import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
-- Credit: @ThatServerGuy

/-!
# From signed incidence to a local extension problem

The total triangle count forces a vertex of degree eight with more
than twelve link edges, unless every nonisolated vertex has degree
eight and exactly twelve link edges.

For equality, a negative sum on a single nonmaximal triangle would
extend the signing. The square incidence matrix therefore precludes
four-cliques. A low-degree deletion cannot make a link bipartite.
On eight vertices this forces every link to be cubic. A four-cycle in
a cubic link supports an alternating signing. Hall's theorem on the
remaining rows then propagates the signs, eliminating equality.

In the strict case a link with more than twelve edges on eight vertices
must contain a triangle. Deleting a star yields the exterior signing
appearing in the second step.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
/- The triangle count forces positive surplus at a degree-eight vertex
or equality throughout the nonisolated part of the obstruction. -/

namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

-- count_six and the star extension below reuse @ThatServerGuy's earlier proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean#L1292-L1531
private lemma count_six (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
    let N := fun v => univ.filter (J.Adj v)
    6 * (J.cliqueFinset 3).card ≤
      ∑ v, ∑ u ∈ N v, ((N v).filter (J.Adj u)).card := by
  intro N
  let T := J.cliqueFinset 3
  let incid := fun (v u : Fin n) (t : Finset (Fin n)) => v ∈ t ∧ u ∈ t
  have first (t) (ht : t ∈ T) :
      6 ≤ ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
    obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have inside (v) (hv : v ∈ t) : 2 ≤ ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have eq := card_erase_of_mem hv
      have sub : t.erase v ⊆ (N v).filter fun u => incid v u t := by
        intro u hu
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cl hv h ne.symm⟩,hv,h⟩
      have := card_le_card sub
      omega
    have z := sum_le_sum inside
    rw [sum_const, smul_eq_mul, sz] at z
    exact z.trans (sum_le_sum_of_subset (subset_univ _))
  have last (v u : Fin n) (hu : u ∈ N v) :
      (∑ t ∈ T, if incid v u t then (1:ℕ) else 0) ≤ ((N v).filter (J.Adj u)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have vu : J.Adj v u := (mem_filter.mp hu).2
    let B := (N v).filter (J.Adj u)
    have sub : T.filter (incid v u) ⊆ B.image (fun w => ({v,u,w} : Finset (Fin n))) := by
      intro t ht
      obtain ⟨ht,hv,hu⟩ := mem_filter.mp ht
      obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have more : ¬ t ⊆ ({v,u} : Finset (Fin n)) := by
        intro sub
        have := card_le_card sub
        rw [card_pair vu.ne, sz] at this
        omega
      obtain ⟨w,hw,no⟩ := not_subset.mp more
      simp only [mem_insert,mem_singleton,not_or] at no
      have h : w ∈ B := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,cl hv hw (Ne.symm no.1)⟩,cl hu hw (Ne.symm no.2)⟩
      refine mem_image.mpr ⟨w,h,eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩⟩
      rw [card_insert_of_notMem (by simp [vu.ne, Ne.symm no.1]),card_pair (Ne.symm no.2),sz]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑ _t ∈ T, (6:ℕ) := by simp [T,mul_comm]
    _ ≤ ∑ t ∈ T, ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := sum_le_sum first
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      exact sum_le_sum (last v)

/-- Each edge of a link contributes at both ends. -/
lemma link_even61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (A.filter (J.Adj x)).card) = 2*m := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + (A.filter (J.Adj x)).card,?_⟩
    have count : (∑ y ∈ A, ((insert x A).filter (J.Adj y)).card) =
        (∑ y ∈ A, (A.filter (J.Adj y)).card) + (A.filter (J.Adj x)).card := by
      rw [card_filter (J.Adj x),← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [filter_insert,J.adj_comm y x]
      split
      · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
      simp
    rw [sum_insert hx,filter_insert,if_neg (J.irrefl (v := x)),count,hm]
    omega

lemma euler61 (G J : SimpleGraph (Fin n)) :
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  (∀ v, q v ≤ 8 ∨ (q v = 9 ∧ M v + high v ≤ 27)) →
    (∃ v, q v = 8 ∧ 24 < M v) ∨
    ((∀ v, 0 < q v → q v = 8 ∧ M v = 24) ∧ (∃ v, 0 < q v) ∧
      (J.cliqueFinset 3).card = J.edgeFinset.card) := by
  intro V good P q M high data none
  obtain ⟨_,bad,_,hall,_,low⟩ := data
  have pos : ∃ v, 0 < q v := by
    by_contra! nonpos
    apply bad
    refine ⟨⊥,bot_le,cliqueFree_bot (by decide),?_⟩
    intro t ht cl
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ht.2
    have present : 0 < q x := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,cl hx hy ne⟩⟩
    exact ((nonpos x).not_gt present).elim
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [P]
  have enough : ∑ v, 3 * q v ≤ ∑ v, M v := by
    have z := count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  by_cases hit : ∃ v, q v = 8 ∧ 24 < M v
  · exact Or.inl hit
  have upper (v) (_ : v ∈ univ) : M v ≤ 3*q v := by
    rcases none v with small | nine
    · by_cases hv : (P v).Nonempty
      · have exact8 := le_antisymm small (low v hv).1
        have le := le_of_not_gt (fun h => hit ⟨v,exact8,h⟩)
        omega
      simp [M,q,not_nonempty_iff_eq_empty.mp hv]
    omega
  have sq : (J.cliqueFinset 3).card = J.edgeFinset.card := by
    have le : 6 * (J.cliqueFinset 3).card ≤ ∑ v, 3 * q v :=
      (count_six J).trans (sum_le_sum upper)
    rw [← mul_sum] at le
    simp_rw [qeq] at le
    rw [J.sum_degrees_eq_twice_card_edges] at le
    omega
  refine Or.inr ⟨?_,pos,sq⟩
  intro v hv
  have equal : 3*q v ≤ M v := by
    by_contra! lt
    exact enough.not_gt (sum_lt_sum upper ⟨v,mem_univ _,lt⟩)
  have ub := upper v (mem_univ _)
  have lo := (low v (card_pos.mp hv)).1
  obtain ⟨m,hm⟩ := link_even61 J (P v)
  change M v = 2*m at hm
  have := none v
  omega

-- The star construction below is adapted from @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
/-- The exterior signing on the link admits no independent set meeting all
maximal link cliques still unhit. -/
lemma linkBlock61 (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧
        ∀ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) →
          ∃ t : Finset (Fin n), t.Nonempty ∧
            Maximal (fun Q : Finset (Fin n) => Q ⊆ N ∧ J.IsClique (Q : Set (Fin n))) t ∧
            (∀ x ∈ t, x ∉ A) ∧ ∀ x ∈ t, ∀ y ∈ t, ¬ R.Adj x y := by
  intro Good sub bad minimal v u hvu N
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  refine ⟨R,rsub.trans lt.le,tf,?_⟩
  intro A hA indep
  by_contra none
  have link (t : Finset (Fin n)) (ne : t.Nonempty)
      (maxi : Maximal (fun Q : Finset (Fin n) => Q ⊆ N ∧ J.IsClique (Q : Set (Fin n))) t) :
      (∃ x ∈ t, x ∈ A) ∨ ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
    by_contra! no
    exact none ⟨t,ne,maxi,no⟩
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨hne, hmax⟩ :=
        OMA.R_Erdos151_erdos_151_R3.erase_in_link J univ t v hv hbig (subset_univ _)
      rcases link (t.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hv,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

/-- A vertex in a link cannot be adjacent to all but itself and at most
one further vertex. Its non-neighbours would be an independent transversal. -/
lemma linkMax61 (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      (N.filter (J.Adj u)).card + 3 ≤ N.card := by
  intro Good sub bad minimal v u hvu N
  obtain ⟨R,le,_,block⟩ := linkBlock61 G J sub bad minimal v u hvu
  by_contra! large
  let A := N \ N.filter (J.Adj u)
  have hA : A ⊆ N := sdiff_subset
  have hu : u ∈ N := mem_filter.mpr ⟨mem_univ _,hvu⟩
  have ua : u ∈ A := mem_sdiff.mpr ⟨hu,fun h => J.irrefl (mem_filter.mp h).2⟩
  have missed (x) (hx : x ∈ A) : ¬ J.Adj u x := fun e =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hA hx,e⟩)
  have size : A.card ≤ 2 := by
    unfold A
    rw [card_sdiff_of_subset (filter_subset _ _)]
    omega
  have indep : R.IsIndepSet (A : Set (Fin n)) := by
    intro x hx y hy ne xy
    have xu : x ≠ u := fun e => missed y hy (e ▸ le xy)
    have yu : y ≠ u := fun e => missed x hx (e ▸ (le xy).symm)
    have tiny : (A.erase u).card ≤ 1 := by rw [card_erase_of_mem ua]; omega
    exact ne (card_le_one.mp tiny x (mem_erase.mpr ⟨xu,hx⟩) y (mem_erase.mpr ⟨yu,hy⟩))
  obtain ⟨t,_,maxi,dis,_⟩ := block A hA indep
  have joined (x) (hx : x ∈ t) : J.Adj u x := by
    by_contra no
    exact dis x hx (mem_sdiff.mpr ⟨maxi.1.1 hx,fun h => no (mem_filter.mp h).2⟩)
  have cl : J.IsClique ((insert u t : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    exact maxi.1.2.insert (fun x hx _ => joined x hx)
  have ut : u ∈ t := maxi.2 ⟨insert_subset hu maxi.1.1,cl⟩
    (subset_insert _ _) (mem_insert_self _ _)
  exact dis u ut ua

end Assignment61

/- Every triangle in the equality case must be maximal. The incidence
argument adapts the strict Hall and signed extension arguments by @ThatServerGuy. -/
namespace Assignment61.Mark
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def On (e : Sym2 (Fin n)) (t : Finset (Fin n)) : Prop :=
  e ∈ t.sym2 ∧ ¬e.IsDiag

def Active (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, On e t

def Hits (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∈ X, On e t

private noncomputable def incidence (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n))) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun f t := ∑ e : X with On e.val t.val, f e
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext t
    simp [Finset.mul_sum]

/-- The signs of any vector annihilated by incidence balance on every triangle. -/
private lemma signs {G : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
    {Q : Finset (Fin n)} (f : X → ℚ)
    (hf : incidence X (((G.cliqueFinset 3).filter (Hits X)).erase Q) f = 0)
    (t : Finset (Fin n)) (ht : t ∈ G.cliqueFinset 3) (hneq : t ≠ Q) :
    Hits ((univ.filter fun e : X => 0 < f e).image Subtype.val) t ↔
    Hits ((univ.filter fun e : X => f e < 0).image Subtype.val) t := by
  have hsum : ∀ e : X, On e.val t → (∑ i : X with On i.val t, f i) = 0 := by
    intro e he
    exact congrFun hf ⟨t, mem_erase.mpr ⟨hneq, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩⟩
  constructor
  · rintro ⟨x, hx, hx'⟩
    by_contra hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_gt
    apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  · rintro ⟨x, hx, hx'⟩
    by_contra hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_lt
    apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩


variable {G : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

private lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    On s(x,y) t ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [On, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

private lemma hit_pair {t : Finset (Fin n)} (h : Hits P t) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

private lemma active_adj {x y : Fin n} (h : Active G s(x,y)) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

private lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ On s(x,y) q := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

private lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ Hits N t := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

private lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, Active G e) (hit : Hits N t) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ Hits N q := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

private lemma other_triangle {Q t : Finset (Fin n)} (hQ : ¬ G.IsBigMaximalClique Q)
    (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, Active G e) (hit : Hits N t) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ Hits N q ∧ q ≠ Q := by
  obtain ⟨q,hq,hqt,hh⟩ := negative_triangle ht hn hit
  by_cases eq : q = Q
  · subst q
    obtain ⟨z,zt,zq⟩ := not_subset.mp
      (show ¬t ⊆ Q from fun inc => hQ ((Subset.antisymm inc hqt : t = Q) ▸ ht))
    obtain ⟨x,hx,y,hy,hne,he⟩ := hit_pair hh
    have xz : x ≠ z := fun e => zq (e ▸ hx)
    have yz : y ≠ z := fun e => zq (e ▸ hy)
    refine ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨ht.1.1 (hqt hx) (hqt hy) hne, ht.1.1 (hqt hx) zt xz,
        ht.1.1 (hqt hy) zt yz⟩), ?_, ⟨_,he,on_pair.mpr ⟨by simp,by simp,hne⟩⟩, ?_⟩
    · exact insert_subset (hqt hx) (insert_subset (hqt hy) (singleton_subset_iff.mpr zt))
    · intro h
      exact zq (h ▸ (show z ∈ ({x,y,z} : Finset _) by simp))
  · exact ⟨q,hq,hqt,hh,eq⟩


def Good (G L : SimpleGraph (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
      ∃ x ∈ t, ∃ y ∈ t, F.Adj x y

variable {J : SimpleGraph (Fin n)}

private theorem impossible {Q : Finset (Fin n)} (hQ : ¬ J.IsBigMaximalClique Q)
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, Active J e) (hn : ∀ e ∈ N, Active J e)
    (hb : ∀ t ∈ J.cliqueFinset 3, t ≠ Q → (Hits P t ↔ Hits N t))
    (special : Hits P Q → Hits N Q) (ne : N.Nonempty ∨ P.Nonempty) : False := by
  have fwd : ∀ t ∈ J.cliqueFinset 3, Hits P t → Hits N t := by
    intro t ht
    by_cases e : t = Q
    · exact e.symm ▸ special
    · exact (hb t ht e).mp
  have nonempty : N.Nonempty := by
    rcases ne with h|⟨e,he⟩
    · exact h
    obtain ⟨q,hq,heq⟩ := hp _ he
    obtain ⟨a,ha,_⟩ := fwd q hq ⟨_,he,heq⟩
    exact ⟨a,ha⟩
  have lt : J.deleteEdges N < J := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    obtain ⟨e,he⟩ := nonempty
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (h (active_adj (hn _ he)))).2 he
  obtain ⟨F,le,free,hit⟩ := minimal _ lt
  apply bad
  let R : SimpleGraph (Fin n) := {
    Adj x y := F.Adj x y ∨ s(x,y) ∈ P
    symm := by
      constructor
      intro x y h
      rw [Sym2.eq_swap]
      exact h.imp Adj.symm id
    loopless := by
      constructor
      intro x h
      exact h.elim (fun e => e.ne rfl) (fun e => (active_adj (hp _ e)).ne rfl)
  }
  have rl : R ≤ J.deleteEdges N := by
    intro x y h
    exact h.elim (fun a => le a) fun e =>
      deleteEdges_adj.mpr ⟨active_adj (hp _ e),disjoint_left.mp hd e⟩
  have rj : R ≤ J := rl.trans (deleteEdges_le _)
  refine ⟨R,rj,?_,?_⟩
  · intro t ht
    have jt : t ∈ J.cliqueFinset 3 := mem_cliqueFinset_iff.mpr (IsNClique.mono rj ht)
    have nt := untouched (N := N) (IsClique.mono rl (R.isNClique_iff.mp ht).1)
    refine free t (F.isNClique_iff.mpr ⟨?_,(R.isNClique_iff.mp ht).2⟩)
    intro x hx y hy ne
    exact ((R.isNClique_iff.mp ht).1 hx hy ne).resolve_right fun e =>
      nt (fwd t jt ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩)
  intro t tg tj
  by_cases bad : ∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag
  · have big : J.IsBigMaximalClique t :=
      ⟨⟨tj,fun _ hc => tg.1.2 (IsClique.mono sub hc)⟩,tg.2⟩
    obtain ⟨q,hq,hqt,qn,ne⟩ := other_triangle hQ big hn bad
    obtain ⟨x,hx,y,hy,_,e⟩ := hit_pair ((hb _ hq ne).mpr qn)
    exact ⟨x,hqt hx,y,hqt hy,Or.inr e⟩
  have keep : (J.deleteEdges N).IsClique (t : Set (Fin n)) :=
    fun _ hx _ hy ne => deleteEdges_adj.mpr ⟨tj hx hy ne,
      fun e => bad ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := hit t tg keep
  exact ⟨x,hx,y,hy,Or.inl e⟩

/-- One nonmaximal triangle may be discarded. -/
theorem erase_bound (G J : SimpleGraph (Fin n)) (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, Active J e) (Q : Finset (Fin n)) (hQ : ¬ J.IsBigMaximalClique Q) :
    X.card ≤ (((J.cliqueFinset 3).filter (Hits X)).erase Q).card := by
  let Y := ((J.cliqueFinset 3).filter (Hits X)).erase Q
  suffices hinj : Function.Injective (incidence X Y) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, Active J e := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ J.cliqueFinset 3, t ≠ Q → (Hits P t ↔ Hits N t) := signs f hf
  have empty : ¬ (N.Nonempty ∨ P.Nonempty) := by
    intro non
    by_cases hn : Hits N Q
    · exact impossible hQ sub bad minimal hd (ha _) (ha _) hb (fun _ => hn) non
    · exact impossible hQ sub bad minimal hd.symm (ha _) (ha _) (fun t ht nt => (hb t ht nt).symm)
        (fun hit => (hn hit).elim) non.symm
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => empty (Or.inr
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)
  · exact not_lt.mp fun he => empty (Or.inl
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩)

end Assignment61.Mark

namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical
variable {n : ℕ}

lemma active61 (J : SimpleGraph (Fin n))
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card) :
    ∀ e ∈ J.edgeFinset, Active J e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : J.Adj x y := by simpa using he
    obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (many x y xy))
    obtain ⟨h,yz⟩ := mem_filter.mp hz
    have xz := (mem_filter.mp h).2
    exact ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩),
      on_pair.mpr ⟨by simp,by simp,xy.ne⟩⟩

lemma noFour61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card) :
    ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False := by
  intro v a b c va vb vc ab ac bc
  let Q : Finset (Fin n) := {a,b,c}
  have qt : Q ∈ J.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have qn : ¬ J.IsBigMaximalClique Q := by
    intro h
    have vv : ∀ x ∈ Q, J.Adj v x := by
      intro x hx
      simp only [Q,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact va
      · exact vb
      · exact vc
    have ext : J.IsClique (↑(insert v Q) : Set (Fin n)) := by
      rw [coe_insert]
      exact h.1.1.insert fun x hx _ => vv x hx
    exact J.irrefl (vv v (h.1.2 ext (subset_insert v Q) (mem_insert_self _ _)))
  have lower := erase_bound G J sub bad minimal J.edgeFinset (active61 J many) Q qn
  have inc : (((J.cliqueFinset 3).filter (Hits J.edgeFinset)).erase Q) ⊆
      (J.cliqueFinset 3).erase Q := by
    intro t ht
    exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_filter.mp (mem_of_mem_erase ht)).1⟩
  exact (card_erase_lt_of_mem qt).not_ge (eq.le.trans (lower.trans (card_le_card inc)))

end Assignment61

/- A four-cycle in a cubic link extends to a perfect incidence matching.
A hypothetical Hall defect leaves at most one partially covered triangle
off the cycle. Two-edge connectivity then propagates membership at the
ends of a rim edge, giving two different partially covered triangles. -/

namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical

namespace Rim
variable {n : ℕ} {J : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
  {v a b c d : Fin n} {t : Finset (Fin n)}

private lemma three (cubic : ∀ x y, J.Adj x y →
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (e : Sym2 (Fin n)) (he : e ∈ J.edgeFinset) :
    3 ≤ ((J.cliqueFinset 3).filter (On e)).card := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : J.Adj x y := by simpa using he
    refine le_trans (cubic x y xy).ge ?_
    apply card_le_card_of_injOn (fun z => ({x,y,z} : Finset (Fin n)))
    · intro z hz
      obtain ⟨hx,yz⟩ := mem_filter.mp hz
      have xz := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
        (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩),on_pair.mpr ⟨by simp,by simp,xy.ne⟩⟩
    intro z hz w _ eq
    obtain ⟨hx,yz⟩ := mem_filter.mp hz
    have xz := (mem_filter.mp hx).2
    change ({x,y,z} : Finset (Fin n)) = {x,y,w} at eq
    have h : z ∈ ({x,y,w} : Finset (Fin n)) := eq ▸
      (show z ∈ ({x,y,z} : Finset (Fin n)) by simp)
    simpa [xz.ne.symm,yz.ne.symm] using h

private lemma edges (e : Sym2 (Fin n)) (h : On e {a,b,c}) :
    e = s(a,b) ∨ e = s(a,c) ∨ e = s(b,c) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,ne⟩ := on_pair.mp h
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact .inl rfl | exact .inr (.inl rfl)
            | exact .inr (.inr rfl) | exact .inl Sym2.eq_swap
            | exact .inr (.inl Sym2.eq_swap) | exact .inr (.inr Sym2.eq_swap)

private def Gap (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∉ X, On e t

private noncomputable def count (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) :=
  (X.filter fun e => On e t).card

private lemma degree (ht : t ∈ J.cliqueFinset 3) :
    count X t + (if Gap X t then 1 else 0) ≤ 3 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp
    (J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).2
  let A : Finset (Sym2 (Fin n)) := {s(a,b),s(a,c),s(b,c)}
  have inc (e) (he : On e {a,b,c}) : e ∈ A := by
    simp only [A,mem_insert,mem_singleton]
    exact edges e he
  have sub : (X.filter fun e => On e {a,b,c}) ⊆ A :=
    fun e he => inc e (mem_filter.mp he).2
  unfold count
  split
  · next h =>
    obtain ⟨e,ex,he⟩ := h
    have less := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨e,inc e he,fun h => ex (mem_filter.mp h).1⟩)
    exact Nat.lt_of_lt_of_le less card_le_three
  · exact (card_le_card sub).trans card_le_three

private lemma rim (a' : s(v,a) ∉ X) (b' : s(v,b) ∉ X) :
    count X {v,a,b} ≤ if s(a,b) ∈ X then 1 else 0 := by
  have inc : (X.filter fun e => On e {v,a,b}) ⊆
      ({s(a,b)} : Finset (Sym2 (Fin n))).filter (· ∈ X) := by
    intro e he
    obtain ⟨ex,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_singleton.mpr ?_,ex⟩
    exact ((edges e h).resolve_left (fun eq => a' (eq ▸ ex))).resolve_left
      (fun eq => b' (eq ▸ ex))
  exact (card_le_card inc).trans_eq (by rw [card_filter,sum_singleton])

private lemma insert_sum {α : Type} [DecidableEq α] (f : α → ℕ) (x : α) (s : Finset α) :
    ∑ t ∈ insert x s, f t ≤ f x + ∑ t ∈ s, f t := by
  by_cases h : x ∈ s
  · rw [insert_eq_of_mem h]
    omega
  rw [sum_insert h]

private lemma lost (va : s(v,a) ∉ X) (vb : s(v,b) ∉ X) (vc : s(v,c) ∉ X) (vd : s(v,d) ∉ X) :
    (∑ t ∈ ({ {v,a,b}, {v,b,c}, {v,c,d}, {v,d,a} } : Finset (Finset (Fin n))), count X t) ≤
    (if s(a,b) ∈ X then 1 else 0) + (if s(b,c) ∈ X then 1 else 0) +
    (if s(c,d) ∈ X then 1 else 0) + (if s(d,a) ∈ X then 1 else 0) := by
  refine le_trans (insert_sum _ _ _) ?_
  rw [add_assoc, add_assoc]
  apply Nat.add_le_add (rim va vb)
  refine le_trans (insert_sum _ _ _) ?_
  apply Nat.add_le_add (rim vb vc)
  refine le_trans (insert_sum _ _ _) ?_
  rw [sum_singleton]
  exact Nat.add_le_add (rim vc vd) (rim vd va)

private lemma gap_bound (cubic : ∀ x y, J.Adj x y →
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (inc : X ⊆ J.edgeFinset) (R : Finset (Finset (Fin n))) :
    let Y := (J.cliqueFinset 3 \ R).filter (Hits X)
    3 * X.card + (Y.filter (Gap X)).card ≤ 3 * Y.card + ∑ t ∈ R, count X t := by
  intro Y
  let T := J.cliqueFinset 3
  have lb : 3 * X.card ≤ ∑ t ∈ T, count X t := calc
    _ = ∑ _ ∈ X, (3 : ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ e ∈ X, (T.filter (On e)).card := sum_le_sum fun e he => three cubic e (inc he)
    _ = _ := by simp only [count,card_filter]; rw [sum_comm]
  have cover : T ⊆ (T \ R) ∪ R := by
    intro t ht
    by_cases h : t ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)
  have dis : Disjoint (T \ R) R := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have ub := lb.trans (sum_le_sum_of_subset cover)
  have eq : (∑ t ∈ Y, count X t) = ∑ t ∈ T \ R, count X t := by
    apply sum_subset (filter_subset _ _)
    intro t ht nt
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun e he =>
      nt (mem_filter.mpr ⟨ht,e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)
  rw [sum_union dis,← eq] at ub
  have lim := sum_le_sum (s := Y) (fun t h => degree (X := X)
    (mem_sdiff.mp (mem_filter.mp h).1).1)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_comm] at lim
  have named : (∑ t ∈ Y, count X t) + (Y.filter (Gap X)).card ≤ 3 * Y.card := lim
  omega

private def Mixed (J : SimpleGraph (Fin n)) : Prop :=
  ∀ p v, J.Adj p v → ∀ f : Fin n → Prop,
    (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) → (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
    ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
      J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d)

private noncomputable def holes (J : SimpleGraph (Fin n)) (X : Finset (Sym2 (Fin n)))
    (R : Finset (Finset (Fin n))) :=
  ((J.cliqueFinset 3 \ R).filter (Hits X)).filter (Gap X)

private lemma hole {p x y : Fin n} {R : Finset (Finset (Fin n))}
    (px : J.Adj p x) (py : J.Adj p y) (xy : J.Adj x y)
    (yes : s(p,x) ∈ X) (no : s(p,y) ∉ X) (out : ({p,x,y} : Finset (Fin n)) ∉ R) :
    ({p,x,y} : Finset (Fin n)) ∈ holes J X R :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨px,py,xy⟩),out⟩,
    _,yes,on_pair.mpr ⟨by simp,by simp,px.ne⟩⟩,
    _,no,on_pair.mpr ⟨by simp,by simp,py.ne⟩⟩

private lemma propagate {p : Fin n} {R : Finset (Finset (Fin n))}
    (mixed : Mixed J) (center : ∀ t ∈ R, v ∈ t)
    (few : (holes J X R).card ≤ 1) (pv : J.Adj p v)
    (hit : ∃ x, J.Adj p x ∧ x ≠ v ∧ s(p,x) ∈ X) :
    ∀ y, J.Adj p y → y ≠ v → s(p,y) ∈ X := by
  intro y py yv
  by_contra miss
  obtain ⟨a,b,c,d,pa,av,fa,pb,bv,fb,ab,pc,cv,fc,pd,dv,fd,cd,ne⟩ :=
    mixed p v pv (fun x => s(p,x) ∈ X) hit ⟨y,py,yv,miss⟩
  have h1 := hole pa pb ab fa fb (R := R) fun h =>
    (show v ∉ ({p,a,b} : Finset (Fin n)) by simp [pv.ne.symm,av.symm,bv.symm]) (center _ h)
  have h2 := hole pc pd cd fc fd (R := R) fun h =>
    (show v ∉ ({p,c,d} : Finset (Fin n)) by simp [pv.ne.symm,cv.symm,dv.symm]) (center _ h)
  have eq := card_le_one.mp few _ h1 _ h2
  have ac : a = c := by
    have ad : a ≠ d := fun e => fd (e ▸ fa)
    have mem : a ∈ ({p,c,d} : Finset (Fin n)) := eq ▸
      (show a ∈ ({p,a,b} : Finset (Fin n)) by simp)
    simpa [pa.ne.symm,ad] using mem
  have bd : b = d := by
    have bc : b ≠ c := fun e => fb (e.symm ▸ fc)
    have mem : b ∈ ({p,c,d} : Finset (Fin n)) := eq ▸
      (show b ∈ ({p,a,b} : Finset (Fin n)) by simp)
    simpa [pb.ne.symm,bc] using mem
  exact (ne.elim (· ac) (· bd))

private lemma third (nf : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
    J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c)
    (ab : J.Adj a b) (bc : J.Adj b c) :
    ∃ z, J.Adj a z ∧ J.Adj v z ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  let U := (univ.filter (J.Adj v)).filter (J.Adj a)
  have more : ¬ U ⊆ {b,d} := by
    intro h
    have := (card_le_card h).trans card_le_two
    have eq : U.card = 3 := cubic _ _ va
    omega
  obtain ⟨z,hz,no⟩ := not_subset.mp more
  obtain ⟨h,az⟩ := mem_filter.mp hz
  simp only [mem_insert,mem_singleton,not_or] at no
  exact ⟨z,az,(mem_filter.mp h).2,az.ne.symm,no.1,
    fun eq => nf v a b c va vb vc ab (eq ▸ az) bc,no.2⟩

end Rim
open Rim

lemma rimHall61 {n : ℕ} (J : SimpleGraph (Fin n))
    (nf : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (mixed : ∀ p v, J.Adj p v → ∀ f : Fin n → Prop,
      (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) → (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
      ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
        J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d))
    (v a b c d : Fin n) (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c)
    (vd : J.Adj v d) (ab : J.Adj a b) (bc : J.Adj b c) (cd : J.Adj c d)
    (da : J.Adj d a) (_ac : a ≠ c) (_bd : b ≠ d) :
    let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
    let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
    ∀ X ⊆ J.edgeFinset \ W, X.card ≤ ((J.cliqueFinset 3 \ R).filter (Hits X)).card := by
  intro W R X sub
  by_contra! defect
  have exc (e) (he : e ∈ W) : e ∉ X := fun h => (mem_sdiff.mp (sub h)).2 he
  have ma : s(v,a) ∉ X := exc _ (by simp [W])
  have mb : s(v,b) ∉ X := exc _ (by simp [W])
  have mc : s(v,c) ∉ X := exc _ (by simp [W])
  have md : s(v,d) ∉ X := exc _ (by simp [W])
  have gap := gap_bound cubic (sub.trans sdiff_subset) R
  have loss := lost ma mb mc md
  have cost : 3 + (holes J X R).card ≤
      (if s(a,b) ∈ X then 1 else 0) + (if s(b,c) ∈ X then 1 else 0) +
      (if s(c,d) ∈ X then 1 else 0) + (if s(d,a) ∈ X then 1 else 0) := by
    apply le_trans _ loss
    change 3 + (((J.cliqueFinset 3 \ R).filter (Hits X)).filter (Gap X)).card ≤
      ∑ t ∈ R, count X t
    dsimp only at gap
    omega
  have ub (x y : Fin n) : (if s(x,y) ∈ X then 1 else 0) ≤ 1 := by split <;> decide
  have u1 := ub a b
  have u2 := ub b c
  have u3 := ub c d
  have u4 := ub d a
  have few : (holes J X R).card ≤ 1 := by omega
  have hitA : ∃ x, J.Adj a x ∧ x ≠ v ∧ s(a,x) ∈ X := by
    by_cases ha : s(a,b) ∈ X
    · exact ⟨b,ab,vb.ne.symm,ha⟩
    have hd : s(d,a) ∈ X := by by_contra no; rw [if_neg ha,if_neg no] at cost; omega
    exact ⟨d,da.symm,vd.ne.symm,Sym2.eq_swap ▸ hd⟩
  have hitB : ∃ x, J.Adj b x ∧ x ≠ v ∧ s(b,x) ∈ X := by
    by_cases hb : s(b,c) ∈ X
    · exact ⟨c,bc,vc.ne.symm,hb⟩
    have ha : s(a,b) ∈ X := by by_contra no; rw [if_neg hb,if_neg no] at cost; omega
    exact ⟨a,ab.symm,va.ne.symm,Sym2.eq_swap ▸ ha⟩
  have center (t) (h : t ∈ R) : v ∈ t := by
    simp only [R,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp
  have avoid (z) (zv : z ≠ v) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
      (zd : z ≠ d) (p) : ({p,z,v} : Finset (Fin n)) ∉ R := by
    intro h
    have hz : z ∈ ({p,z,v} : Finset (Fin n)) := by simp
    simp only [R,mem_insert,mem_singleton] at h
    rcases h with e|e|e|e <;> rw [e] at hz <;> simp [zv,za,zb,zc,zd] at hz
  obtain ⟨x,ax,vx,xa,xb,xc,xd⟩ := third (d := d) nf cubic va vb vc ab bc
  obtain ⟨y,by',vy,yb,yc,yd,ya⟩ := third (d := a) nf cubic vb vc vd bc cd
  have yesA := propagate mixed center few va.symm hitA x ax vx.ne.symm
  have yesB := propagate mixed center few vb.symm hitB y by' vy.ne.symm
  have h1 := hole ax va.symm vx.symm yesA
    (show s(a,v) ∉ X by rw [Sym2.eq_swap]; exact ma)
    (avoid x vx.ne.symm xa xb xc xd a)
  have h2 := hole by' vb.symm vy.symm yesB
    (show s(b,v) ∉ X by rw [Sym2.eq_swap]; exact mb)
    (avoid y vy.ne.symm ya yb yc yd b)
  have eq := card_le_one.mp few _ h1 _ h2
  have z : a ∈ ({a,x,v} : Finset (Fin n)) := by simp
  rw [eq] at z
  simp [ab.ne,ya.symm,va.ne.symm] at z

end Assignment61

/- An alternating partial signing of reserved triangles is incompatible
with a matching of the remaining rows to unused incident columns. -/
namespace Assignment61
open Finset SimpleGraph Mark
open scoped Classical
namespace Mark
variable {n : ℕ}

lemma noSigns61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (P N : Finset (Sym2 (Fin n))) (incP : P ⊆ J.edgeFinset) (incN : N ⊆ J.edgeFinset)
    (dis : Disjoint P N) (ne : N.Nonempty ∨ P.Nonempty)
    (bal : ∀ t ∈ J.cliqueFinset 3, Hits P t ↔ Hits N t) : False := by
  have no : ¬ J.IsBigMaximalClique ∅ := by
    intro h
    simpa using h.2
  apply impossible no sub bad minimal dis
    (fun e he => active61 J many _ (incP he)) (fun e he => active61 J many _ (incN he))
    (fun t ht _ => bal t ht) _ ne
  rintro ⟨e,_,he,_⟩
  simp at he

end Mark

private lemma enlargeHits61 {A : Finset (Sym2 (Fin n))} {t : Finset (Fin n)}
    (h : Hits A t) (e : Sym2 (Fin n)) : Hits (insert e A) t := by
  obtain ⟨x,hx,m⟩ := h
  exact ⟨x,mem_insert_of_mem hx,m⟩

private lemma grow61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (R : Finset (Finset (Fin n))) (f : Finset (Fin n) → Sym2 (Fin n))
    (inj : Set.InjOn f (↑(J.cliqueFinset 3 \ R)))
    (fit : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ J.edgeFinset ∧ On (f t) t)
    (k : ℕ) (P N : Finset (Sym2 (Fin n))) (incP : P ⊆ J.edgeFinset)
    (incN : N ⊆ J.edgeFinset) (dis : Disjoint P N) (ne : N.Nonempty ∨ P.Nonempty)
    (bal : ∀ t ∈ R, Hits P t ∧ Hits N t)
    (used : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ P ∪ N → Hits P t ∧ Hits N t)
    (bound : J.edgeFinset.card ≤ P.card + N.card + k) : False := by
  induction k using Nat.strong_induction_on generalizing P N with
  | h k ih =>
    have step (A B : Finset (Sym2 (Fin n))) (ha : A ⊆ J.edgeFinset)
        (hb : B ⊆ J.edgeFinset) (sep : Disjoint A B)
        (start : ∀ t ∈ R, Hits A t ∧ Hits B t)
        (done : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ A ∪ B → Hits A t ∧ Hits B t)
        (bd : J.edgeFinset.card ≤ A.card + B.card + k) :
        ∀ t ∈ J.cliqueFinset 3, Hits A t → Hits B t := by
      intro t ht hit
      by_contra no
      have tr : t ∈ J.cliqueFinset 3 \ R :=
        mem_sdiff.mpr ⟨ht,fun h => no (start t h).2⟩
      have fresh : f t ∉ A ∪ B := fun h => no (done t tr h).2
      have avoidA : f t ∉ A := fun h => fresh (mem_union_left _ h)
      have avoidB : f t ∉ B := fun h => fresh (mem_union_right _ h)
      have lower := card_lt_card (show A ∪ B ⊂ J.edgeFinset from
        ⟨union_subset ha hb,fun h => fresh (h (fit t tr).1)⟩)
      rw [card_union_of_disjoint sep] at lower
      refine ih (k-1) (by omega) A (insert (f t) B) ha
        (insert_subset (fit t tr).1 hb) (Finset.disjoint_insert_right.mpr ⟨avoidA,sep⟩)
        (.inl (insert_nonempty _ _)) ?_ ?_ ?_
      · exact fun q hq => ⟨(start q hq).1,enlargeHits61 (start q hq).2 _⟩
      · intro q hq m
        by_cases e : f q = f t
        · have h : q = t := inj hq tr e
          subst q
          exact ⟨hit,f t,mem_insert_self _ _,(fit t tr).2⟩
        have old : f q ∈ A ∪ B := by
          rcases mem_union.mp m with a|b
          · exact mem_union_left _ a
          exact mem_union_right _ ((mem_insert.mp b).resolve_left e)
        exact ⟨(done q hq old).1,enlargeHits61 (done q hq old).2 _⟩
      rw [card_insert_of_notMem avoidB]
      omega
    apply noSigns61 G J sub bad minimal many P N incP incN dis ne
    intro t ht
    refine ⟨step P N incP incN dis bal used bound t ht,?_⟩
    apply step N P incN incP dis.symm (fun q hq => (bal q hq).symm) _ (by omega) t ht
    intro q hq m
    rw [union_comm] at m
    exact (used q hq m).symm

lemma noExtend61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (P N : Finset (Sym2 (Fin n))) (R : Finset (Finset (Fin n)))
    (incP : P ⊆ J.edgeFinset) (incN : N ⊆ J.edgeFinset)
    (dis : Disjoint P N) (ne : N.Nonempty)
    (bal : ∀ t ∈ R, Hits P t ∧ Hits N t)
    (f : Finset (Fin n) → Sym2 (Fin n))
    (inj : Set.InjOn f (↑(J.cliqueFinset 3 \ R)))
    (fit : ∀ t ∈ J.cliqueFinset 3 \ R, f t ∈ J.edgeFinset \ (P ∪ N) ∧ On (f t) t) :
    False := by
  apply grow61 G J sub bad minimal many R f inj
    (fun t ht => ⟨(mem_sdiff.mp (fit t ht).1).1,(fit t ht).2⟩)
    J.edgeFinset.card P N incP incN dis (.inl ne) bal
  · exact fun t ht m => ((mem_sdiff.mp (fit t ht).1).2 m).elim
  omega


/-- The given Hall estimate is for column sets. Invert its matching to
assign an unused column to every remaining row. -/
private lemma inverseHall61 (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n)))
    (d : Sym2 (Fin n)) (size : Y.card ≤ X.card)
    (hall : ∀ A ⊆ X, A.card ≤ (Y.filter (Hits A)).card) :
    ∃ f : Finset (Fin n) → Sym2 (Fin n), Set.InjOn f Y ∧
      ∀ t ∈ Y, f t ∈ X ∧ On (f t) t := by
  let T := fun e : X => Y.filter (On e.val)
  have h (A : Finset X) : A.card ≤ (A.biUnion T).card := by
    let B := A.image Subtype.val
    have inc : B ⊆ X := by
      intro e he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact z.property
    have eq : B.card = A.card := card_image_of_injective A Subtype.val_injective
    rw [← eq]
    apply (hall B inc).trans
    apply card_le_card
    intro t ht
    obtain ⟨ty,e,em,oe⟩ := mem_filter.mp ht
    obtain ⟨z,za,rfl⟩ := mem_image.mp em
    exact mem_biUnion.mpr ⟨z,za,mem_filter.mpr ⟨ty,oe⟩⟩
  obtain ⟨g,inj,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp h
  have image : univ.image g = Y := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp (fit e)).1
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact size
  have ex (t : Finset (Fin n)) (ht : t ∈ Y) : ∃ e : X, g e = t := by
    rw [← image] at ht
    obtain ⟨e,_,he⟩ := mem_image.mp ht
    exact ⟨e,he⟩
  let f := fun t => if ht : t ∈ Y then (ex t ht).choose.val else d
  have fv (t : Finset (Fin n)) (ht : t ∈ Y) : f t = (ex t ht).choose.val := dif_pos ht
  refine ⟨f,?_,?_⟩
  · intro t ht q hq eq
    rw [fv t ht,fv q hq] at eq
    exact (ex t ht).choose_spec.symm.trans
      ((congrArg g (Subtype.ext eq)).trans (ex q hq).choose_spec)
  intro t ht
  rw [fv t ht]
  refine ⟨(ex t ht).choose.property,?_⟩
  have mem := (mem_filter.mp (fit (ex t ht).choose)).2
  rw [(ex t ht).choose_spec] at mem
  exact mem


private lemma rimCard61 {v a b c d : Fin n}
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) (_vd : v ≠ d)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (da : d ≠ a) (ac : a ≠ c) (bd : b ≠ d) :
    ({{v,a,b},{v,b,c},{v,c,d},{v,d,a}} : Finset (Finset (Fin n))).card = 4 := by
  have first : ({v,a,b} : Finset (Fin n)) ∉ ({ {v,b,c},{v,c,d},{v,d,a} } :
      Finset (Finset (Fin n))) := by
    simp only [mem_insert,mem_singleton,not_or]
    refine ⟨?_,?_,?_⟩
    · intro eq
      have h := eq ▸ (show a ∈ ({v,a,b} : Finset _) by simp)
      simp [va.symm,ab,ac] at h
    · intro eq
      have h := eq ▸ (show a ∈ ({v,a,b} : Finset _) by simp)
      simp [va.symm,ac,da.symm] at h
    intro eq
    have h := eq ▸ (show b ∈ ({v,a,b} : Finset _) by simp)
    simp [vb.symm,bd,ab.symm] at h
  have second : ({v,b,c} : Finset (Fin n)) ∉ ({ {v,c,d},{v,d,a} } :
      Finset (Finset (Fin n))) := by
    simp only [mem_insert,mem_singleton,not_or]
    constructor
    · intro eq
      have h := eq ▸ (show b ∈ ({v,b,c} : Finset _) by simp)
      simp [vb.symm,bc,bd] at h
    intro eq
    have h := eq ▸ (show b ∈ ({v,b,c} : Finset _) by simp)
    simp [vb.symm,bd,ab.symm] at h
  have last : ({v,c,d} : Finset (Fin n)) ≠ {v,d,a} := by
    intro eq
    have h := eq ▸ (show c ∈ ({v,c,d} : Finset _) by simp)
    simp [vc.symm,cd,ac.symm] at h
  rw [card_insert_of_notMem first,card_insert_of_notMem second,card_pair last]

lemma noCycle61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Good G J) (minimal : ∀ L, L < J → Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card)
    (v a b c d : Fin n) (va : J.Adj v a) (vb : J.Adj v b) (vc : J.Adj v c) (vd : J.Adj v d)
    (ab : J.Adj a b) (bc : J.Adj b c) (cd : J.Adj c d) (da : J.Adj d a) (ac : a ≠ c) (bd : b ≠ d)
    (hall :
      let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
      let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
      ∀ X ⊆ J.edgeFinset \ W, X.card ≤ ((J.cliqueFinset 3 \ R).filter (Hits X)).card) :
    False := by
  let W : Finset (Sym2 (Fin n)) := {s(v,a),s(v,b),s(v,c),s(v,d)}
  let R : Finset (Finset (Fin n)) := {{v,a,b},{v,b,c},{v,c,d},{v,d,a}}
  let P : Finset (Sym2 (Fin n)) := {s(v,a),s(v,c)}
  let N : Finset (Sym2 (Fin n)) := {s(v,b),s(v,d)}
  have both : P ∪ N = W := by
    ext e
    simp only [P,N,W,mem_union,mem_insert,mem_singleton]
    tauto
  have rp : R ⊆ J.cliqueFinset 3 := by
    intro t ht
    simp only [R,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨va,vb,ab⟩)
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vb,vc,bc⟩)
    · exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vc,vd,cd⟩)
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vd,va,da⟩)
  have incP : P ⊆ J.edgeFinset := by simp [P,insert_subset_iff,va,vc]
  have incN : N ⊆ J.edgeFinset := by simp [N,insert_subset_iff,vb,vd]
  have incW : W ⊆ J.edgeFinset := both ▸ union_subset incP incN
  have size : (J.cliqueFinset 3 \ R).card ≤ (J.edgeFinset \ W).card := by
    have r4 : R.card = 4 := rimCard61 va.ne vb.ne vc.ne vd.ne ab.ne bc.ne cd.ne da.ne ac bd
    have w4 : W.card ≤ 4 := (card_insert_le _ _).trans (by
      have u := card_insert_le s(v,b) ({s(v,c),s(v,d)} : Finset (Sym2 (Fin n)))
      have h := card_insert_le s(v,c) ({s(v,d)} : Finset (Sym2 (Fin n)))
      rw [card_singleton] at h
      omega)
    rw [card_sdiff_of_subset rp,card_sdiff_of_subset incW,eq,r4]
    omega
  obtain ⟨f,inj,fit⟩ := inverseHall61 _ _ s(v,a) size hall
  rw [← both] at fit
  apply noExtend61 G J sub bad minimal many P N R incP incN _ (insert_nonempty _ _) _ f inj fit
  · simp [P,N,va.ne,vc.ne]
    exact ⟨⟨ab.ne.symm,bc.ne⟩,da.ne,cd.ne.symm⟩
  intro t ht
  simp only [R,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨⟨s(v,a),by simp [P],by simp [On,va.ne]⟩,⟨s(v,b),by simp [N],by simp [On,vb.ne]⟩⟩
  · exact ⟨⟨s(v,c),by simp [P],by simp [On,vc.ne]⟩,⟨s(v,b),by simp [N],by simp [On,vb.ne]⟩⟩
  · exact ⟨⟨s(v,c),by simp [P],by simp [On,vc.ne]⟩,⟨s(v,d),by simp [N],by simp [On,vd.ne]⟩⟩
  exact ⟨⟨s(v,a),by simp [P],by simp [On,va.ne]⟩,⟨s(v,d),by simp [N],by simp [On,vd.ne]⟩⟩

end Assignment61

/- The eight-vertex links in the equality case are cubic. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {A : Finset (Fin n)}

private structure LinkShape61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop where
  size : A.card = 8
  sum : (∑ x ∈ A, (A.filter (J.Adj x)).card) = 24
  tri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, J.Adj a b → J.Adj a c → J.Adj b c → False
  bad : ∀ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
    (∀ a ∈ A.erase x, ∀ b ∈ A.erase x, J.Adj a b → f a ≠ f b) → False

/-- Removing a low-degree vertex leaves an edge outside any closed neighbourhood.
Otherwise that neighbourhood's open part and its complement give a colouring. -/
private lemma leftover61 (H : LinkShape61 J A) (c x : Fin n) (hc : c ∈ A) (hx : x ∈ A)
    (small : (A.filter (J.Adj x)).card ≤ 3) :
    let C := (A \ A.filter (J.Adj c)).erase c
    ∃ a ∈ C.erase x, ∃ b ∈ C.erase x, J.Adj a b := by
  intro C
  by_contra none
  apply H.bad x hx small (fun a => decide (J.Adj c a))
  intro a ha b hb ab he
  have ma := mem_of_mem_erase ha
  have mb := mem_of_mem_erase hb
  by_cases ca : J.Adj c a
  · by_cases cb : J.Adj c b
    · exact H.tri c hc a ma b mb ca cb ab
    simp [ca,cb] at he
  by_cases cb : J.Adj c b
  · simp [ca,cb] at he
  have ac : a ≠ c := fun e => cb (e ▸ ab)
  have bc : b ≠ c := fun e => ca (e ▸ ab.symm)
  have m (y) (hy : y ∈ A.erase x) (yc : y ≠ c) (cy : ¬ J.Adj c y) : y ∈ C.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_erase.mpr ⟨yc,mem_sdiff.mpr
      ⟨mem_of_mem_erase hy,fun h => cy (mem_filter.mp h).2⟩⟩⟩
  exact none ⟨a,m a ha ac ca,b,m b hb bc cb,ab⟩

private lemma lowVertex61 (H : LinkShape61 J A) : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 := by
  by_contra! huge
  have le := sum_le_sum (s := A) (f := fun _ => 4)
    (g := fun x => (A.filter (J.Adj x)).card) (fun x hx => huge x hx)
  rw [sum_const,smul_eq_mul,H.size,H.sum] at le
  omega

/-- The independent neighbourhoods of adjacent vertices cannot cover the link. -/
private lemma neighbourLow61 (H : LinkShape61 J A) (c a : Fin n) (hc : c ∈ A) (ha : a ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) (ca : J.Adj c a) :
    (A.filter (J.Adj a)).card ≤ 3 := by
  by_contra! other
  have eq : A.filter (J.Adj a) = A \ A.filter (J.Adj c) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ym,ay⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨ym,fun h => H.tri c hc a ha y ym ca (mem_filter.mp h).2 ay⟩
    rw [card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨x,hx,sm⟩ := lowVertex61 H
  obtain ⟨b,hb,d,hd,e⟩ := leftover61 H c x hc hx sm
  have mb := mem_of_mem_erase (mem_of_mem_erase hb)
  have md := mem_of_mem_erase (mem_of_mem_erase hd)
  rw [← eq] at mb md
  exact H.tri a ha b (mem_filter.mp mb).1 d (mem_filter.mp md).1
    (mem_filter.mp mb).2 (mem_filter.mp md).2 e

/-- Outside the closed neighbourhood of a high-degree vertex there are
exactly three vertices. They form a path with a high-degree middle vertex. -/
private lemma path61 (H : LinkShape61 J A) (c : Fin n) (hc : c ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) :
    (A.filter (J.Adj c)).card = 4 ∧
    ∃ z ∈ A, 4 ≤ (A.filter (J.Adj z)).card ∧ z ≠ c ∧ ¬ J.Adj c z ∧
      ∀ y ∈ A, y ≠ c → y ≠ z → J.Adj c y ∨ J.Adj z y := by
  let C := (A \ A.filter (J.Adj c)).erase c
  have inc : C ⊆ A := (erase_subset _ _).trans sdiff_subset
  have rem := leftover61 H c
  have pick : ∃ a ∈ C, ∃ b ∈ C, J.Adj a b ∧ (A.filter (J.Adj a)).card ≤ 3 := by
    obtain ⟨x,hx,sm⟩ := lowVertex61 H
    obtain ⟨a,ma,b,mb,e⟩ := rem x hc hx sm
    have ha : a ∈ C := mem_of_mem_erase ma
    have hb : b ∈ C := mem_of_mem_erase mb
    by_cases h : (A.filter (J.Adj a)).card ≤ 3
    · exact ⟨a,ha,b,hb,e,h⟩
    exact ⟨b,hb,a,ha,e.symm,neighbourLow61 H a b (inc ha) (inc hb) (by omega) e⟩
  obtain ⟨a,ha,z,hz,az,small⟩ := pick
  have cs : C.card = 7 - (A.filter (J.Adj c)).card := by
    have h : c ∈ A \ A.filter (J.Adj c) :=
      mem_sdiff.mpr ⟨hc,fun h => J.irrefl (mem_filter.mp h).2⟩
    unfold C
    rw [card_erase_of_mem h,card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨u,mu,w,mw,uw⟩ := rem a hc (inc ha) small
  have pair : C.erase a = {u,w} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mu (singleton_subset_iff.mpr mw))
    rw [card_erase_of_mem ha,card_pair uw.ne]
    omega
  have two := congrArg Finset.card pair
  rw [card_erase_of_mem ha,card_pair uw.ne] at two
  have all (b) (hb : b ∈ C) (ba : b ≠ a) : b = u ∨ b = w := by
    have : b ∈ C.erase a := mem_erase.mpr ⟨ba,hb⟩
    simpa [pair] using this
  have zv (y) (hy : y ∈ C) (yz : y ≠ z) : J.Adj z y := by
    by_cases ay : y = a
    · exact ay.symm ▸ az.symm
    rcases all z hz az.ne.symm with ez|ez <;> rcases all y hy ay with ey|ey
    · exact (yz (ey.trans ez.symm)).elim
    · rw [ez,ey]; exact uw
    · rw [ez,ey]; exact uw.symm
    exact (yz (ey.trans ez.symm)).elim
  have high : 4 ≤ (A.filter (J.Adj z)).card := by
    by_contra! low
    obtain ⟨b,hb,d,hd,bd⟩ := rem z hc (inc hz) (by omega)
    obtain ⟨bz,bc⟩ := mem_erase.mp hb
    obtain ⟨dz,dc⟩ := mem_erase.mp hd
    exact H.tri z (inc hz) b (inc bc) d (inc dc) (zv b bc bz) (zv d dc dz) bd
  obtain ⟨zc,rest⟩ := mem_erase.mp hz
  have cz : ¬ J.Adj c z := fun h => (mem_sdiff.mp rest).2 (mem_filter.mpr ⟨inc hz,h⟩)
  refine ⟨by omega,z,inc hz,high,zc,cz,?_⟩
  intro y hy yc yz
  by_cases cy : J.Adj c y
  · exact Or.inl cy
  exact Or.inr (zv y (mem_erase.mpr ⟨yc,mem_sdiff.mpr ⟨hy,
    fun h => cy (mem_filter.mp h).2⟩⟩) yz)

/-- The high vertices have two common neighbours. Their two units of
surplus pay for these common neighbours, leaving no other deficits. -/
private lemma shortBig61 (H : LinkShape61 J A) (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A)
    (short : (A.filter (J.Adj x)).card ≤ 2) (xy : J.Adj x y) :
    4 ≤ (A.filter (J.Adj y)).card := by
  have someHigh : ∃ c ∈ A, 4 ≤ (A.filter (J.Adj c)).card := by
    by_contra! none
    have lt : (∑ a ∈ A, (A.filter (J.Adj a)).card) < ∑ _a ∈ A, 3 :=
      sum_lt_sum (fun a ha => by have := none a ha; omega) ⟨x,hx,by omega⟩
    rw [H.sum,sum_const,smul_eq_mul,H.size] at lt
    omega
  obtain ⟨c,hc,high⟩ := someHigh
  obtain ⟨dc,z,hz,big,zc,cz,cover⟩ := path61 H c hc high
  have dz := (path61 H z hz big).1
  let D : Finset (Fin n) := {c,z}
  let B := A.filter (J.Adj c)
  let F := A.filter (J.Adj z)
  have inc : D ⊆ A := insert_subset hc (singleton_subset_iff.mpr hz)
  have size : D.card = 2 := card_pair zc.symm
  have out (a) (ha : a ∈ A) (no : a ∉ D) : J.Adj c a ∨ J.Adj z a := by
    simp only [D,mem_insert,mem_singleton,not_or] at no
    exact cover a ha no.1 no.2
  have dis : B ∪ F ⊆ A \ D := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨ma,ca⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ma,?_⟩
      simp only [D,mem_insert,mem_singleton,not_or]
      exact ⟨ca.ne.symm,fun e => cz (e ▸ ca)⟩
    obtain ⟨ma,za⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨ma,?_⟩
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => cz (e ▸ za.symm),za.ne.symm⟩
  have common : 2 ≤ (B ∩ F).card := by
    have le := card_le_card dis
    rw [card_sdiff_of_subset inc,H.size,size] at le
    have eq := card_union_add_card_inter B F
    change B.card = 4 at dc
    change F.card = 4 at dz
    omega
  have into (a) (ha : a ∈ B ∩ F) : A.filter (J.Adj a) ⊆ D := by
    intro b hb
    obtain ⟨ca,za⟩ := mem_inter.mp ha
    obtain ⟨mb,ab⟩ := mem_filter.mp hb
    by_contra miss
    rcases out b mb miss with cb|zb
    · exact H.tri c hc a (mem_filter.mp ca).1 b mb (mem_filter.mp ca).2 cb ab
    exact H.tri z hz a (mem_filter.mp za).1 b mb (mem_filter.mp za).2 zb ab
  have dist (a) (ha : a ∈ A) :
      (A.filter (J.Adj a)).card + (if a ∈ B ∩ F then 1 else 0) ≤
        3 + (if a ∈ D then 1 else 0) := by
    by_cases wa : a ∈ B ∩ F
    · have := card_le_card (into a wa)
      rw [if_pos wa]
      omega
    rw [if_neg wa]
    by_cases da : a ∈ D
    · rw [if_pos da]
      simp only [D,mem_insert,mem_singleton] at da
      rcases da with rfl|rfl <;> omega
    rcases out a ha da with ca|za
    · have := neighbourLow61 H c a hc ha high ca
      omega
    have := neighbourLow61 H z a hz ha big za
    omega
  have xw : x ∈ B ∩ F := by
    by_contra miss
    have score := sum_lt_sum dist ⟨x,hx,by rw [if_neg miss]; omega⟩
    have fw : A.filter (· ∈ B ∩ F) = B ∩ F := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp (mem_inter.mp h).1).1,h⟩⟩
    have fd : A.filter (· ∈ D) = D := by
      ext a
      exact mem_filter.trans ⟨And.right,fun h => ⟨inc h,h⟩⟩
    rw [sum_add_distrib,sum_add_distrib,H.sum,sum_const,smul_eq_mul,H.size,
      ← card_filter,← card_filter,fw,fd,size] at score
    omega
  have yd := into x xw (mem_filter.mpr ⟨hy,xy⟩)
  simp only [D,mem_insert,mem_singleton] at yd
  rcases yd with rfl|rfl
  · exact high
  exact big

/-- At a degree-two slot, each of the two others in its triangle must
give a high slot in the opposite link. Those high slots are adjacent
in the third link, which is impossible. -/
lemma cubic61 (J : SimpleGraph (Fin n)) :
    let P := fun v => univ.filter (J.Adj v)
    (∀ v, 0 < (P v).card → (P v).card = 8 ∧
      (∑ x ∈ P v, ((P v).filter (J.Adj x)).card) = 24) →
    (∀ v x, J.Adj v x → 2 ≤ ((P v).filter (J.Adj x)).card) →
    (∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False) →
    (∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
      (∀ a ∈ (P v).erase x, ∀ b ∈ (P v).erase x, J.Adj a b → f a ≠ f b) → False) →
    ∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card = 3 := by
  intro P all8 two tri bad
  have mem (a b) : b ∈ P a ↔ J.Adj a b := by simp [P]
  have swap (a b) : (P a).filter (J.Adj b) = (P b).filter (J.Adj a) := by
    ext y
    simp only [mem_filter,mem,and_comm]
  have shape (v x) (vx : J.Adj v x) : LinkShape61 J (P v) := by
    obtain ⟨size,degree⟩ := all8 v (card_pos.mpr ⟨x,(mem v x).mpr vx⟩)
    refine ⟨size,degree,?_,?_⟩
    · exact fun a ha b hb c hc => tri v a b c
        ((mem v a).mp ha) ((mem v b).mp hb) ((mem v c).mp hc)
    exact fun a ha => bad v a ((mem v a).mp ha)
  have lower (v x) (vx : J.Adj v x) : 3 ≤ ((P v).filter (J.Adj x)).card := by
    by_contra! small
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((P v).filter (J.Adj x)).card from
      lt_of_lt_of_le (by decide) (two v x vx))
    obtain ⟨yv,xy⟩ := mem_filter.mp hy
    have vy := (mem v y).mp yv
    have left := shortBig61 (shape v x vx) x y ((mem v x).mpr vx) yv (by omega) xy
    have right := shortBig61 (shape x v vx.symm) v y ((mem x v).mpr vx.symm)
      ((mem x y).mpr xy) (by rw [swap x v]; omega) vy
    rw [swap v y] at left
    rw [swap x y] at right
    have low := neighbourLow61 (shape y v vy.symm) v x
      ((mem y v).mpr vy.symm) ((mem y x).mpr xy.symm) left vx
    omega
  intro v x vx
  have lo := lower v x vx
  by_contra ne
  have lt : (∑ _a ∈ P v, 3) < ∑ a ∈ P v, ((P v).filter (J.Adj a)).card :=
    sum_lt_sum (fun a ha => lower v a ((mem v a).mp ha)) ⟨x,(mem v x).mpr vx,by omega⟩
  have H := shape v x vx
  rw [sum_const,smul_eq_mul,H.size,H.sum] at lt
  omega

end Assignment61

/- The six two-step paths in a triangle-free cubic link have
only four possible endpoints. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma fourCycle61 (J : SimpleGraph (Fin n)) (v : Fin n)
    (size : (univ.filter (J.Adj v)).card = 8)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c →
      J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3) :
    ∃ a b c d, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ J.Adj v d ∧
      J.Adj a b ∧ J.Adj b c ∧ J.Adj c d ∧ J.Adj d a ∧ a ≠ c ∧ b ≠ d := by
  let H := univ.filter (J.Adj v)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by rw [show H.card = 8 from size]; decide)
  have va := (mem_filter.mp ha).2
  let B := H.filter (J.Adj a)
  let R := fun b => (H.filter (J.Adj b)).erase a
  have three : B.card = 3 := cubic v a va
  have left : (H \ insert a B).card = 4 := by
    have inc : insert a B ⊆ H := insert_subset ha (filter_subset _ _)
    have miss : a ∉ B := fun h => J.irrefl (mem_filter.mp h).2
    rw [card_sdiff_of_subset inc,card_insert_of_notMem miss,three,show H.card = 8 from size]
  have two (b) (hb : b ∈ B) : (R b).card = 2 := by
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    unfold R H
    rw [card_erase_of_mem (mem_filter.mpr ⟨ha,ab.symm⟩),cubic v b (mem_filter.mp bh).2]
  have inc : B.biUnion R ⊆ H \ insert a B := by
    intro c hc
    obtain ⟨b,hb,cb⟩ := mem_biUnion.mp hc
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    obtain ⟨ca,cm⟩ := mem_erase.mp cb
    obtain ⟨ch,bc⟩ := mem_filter.mp cm
    refine mem_sdiff.mpr ⟨ch,fun h => ?_⟩
    have ac := (mem_filter.mp ((mem_insert.mp h).resolve_left ca)).2
    exact tri v a b c va (mem_filter.mp bh).2 (mem_filter.mp ch).2 ab ac bc
  by_contra none
  have dis : (B : Set (Fin n)).PairwiseDisjoint R := by
    intro b hb d hd bd
    refine disjoint_left.mpr fun c hc hc' => none ?_
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    obtain ⟨dh,ad⟩ := mem_filter.mp hd
    obtain ⟨ca,cm⟩ := mem_erase.mp hc
    obtain ⟨ch,bc⟩ := mem_filter.mp cm
    have dc := (mem_filter.mp (mem_of_mem_erase hc')).2
    exact ⟨a,b,c,d,va,(mem_filter.mp bh).2,(mem_filter.mp ch).2,(mem_filter.mp dh).2,
      ab,bc,dc.symm,ad.symm,ca.symm,bd⟩
  have bound := card_le_card inc
  rw [card_biUnion dis,sum_congr rfl two,sum_const,smul_eq_mul,three,left] at bound
  omega

end Assignment61

/- A bipartite link after deleting a vertex of degree at most three would
allow the star to be restored. Orient the bipartition against the minority. -/

namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma orientSmall61 {D : Finset (Fin n)} (tiny : D.card ≤ 1) (f : Fin n → Bool) :
    ∃ b, ∀ y ∈ D, f y = b := by
  by_cases ne : D.Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact ⟨f x,fun y hy => congrArg f (card_le_one.mp tiny y hy x hx)⟩
  exact ⟨false,fun y hy => False.elim (ne ⟨y,hy⟩)⟩

private lemma alt61 (a b c : Bool) (h : a ≠ b) : (a = c ↔ ¬ b = c) ∧ (a ≠ c ↔ ¬ b ≠ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma splitLink61 (J R : SimpleGraph (Fin n)) (sub : R ≤ J)
    (N : Finset (Fin n)) (x : Fin n) (low : (N.filter (J.Adj x)).card ≤ 3)
    (f : Fin n → Bool) (color : ∀ a ∈ N.erase x, ∀ b ∈ N.erase x, J.Adj a b → f a ≠ f b) :
    ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ a ∈ N, ∀ b ∈ N, J.Adj a b → ¬ R.Adj a b → a ∈ A ∨ b ∈ A := by
  let D := N.filter (J.Adj x)
  have pick : ∃ h : Fin n → Prop,
      (∀ a ∈ N, a ≠ x → ∀ b ∈ N, b ≠ x → J.Adj a b → (h a ↔ ¬ h b)) ∧
      (∀ a ∈ D, R.Adj x a → h x → ¬ h a) ∧
      (∀ a ∈ D, ¬ R.Adj x a → h x ∨ h a) := by
    by_cases few : (D.filter (R.Adj x)).card ≤ 1
    · obtain ⟨c,hc⟩ := orientSmall61 few f
      refine ⟨fun a => a = x ∨ f a ≠ c,?_,?_,fun _ _ _ => Or.inl (Or.inl rfl)⟩
      · intro a ha ax b hb bx ab
        have h := color a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) ab
        simpa only [ax,bx,false_or] using (alt61 (f a) (f b) c h).2
      intro a ha e _
      exact fun h => (h.resolve_left (mem_filter.mp ha).2.ne.symm) (hc a (mem_filter.mpr ⟨ha,e⟩))
    have part := card_filter_add_card_filter_not (s := D) (R.Adj x)
    change D.card ≤ 3 at low
    have few' : (D.filter fun y => ¬ R.Adj x y).card ≤ 1 := by omega
    obtain ⟨c,hc⟩ := orientSmall61 few' f
    refine ⟨fun a => a ≠ x ∧ f a = c,?_,fun _ _ _ hx => (hx.1 rfl).elim,?_⟩
    · intro a ha ax b hb bx ab
      have h := color a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) ab
      simpa only [ne_eq,ax,bx,not_false_eq_true,true_and] using (alt61 (f a) (f b) c h).1
    intro a ha e
    exact Or.inr ⟨(mem_filter.mp ha).2.ne.symm,hc a (mem_filter.mpr ⟨ha,e⟩)⟩
  obtain ⟨h,diff,hit,miss⟩ := pick
  refine ⟨N.filter h,filter_subset _ _,?_,?_⟩
  · intro a ha b hb _ e
    obtain ⟨am,ah⟩ := mem_filter.mp ha
    obtain ⟨bm,bh⟩ := mem_filter.mp hb
    by_cases ax : a = x
    · subst a
      exact hit b (mem_filter.mpr ⟨bm,sub e⟩) e ah bh
    by_cases bx : b = x
    · subst b
      exact hit a (mem_filter.mpr ⟨am,(sub e).symm⟩) e.symm bh ah
    exact (diff a am ax b bm bx (sub e)).mp ah bh
  intro a am b bm e no
  simp only [mem_filter,am,bm,true_and]
  by_cases ax : a = x
  · subst a
    exact miss b (mem_filter.mpr ⟨bm,e⟩) no
  by_cases bx : b = x
  · subst b
    exact (miss a (mem_filter.mpr ⟨am,e.symm⟩) (fun p => no p.symm)).symm
  exact or_iff_not_imp_left.mpr fun na => by_contra fun nb => na ((diff a am ax b bm bx e).mpr nb)


lemma noSplit61 (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    let P := fun v => univ.filter (J.Adj v)
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      (∀ v a, J.Adj v a → 2 ≤ ((P v).filter (J.Adj a)).card) →
      ∀ v x, J.Adj v x → ((P v).filter (J.Adj x)).card ≤ 3 →
      ∀ f : Fin n → Bool, (∀ a ∈ (P v).erase x,
        ∀ b ∈ (P v).erase x, J.Adj a b → f a ≠ f b) → False := by
  intro Good P sub bad minimal low v x vx tiny f color
  obtain ⟨R,le,_,block⟩ := linkBlock61 G J sub bad minimal v x vx
  obtain ⟨A,inc,ind,hit⟩ := splitLink61 J R le (P v) x tiny f color
  obtain ⟨t,⟨a,ha⟩,maxi,dis,no⟩ := block A inc ind
  have one (b : Fin n) (hb : b ∈ t) : a = b := by
    by_contra ne
    have e := maxi.1.2 ha hb ne
    exact dis b hb ((hit a (maxi.1.1 ha) b (maxi.1.1 hb) e (no a ha b hb)).resolve_left (dis a ha))
  have pos := low v a (mem_filter.mp (maxi.1.1 ha)).2
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) pos)
  obtain ⟨m,az⟩ := mem_filter.mp hz
  have cl : J.IsClique ((insert z t : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    exact maxi.1.2.insert fun b hb _ => (one b hb) ▸ az.symm
  have zt : z ∈ t := maxi.2 ⟨insert_subset m maxi.1.1,cl⟩
    (subset_insert _ _) (mem_insert_self _ _)
  exact az.ne (one z zt)

end Assignment61

/- In a triangle-free cubic graph on eight vertices after deleting one vertex,
every nontrivial cut has at least two edges. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma smallSide61 (J : SimpleGraph (Fin n)) (L : Finset (Fin n)) (p v a b : Fin n)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c → J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3)
    (sub : L ⊆ (univ.filter (J.Adj p)).erase v) (ne : L.Nonempty)
    (cut : ∀ x ∈ L, ∀ y, J.Adj p y → y ≠ v → y ∉ L → J.Adj x y → x = a ∧ y = b) :
    4 ≤ L.card := by
  have pal {x} (h : x ∈ L) := (mem_filter.mp (mem_of_mem_erase (sub h))).2
  let D := fun x => (univ.filter (J.Adj p)).filter (J.Adj x)
  have step (x) (hx : x ∈ L) (y) (hy : y ∈ D x) (yv : y ≠ v) (yl : y ∉ L) :
      x = a ∧ y = b := by
    obtain ⟨py,xy⟩ := mem_filter.mp hy
    exact cut x hx y (mem_filter.mp py).2 yv yl xy
  have seed : ∃ x ∈ L, x ≠ a := by
    obtain ⟨x,hx⟩ := ne
    by_cases xa : x = a
    · have side : D x ⊆ insert v (insert b (L.erase x)) := by
        intro y hy
        by_cases yv : y = v
        · exact mem_insert.mpr (Or.inl yv)
        by_cases yl : y ∈ L
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,yl⟩))
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (step x hx y hy yv yl).2))
      have eq : (D x).card = 3 := cubic p x (pal hx)
      have bd := card_le_card side
      have := card_insert_le v (insert b (L.erase x))
      have := card_insert_le b (L.erase x)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L.erase x).card by omega)
      exact ⟨y,mem_of_mem_erase hy,xa ▸ (mem_erase.mp hy).1⟩
    exact ⟨x,hx,xa⟩
  have degree (x) (hx : x ∈ L) (xa : x ≠ a) : 2 ≤ (L.filter (J.Adj x)).card := by
    have follow : D x ⊆ insert v (L.filter (J.Adj x)) := by
      intro y hy
      by_cases yv : y = v
      · exact mem_insert.mpr (Or.inl yv)
      exact mem_insert_of_mem (mem_filter.mpr ⟨by_contradiction fun yl => xa (step x hx y hy yv yl).1,
        (mem_filter.mp hy).2⟩)
    have eq : (D x).card = 3 := cubic p x (pal hx)
    have := (card_le_card follow).trans (card_insert_le _ _)
    omega
  obtain ⟨x,hx,xa⟩ := seed
  have lower := degree x hx xa
  have other : ∃ y ∈ L.filter (J.Adj x), y ≠ a := by
    by_contra! only
    have one : (L.filter (J.Adj x)).card ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (only s hs).trans (only t ht).symm
    omega
  obtain ⟨y,hy,ya⟩ := other
  obtain ⟨yl,xy⟩ := mem_filter.mp hy
  have lower' := degree y yl ya
  have dis : Disjoint (L.filter (J.Adj x)) (L.filter (J.Adj y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact tri p x y z (pal hx) (pal yl) (pal (mem_filter.mp hz).1)
      xy (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have bd := card_le_card (union_subset (filter_subset (J.Adj x) L) (filter_subset (J.Adj y) L))
  rw [card_union_of_disjoint dis] at bd
  omega

lemma mixed61 (J : SimpleGraph (Fin n))
    (eight : ∀ v u, J.Adj v u → (univ.filter (J.Adj v)).card = 8)
    (tri : ∀ v a b c, J.Adj v a → J.Adj v b → J.Adj v c → J.Adj a b → J.Adj a c → J.Adj b c → False)
    (cubic : ∀ x y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 3) :
    ∀ p v, J.Adj p v → ∀ f : Fin n → Prop, (∃ x, J.Adj p x ∧ x ≠ v ∧ f x) →
      (∃ y, J.Adj p y ∧ y ≠ v ∧ ¬ f y) →
      ∃ a b c d, J.Adj p a ∧ a ≠ v ∧ f a ∧ J.Adj p b ∧ b ≠ v ∧ ¬ f b ∧ J.Adj a b ∧
        J.Adj p c ∧ c ≠ v ∧ f c ∧ J.Adj p d ∧ d ≠ v ∧ ¬ f d ∧ J.Adj c d ∧ (a ≠ c ∨ b ≠ d) := by
  rintro p v pv f ⟨x,px,xv,fx⟩ ⟨y,py,yv,fy⟩
  let N := (univ.filter (J.Adj p)).erase v
  have sz : N.card = 7 := by
    unfold N
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,pv⟩),eight p v pv]
  let L := N.filter f
  let R := N.filter (fun t => ¬ f t)
  have part : L.card + R.card = N.card := card_filter_add_card_filter_not (s := N) f
  have m {t} (h : J.Adj p t) (e : t ≠ v) : t ∈ N :=
    mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have lm : L.Nonempty := ⟨x,mem_filter.mpr ⟨m px xv,fx⟩⟩
  have rm : R.Nonempty := ⟨y,mem_filter.mpr ⟨m py yv,fy⟩⟩
  have cross (a b : Fin n) : ∃ c ∈ L, ∃ d ∈ R, J.Adj c d ∧ (a ≠ c ∨ b ≠ d) := by
    by_contra! none
    have l := smallSide61 J L p v a b tri cubic (filter_subset _ _) lm (by
      intro c hc d pd dv dl cd
      have dr : d ∈ R := mem_filter.mpr ⟨m pd dv,fun h => dl (mem_filter.mpr ⟨m pd dv,h⟩)⟩
      have both := none c hc d dr cd
      exact ⟨both.1.symm,both.2.symm⟩)
    have r := smallSide61 J R p v b a tri cubic (filter_subset _ _) rm (by
      intro d hd c pc cv cr dc
      have cl : c ∈ L := mem_filter.mpr ⟨m pc cv,by_contradiction fun h => cr (mem_filter.mpr ⟨m pc cv,h⟩)⟩
      have both := none c cl d hd dc.symm
      exact ⟨both.2.symm,both.1.symm⟩)
    omega
  obtain ⟨a,al,b,br,ab,_⟩ := cross v v
  obtain ⟨c,cl,d,dr,cd,ne⟩ := cross a b
  have h {x} (hx : x ∈ N) := (mem_filter.mp (mem_of_mem_erase hx)).2
  obtain ⟨am,fa⟩ := mem_filter.mp al
  obtain ⟨bm,fb⟩ := mem_filter.mp br
  obtain ⟨cm,fc⟩ := mem_filter.mp cl
  obtain ⟨dm,fd⟩ := mem_filter.mp dr
  exact ⟨a,b,c,d,h am,(mem_erase.mp am).1,fa,h bm,(mem_erase.mp bm).1,fb,ab,
    h cm,(mem_erase.mp cm).1,fc,h dm,(mem_erase.mp dm).1,fd,cd,ne⟩

end Assignment61

/- No equality case remains. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical

lemma regular61 {n : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (bad : ¬ Mark.Good G J) (minimal : ∀ L, L < J → Mark.Good G L)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (eq : (J.cliqueFinset 3).card = J.edgeFinset.card)
    (all8 : ∀ v, 0 < (univ.filter (J.Adj v)).card → (univ.filter (J.Adj v)).card = 8 ∧
      (∑ x ∈ univ.filter (J.Adj v), ((univ.filter (J.Adj v)).filter (J.Adj x)).card) = 24)
    (pos : ∃ v, 0 < (univ.filter (J.Adj v)).card) : False := by
  have tri := noFour61 G J sub bad minimal many eq
  have no := noSplit61 G J sub bad minimal many
  have cubic := cubic61 J all8 many tri no
  have eight (v u) (h : J.Adj v u) :=
    (all8 v (card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).1
  have mixed := mixed61 J eight tri cubic
  obtain ⟨v,hv⟩ := pos
  obtain ⟨a,b,c,d,va,vb,vc,vd,ab,bc,cd,da,ac,bd⟩ := fourCycle61 J v (all8 v hv).1 tri cubic
  have hall := rimHall61 J tri cubic mixed v a b c d va vb vc vd ab bc cd da ac bd
  exact noCycle61 G J sub bad minimal many eq v a b c d va vb vc vd ab bc cd da ac bd hall

end Assignment61

/- A link on eight vertices with more than twelve edges contains
a triangle. Adapt the degree-four path analysis to strict surplus. -/
namespace Assignment61
namespace Rich
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {A : Finset (Fin n)}

private structure LinkShape61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop where
  size : A.card = 8
  low : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3
  tri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, J.Adj a b → J.Adj a c → J.Adj b c → False
  bad : ∀ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 → ∀ f : Fin n → Bool,
    (∀ a ∈ A.erase x, ∀ b ∈ A.erase x, J.Adj a b → f a ≠ f b) → False

/-- Removing a low-degree vertex leaves an edge outside any closed neighbourhood.
Otherwise that neighbourhood's open part and its complement give a colouring. -/
private lemma leftover61 (H : LinkShape61 J A) (c x : Fin n) (hc : c ∈ A) (hx : x ∈ A)
    (small : (A.filter (J.Adj x)).card ≤ 3) :
    let C := (A \ A.filter (J.Adj c)).erase c
    ∃ a ∈ C.erase x, ∃ b ∈ C.erase x, J.Adj a b := by
  intro C
  by_contra none
  apply H.bad x hx small (fun a => decide (J.Adj c a))
  intro a ha b hb ab he
  have ma := mem_of_mem_erase ha
  have mb := mem_of_mem_erase hb
  by_cases ca : J.Adj c a
  · by_cases cb : J.Adj c b
    · exact H.tri c hc a ma b mb ca cb ab
    simp [ca,cb] at he
  by_cases cb : J.Adj c b
  · simp [ca,cb] at he
  have ac : a ≠ c := fun e => cb (e ▸ ab)
  have bc : b ≠ c := fun e => ca (e ▸ ab.symm)
  have m (y) (hy : y ∈ A.erase x) (yc : y ≠ c) (cy : ¬ J.Adj c y) : y ∈ C.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_erase.mpr ⟨yc,mem_sdiff.mpr
      ⟨mem_of_mem_erase hy,fun h => cy (mem_filter.mp h).2⟩⟩⟩
  exact none ⟨a,m a ha ac ca,b,m b hb bc cb,ab⟩

/-- The independent neighbourhoods of adjacent vertices cannot cover the link. -/
private lemma neighbourLow61 (H : LinkShape61 J A) (c a : Fin n) (hc : c ∈ A) (ha : a ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) (ca : J.Adj c a) :
    (A.filter (J.Adj a)).card ≤ 3 := by
  by_contra! other
  have eq : A.filter (J.Adj a) = A \ A.filter (J.Adj c) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨ym,ay⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨ym,fun h => H.tri c hc a ha y ym ca (mem_filter.mp h).2 ay⟩
    rw [card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨x,hx,sm⟩ := H.low
  obtain ⟨b,hb,d,hd,e⟩ := leftover61 H c x hc hx sm
  have mb := mem_of_mem_erase (mem_of_mem_erase hb)
  have md := mem_of_mem_erase (mem_of_mem_erase hd)
  rw [← eq] at mb md
  exact H.tri a ha b (mem_filter.mp mb).1 d (mem_filter.mp md).1
    (mem_filter.mp mb).2 (mem_filter.mp md).2 e

/-- Outside the closed neighbourhood of a high-degree vertex there are
exactly three vertices. They form a path with a high-degree middle vertex. -/
private lemma path61 (H : LinkShape61 J A) (c : Fin n) (hc : c ∈ A)
    (large : 4 ≤ (A.filter (J.Adj c)).card) :
    (A.filter (J.Adj c)).card = 4 ∧
    ∃ z ∈ A, 4 ≤ (A.filter (J.Adj z)).card ∧ z ≠ c ∧ ¬ J.Adj c z ∧
      ∀ y ∈ A, y ≠ c → y ≠ z → J.Adj c y ∨ J.Adj z y := by
  let C := (A \ A.filter (J.Adj c)).erase c
  have inc : C ⊆ A := (erase_subset _ _).trans sdiff_subset
  have rem := leftover61 H c
  have pick : ∃ a ∈ C, ∃ b ∈ C, J.Adj a b ∧ (A.filter (J.Adj a)).card ≤ 3 := by
    obtain ⟨x,hx,sm⟩ := H.low
    obtain ⟨a,ma,b,mb,e⟩ := rem x hc hx sm
    have ha : a ∈ C := mem_of_mem_erase ma
    have hb : b ∈ C := mem_of_mem_erase mb
    by_cases h : (A.filter (J.Adj a)).card ≤ 3
    · exact ⟨a,ha,b,hb,e,h⟩
    exact ⟨b,hb,a,ha,e.symm,neighbourLow61 H a b (inc ha) (inc hb) (by omega) e⟩
  obtain ⟨a,ha,z,hz,az,small⟩ := pick
  have cs : C.card = 7 - (A.filter (J.Adj c)).card := by
    have h : c ∈ A \ A.filter (J.Adj c) :=
      mem_sdiff.mpr ⟨hc,fun h => J.irrefl (mem_filter.mp h).2⟩
    unfold C
    rw [card_erase_of_mem h,card_sdiff_of_subset (filter_subset _ _),H.size]
    omega
  obtain ⟨u,mu,w,mw,uw⟩ := rem a hc (inc ha) small
  have pair : C.erase a = {u,w} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mu (singleton_subset_iff.mpr mw))
    rw [card_erase_of_mem ha,card_pair uw.ne]
    omega
  have two := congrArg Finset.card pair
  rw [card_erase_of_mem ha,card_pair uw.ne] at two
  have all (b) (hb : b ∈ C) (ba : b ≠ a) : b = u ∨ b = w := by
    have : b ∈ C.erase a := mem_erase.mpr ⟨ba,hb⟩
    simpa [pair] using this
  have zv (y) (hy : y ∈ C) (yz : y ≠ z) : J.Adj z y := by
    by_cases ay : y = a
    · exact ay.symm ▸ az.symm
    rcases all z hz az.ne.symm with ez|ez <;> rcases all y hy ay with ey|ey
    · exact (yz (ey.trans ez.symm)).elim
    · rw [ez,ey]; exact uw
    · rw [ez,ey]; exact uw.symm
    exact (yz (ey.trans ez.symm)).elim
  have high : 4 ≤ (A.filter (J.Adj z)).card := by
    by_contra! low
    obtain ⟨b,hb,d,hd,bd⟩ := rem z hc (inc hz) (by omega)
    obtain ⟨bz,bc⟩ := mem_erase.mp hb
    obtain ⟨dz,dc⟩ := mem_erase.mp hd
    exact H.tri z (inc hz) b (inc bc) d (inc dc) (zv b bc bz) (zv d dc dz) bd
  obtain ⟨zc,rest⟩ := mem_erase.mp hz
  have cz : ¬ J.Adj c z := fun h => (mem_sdiff.mp rest).2 (mem_filter.mpr ⟨inc hz,h⟩)
  refine ⟨by omega,z,inc hz,high,zc,cz,?_⟩
  intro y hy yc yz
  by_cases cy : J.Adj c y
  · exact Or.inl cy
  exact Or.inr (zv y (mem_erase.mpr ⟨yc,mem_sdiff.mpr ⟨hy,
    fun h => cy (mem_filter.mp h).2⟩⟩) yz)

private lemma bound61 (H : LinkShape61 J A)
    (rich : 24 < ∑ x ∈ A, (A.filter (J.Adj x)).card) : False := by
  have someHigh : ∃ c ∈ A, 4 ≤ (A.filter (J.Adj c)).card := by
    by_contra! none
    have le : (∑ a ∈ A, (A.filter (J.Adj a)).card) ≤ ∑ _a ∈ A, 3 :=
      sum_le_sum fun a ha => by have := none a ha; omega
    rw [sum_const,smul_eq_mul,H.size] at le
    omega
  obtain ⟨c,hc,high⟩ := someHigh
  obtain ⟨dc,z,hz,big,zc,cz,cover⟩ := path61 H c hc high
  have dz := (path61 H z hz big).1
  let D : Finset (Fin n) := {c,z}
  let B := A.filter (J.Adj c)
  let F := A.filter (J.Adj z)
  have inc : D ⊆ A := insert_subset hc (singleton_subset_iff.mpr hz)
  have size : D.card = 2 := card_pair zc.symm
  have out (a) (ha : a ∈ A) (no : a ∉ D) : J.Adj c a ∨ J.Adj z a := by
    simp only [D,mem_insert,mem_singleton,not_or] at no
    exact cover a ha no.1 no.2
  have dis : B ∪ F ⊆ A \ D := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨ma,ca⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ma,?_⟩
      simp only [D,mem_insert,mem_singleton,not_or]
      exact ⟨ca.ne.symm,fun e => cz (e ▸ ca)⟩
    obtain ⟨ma,za⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨ma,?_⟩
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => cz (e ▸ za.symm),za.ne.symm⟩
  have common : 2 ≤ (B ∩ F).card := by
    have le := card_le_card dis
    rw [card_sdiff_of_subset inc,H.size,size] at le
    have eq := card_union_add_card_inter B F
    change B.card = 4 at dc
    change F.card = 4 at dz
    omega
  have into (a) (ha : a ∈ B ∩ F) : A.filter (J.Adj a) ⊆ D := by
    intro b hb
    obtain ⟨ca,za⟩ := mem_inter.mp ha
    obtain ⟨mb,ab⟩ := mem_filter.mp hb
    by_contra miss
    rcases out b mb miss with cb|zb
    · exact H.tri c hc a (mem_filter.mp ca).1 b mb (mem_filter.mp ca).2 cb ab
    exact H.tri z hz a (mem_filter.mp za).1 b mb (mem_filter.mp za).2 zb ab
  have dist (a) (ha : a ∈ A) :
      (A.filter (J.Adj a)).card + (if a ∈ B ∩ F then 1 else 0) ≤
        3 + (if a ∈ D then 1 else 0) := by
    by_cases wa : a ∈ B ∩ F
    · have := card_le_card (into a wa)
      rw [if_pos wa]
      omega
    rw [if_neg wa]
    by_cases da : a ∈ D
    · rw [if_pos da]
      simp only [D,mem_insert,mem_singleton] at da
      rcases da with rfl|rfl <;> omega
    rcases out a ha da with ca|za
    · have := neighbourLow61 H c a hc ha high ca
      omega
    have := neighbourLow61 H z a hz ha big za
    omega
  have score := sum_le_sum dist
  have fw : A.filter (· ∈ B ∩ F) = B ∩ F := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp (mem_inter.mp h).1).1,h⟩⟩
  have fd : A.filter (· ∈ D) = D := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨inc h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,H.size,
    ← card_filter,← card_filter,fw,fd,size] at score
  omega
end Rich
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

lemma rich61 (G J : SimpleGraph (Fin n))
    (sub : J ≤ G)
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → J.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y)
    (minimal : ∀ L, L < J → ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y)
    (many : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card)
    (v : Fin n) (q8 : (univ.filter (J.Adj v)).card = 8)
    (rich : 24 < ∑ x ∈ univ.filter (J.Adj v), ((univ.filter (J.Adj v)).filter (J.Adj x)).card) :
    ∃ a b c, J.Adj v a ∧ J.Adj v b ∧ J.Adj v c ∧ J.Adj a b ∧ J.Adj a c ∧ J.Adj b c := by
  let A := univ.filter (J.Adj v)
  by_contra none
  have tri (a) (ha : a ∈ A) (b) (hb : b ∈ A) (c) (hc : c ∈ A)
      (ab : J.Adj a b) (ac : J.Adj a c) (bc : J.Adj b c) : False :=
    none ⟨a,b,c,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2,ab,ac,bc⟩
  suffices low : ∃ x ∈ A, (A.filter (J.Adj x)).card ≤ 3 by
    apply Rich.bound61 (A := A) (J := J) _ rich
    exact ⟨q8,low,tri,fun x hx => noSplit61 G J sub bad minimal many v x (mem_filter.mp hx).2⟩
  by_contra! all
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card from q8.symm ▸ (by decide : 0 < 8))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.filter (J.Adj x)).card by have := all x hx; omega)
  obtain ⟨ym,xy⟩ := mem_filter.mp hy
  let B := A.filter (J.Adj x)
  have eq : A.filter (J.Adj y) = A \ B := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨zm,yz⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨zm,fun h => tri x hx y ym z zm xy (mem_filter.mp h).2 yz⟩
    unfold B
    rw [card_sdiff_of_subset (filter_subset _ _)]
    have h := all x hx
    have l := all y ym
    change A.card = 8 at q8
    omega
  obtain ⟨R,le,_,block⟩ := linkBlock61 G J sub bad minimal v x (mem_filter.mp hx).2
  have ind : R.IsIndepSet (B : Set (Fin n)) := by
    intro a ha b hb _ ab
    obtain ⟨am,xa⟩ := mem_filter.mp (show a ∈ B from ha)
    obtain ⟨bm,xb⟩ := mem_filter.mp (show b ∈ B from hb)
    exact tri x hx a am b bm xa xb (le ab)
  obtain ⟨t,⟨a,ha⟩,maxi,dis,_⟩ := block B (filter_subset _ _) ind
  have other (b) (hb : b ∈ t) : J.Adj y b :=
    (mem_filter.mp (show b ∈ A.filter (J.Adj y) from eq.symm ▸
      (show b ∈ A \ B from mem_sdiff.mpr ⟨maxi.1.1 hb,dis b hb⟩))).2
  have one (b : Fin n) (hb : b ∈ t) : a = b := by
    by_contra ne
    exact tri y ym a (maxi.1.1 ha) b (maxi.1.1 hb) (other a ha) (other b hb)
      (maxi.1.2 ha hb ne)
  exact (other a ha).ne (one y (maxi.2 ⟨insert_subset ym maxi.1.1,by
    rw [coe_insert]
    exact maxi.1.2.insert (fun b hb _ => other b hb)⟩
    (subset_insert _ _) (mem_insert_self _ _))).symm

end Assignment61

/- A common neighbourhood cannot be a clique. Adapt the edge-deletion argument of @ThatServerGuy. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
lemma separate61 {n : ℕ} (G J : SimpleGraph (Fin n)) (subG : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧
        J.Adj x b ∧ J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b := by
  intro Good fail least x y edge
  by_contra few
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  have none : ¬ ∃ c, F.Adj x c ∧ F.Adj y c := by
    rintro ⟨c,xc,yc⟩
    have cx := lt.le (sub xc)
    have cy := lt.le (sub yc)
    apply fail
    refine ⟨F,sub.trans lt.le,free,?_⟩
    intro t tg tj
    by_cases h : x ∈ t ∧ y ∈ t
    · have cl : G.IsClique (↑(insert c t) : Set (Fin n)) := by
        rw [coe_insert]
        apply tg.1.1.insert
        intro z hz cz
        by_cases ex : x = z
        · exact ex ▸ subG cx.symm
        by_cases ey : y = z
        · exact ey ▸ subG cy.symm
        apply subG
        by_contra no
        exact few ⟨c,z,cx,cy,tj h.1 hz ex,tj h.2 hz ey,cz,no⟩
      have hc := tg.1.2 cl (subset_insert c t) (mem_insert_self c t)
      exact ⟨x,h.1,c,hc,xc⟩
    exact hit _ tg (fun _ ha _ hb ne =>
      ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩)
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  have drop {c} (ac : R.Adj x c) (bc : R.Adj y c) : False := by
    refine none ⟨c,?_,?_⟩
    · exact ac.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
    · exact bc.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (drop ac bc).elim
      exact (drop bc ac).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

variable {n : ℕ} {J : SimpleGraph (Fin n)}

def Separated61 (J : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧
    J.Adj x b ∧ J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b

lemma outside61 (sep : Separated61 J) (x y : Fin n) (xy : J.Adj x y)
    (C : Finset (Fin n)) (cl : J.IsClique (C : Set (Fin n))) :
    ∃ z, J.Adj x z ∧ J.Adj y z ∧ z ∉ C := by
  obtain ⟨a,b,xa,ya,xb,yb,ab,no⟩ := sep x y xy
  by_cases ha : a ∈ C
  · exact ⟨b,xb,yb,fun hb => no (cl ha hb ab)⟩
  exact ⟨a,xa,ya,ha⟩

lemma commonSize61 (sep : Separated61 J) (x y : Fin n) (xy : J.Adj x y)
    (C : Finset (Fin n)) (cl : J.IsClique (C : Set (Fin n)))
    (contacts : ∀ a ∈ C, J.Adj x a ∧ J.Adj y a) :
    C.card + 1 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card := by
  obtain ⟨z,xz,yz,out⟩ := outside61 sep x y xy C cl
  rw [← card_insert_of_notMem out]
  apply card_le_card
  apply insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xz⟩,yz⟩)
  exact fun a ha => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(contacts a ha).1⟩,(contacts a ha).2⟩

lemma fourSize61 (sep : Separated61 J) (x y a b : Fin n) (xy : J.Adj x y)
    (xa : J.Adj x a) (xb : J.Adj x b) (ya : J.Adj y a) (yb : J.Adj y b) (ab : J.Adj a b) :
    3 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card := by
  have cl : J.IsClique (↑({a,b} : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert]
    apply (show J.IsClique (↑({b} : Finset (Fin n)) : Set (Fin n)) by simp).insert
    intro z hz _
    exact (show z = b by simpa using hz).symm ▸ ab
  have hit (z) (hz : z ∈ ({a,b} : Finset (Fin n))) : J.Adj x z ∧ J.Adj y z := by
    rw [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨xa,ya⟩
    exact ⟨xb,yb⟩
  have size := commonSize61 sep x y xy {a,b} cl hit
  rw [card_pair ab.ne] at size
  exact size

lemma fiveSize61 (sep : Separated61 J) (x y a b c : Fin n) (xy : J.Adj x y)
    (xa : J.Adj x a) (xb : J.Adj x b) (xc : J.Adj x c)
    (ya : J.Adj y a) (yb : J.Adj y b) (yc : J.Adj y c)
    (ab : J.Adj a b) (ac : J.Adj a c) (bc : J.Adj b c) :
    4 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card := by
  obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have hit (z) (hz : z ∈ ({a,b,c} : Finset (Fin n))) : J.Adj x z ∧ J.Adj y z := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨xa,ya⟩
    · exact ⟨xb,yb⟩
    exact ⟨xc,yc⟩
  have size := commonSize61 sep x y xy {a,b,c} cl hit
  rw [sz] at size
  exact size

end Assignment61

/- Discharge and the local obstruction at a vertex of degree eight. -/
open Assignment61 Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n G J V good P q M high data low
  obtain ⟨sub,bad,minimal,rank,two,many⟩ := data
  refine ⟨separate61 G J sub bad minimal,linkMax61 G J sub bad minimal,?_,?_⟩
  · rcases euler61 G J ⟨sub,bad,minimal,rank,two,many⟩ low with ⟨v,eight,rich⟩|⟨reg,ne,eq⟩
    · exact ⟨v,eight,rich,rich61 G J sub bad minimal two v eight rich⟩
    exact (regular61 G J sub bad minimal two eq reg ne).elim
  let D : Finset (Finset (Fin n)) := univ.filter fun t =>
    G.IsBigMaximalClique t ∧ J.IsClique (t : Set (Fin n))
  refine ⟨D,?_,?_⟩
  · intro t ht
    obtain ⟨big,cl⟩ := (mem_filter.mp ht).2
    refine ⟨⟨cl,?_⟩,big.2⟩
    intro u hu tu
    exact big.1.2 (fun _ ha _ hb ab => sub (hu ha hb ab)) tu
  intro x y xy
  let L : SimpleGraph (Fin n) := {
    Adj := fun a b => J.Adj a b ∧ a ≠ x ∧ b ≠ x
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩ }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h x y xy).2.1 rfl⟩
  obtain ⟨R,le,tf,hit⟩ := minimal L lt
  have old (t) (ht : t ∈ D) (absent : x ∉ t) : ∃ a ∈ t, ∃ b ∈ t, R.Adj a b := by
    obtain ⟨big,cl⟩ := (mem_filter.mp ht).2
    apply hit t big
    intro a ha b hb ne
    exact ⟨cl ha hb ne,fun e => absent (e ▸ (show a ∈ t from ha)),
      fun e => absent (e ▸ (show b ∈ t from hb))⟩
  refine ⟨R,le.trans lt.le,tf,old,?_⟩
  intro C xc _size F fsub ftf kept
  by_contra! miss
  refine bad ⟨F,fsub,ftf,?_⟩
  intro t big cl
  have mt : t ∈ D := mem_filter.mpr ⟨mem_univ _,big,cl⟩
  by_cases ne : (t ∩ C).Nonempty
  · exact miss t mt ne
  have off (a) (ha : a ∈ t) : a ∉ C := fun ac => ne ⟨a,mem_inter.mpr ⟨ha,ac⟩⟩
  obtain ⟨a,ha,b,hb,ab⟩ := old t mt (fun xt => off x xt xc)
  exact ⟨a,ha,b,hb,kept a (off a ha) b (off b hb) ab⟩

