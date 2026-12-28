import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
-- Credit: @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384108

/-! Central edges of induced diamonds in the original graph. -/

open SimpleGraph Finset
open scoped Classical


/-
Edges of a minimal obstruction must be the middle edge of an induced
diamond in the original graph. The witness also includes a maximal clique
of the original graph whose every edge is present in the obstruction.
The deduction strengthens the two-common-neighbour argument in Joined.
-/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

def Diamond (G : SimpleGraph (Fin n)) (A : Fin n → Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ c ∈ A x, c ∈ A y ∧ ∃ t, G.IsBigMaximalClique t ∧ x ∈ t ∧ y ∈ t ∧
    (∀ a ∈ t, ∀ b ∈ t, a ≠ b → b ∈ A a) ∧
    ∃ z ∈ t, z ∈ A x ∧ z ∈ A y ∧ z ≠ c ∧ ¬ G.Adj c z

noncomputable def nbrs (J : SimpleGraph (Fin n)) (v : Fin n) := univ.filter (J.Adj v)

set_option maxHeartbeats 1800000 in
lemma toRow {J : SimpleGraph (Fin n)} {x y : Fin n} (e : J.Adj x y) : y ∈ nbrs J x :=
  mem_filter.mpr ⟨mem_univ _,e⟩

set_option maxHeartbeats 1800000 in
theorem diamond_of_minimal {n : ℕ} (G J : SimpleGraph (Fin n)) (subG : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → Diamond G (nbrs J) x y := by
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
        by_contra miss
        exact few ⟨c,toRow cx,toRow cy,t,tg,h.1,h.2,
          fun _ ha _ hb ab => toRow (tj ha hb ab),z,hz,toRow (tj h.1 hz ex),
          toRow (tj h.2 hz ey),cz.symm,miss⟩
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


end Assignment61
open Assignment61

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n G _V _E nohit R tf
  let good := fun L : SimpleGraph (Fin n) =>
    ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let small := fun k : ℕ => ∃ J : SimpleGraph (Fin n),
    J.edgeFinset.card = k ∧ J ≤ G ∧ ¬ good J
  have ex : ∃ k, small k := by
    refine ⟨_,G,rfl,le_rfl,?_⟩
    rintro ⟨F,sub,free,hit⟩
    exact nohit ⟨F,free,fun t tg => hit t tg tg.1.1⟩
  obtain ⟨J,cnt,sub,fail⟩ := Nat.find_spec ex
  have least (L : SimpleGraph (Fin n)) (lt : L < J) : good L := by
    by_contra no
    have h := Nat.find_min' ex (m := L.edgeFinset.card) ⟨L,rfl,lt.le.trans sub,no⟩
    exact (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)).not_ge (cnt.trans_le h)
  have all := diamond_of_minimal G J sub fail least
  by_contra! no
  apply fail
  refine ⟨J ⊓ R,inf_le_left,?_,?_⟩
  · intro t ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr (show R.Adj x y ∧ R.Adj x z ∧ R.Adj y z from
      ⟨xy.2,xz.2,yz.2⟩))
  intro t ht cl
  by_contra! miss
  have ind : R.IsIndepSet (t : Set (Fin n)) := by
    intro x hx y hy ne edge
    exact miss x hx y hy ⟨cl hx hy ne,edge⟩
  obtain ⟨x,hx,y,hy,ne,avoid⟩ := no t ht ind
  obtain ⟨c,cx,cy,_,_,_,_,_,z,_,zx,zy,zc,missed⟩ := all x y (cl hx hy ne)
  exact missed (avoid c z zc.symm (sub (mem_filter.mp cx).2) (sub (mem_filter.mp cy).2)
    (sub (mem_filter.mp zx).2) (sub (mem_filter.mp zy).2))
