import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
-- Credit: @ThatServerGuy

/-! Place new edges at one vertex of the exceptional triangle and keep the
old spokes compatible with them. The choice of the new neighbours can
depend on the full graph. -/
namespace TriangleSwitch151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private def Free (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ t, F.IsBigMaximalClique t → ¬t ⊆ S

private lemma large (G D : SimpleGraph (Fin n))
    (crit : D.cliqueTransversalNumber < G.cliqueTransversalNumber) :
    ∃ S : Finset (Fin n), S.card = n - G.cliqueTransversalNumber + 1 ∧ Free D S := by
  have hu : D.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨a,_,ha,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨a,ha,mem_univ _⟩
  obtain ⟨T,hT,sz⟩ := Nat.sInf_mem (s := {k | ∃ T, D.IsCliqueTransversal T ∧ T.card = k})
    ⟨_,univ,hu,rfl⟩
  change T.card = D.cliqueTransversalNumber at sz
  have cap : G.cliqueTransversalNumber ≤ n := by
    have gu : G.IsCliqueTransversal univ := by
      intro t ht
      obtain ⟨a,_,ha,_,_⟩ := one_lt_card_iff.mp ht.2
      exact ⟨a,ha,mem_univ _⟩
    exact Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k})
      ⟨univ,gu,by simp⟩
  have enough : n - G.cliqueTransversalNumber + 1 ≤ Tᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨S,st,card⟩ := Finset.exists_subset_card_eq enough
  refine ⟨S,card,fun t ht sub => ?_⟩
  obtain ⟨x,hx,hxt⟩ := hT t ht
  exact mem_compl.mp (st (sub hx)) hxt

private lemma lone {D : SimpleGraph (Fin n)} {x y : Fin n}
    (edge : D.Adj x y) (clear : ∀ v, D.Adj x v → D.Adj y v → False) :
    D.IsBigMaximalClique {x,y} := by
  refine ⟨⟨?_,?_⟩,by rw [card_pair edge.ne]⟩
  · change D.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => edge
  intro u cu su z zu
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  exact clear z (cu (su (by simp)) zu (Ne.symm no.1)) (cu (su (by simp)) zu (Ne.symm no.2))

private lemma stable {F D : SimpleGraph (Fin n)} {t : Finset (Fin n)}
    (bt : F.IsBigMaximalClique t) (cl : D.IsClique (t : Set (Fin n)))
    (newLone : ∀ v w, D.Adj v w → ¬F.Adj v w → D.IsBigMaximalClique {v,w}) :
    D.IsBigMaximalClique t := by
  refine ⟨⟨cl,?_⟩,bt.2⟩
  intro u cu su
  apply bt.1.2 _ su
  intro v hv w hw ne
  by_contra miss
  have bg := newLone v w (cu hv hw ne) miss
  have pair : ({v,w} : Finset (Fin n)) ⊆ u :=
    insert_subset hv (singleton_subset_iff.mpr hw)
  have tu := su.trans (bg.1.2 cu pair)
  have eq : t = {v,w} := eq_of_subset_of_card_le tu (by rw [card_pair ne]; exact bt.2)
  exact miss (bt.1.1 (by rw [eq]; simp) (by rw [eq]; simp) ne)

set_option maxHeartbeats 1000000 in
/-- Every independent choice of new neighbours covering the other two
vertices of the triangle forces a maximum free set outside them. This
set meets an old spoke which would form a triangle with a new one. -/
theorem switched (n : ℕ) (G F : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (ha : a ∈ G.cliqueFinset 3) (fg : F ≤ G)
    (ind : F.IsIndepSet (a : Set (Fin n)))
    (critical : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) :
    let free := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) =>
      ∀ t, H.IsBigMaximalClique t → ¬ t ⊆ S
    let b := n - G.cliqueTransversalNumber
    (∀ S, free F S → S.card = b + 1 → a ⊆ S) →
    ∀ x ∈ a, ∀ Y : Finset (Fin n), a.erase x ⊆ Y → (∀ y ∈ Y, G.Adj x y) →
      F.IsIndepSet (Y : Set (Fin n)) →
      ∃ I : Finset (Fin n), I.card = b ∧ Disjoint I a ∧ Disjoint I Y ∧ free F I ∧
        (∀ u ∈ a, ¬ free F (insert u I)) ∧
        ∃ z ∈ I, F.Adj x z ∧ ∃ y ∈ Y, F.Adj z y := by
  intro free b force x hx Y ay spoke flat
  let ok := fun w => ∀ y ∈ Y, ¬ F.Adj w y
  let D : SimpleGraph (Fin n) := {
    Adj i j := (F.Adj i j ∧ (i=x → ok j) ∧ (j=x → ok i)) ∨
      (i=x ∧ j ∈ Y) ∨ (j=x ∧ i ∈ Y)
    symm := by
      constructor
      rintro i j (⟨ij,h,k⟩|alt)
      · exact .inl ⟨ij.symm,k,h⟩
      exact .inr alt.symm
    loopless := by
      constructor
      rintro i (⟨ii,_⟩|⟨e,h⟩|⟨e,h⟩)
      · exact ii.ne rfl
      · exact (spoke i h).ne e.symm
      exact (spoke i h).ne e.symm
  }
  have old {i j} (hi : i ≠ x) (hj : j ≠ x) (ij : D.Adj i j) : F.Adj i j := by
    rcases ij with ⟨f,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact f
    · exact (hi e).elim
    exact (hj e).elim
  have tri := mem_cliqueFinset_iff.mp ha
  have remaining (i) (hi : i ∈ a) : (a.erase i).card = 2 := by
    rw [card_erase_of_mem hi,tri.card_eq]
  have fewer : D < G := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro i j (⟨ij,_⟩|⟨e,hj⟩|⟨e,hi⟩)
      · exact fg ij
      · exact e.symm ▸ spoke j hj
      exact e.symm ▸ (spoke i hi).symm
    intro gd
    obtain ⟨i,j,hi,hj,ne⟩ := one_lt_card_iff.mp (show 1 < (a.erase x).card by
      rw [remaining x hx]; decide)
    obtain ⟨ix,ia⟩ := mem_erase.mp hi
    obtain ⟨jx,ja⟩ := mem_erase.mp hj
    exact ind ia ja ne (old ix jx (gd (tri.1 ia ja ne)))
  have star (y) (hy : y ∈ Y) : D.IsBigMaximalClique {x,y} := by
    apply lone (show D.Adj x y from .inr (.inl ⟨rfl,hy⟩))
    intro v xv yv
    have vx := xv.ne.symm
    have edge := old (spoke y hy).ne.symm vx yv
    rcases xv with ⟨_,keep,_⟩|⟨_,vy⟩|⟨e,_⟩
    · exact keep rfl y hy edge.symm
    · exact flat hy vy edge.ne edge
    exact vx e
  have newLone (i j) (ij : D.Adj i j) (miss : ¬ F.Adj i j) : D.IsBigMaximalClique {i,j} := by
    rcases ij with ⟨f,_⟩|⟨e,y⟩|⟨e,y⟩
    · exact (miss f).elim
    · subst i
      exact star j y
    subst j
    rw [pair_comm]
    exact star i y
  have strict (J : SimpleGraph (Fin n)) (lt : J < G) :
      J.cliqueTransversalNumber < G.cliqueTransversalNumber :=
    critical J (card_lt_card (edgeFinset_strict_mono lt))
  obtain ⟨S,sz,ds⟩ := large G D (strict D fewer)
  have protect (T : Finset (Fin n)) (ts : T ⊆ S)
      (keep : ∀ i ∈ T, ∀ j ∈ T, F.Adj i j → i = x → ok j) : free F T := by
    intro t big sub
    refine ds t (stable big ?_ newLone) (sub.trans ts)
    intro i hi j hj ne
    have ij := big.1.1 hi hj ne
    exact .inl ⟨ij,keep i (sub hi) j (sub hj) ij,keep j (sub hj) i (sub hi) ij.symm⟩
  have xs : x ∈ S := by
    by_contra out
    have fs := protect S Subset.rfl (fun i hi _ _ _ e => (out (e ▸ hi)).elim)
    exact out (force S fs sz hx)
  let I := S.erase x
  have xi : x ∉ I := notMem_erase _ _
  have incl : I ⊆ S := erase_subset _ _
  have card : I.card = b := by
    unfold I
    rw [card_erase_of_mem xs,sz,Nat.add_sub_cancel]
  have separate : Disjoint I Y := by
    refine disjoint_left.mpr fun y yi hy => ds _ (star y hy) ?_
    exact insert_subset xs (singleton_subset_iff.mpr (incl yi))
  have apart : Disjoint I a := by
    refine disjoint_left.mpr fun y yi ya => disjoint_left.mp separate yi ?_
    exact ay (mem_erase.mpr ⟨(mem_erase.mp yi).1,ya⟩)
  have blocked (u) (hu : u ∈ a) : ¬ free F (insert u I) := by
    intro fs
    have outside : u ∉ I := fun ui => disjoint_left.mp apart ui hu
    have sub := force _ fs (by rw [card_insert_of_notMem outside,card])
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (a.erase u).card by rw [remaining u hu]; decide)
    obtain ⟨ne,ya⟩ := mem_erase.mp hy
    exact disjoint_left.mp apart ((mem_insert.mp (sub ya)).resolve_left ne) ya
  refine ⟨I,card,apart,separate,protect I incl (fun i hi _ _ _ e => (xi (e ▸ hi)).elim),
    blocked,?_⟩
  by_contra no
  apply blocked x hx
  change free F (insert x (S.erase x))
  rw [insert_erase xs]
  apply protect S Subset.rfl
  intro i _ j hj ij e y hy jy
  subst i
  exact no ⟨j,mem_erase.mpr ⟨ij.ne.symm,hj⟩,ij,y,hy,jy⟩

end TriangleSwitch151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  exact TriangleSwitch151.switched
