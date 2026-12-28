import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
-- Credit: @ThatServerGuy

/-! A rectangle of singleton contacts forces a two-vertex demand on a diagonal. -/
namespace Slot151
open SimpleGraph Finset
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {t s : Finset (Fin n)}
  {M : Finset (Finset (Fin n))} {x z i j a b c d : Fin n}

def PrivateCover (k : ℕ) (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n)))
    (t s : Finset (Fin n)) : Prop :=
  (∀ S : Finset (Fin n), S.card = k → ∃ t ∈ M, t ⊆ S) ∧
  (∀ q ∈ M, G.IsBigMaximalClique q) ∧ t ∈ M ∧
  s.card = k ∧ t ⊆ s ∧ ∀ q ∈ M, q ⊆ s → q = t

structure Slot (G : SimpleGraph (Fin n)) (t s : Finset (Fin n)) (x i a : Fin n) : Prop where
  xt : x ∈ t
  it : i ∈ s \ t
  out : a ∉ s
  single : (s \ t).filter (G.Adj a) = {i}
  pivot : t.filter (G.Adj a) = {x}

def pairGraph (M : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u,v} : Finset (Fin n)) ∈ M
  symm := ⟨fun u v h => ⟨Ne.symm h.1, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma pair_excludes (p : PrivateCover k G M t s) (h : ({a,b} : Finset _) ∈ M)
    (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  have big := p.2.1 _ h
  have cl : G.IsClique (↑(insert c ({a,b} : Finset (Fin n))) : Set (Fin n)) := by
    rw [coe_insert]
    refine big.1.1.insert ?_
    intro w hw _
    rcases mem_insert.mp hw with rfl|hw
    · exact ac.symm
    exact (mem_singleton.mp hw).symm ▸ bc.symm
  have cm : c ∈ ({a,b} : Finset (Fin n)) :=
    big.1.2 cl (subset_insert _ _) (mem_insert_self _ _)
  rcases mem_insert.mp cm with e|e
  · exact ac.ne e.symm
  exact bc.ne (mem_singleton.mp e).symm

theorem PrivateCover.pairGraph_free (p : PrivateCover k G M t s) :
    (pairGraph M).CliqueFree 3 := by
  have edge {u v} (uv : (pairGraph M).Adj u v) : G.Adj u v :=
    (p.2.1 _ uv.2).1.1 (mem_insert_self _ _) (by simp) uv.1
  intro r h
  obtain ⟨u,v,w,uv,uw,vw,_⟩ := is3Clique_iff.mp h
  exact pair_excludes p uv.2 (edge uw) (edge vw)

private lemma Slot.ofSlot (u : Slot G t s x i a) : G.Adj a i := by
  have h : i ∈ (s \ t).filter (G.Adj a) := by
    rw [u.single]
    exact mem_singleton_self _
  exact (mem_filter.mp h).2

private lemma Slot.ofPivot (u : Slot G t s x i a) : G.Adj a x := by
  have h : x ∈ t.filter (G.Adj a) := by rw [u.pivot]; exact mem_singleton_self _
  exact (mem_filter.mp h).2

private lemma Slot.only (u : Slot G t s x i a) (hz : z ∈ s \ t) (az : G.Adj a z) :
    z = i := by
  have h := mem_filter.mpr ⟨hz,az⟩
  rw [u.single] at h
  exact mem_singleton.mp h

private lemma Slot.contacts (u : Slot G t s x i a) (hz : z ∈ s) (az : G.Adj a z) :
    z = x ∨ z = i := by
  by_cases h : z ∈ t
  · have hz' := mem_filter.mpr ⟨h,az⟩
    rw [u.pivot] at hz'
    exact .inl (mem_singleton.mp hz')
  exact .inr (u.only (mem_sdiff.mpr ⟨hz,h⟩) az)

private lemma Slot.row_ne (u : Slot G t s x i a) (v : Slot G t s z j b) (ne : x ≠ z) :
    a ≠ b := by
  intro h
  subst b
  exact ne (singleton_injective (u.pivot.symm.trans v.pivot))

private lemma Slot.col_ne (u : Slot G t s x i a) (v : Slot G t s z j b) (ne : i ≠ j) :
    a ≠ b := by
  intro h
  subst b
  exact ne (u.only v.it v.ofSlot).symm

private lemma inserted (p : PrivateCover k G M t s) (D B : Finset (Fin n))
    (out : Disjoint D s) (bs : B ⊆ s) (xt : x ∈ t) (xb : x ∈ B) (sz : B.card ≤ D.card) :
    ∃ q ∈ M, q ⊆ D ∪ (s \ B) ∧ ∃ u ∈ D, u ∈ q := by
  have enough : k ≤ (D ∪ (s \ B)).card := by
    rw [card_union_of_disjoint (Disjoint.mono_right sdiff_subset out)]
    have := card_sdiff_add_card_eq_card bs
    rw [← p.2.2.2.1]
    omega
  obtain ⟨r,sub,size⟩ := exists_subset_card_eq enough
  obtain ⟨q,hq,qr⟩ := p.1 r size
  have qs := qr.trans sub
  refine ⟨q,hq,qs,?_⟩
  by_contra! no
  have old : q ⊆ s \ B := fun u hu =>
    (mem_union.mp (qs hu)).resolve_left fun ud => no u ud hu
  have xq : x ∈ q := (p.2.2.2.2.2 _ hq (old.trans sdiff_subset)).symm ▸ xt
  exact (mem_sdiff.mp (old xq)).2 xb

private lemma forcePair (p : PrivateCover k G M t s) {q : Finset (Fin n)} (hq : q ∈ M)
    (aq : a ∈ q) (only : ∀ w ∈ q, G.Adj a w → w = b) : (pairGraph M).Adj a b := by
  have big := p.2.1 _ hq
  have rest (w) (hw : w ∈ q) (ne : w ≠ a) : w = b :=
    only w hw (big.1.1 aq hw ne.symm)
  obtain ⟨w,hw,ne⟩ := exists_mem_ne big.2 a
  have wb := rest w hw ne
  have eq : q = {a,b} := by
    refine Subset.antisymm ?_ (insert_subset aq (singleton_subset_iff.mpr (wb ▸ hw)))
    intro u hu
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_singleton.mpr (rest u hu h))
  exact ⟨wb ▸ ne.symm,eq ▸ hq⟩

/-- Erase the pivot and insert the representative. Its only remaining
neighbour in the witness is the vertex indexing its column. -/
private lemma Slot.toColumn (u : Slot G t s x i a) (p : PrivateCover k G M t s) :
    (pairGraph M).Adj a i := by
  have dis : Disjoint ({a} : Finset (Fin n)) s := by simp [u.out]
  have sub := singleton_subset_iff.mpr (p.2.2.2.2.1 u.xt)
  obtain ⟨q,hq,qs,w,hw,wq⟩ := inserted p _ _ dis sub u.xt (mem_singleton_self _) (by simp)
  have aq : a ∈ q := (mem_singleton.mp hw) ▸ wq
  refine forcePair p hq aq ?_
  intro r hr ar
  rcases mem_union.mp (qs hr) with h|h
  · exact (ar.ne (mem_singleton.mp h).symm).elim
  obtain ⟨rs,no⟩ := mem_sdiff.mp h
  exact (u.contacts rs ar).resolve_left fun rx => no (mem_singleton.mpr rx)

private lemma Slot.sameCol (u : Slot G t s x i a) (v : Slot G t s z i b)
    (p : PrivateCover k G M t s) : ¬ G.Adj a b :=
  fun ab => pair_excludes p (u.toColumn p).2 ab v.ofSlot.symm

/-- A second singleton in the same column forces the edge to the pivot to be lone. -/
theorem PrivateCover.slot_pivot (p : PrivateCover k G M t s) (u : Slot G t s x i a)
    (v : Slot G t s z i b) (ne : x ≠ z) : (pairGraph M).Adj a x := by
  have sz : ({z,i} : Finset (Fin n)).card ≤ ({a,b} : Finset (Fin n)).card := by
    rw [card_pair (u.row_ne v ne)]
    exact card_le_two
  have ab := u.sameCol v p
  have dis : Disjoint ({a,b} : Finset (Fin n)) s := by simp [u.out,v.out]
  have sub : ({z,i} : Finset (Fin n)) ⊆ s :=
    insert_subset (p.2.2.2.2.1 v.xt) (singleton_subset_iff.mpr (mem_sdiff.mp v.it).1)
  obtain ⟨q,hq,qs,w,hw,wq⟩ := inserted p _ _ dis sub v.xt (mem_insert_self _ _) sz
  rcases mem_insert.mp hw with e|h
  · refine forcePair p hq (show a ∈ q from e ▸ wq) ?_
    intro r hr ar
    rcases mem_union.mp (qs hr) with d|h
    · simp only [mem_insert,mem_singleton] at d
      rcases d with rfl|rfl
      · exact (ar.ne rfl).elim
      exact (ab ar).elim
    obtain ⟨rs,no⟩ := mem_sdiff.mp h
    exact (u.contacts rs ar).resolve_right fun ri => no (by simp [ri])
  have bq : b ∈ q := (mem_singleton.mp h) ▸ wq
  have big := p.2.1 _ hq
  obtain ⟨r,hr,diff⟩ := exists_mem_ne big.2 b
  have br := big.1.1 bq hr diff.symm
  rcases mem_union.mp (qs hr) with d|h
  · rcases mem_insert.mp d with e|e
    · exact (ab (e ▸ br.symm)).elim
    exact (diff (mem_singleton.mp e)).elim
  obtain ⟨rs,no⟩ := mem_sdiff.mp h
  exact (no (mem_insert.mpr ((v.contacts rs br).imp_right mem_singleton.mpr))).elim

private lemma Slot.sameRow (u : Slot G t s x i a) (v : Slot G t s z i b)
    (w : Slot G t s x j c) (p : PrivateCover k G M t s) (ne : x ≠ z) : ¬ G.Adj a c :=
  fun ac => pair_excludes p (p.slot_pivot u v ne).2 ac w.ofPivot.symm

private lemma Slot.blocked (u : Slot G t s x i a) {B : Finset (Fin n)}
    (xb : x ∈ B) (ib : i ∈ B) (h : b ∈ s \ B) : ¬ G.Adj a b := by
  obtain ⟨bs,no⟩ := mem_sdiff.mp h
  intro ab
  rcases u.contacts bs ab with rfl|rfl
  · exact no xb
  exact no ib

set_option maxHeartbeats 800000 in
theorem PrivateCover.slot_rectangle (p : PrivateCover k G M t s) (xz : x ≠ z) (ij : i ≠ j)
    (u : Slot G t s x i a) (v : Slot G t s z i b)
    (w : Slot G t s x j c) (l : Slot G t s z j d) :
    (pairGraph M).Adj a d ∨ (pairGraph M).Adj b c := by
  let D := ({a,b,c,d} : Finset (Fin n))
  let B := ({x,z,i,j} : Finset (Fin n))
  have size : B.card ≤ D.card := by
    have dc : D.card = 4 := by
      simp [D,u.row_ne v xz,u.col_ne w ij,u.row_ne l xz,v.row_ne w xz.symm,
        v.col_ne l ij,w.row_ne l xz,card_insert_of_notMem]
    have small (k r h g : Fin n) : ({k,r,h,g} : Finset (Fin n)).card ≤ 4 := by
      have m := card_insert_le k ({r,h,g} : Finset _)
      have n' := card_insert_le r ({h,g} : Finset _)
      have e := card_insert_le h ({g} : Finset _)
      rw [card_singleton] at e
      omega
    exact dc.symm ▸ small x z i j
  have dis : Disjoint D s := by simp [D,u.out,v.out,w.out,l.out]
  have ts := p.2.2.2.2.1
  have sub : B ⊆ s := by
    exact insert_subset (ts u.xt) (insert_subset (ts v.xt) (insert_subset
      (mem_sdiff.mp u.it).1 (singleton_subset_iff.mpr (mem_sdiff.mp l.it).1)))
  obtain ⟨q,hq,qs,r,hr,rq⟩ := inserted p D B dis sub u.xt (by simp [B]) size
  have ab := u.sameCol v p
  have cd := w.sameCol l p
  have ac := u.sameRow v w p xz
  have bd := v.sameRow u l p xz.symm
  have rev {m k : Fin n} (h : ¬ G.Adj m k) : ¬ G.Adj k m := fun g => h g.symm
  have work {k m : Fin n} (kq : k ∈ q) (no : ∀ h ∈ s \ B, ¬ G.Adj k h)
      (only : ∀ h ∈ D, G.Adj k h → h = m) : (pairGraph M).Adj k m := by
    refine forcePair p hq kq ?_
    intro h hh kh
    rcases mem_union.mp (qs hh) with hd|hs
    · exact only h hd kh
    exact (no h hs kh).elim
  simp only [D,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · left
    refine work rq (fun _ => u.blocked (by simp [B]) (by simp [B])) ?_
    simp [D,ab,ac]
  · right
    refine work rq (fun _ => v.blocked (by simp [B]) (by simp [B])) ?_
    simp [D,rev ab,bd]
  · right
    apply SimpleGraph.Adj.symm
    refine work rq (fun _ => w.blocked (by simp [B]) (by simp [B])) ?_
    simp [D,rev ac,cd]
  left
  apply SimpleGraph.Adj.symm
  refine work rq (fun _ => l.blocked (by simp [B]) (by simp [B])) ?_
  simp [D,rev bd,rev cd]

end Slot151

open Slot151 Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n k G M covers big t mt S size sub uniq r c X Y hx hy xt ys a cells
  have p : PrivateCover k G M t S := ⟨covers,big,mt,size,sub,uniq⟩
  have info (x i) : Slot G t S (X x) (Y i) (a x i) := by
    obtain ⟨out,row,col⟩ := cells x i
    exact ⟨xt x,ys i,out,col,row⟩
  refine ⟨pairGraph M,p.pairGraph_free,?_⟩
  intro i j ij x y xy
  exact p.slot_rectangle (hx.ne xy) (hy.ne ij)
    (info x i) (info y i) (info x j) (info y j)
