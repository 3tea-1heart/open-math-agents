import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy

/-! Minimum active degree at an edge-minimal obstruction to Erdős 151. -/
-- Credit: @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390675
-- The independent link lemma uses escapes_neighbor from the imported reduction by @ellisjr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L829-L839

namespace ActiveDegree151

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

end Weighted151

/- A link on at most four nonisolated vertices has an independent set
meeting every maximal clique. The proof uses no enumeration. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {a b : Fin n}

private lemma link_pair (ab : ¬ G.Adj a b) :
    G.IsIndepSet (({a,b} : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy _ xy
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact G.irrefl xy | exact ab xy | exact ab xy.symm

/-- In a nonempty link with no isolated vertices, either a vertex sees
everything else, or the link can be split into two independent sets. -/
private lemma link_four (few : A.card ≤ 4)
    (active : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ B ⊆ A, G.IsIndepSet (B : Set (Fin n)) ∧
      (G.IsIndepSet ((A \ B : Finset (Fin n)) : Set (Fin n)) ∨
       ∃ z ∈ B, ∀ y ∈ A \ B, G.Adj z y) := by
  by_cases universal : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y
  · obtain ⟨x,hx,all⟩ := universal
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,Or.inr ⟨x,mem_singleton_self _,?_⟩⟩
    · intro y hy z hz yz
      exact (yz ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
    · intro y hy
      obtain ⟨m,h⟩ := mem_sdiff.mp hy
      exact all y m fun e => h (mem_singleton.mpr e.symm)
  obtain empty | ⟨a,ha⟩ := A.eq_empty_or_nonempty
  · subst A
    exact ⟨∅,Subset.refl _,by simp,Or.inl (by simp)⟩
  obtain ⟨b,hb,ab,miss⟩ : ∃ b ∈ A, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! none
    exact universal ⟨a,ha,none⟩
  let R := A \ {a,b}
  have pair : ({a,b} : Finset (Fin n)) ⊆ A :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have short : R.card ≤ 2 := by
    unfold R
    rw [card_sdiff_of_subset pair, card_pair ab]
    omega
  by_cases edge : ∃ e ∈ R, ∃ f ∈ R, G.Adj e f
  swap
  · refine ⟨{a,b},pair,link_pair miss,Or.inl ?_⟩
    exact fun {e} he {f} hf _ ef => edge ⟨e,he,f,hf,ef⟩
  obtain ⟨e,he,f,hf,ef⟩ := edge
  have two {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (xy : G.Adj x y) :
      R = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rwa [card_pair xy.ne]
  obtain ⟨c,hc,ac⟩ := active a ha
  have cr : c ∈ R := mem_sdiff.mpr ⟨hc,by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim ac.ne.symm (fun h => miss (h ▸ ac))⟩
  obtain ⟨d,dr,cd⟩ : ∃ d ∈ R, G.Adj c d := by
    have cc := cr
    rw [two he hf ef,mem_insert,mem_singleton] at cc
    rcases cc with h | h
    · exact ⟨f,hf,h.symm ▸ ef⟩
    · exact ⟨e,he,h.symm ▸ ef.symm⟩
  have hd := (mem_sdiff.mp dr).1
  have all (z : Fin n) (hz : z ∈ A) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    by_cases h : z ∈ ({a,b} : Finset (Fin n))
    · rcases mem_insert.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (mem_singleton.mp h))
    have zr : z ∈ R := mem_sdiff.mpr ⟨hz,h⟩
    rw [two cr dr cd,mem_insert,mem_singleton] at zr
    exact .inr (.inr zr)
  have bc : ¬ G.Adj b c := by
    intro bc
    apply universal
    refine ⟨c,hc,?_⟩
    intro z hz cz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ac.symm
    · exact bc.symm
    · exact (cz rfl).elim
    · exact cd
  have bd : G.Adj b d := by
    obtain ⟨z,hz,bz⟩ := active b hb
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact (miss bz.symm).elim
    · exact (G.irrefl bz).elim
    · exact (bc bz).elim
    · exact bz
  have ad : ¬ G.Adj a d := by
    intro ad
    apply universal
    refine ⟨d,hd,?_⟩
    intro z hz dz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (dz rfl).elim
  refine ⟨{a,d},insert_subset ha (singleton_subset_iff.mpr hd),link_pair ad,Or.inl ?_⟩
  have rest : A \ {a,d} ⊆ ({b,c} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases all z m with h' | h' | h' | h'
    · exact (h (.inl h')).elim
    · exact .inl h'
    · exact .inr h'
    · exact (h (.inr h')).elim
  exact fun {_} hx {_} hy h => link_pair bc (rest hx) (rest hy) h

/-- At most four active neighbours suffice for a local independent transversal.
Include all lone neighbours together with the side selected in the active link. -/
lemma small_active (G : SimpleGraph (Fin n)) (v : Fin n)
    (few : (univ.filter (Active G v)).card ≤ 4) :
    ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
      G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  let A := univ.filter (Active G v)
  have active (x : Fin n) (hx : x ∈ A) : ∃ y ∈ A, G.Adj x y := by
    obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,vy,x,vx,xy.symm⟩,xy⟩
  obtain ⟨B,sub,ind,split⟩ := link_four few active
  let I := (univ.filter (G.Adj v)) \ (A \ B)
  have both {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : x ∈ B := by
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    have vx := (mem_filter.mp mx).2
    have vy := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_contra out
    exact nx (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vx,y,vy,xy⟩,out⟩)
  refine ⟨I,sdiff_subset,?_,?_⟩
  · intro x hx y hy ne xy
    exact ind (both hx hy xy) (both hy hx xy.symm) ne xy
  intro t ht vt
  by_contra miss
  have rest {z : Fin n} (hz : z ∈ t) (zv : z ≠ v) : z ∈ A \ B := by
    by_contra no
    have vz := ht.1.1 vt hz zv.symm
    exact miss ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vz⟩,no⟩⟩⟩
  rcases split with other | ⟨z,hz,all⟩
  · obtain ⟨x,hx,xv⟩ := exists_mem_ne (show 1 < t.card from ht.2) v
    have xr := rest hx xv
    obtain ⟨_,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp xr).1).2
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    have xy : x ≠ y := fun e => zy (e ▸ xz.symm)
    exact other xr (rest hy yv) xy (ht.1.1 hx hy xy)
  · have vz := (mem_filter.mp (sub hz)).2.1
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    exact zy (all y (rest hy yv))

end Weighted151.P65

open Finset SimpleGraph
open scoped Classical

-- Adapt the independent-spoke pruning in the four-clique-free case to strict edge minimality.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384855
/-- In an edge-minimal obstruction a nonempty active star has at least
five spokes. Retaining only the selected independent transversal loses
an edge while keeping the transversal number at least as large. -/
theorem edgePositive {n : ℕ} (G : SimpleGraph (Fin n))
    (crit : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber)
    (v : Fin n) :
    (univ.filter (Weighted151.Active G v)).card = 0 ∨
      5 ≤ (univ.filter (Weighted151.Active G v)).card := by
  by_cases zero : (univ.filter (Weighted151.Active G v)).card = 0
  · exact .inl zero
  right
  by_contra! small
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
  obtain ⟨I,sub,ind,hit⟩ := Weighted151.P65.small_active G v (by omega)
  let D : SimpleGraph (Fin n) := {
    Adj := fun p q => G.Adj p q ∧ (p = v → q ∈ I) ∧ (q = v → p ∈ I)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let : DecidableRel D.Adj := fun _ _ => Classical.propDecidable _
  have le : D ≤ G := fun _ _ h => h.1
  have leaf {z} (h : z ∈ I) : D.Adj v z := by
    have adj := (mem_filter.mp (sub h)).2
    exact ⟨adj,fun _ => h,fun e => (adj.ne.symm e).elim⟩
  have never {a b} (va : D.Adj v a) (vb : D.Adj v b) (ab : D.Adj a b) : False :=
    ind (va.2.1 rfl) (vb.2.1 rfl) ab.ne (le ab)
  have lt : D < G := ⟨le,fun (rev : G ≤ D) => never (rev vx) (rev vy) (rev xy)⟩
  apply (crit D (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt))).not_ge
  have hu : D.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨a,_,ha,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨a,ha,mem_univ _⟩
  obtain ⟨T,hT,sz⟩ := Nat.sInf_mem (s := {k | ∃ T, D.IsCliqueTransversal T ∧ T.card = k})
    ⟨_,univ,hu,rfl⟩
  refine Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨T,?_,sz⟩
  intro t ht
  by_cases vt : v ∈ t
  · obtain ⟨a,ha⟩ := hit t ht vt
    obtain ⟨at',ai⟩ := mem_inter.mp ha
    have va := leaf ai
    have edge : D.IsBigMaximalClique {v,a} := by
      refine ⟨⟨?_,?_⟩,by rw [card_pair va.ne]⟩
      · change D.IsClique (({v,a} : Finset (Fin n)) : Set (Fin n))
        rw [coe_insert,coe_singleton,isClique_pair]
        exact fun _ => va
      intro u cu su z zu
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      exact never va (cu (su (by simp)) zu (Ne.symm no.1)) (cu (su (by simp)) zu (Ne.symm no.2))
    obtain ⟨z,hz,tz⟩ := hT _ edge
    exact ⟨z,(insert_subset vt (singleton_subset_iff.mpr at')) hz,tz⟩
  have away {z} (h : z ∈ t) : z ≠ v := fun e => vt (e ▸ h)
  apply hT t
  refine ⟨⟨?_,fun u cu => ht.1.2 (cu.mono le)⟩,ht.2⟩
  intro a ha b hb ab
  exact ⟨ht.1.1 ha hb ab,fun e => (away ha e).elim,fun e => (away hb e).elim⟩

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
    J.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  ∀ v, let p := (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  p = 0 ∨ 5 ≤ p

theorem first : H1 := by
  intro n G crit v
  have eq : univ.filter (Weighted151.Active G v) =
      univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z) := by
    ext x
    simp only [mem_filter, Weighted151.Active]
  have h := edgePositive G crit v
  rw [eq] at h
  exact h


end ActiveDegree151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact ActiveDegree151.first
