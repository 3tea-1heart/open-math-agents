import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
Five-clique exclusion with a kernel-checked eight-slot certificate

At a vertex with degree nine, the link outside the four-clique is
a three-vertex path and a single edge. In the remaining case,
identify the four exterior spokes by their contacts on the clique.
Choose complementary independent sets, flipping at most one choice.
An overlap of the contacts reduces to the eight-slot test.
The resolution transcript is data. The kernel checks each inference
and the semantic argument connects all initial clauses to the graph.
-/

/- A deterministic choice of the exterior spokes at a five-clique. -/
namespace Assignment61
open Finset
open scoped Classical
variable {n : ℕ}

private lemma allTwo61 {Q T : Finset (Fin n)} {D : Fin n → Finset (Fin n)}
    (low : ∀ x ∈ Q, (D x).card ≤ 2) (sub : T ⊆ Q) (three : T.card = 3)
    (all : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∈ D x) (x : Fin n) (hx : x ∈ T) :
    D x = T.erase x := by
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    exact all x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
  rw [card_erase_of_mem hx,three]
  exact low x (sub hx)

/-- Flip at most one of the five rows of size at most two to kill every
triangle in the graph of mutually negative spokes. -/
lemma flipFive61 (Q : Finset (Fin n)) (size : Q.card = 5)
    (D : Fin n → Finset (Fin n)) (low : ∀ x ∈ Q, (D x).card ≤ 2) :
    ∃ E : Fin n → Finset (Fin n),
      (∀ x ∈ Q, E x = D x ∨ E x = Q.erase x \ D x) ∧
      (∀ x ∈ Q, (E x).card ≤ 2) ∧
      ∀ T ⊆ Q, T.card = 3 → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ y ∉ E x := by
  by_cases done : ∀ T ⊆ Q, T.card = 3 → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ y ∉ D x
  · exact ⟨D,fun _ _ => Or.inl rfl,low,done⟩
  push Not at done
  obtain ⟨T,sub,three,bad⟩ := done
  have row := allTwo61 low sub three bad
  have two : (Q \ T).card = 2 := by rw [card_sdiff_of_subset sub,size,three]
  obtain ⟨d,dm⟩ := card_pos.mp (show 0 < (Q \ T).card by omega)
  obtain ⟨dq,dt⟩ := mem_sdiff.mp dm
  have miss : ¬ T ⊆ D d := by
    intro h
    have := card_le_card h
    have := low d dq
    omega
  obtain ⟨a,at',ad⟩ := not_subset.mp miss
  let E := fun x => if x = a then Q \ T else D x
  have small : ∀ x ∈ Q, (E x).card ≤ 2 := by
    intro x hx
    unfold E
    split
    · exact two.le
    exact low x hx
  refine ⟨E,?_,small,?_⟩
  · intro x hx
    by_cases e : x = a
    · subst x
      right
      rw [row a at']
      ext y
      simp only [E,if_true,mem_sdiff,mem_erase]
      by_cases ya : y = a
      · subst y
        simp [at']
      simp [ya]
    exact Or.inl (if_neg e)
  intro U uq count
  by_contra! all
  have ar : a ∈ U := by
    by_contra no
    have total := card_union_add_card_inter T U
    have upper := card_le_card (union_subset sub uq)
    obtain ⟨z,zm⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
    obtain ⟨zt,zu⟩ := mem_inter.mp zm
    have za : z ≠ a := fun e => no (e ▸ zu)
    have hit : a ∈ E z := by
      rw [show E z = D z from if_neg za]
      exact bad z zt a at' za
    rw [allTwo61 small uq count all z zu] at hit
    exact no (mem_of_mem_erase hit)
  have du : d ∈ U := by
    have e := allTwo61 small uq count all a ar
    have m : d ∈ E a := by simp [E,dm]
    rw [e] at m
    exact mem_of_mem_erase m
  have da : d ≠ a := fun e => dt (e.symm ▸ at')
  have hit := all d du a ar da
  rw [show E d = D d from if_neg da] at hit
  exact ad hit

open SimpleGraph

/-- Complete the internal edges of the five-clique after choosing the
spoke orientations. The internal edge xy must be positive if both
spokes to its common exterior vertex are negative, and it must be
negative if both spokes are positive. -/
private lemma chooseCore61 (Q : Finset (Fin n)) (size : Q.card = 5)
    (E : Fin n → Finset (Fin n)) (nonempty : ∀ x ∈ Q, (E x).Nonempty)
    (sub : ∀ x ∈ Q, E x ⊆ Q.erase x)
    (clear : ∀ T ⊆ Q, T.card = 3 → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ y ∉ E x) :
    ∃ K : SimpleGraph (Fin n), K.CliqueFree 3 ∧ (∃ x ∈ Q, ∃ y ∈ Q, K.Adj x y) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
        (y ∈ E x → x ∈ E y → K.Adj x y) ∧ (K.Adj x y → y ∈ E x ∨ x ∈ E y) := by
  by_cases yes : ∃ x ∈ Q, ∃ y ∈ Q, y ∈ E x ∧ x ∈ E y
  · let K : SimpleGraph (Fin n) := {
      Adj x y := (x ∈ Q ∧ y ∈ E x) ∧ (y ∈ Q ∧ x ∈ E y)
      symm := ⟨fun _ _ e => e.symm⟩
      loopless := ⟨fun x e => (mem_erase.mp (sub x e.1.1 e.1.2)).1 rfl⟩ }
    obtain ⟨x,xq,y,yq,xy,yx⟩ := yes
    refine ⟨K,?_,⟨x,xq,y,yq,⟨xq,xy⟩,yq,yx⟩,?_⟩
    · intro T tri
      obtain ⟨cl,ct⟩ := K.isNClique_iff.mp tri
      have inc : T ⊆ Q := by
        intro a at'
        obtain ⟨b,bt,ba⟩ := exists_mem_ne (show 1 < T.card by omega) a
        exact (cl at' bt ba.symm).1.1
      obtain ⟨a,at',b,bt,ab,no⟩ := clear T inc ct
      exact no (cl at' bt ab).1.2
    exact fun a aq b bq _ => ⟨fun ba ab => ⟨⟨aq,ba⟩,bq,ab⟩,fun e => .inl e.1.2⟩
  obtain ⟨x,xq⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨y,yx⟩ := nonempty x xq
  obtain ⟨yx',yq⟩ := mem_erase.mp (sub x xq yx)
  let K : SimpleGraph (Fin n) := {
    Adj a b := (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      rintro z (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact yx' h.symm⟩ }
  refine ⟨K,?_,⟨x,xq,y,yq,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
  · intro T tri
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp tri
    rcases ab with ⟨ax,by'⟩|⟨bx,ay⟩ <;> rcases ac with ⟨ax',cy⟩|⟨cx,ay'⟩ <;> grind
  intro a aq b bq _
  refine ⟨fun ba ab => (yes ⟨a,aq,b,bq,ba,ab⟩).elim,?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact Or.inl yx
  exact Or.inr yx


/-- One exterior option at a five-clique vertex. E records which spokes
are negative, indexed by the other endpoints in the clique. -/
def FiveRow61 (J R : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (D : Finset (Finset (Fin n)))
    (x : Fin n) (E : Finset (Fin n)) : Prop :=
  E.Nonempty ∧ E ⊆ Q.erase x ∧
  ∃ P : Fin n → Prop, (∀ z, P z → J.Adj x z) ∧
    (∀ a b, P a → P b → ¬ R.Adj a b) ∧
    (∀ y ∈ Q, x ≠ y → ∀ z ∉ Q, J.Adj x z → J.Adj y z → (P z ↔ y ∉ E)) ∧
    ∀ t ∈ D, t ∩ Q = {x} →
      (∃ z ∈ t, z ∉ Q ∧ P z) ∨ ∃ a ∈ t, ∃ b ∈ t, a ∉ Q ∧ b ∉ Q ∧ R.Adj a b

set_option maxHeartbeats 800000 in
lemma fiveExtend61 (J R : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (D : Finset (Finset (Fin n)))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n))) (sub : R ≤ J) (tf : R.CliqueFree 3)
    (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (options : ∀ x ∈ Q, ∃ A : Finset (Fin n), A.card ≤ 2 ∧
      FiveRow61 J R Q D x A ∧ FiveRow61 J R Q D x (Q.erase x \ A)) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ a ∉ Q, ∀ b ∉ Q, R.Adj a b → F.Adj a b) ∧
      ∀ t ∈ D, (t ∩ Q).Nonempty → ∃ a ∈ t, ∃ b ∈ t, F.Adj a b := by
  choose! A low option using options
  obtain ⟨E,flip,_,clear⟩ := flipFive61 Q size A low
  have good (x) (hq : x ∈ Q) : FiveRow61 J R Q D x (E x) := by
    rcases flip x hq with h|h
    · exact h.symm ▸ (option x hq).1
    exact h.symm ▸ (option x hq).2
  obtain ⟨K,kt,non,signs⟩ := chooseCore61 Q size E (fun x h => (good x h).1)
    (fun x h => (good x h).2.1) clear
  have lift (x) (h : x ∈ Q) := (good x h).2.2
  choose! P le avoid tag hit using lift
  let F : SimpleGraph (Fin n) := {
    Adj x y := if x ∈ Q then (if y ∈ Q then K.Adj x y else P x y)
      else if y ∈ Q then P y x else R.Adj x y
    symm := ⟨by
      intro x y h
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q <;>
        simp only [hx,hy,if_pos,if_neg,not_false_eq_true] at h ⊢
      · exact h.symm
      · exact h
      · exact h
      exact h.symm⟩
    loopless := ⟨by
      intro x e
      by_cases h : x ∈ Q <;> simp [h] at e⟩ }
  have core {x y} (hx : x ∈ Q) (hy : y ∈ Q) : F.Adj x y ↔ K.Adj x y := by simp [F,hx,hy]
  have mid {x y} (hx : x ∈ Q) (hy : y ∉ Q) : F.Adj x y ↔ P x y := by simp [F,hx,hy]
  have old {x y} (hx : x ∉ Q) (hy : y ∉ Q) : F.Adj x y ↔ R.Adj x y := by simp [F,hx,hy]
  have few {x y z} (hx : x ∈ Q) (hy : y ∉ Q) (hz : z ∉ Q)
      (xy : F.Adj x y) (xz : F.Adj x z) (yz : F.Adj y z) : False :=
    avoid x hx y z ((mid hx hy).mp xy) ((mid hx hz).mp xz) ((old hy hz).mp yz)
  have pair {x y z} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∉ Q)
      (xy : F.Adj x y) (xz : F.Adj x z) (yz : F.Adj y z) : False := by
    have p := (mid hx hz).mp xz
    have q := (mid hy hz).mp yz
    have xg := le x hx _ p
    have yg := le y hy _ q
    rcases (signs x hx y hy xy.ne).2 ((core hx hy).mp xy) with h|h
    · exact (tag x hx y hy xy.ne z hz xg yg).mp p h
    exact (tag y hy x hx xy.ne.symm z hz yg xg).mp q h
  refine ⟨F,?_,?_,fun a ha b hb => (old ha hb).mpr,?_⟩
  · intro x y e
    by_cases hx : x ∈ Q
    · by_cases hy : y ∈ Q
      · exact cl hx hy e.ne
      exact le x hx _ ((mid hx hy).mp e)
    by_cases hy : y ∈ Q
    · exact (le y hy _ ((mid hy hx).mp e.symm)).symm
    exact sub ((old hx hy).mp e)
  · intro t tri
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp tri
    by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q <;> by_cases hz : z ∈ Q
    · exact kt _ (is3Clique_triple_iff.mpr
        ⟨(core hx hy).mp xy,(core hx hz).mp xz,(core hy hz).mp yz⟩)
    · exact pair hx hy hz xy xz yz
    · exact pair hx hz hy xz xy yz.symm
    · exact few hx hy hz xy xz yz
    · exact pair hy hz hx yz xy.symm xz.symm
    · exact few hy hx hz xy.symm yz xz
    · exact few hz hx hy xz.symm yz.symm xy
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨(old hx hy).mp xy,(old hx hz).mp xz,(old hy hz).mp yz⟩)
  rintro t td ⟨x,xtq⟩
  obtain ⟨xt,hx⟩ := mem_inter.mp xtq
  have tg := req t td
  by_cases small : t ∩ Q = {x}
  · rcases hit x hx t td small with ⟨z,zt,hz,p⟩ | ⟨a,at',b,bt,ha,hb,r⟩
    · exact ⟨x,xt,z,zt,(mid hx hz).mpr p⟩
    exact ⟨a,at',b,bt,(old ha hb).mpr r⟩
  have more : ∃ y ∈ t ∩ Q, x ≠ y := by
    by_contra! no
    apply small
    exact Subset.antisymm (fun y hy => mem_singleton.mpr (no y hy).symm)
      (singleton_subset_iff.mpr xtq)
  obtain ⟨y,ytq,xy⟩ := more
  obtain ⟨yt,hy⟩ := mem_inter.mp ytq
  by_cases incl : t ⊆ Q
  · have rev := tg.1.2 cl incl
    obtain ⟨a,ha,b,hb,e⟩ := non
    exact ⟨a,rev ha,b,rev hb,(core ha hb).mpr e⟩
  obtain ⟨z,zt,hz⟩ := not_subset.mp incl
  have xz := tg.1.1 xt zt (fun e => hz (e ▸ hx))
  have yz := tg.1.1 yt zt (fun e => hz (e ▸ hy))
  by_cases p : P x z
  · exact ⟨x,xt,z,zt,(mid hx hz).mpr p⟩
  by_cases q : P y z
  · exact ⟨y,yt,z,zt,(mid hy hz).mpr q⟩
  have yx : y ∈ E x := by_contra fun h => p ((tag x hx y hy xy z hz xz yz).mpr h)
  have ex : x ∈ E y := by_contra fun h => q ((tag y hy x hx xy.symm z hz yz xz).mpr h)
  exact ⟨x,xt,y,yt,(core hx hy).mpr ((signs x hx y hy xy).1 yx ex)⟩

end Assignment61

/- An elementary substitute for the four-neighbour test. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma pairOrStar61 (U : Finset (Fin n)) (size : U.card = 4)
    (B : Fin n → Fin n → Prop) (sym : ∀ x y, B x y → B y x)
    (tf : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, B x y → B x z → B y z → False) :
    (∃ x ∈ U, ∀ y ∈ U, y ≠ x → B x y) ∨
    (∃ a b c d, U = {a,b,c,d} ∧ ¬ B a b ∧ ¬ B c d) := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp size
  have ha : a ∈ U := by simp [eq]
  have hb : b ∈ U := by simp [eq]
  have hc : c ∈ U := by simp [eq]
  have hd : d ∈ U := by simp [eq]
  have bound (x) (hx : x ∈ U) : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa [eq] using hx
  by_contra! no
  have p := no.2 a b c d eq
  have q := no.2 a c b d (by ext x; simp [eq]; tauto)
  have r := no.2 a d b c (by ext x; simp [eq]; tauto)
  have t1 := tf a ha b hb c hc
  have t2 := tf a ha b hb d hd
  have t3 := tf a ha c hc d hd
  have t4 := tf b hb c hc d hd
  have na : B a b → B a c → B a d → False := by
    intro h0 h1 h2
    obtain ⟨z,hz,zx,bad⟩ := no.1 a ha
    rcases bound z hz with h|h|h|h
    · exact zx h
    · exact bad (h.symm ▸ h0)
    · exact bad (h.symm ▸ h1)
    · exact bad (h.symm ▸ h2)
  have nb : B b a → B b c → B b d → False := by
    intro h0 h1 h2
    obtain ⟨z,hz,zx,bad⟩ := no.1 b hb
    rcases bound z hz with h|h|h|h
    · exact bad (h.symm ▸ h0)
    · exact zx h
    · exact bad (h.symm ▸ h1)
    · exact bad (h.symm ▸ h2)
  have nc : B c a → B c b → B c d → False := by
    intro h0 h1 h2
    obtain ⟨z,hz,zx,bad⟩ := no.1 c hc
    rcases bound z hz with h|h|h|h
    · exact bad (h.symm ▸ h0)
    · exact bad (h.symm ▸ h1)
    · exact zx h
    · exact bad (h.symm ▸ h2)
  have nd : B d a → B d b → B d c → False := by
    intro h0 h1 h2
    obtain ⟨z,hz,zx,bad⟩ := no.1 d hd
    rcases bound z hz with h|h|h|h
    · exact bad (h.symm ▸ h0)
    · exact bad (h.symm ▸ h1)
    · exact bad (h.symm ▸ h2)
    · exact zx h
  by_cases e1 : B a b <;> by_cases e2 : B a c <;> by_cases e3 : B a d
  · exact na e1 e2 e3
  · exact t1 e1 e2 (r e3)
  · exact t2 e1 e3 (q e2)
  · exact nb (sym a b e1) (r e3) (q e2)
  · exact t3 e2 e3 (p e1)
  · exact nc (sym a c e2) (sym b c (r e3)) (p e1)
  · exact nd (sym a d e3) (sym b d (q e2)) (sym c d (p e1))
  · exact t4 (r e3) (q e2) (p e1)

lemma fourPattern61 (J R : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (size : U.card = 4) (sub : R ≤ J) (tf : R.CliqueFree 3) :
    let B := fun a b => R.Adj a b ∨
      (J.Adj a b ∧ ¬ ∃ c ∈ U, J.Adj a c ∧ J.Adj b c)
    (∃ x ∈ U, ∀ y ∈ U, y ≠ x → B x y) ∨
    (∃ a b c d, U = {a,b,c,d} ∧ ¬ B a b ∧ ¬ B c d) := by
  intro B
  have sym (x y) (h : B x y) : B y x := by
    rcases h with e|⟨e,no⟩
    · exact .inl e.symm
    refine .inr ⟨e.symm,?_⟩
    rintro ⟨z,hz,yz,xz⟩
    exact no ⟨z,hz,xz,yz⟩
  have adj (x y) (h : B x y) : J.Adj x y := h.elim (fun e => sub e) And.left
  apply pairOrStar61 U size B sym
  intro x hx y hy z hz xy xz yz
  have a := xy.resolve_right (fun h => h.2 ⟨z,hz,adj _ _ xz,adj _ _ yz⟩)
  have b := xz.resolve_right (fun h => h.2 ⟨y,hy,adj _ _ xy,(adj _ _ yz).symm⟩)
  have c := yz.resolve_right (fun h => h.2 ⟨x,hx,(adj _ _ xy).symm,(adj _ _ xz).symm⟩)
  exact tf _ (is3Clique_triple_iff.mpr ⟨a,b,c⟩)

end Assignment61

/-
At a five-clique, assume no exterior vertex sees three members. The
common-neighbour condition and the degree bound then force a bijection
between the exterior neighbours of each member and its incident clique
edges. A local change on this clique contradicts the blocked extension.
-/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

def PartialSide61 (J R : SimpleGraph (Fin n)) (U A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ (∀ a ∈ A, ∀ b ∈ A, ¬ R.Adj a b) ∧
    ∀ a ∈ A, ∀ b ∈ A, J.Adj a b → ∃ c ∈ U, ∀ d ∈ A, J.Adj c d

lemma bothSides61 (J R : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (size : U.card = 4) (sub : R ≤ J) (tf : R.CliqueFree 3) :
    ∃ A B : Finset (Fin n), PartialSide61 J R U A ∧ PartialSide61 J R U B ∧
      (∀ z ∈ U, z ∈ B ↔ z ∉ A) := by
  let H := fun a b => R.Adj a b ∨
    (J.Adj a b ∧ ¬ ∃ c ∈ U, J.Adj a c ∧ J.Adj b c)
  have le (a b) (h : H a b) : J.Adj a b := h.elim (fun e => sub e) And.left
  rcases fourPattern61 J R U size sub tf with ⟨x,hx,hub⟩|⟨a,b,c,d,eq,ab,cd⟩
  · have adj (y) (hy : y ∈ U.erase x) := le x y
      (hub y (mem_of_mem_erase hy) (mem_erase.mp hy).1)
    refine ⟨{x},U.erase x,?_,?_,?_⟩
    · refine ⟨singleton_nonempty _,singleton_subset_iff.mpr hx,?_,?_⟩
      · simp
      simp
    · refine ⟨card_pos.mp (by rw [card_erase_of_mem hx,size]; decide),erase_subset _ _,?_,?_⟩
      · intro a ha b hb edge
        have pos (a b) (ha : a ∈ U.erase x) (hb : b ∈ U.erase x)
            (ab : R.Adj a b) : R.Adj x a :=
          (hub _ (mem_of_mem_erase ha) (mem_erase.mp ha).1).resolve_right
            (fun h => h.2 ⟨b,mem_of_mem_erase hb,adj _ hb,sub ab⟩)
        exact tf _ (is3Clique_triple_iff.mpr ⟨pos a b ha hb edge,pos b a hb ha edge.symm,edge⟩)
      exact fun _ _ _ _ _ => ⟨x,hx,adj⟩
    intro z hz
    simp [hz]
  have pair (a b) (hh : ¬ H a b) (inc : ({a,b} : Finset (Fin n)) ⊆ U) :
      PartialSide61 J R U {a,b} := by
    refine ⟨by simp,inc,?_,?_⟩
    · intro u hu v hv edge
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact edge.ne rfl
      · exact hh (.inl edge)
      · exact hh (.inl edge.symm)
      exact edge.ne rfl
    intro u hu v hv edge
    have e : J.Adj a b := by
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact (edge.ne rfl).elim
      · exact edge
      · exact edge.symm
      exact (edge.ne rfl).elim
    obtain ⟨w,hw,aw,bw⟩ := by_contra fun no => hh (.inr ⟨e,no⟩)
    exact ⟨w,hw,by simp [aw.symm,bw.symm]⟩
  have union : ({a,b} : Finset (Fin n)) ∪ {c,d} = U := by ext z; simp [eq]; tauto
  have disj : Disjoint ({a,b} : Finset (Fin n)) {c,d} := by
    apply Finset.disjoint_left.mpr
    intro z left right
    have positive := card_pos.mpr (show (({a,b} : Finset (Fin n)) ∩ {c,d}).Nonempty from
      ⟨z,mem_inter.mpr ⟨left,right⟩⟩)
    have hs := card_union_add_card_inter ({a,b} : Finset (Fin n)) {c,d}
    rw [union, size] at hs
    have h1 := card_insert_le a ({b} : Finset (Fin n))
    have h2 := card_insert_le c ({d} : Finset (Fin n))
    rw [card_singleton] at h1 h2
    omega
  refine ⟨{a,b},{c,d},pair a b ab (union ▸ subset_union_left),
    pair c d cd (union ▸ subset_union_right),?_⟩
  intro z hz
  rw [← union] at hz
  exact ⟨fun right left => disjoint_left.mp disj left right,
    fun left => (mem_union.mp hz).resolve_left left⟩

/-- With at most two neighbours in Q for each exterior vertex, the
separation condition forces all four exterior positions to be occupied
exactly once. -/
lemma slotFive61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n)))
    (sep : ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧
      J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b)
    (x : Fin n) (hx : x ∈ Q) (low : (univ.filter (J.Adj x)).card ≤ 8)
    (few : ∀ z ∉ Q, J.Adj x z → ∀ y ∈ Q.erase x, ∀ w ∈ Q.erase x,
      J.Adj y z → J.Adj w z → y = w) :
    let U := (univ.filter (J.Adj x)) \ Q
    U.card = 4 ∧ ∃ f : Fin n → Fin n, (Q.erase x).image f = U ∧
      ∀ y ∈ Q.erase x, ∀ z ∈ U, J.Adj y z ↔ f y = z := by
  intro U
  have mem (z) : z ∈ U ↔ J.Adj x z ∧ z ∉ Q := by simp [U]
  have four : (Q.erase x).card = 4 := by rw [card_erase_of_mem hx,size]
  have inside : Q.erase x ⊆ univ.filter (J.Adj x) := fun y hy =>
    mem_filter.mpr ⟨mem_univ _, cl hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
  have count : U.card ≤ 4 := by
    have inc : U ⊆ (univ.filter (J.Adj x)) \ Q.erase x := fun z hz =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h => (mem_sdiff.mp hz).2 (mem_of_mem_erase h)⟩
    have le := card_le_card inc
    rw [card_sdiff_of_subset inside, four] at le
    exact le.trans (by omega)
  have slot (y) (hy : y ∈ Q.erase x) : ∃ z ∈ U, J.Adj y z := by
    obtain ⟨a,b,xa,ya,xb,yb,ab,no⟩ := sep x y (mem_filter.mp (inside hy)).2
    by_cases aq : a ∈ Q
    · exact ⟨b,(mem _).mpr ⟨xb,fun bq => no (cl aq bq ab)⟩,yb⟩
    exact ⟨a,(mem _).mpr ⟨xa,aq⟩,ya⟩
  choose! f here edge using slot
  have inj : Set.InjOn f (↑(Q.erase x) : Set (Fin n)) := by
    intro y hy w hw e
    exact few (f w) ((mem _).mp (here w hw)).2 ((mem _).mp (here w hw)).1
      y hy w hw (e ▸ edge y hy) (edge w hw)
  have card : ((Q.erase x).image f).card = 4 := (card_image_of_injOn inj).trans four
  have onto : (Q.erase x).image f = U := eq_of_subset_of_card_le
    (image_subset_iff.mpr here) (count.trans card.ge)
  refine ⟨onto ▸ card, f, onto, ?_⟩
  intro y hy z hz
  constructor
  · intro yz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (show z ∈ (Q.erase x).image f by rwa [onto])
    have eq := few (f w) ((mem _).mp hz).2 ((mem _).mp hz).1 y hy w hw yz (edge w hw)
    exact congrArg f eq
  exact fun e => e ▸ edge y hy

private lemma oneSide61 (J R : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (D : Finset (Finset (Fin n))) (cl : J.IsClique (Q : Set (Fin n)))
    (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (x : Fin n) (hx : x ∈ Q) (U : Finset (Fin n))
    (mem : ∀ z, z ∈ U ↔ J.Adj x z ∧ z ∉ Q)
    (f : Fin n → Fin n) (onto : (Q.erase x).image f = U)
    (tag : ∀ y ∈ Q.erase x, ∀ z ∈ U, J.Adj y z ↔ f y = z)
    (A B : Finset (Fin n)) (left : PartialSide61 J R U A) (right : PartialSide61 J R U B)
    (part : ∀ z ∈ U, z ∈ B ↔ z ∉ A) :
    FiveRow61 J R Q D x ((Q.erase x).filter (fun y => f y ∈ A)) := by
  have rev (z) (hz : z ∈ U) : ∃ y ∈ Q.erase x, f y = z := by
    apply mem_image.mp
    rwa [onto]
  obtain ⟨a,ha⟩ := left.1
  obtain ⟨y,hy,fy⟩ := rev a (left.2.1 ha)
  refine ⟨⟨y,mem_filter.mpr ⟨hy,fy.symm ▸ ha⟩⟩,filter_subset _ _,
    (fun z => z ∈ B),fun z hz => ((mem z).mp (right.2.1 hz)).1,?_,?_,?_⟩
  · exact fun a b ha hb => right.2.2.1 a ha b hb
  · intro w hw xw z hz xz wz
    have wu := mem_erase.mpr ⟨xw.symm,hw⟩
    have zu := (mem z).mpr ⟨xz,hz⟩
    change z ∈ B ↔ _
    rw [part z zu,mem_filter,(tag w wu z zu).mp wz]
    simp [wu]
  intro t td eq
  have big := req t td
  have xt := (mem_inter.mp (show x ∈ t ∩ Q by simp [eq])).1
  left
  by_contra! no
  have neg (z) (zt : z ∈ t) (zx : z ≠ x) : z ∈ A := by
    have zq : z ∉ Q := fun h => zx (mem_singleton.mp
      (show z ∈ ({x} : Finset (Fin n)) from eq ▸ mem_inter.mpr ⟨zt,h⟩))
    have zu := (mem z).mpr ⟨big.1.1 xt zt zx.symm,zq⟩
    exact by_contra (fun p => no z zt zq ((part z zu).mpr p))
  have impossible (d) (all : ∀ z ∈ t, J.Adj d z) : False := by
    have ext : J.IsClique (↑(insert d t) : Set (Fin n)) := by
      rw [coe_insert]
      exact big.1.1.insert (fun z hz _ => all z hz)
    exact J.irrefl (all d (big.1.2 ext (subset_insert d t) (mem_insert_self _ _)))
  by_cases other : ∃ b ∈ t, b ≠ x
  · obtain ⟨b,bt,bx⟩ := other
    have ba := neg b bt bx
    by_cases more : ∃ c ∈ t, c ≠ x ∧ c ≠ b
    · obtain ⟨c,ct,cx,cb⟩ := more
      obtain ⟨d,du,adj⟩ := left.2.2.2 b ba c (neg c ct cx) (big.1.1 bt ct cb.symm)
      apply impossible d
      intro z zt
      by_cases zx : z = x
      · exact zx.symm ▸ ((mem d).mp du).1.symm
      exact adj z (neg z zt zx)
    obtain ⟨d,hd,fd⟩ := rev b (left.2.1 ba)
    have dx := cl (mem_of_mem_erase hd) hx (mem_erase.mp hd).1
    have db := (tag d hd b (left.2.1 ba)).mpr fd
    apply impossible d
    intro z zt
    by_cases zx : z = x
    · exact zx.symm ▸ dx
    have zb : z = b := by_contra fun ne => more ⟨z,zt,zx,ne⟩
    exact zb.symm ▸ db
  apply impossible y
  intro z zt
  have zx : z = x := by_contra fun ne => other ⟨z,zt,ne⟩
  exact zx.symm ▸ cl (mem_of_mem_erase hy) hx (mem_erase.mp hy).1

private lemma choicesFive61 (J R : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (D : Finset (Finset (Fin n))) (size : Q.card = 5)
    (cl : J.IsClique (Q : Set (Fin n))) (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (sub : R ≤ J) (tf : R.CliqueFree 3)
    (sep : ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧
      J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b)
    (x : Fin n) (hx : x ∈ Q) (low : (univ.filter (J.Adj x)).card ≤ 8)
    (few : ∀ z ∉ Q, J.Adj x z → ∀ y ∈ Q.erase x, ∀ w ∈ Q.erase x,
      J.Adj y z → J.Adj w z → y = w) :
    ∃ A : Finset (Fin n), A.card ≤ 2 ∧ FiveRow61 J R Q D x A ∧
       FiveRow61 J R Q D x (Q.erase x \ A) := by
  let U := (univ.filter (J.Adj x)) \ Q
  have mem (z) : z ∈ U ↔ J.Adj x z ∧ z ∉ Q := by simp [U]
  obtain ⟨four,f,onto,tag⟩ := slotFive61 J Q size cl sep x hx low few
  obtain ⟨A,B,left,right,part⟩ := bothSides61 J R U four sub tf
  have opp (z) (hz : z ∈ U) : z ∈ A ↔ z ∉ B := by simp [part z hz]
  let E := (Q.erase x).filter (fun y => f y ∈ A)
  have e : FiveRow61 J R Q D x E := oneSide61 J R Q D cl req x hx U mem f onto tag
    A B left right part
  have h : (Q.erase x).filter (fun y => f y ∈ B) = Q.erase x \ E := by
    ext y
    by_cases m : y ∈ Q.erase x
    · have fy : f y ∈ U := by unfold U; rw [← onto]; exact mem_image_of_mem _ m
      simp [E,m,part _ fy]
    simp [E,m]
  have g := oneSide61 J R Q D cl req x hx U mem f onto tag B A right left opp
  rw [h] at g
  by_cases small : E.card ≤ 2
  · exact ⟨E,small,e,g⟩
  refine ⟨Q.erase x \ E,?_,g,?_⟩
  · rw [card_sdiff_of_subset e.2.1,card_erase_of_mem hx,size]
    omega
  rw [Finset.sdiff_sdiff_eq_self e.2.1]
  exact e

/-- A blocked five-clique of low vertices has an exterior vertex
adjacent to at least three members. No ambient graph is needed. -/
theorem fiveFull61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n)))
    (low : ∀ x ∈ Q, (univ.filter (J.Adj x)).card ≤ 8)
    (sep : ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧
      J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b)
    (blocked : ∃ D : Finset (Finset (Fin n)), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
      ∀ x y, J.Adj x y → ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧
        (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
        ∀ C : Finset (Fin n), x ∈ C → C.card ≤ 5 →
          ∀ F : SimpleGraph (Fin n), F ≤ J → F.CliqueFree 3 →
            (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
            ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) :
    ∃ z ∉ Q, ∃ x ∈ Q, ∃ y ∈ Q.erase x, ∃ w ∈ Q.erase x,
      y ≠ w ∧ J.Adj x z ∧ J.Adj y z ∧ J.Adj w z := by
  obtain ⟨D,req,block⟩ := blocked
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (show 1 < Q.card by omega) x
  obtain ⟨R,sub,tf,_,stop⟩ := block x y (cl hx hy yx.symm)
  by_contra no
  have few (a) (ha : a ∈ Q) (z) (hz : z ∉ Q) (az : J.Adj a z)
      (b) (hb : b ∈ Q.erase a) (c) (hc : c ∈ Q.erase a)
      (bz : J.Adj b z) (cz : J.Adj c z) : b = c :=
    by_contra fun ne => no ⟨z,hz,a,ha,b,hb,c,hc,ne,az,bz,cz⟩
  obtain ⟨F,le,free,preserve,meet⟩ := fiveExtend61 J R Q D size cl sub tf req
    (fun a ha => choicesFive61 J R Q D size cl req sub tf sep a ha (low a ha) (few a ha))
  obtain ⟨t,td,non,miss⟩ := stop Q hx size.le F le free preserve
  obtain ⟨a,ha,b,hb,ab⟩ := meet t td non
  exact miss a ha b hb ab

end Assignment61

/- Labelled eight-vertex test for an intersecting triangle and four-clique. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical

def slotsEight61 : Prop :=
  ∀ H R : SimpleGraph (Fin 8), H.IsClique ({0,1,2,3} : Set (Fin 8)) →
    H.Adj 4 0 → H.Adj 4 1 → R ≤ H → R.CliqueFree 3 →
    ∃ S : Finset (Fin 8), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
      ∀ T : Finset (Fin 8), 2 ≤ T.card → H.IsClique (T : Set (Fin 8)) →
        (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

end Assignment61

/- Transport the eight-vertex extension to a low five-clique. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma labelSlots61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n))) (x : Fin n) (hx : x ∈ Q)
    (degree : (univ.filter (J.Adj x)).card = 8)
    (y w : Fin n) (hy : y ∈ Q.erase x) (hw : w ∈ Q.erase x) (yw : y ≠ w)
    (z : Fin n) (hz : z ∉ Q) (xz : J.Adj x z) (yz : J.Adj y z) (wz : J.Adj w z) :
    ∃ f : Fin 8 → Fin n, Function.Injective f ∧ (∀ u, J.Adj x u ↔ ∃ i, f i = u) ∧
      (J.comap f).IsClique ({0,1,2,3} : Set (Fin 8)) ∧ J.Adj (f 4) (f 0) ∧ J.Adj (f 4) (f 1) := by
  let U := univ.filter (J.Adj x)
  have sub : Q.erase x ⊆ U := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,cl hx (mem_of_mem_erase hi) (mem_erase.mp hi).1.symm⟩
  have four : (Q.erase x).card = 4 := by rw [card_erase_of_mem hx,size]
  have inc : ({y,w} : Finset (Fin n)) ⊆ Q.erase x := insert_subset hy (singleton_subset_iff.mpr hw)
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp (show (Q.erase x \ {y,w}).card = 2 by
    rw [card_sdiff_of_subset inc, four]; simp [yw])
  have ha : a ∈ Q.erase x := (mem_sdiff.mp (show a ∈ Q.erase x \ {y,w} by simp [eq])).1
  have hb : b ∈ Q.erase x := (mem_sdiff.mp (show b ∈ Q.erase x \ {y,w} by simp [eq])).1
  have out : z ∈ U \ Q.erase x :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,xz⟩,fun h => hz (mem_of_mem_erase h)⟩
  have eight : U.card = 8 := degree
  obtain ⟨c,d,e,_,_,_,eq'⟩ := card_eq_three.mp (show ((U \ Q.erase x).erase z).card = 3 by
    rw [card_erase_of_mem out,card_sdiff_of_subset sub, eight,four])
  let f : Fin 8 → Fin n := ![y,w,a,b,z,c,d,e]
  have first : Q.erase x = {y,w,a,b} := by
    rw [← insert_erase hy, ← insert_erase (show w ∈ (Q.erase x).erase y from
      mem_erase.mpr ⟨yw.symm,hw⟩)]
    have rest : ((Q.erase x).erase y).erase w = Q.erase x \ {y,w} := by
      ext u
      simp; tauto
    rw [rest,eq]
  have last : U \ Q.erase x = {z,c,d,e} := by rw [← insert_erase out,eq']
  have whole : U = {y,w,a,b,z,c,d,e} := by
    have un : Q.erase x ∪ (U \ Q.erase x) = U := union_sdiff_of_subset sub
    rw [last,first] at un
    rw [← un]
    ext u
    simp
    tauto
  have image : univ.image f = U := by
    have all : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
    rw [all,whole]
    simp [f]
  have inj : Function.Injective f := by
    have hi : Set.InjOn f (↑(univ : Finset (Fin 8)) : Set (Fin 8)) :=
      Finset.card_image_iff.mp (by rw [image,eight]; simp)
    exact fun a b h => hi (mem_univ _) (mem_univ _) h
  have small (i : Fin 8) (hi : i ∈ ({0,1,2,3} : Set (Fin 8))) : f i ∈ Q := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact mem_of_mem_erase hy
    · exact mem_of_mem_erase hw
    · exact mem_of_mem_erase ha
    exact mem_of_mem_erase hb
  refine ⟨f,inj,?_,fun i hi j hj ne => cl (small i hi) (small j hj) (inj.ne ne),yz.symm,wz.symm⟩
  intro u
  have : J.Adj x u ↔ u ∈ U := by simp [U]
  rw [this,← image]
  simp

private lemma slotStar61 (J R : SimpleGraph (Fin n)) (x : Fin n)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (A : Finset (Fin n))
    (adj : ∀ u ∈ A, J.Adj x u) (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ R.Adj u v) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ a ∉ ({x} : Finset (Fin n)), ∀ b ∉ ({x} : Finset (Fin n)), R.Adj a b → F.Adj a b) ∧
      (∀ a ∈ A, F.Adj x a) := by
  let F : SimpleGraph (Fin n) := {
    Adj a b := if a = x then b ∈ A else if b = x then a ∈ A else R.Adj a b
    symm := ⟨by
      intro a b h
      by_cases ax : a = x <;> by_cases bx : b = x <;>
        simp only [ax,bx,if_pos,if_neg,not_false_eq_true] at h ⊢
      · exact h
      · exact h
      · exact h
      exact h.symm⟩
    loopless := ⟨by
      intro a h
      by_cases ax : a = x
      · subst a
        exact J.irrefl (adj _ (by simpa using h))
      simp [ax] at h⟩ }
  have old (a b) (ax : a ≠ x) (bx : b ≠ x) : F.Adj a b ↔ R.Adj a b := by simp [F,ax,bx]
  have new (a) : F.Adj x a ↔ a ∈ A := by simp [F]
  have no (a b) (xa : F.Adj x a) (xb : F.Adj x b) (ab : F.Adj a b) : False :=
    ind a ((new _).mp xa) b ((new _).mp xb) ((old a b xa.ne.symm xb.ne.symm).mp ab)
  refine ⟨F,?_,?_,?_,fun a ha => (new a).mpr ha⟩
  · intro a b e
    by_cases ax : a = x
    · subst a
      exact adj _ ((new _).mp e)
    by_cases bx : b = x
    · subst b
      exact (adj _ ((new _).mp e.symm)).symm
    exact sub ((old _ _ ax bx).mp e)
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ax : a = x
    · subst a
      exact no b c ab ac bc
    by_cases bx : b = x
    · subst b
      exact no a c ab.symm bc ac
    by_cases cx : c = x
    · subst c
      exact no a b ac.symm bc.symm ab
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨(old _ _ ax bx).mp ab,(old _ _ ax cx).mp ac,(old _ _ bx cx).mp bc⟩)
  intro a ha b hb
  exact (old a b (by simpa using ha) (by simpa using hb)).mpr

theorem noLowFive61 (eight : slotsEight61) (J : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n)))
    (low : ∀ x ∈ Q, (univ.filter (J.Adj x)).card = 8)
    (sep : ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧
      J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b)
    (blocked : ∃ D : Finset (Finset (Fin n)), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
      ∀ x y, J.Adj x y → ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧
        (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
        ∀ C : Finset (Fin n), x ∈ C → C.card ≤ 5 →
          ∀ F : SimpleGraph (Fin n), F ≤ J → F.CliqueFree 3 →
            (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
            ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) :
    False := by
  obtain ⟨z,hz,x,hx,y,hy,w,hw,yw,xz,yz,wz⟩ :=
    fiveFull61 J Q size cl (fun i hi => (low i hi).le) sep blocked
  obtain ⟨f,inj,range',clique,e0,e1⟩ :=
    labelSlots61 J Q size cl x hx (low x hx) y w hy hw yw z hz xz yz wz
  have neighbor (i : Fin 8) : J.Adj x (f i) := (range' _).mpr ⟨i,rfl⟩
  obtain ⟨D,req,block⟩ := blocked
  obtain ⟨R,sub,tf,_,stop⟩ := block x z xz
  have pull : (R.comap f).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr (show R.Adj (f a) (f b) ∧
      R.Adj (f a) (f c) ∧ R.Adj (f b) (f c) from ⟨ab,ac,bc⟩))
  obtain ⟨S,ind,hit⟩ := eight (J.comap f) (R.comap f) clique e0 e1 (fun _ _ h => sub h) pull
  have adj : ∀ u ∈ S.image f, J.Adj x u := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact neighbor i
  have avoid : ∀ u ∈ S.image f, ∀ v ∈ S.image f, ¬ R.Adj u v := by
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact ind i hi j hj
  obtain ⟨F,le,free,retain,star⟩ := slotStar61 J R x sub tf (S.image f) adj avoid
  obtain ⟨t,td,non,miss⟩ := stop {x} (mem_singleton_self _) (by simp) F le free retain
  have xt : x ∈ t := by
    obtain ⟨u,hu⟩ := non
    obtain ⟨ut,ux⟩ := mem_inter.mp hu
    exact mem_singleton.mp ux ▸ ut
  let T := univ.filter (fun i => f i ∈ t)
  have inside (i) (hi : i ∈ T) : f i ∈ t := (mem_filter.mp hi).2
  have tg := req t td
  have localcl : (J.comap f).IsClique (T : Set (Fin 8)) :=
    fun i hi j hj ne => tg.1.1 (inside i hi) (inside j hj) (inj.ne ne)
  have maximal (i : Fin 8) : ∃ j ∈ T, ¬ (J.comap f).Adj i j := by
    by_contra! all
    have sees (u) (hu : u ∈ t) : J.Adj (f i) u := by
      by_cases ux : u = x
      · exact ux.symm ▸ (neighbor i).symm
      obtain ⟨j,rfl⟩ := (range' _).mp (tg.1.1 xt hu (Ne.symm ux))
      exact all j (mem_filter.mpr ⟨mem_univ _,hu⟩)
    have ext : J.IsClique (↑(insert (f i) t) : Set (Fin n)) := by
      rw [coe_insert]
      exact tg.1.1.insert (fun u hu _ => sees u hu)
    exact J.irrefl (sees _ (tg.1.2 ext (subset_insert _ t) (mem_insert_self _ _)))
  have sizeT : 2 ≤ T.card := by
    obtain ⟨i,hi,_⟩ := maximal 0
    obtain ⟨a,_,xa,ia,_⟩ := sep x (f i) (neighbor i)
    obtain ⟨k,rfl⟩ := (range' a).mp xa
    obtain ⟨j,hj,no⟩ := maximal k
    have ne : i ≠ j := by
      rintro rfl
      exact no ia.symm
    have h := card_le_card (show ({i,j} : Finset (Fin 8)) ⊆ T from
      insert_subset hi (singleton_subset_iff.mpr hj))
    simpa [ne] using h
  rcases hit T sizeT localcl maximal with ⟨i,h⟩|⟨i,hi,j,hj,edge⟩
  · obtain ⟨si,ti⟩ := mem_inter.mp h
    exact miss x xt (f i) (inside i ti) (star _ (mem_image_of_mem _ si))
  exact miss _ (inside i hi) _ (inside j hj) (retain (f i) (by simp [(neighbor i).ne.symm])
    (f j) (by simp [(neighbor j).ne.symm]) edge)

end Assignment61

/- A language for the signed eight-vertex extension. -/
namespace SlotProof
abbrev Cl := Nat × Nat
def Good (v : Nat → Prop) (c : Cl) : Prop :=
  (∃ i, c.1.testBit i = true ∧ v i) ∨ (∃ i, c.2.testBit i = true ∧ ¬ v i)

def bit (i : Nat) : Nat := 1 <<< i
def edge (i j : Nat) : Nat := min i j * 8 + max i j
def red (i j : Nat) : Nat := 64 + edge i j
def lost (s : Nat) : Nat := 128 + s
def omitBit (s i : Nat) : Nat := s ^^^ (s &&& bit i)
end SlotProof

/-
The eight kinds of clauses for the labelled slot check. A lost mask
contains a maximal clique of size at least two with no positive edge.
The clause generator only computes with natural numbers.
-/
namespace SlotProof

def linkRow (s a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => linkRow s a i ||| (if s.testBit i then bit (edge a i) else 0)

def positiveRow (s a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => positiveRow s a i ||| (if s.testBit i then 0 else bit (red a i))

def outsideMask (s : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => outsideMask s a ||| (if s.testBit a then 0 else positiveRow s a a)

def baseKind (s a b c : Nat) : Nat → Cl
  | 0 => if a < b then (bit (edge a b), bit (red a b)) else (1,1)
  | 1 => if a < b ∧ (b ≤ 3 ∨ (a ≤ 1 ∧ b = 4)) then (bit (edge a b),0) else (1,1)
  | 2 => if a < b ∧ b < c then (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) else (1,1)
  | 3 => if s = 0 ∨ s = bit s.log2 then (0,bit (lost s)) else (1,1)
  | 4 => if s.testBit a then (1,1) else (0,bit (lost s) ||| linkRow s a 8)
  | 5 => if a < b ∧ s.testBit a = true ∧ s.testBit b = true then
      (bit (edge a b) ||| bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s))
    else (1,1)
  | 6 => if a < b ∧ s.testBit a = true ∧ s.testBit b = true then
      (bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s) ||| bit (red a b))
    else (1,1)
  | 7 => (bit (lost s) ||| outsideMask s 8,0)
  | _ => (1,1)

def base (code : Nat) : Cl :=
  baseKind (code % 256) (code / 256 % 8) (code / 2048 % 8)
    (code / 16384 % 8) (code / 131072)

open Finset SimpleGraph
open scoped Classical

private lemma hasBit (i : Nat) : (bit i).testBit i = true := by
  simp [bit,Nat.one_shiftLeft]

private lemma hasL {x i : Nat} (y : Nat) (h : x.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

private lemma hasR (x : Nat) {y i : Nat} (h : y.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

private lemma hasLink {s i : Nat} (a : Nat) (hi : s.testBit i = true)
    (k : Nat) (lt : i < k) : (linkRow s a k).testBit (edge a i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [linkRow]
    by_cases eq : i = k
    · subst k
      rw [if_pos hi]
      exact hasR _ (hasBit _)
    exact hasL _ (ih (by omega))

private lemma hasPositive {s i : Nat} (a : Nat) (hi : s.testBit i ≠ true)
    (k : Nat) (lt : i < k) : (positiveRow s a k).testBit (red a i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [positiveRow]
    by_cases eq : i = k
    · subst k
      rw [if_neg hi]
      exact hasR _ (hasBit _)
    exact hasL _ (ih (by omega))

private lemma hasOutside {s a b : Nat} (ha : s.testBit a ≠ true) (hb : s.testBit b ≠ true)
    (ba : b < a) (k : Nat) (lt : a < k) : (outsideMask s k).testBit (red a b) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [outsideMask]
    by_cases eq : a = k
    · subst k
      rw [if_neg ha]
      exact hasR _ (hasPositive a hb a ba)
    exact hasL _ (ih (by omega))

private lemma offBit {s i j : Nat} (inS : s.testBit j = true) (ne : i ≠ j) :
    (omitBit s i).testBit j = true := by
  simp [omitBit,Nat.testBit_xor,Nat.testBit_and,bit,Nat.one_shiftLeft,
    ne,inS]

private def Missing (H R : SimpleGraph (Fin 8)) (s : Nat) : Prop :=
  ∃ T : Finset (Fin 8), 2 ≤ T.card ∧ H.IsClique (T : Set (Fin 8)) ∧
    (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) ∧
    (∀ a ∈ T, ∀ b ∈ T, ¬ R.Adj a b) ∧ ∀ a ∈ T, s.testBit a.val = true

private def valueAt (H R : SimpleGraph (Fin 8)) (i : Nat) : Prop :=
  if i < 64 then H.Adj (Fin.ofNat 8 (i / 8)) (Fin.ofNat 8 i)
  else if i < 128 then R.Adj (Fin.ofNat 8 (i / 8)) (Fin.ofNat 8 i)
  else Missing H R (i-128)

variable (H R : SimpleGraph (Fin 8))

private lemma edgeLit (a b : Fin 8) :
    valueAt H R (edge a b) ↔ H.Adj a b := by
  have ord (i j : Fin 8) (h : i.val ≤ j.val) : valueAt H R (edge i j) ↔ H.Adj i j := by
    unfold valueAt edge
    rw [min_eq_left h,max_eq_right h,if_pos (by omega)]
    have ha : Fin.ofNat 8 ((i.val * 8 + j.val) / 8) = i := by
      apply Fin.ext
      change (i.val * 8 + j.val) / 8 % 8 = i.val
      omega
    have hb : Fin.ofNat 8 (i.val * 8 + j.val) = j := by
      apply Fin.ext
      change (i.val * 8 + j.val) % 8 = j.val
      omega
    rw [ha,hb]
  rcases le_total a.val b.val with h|h
  · exact ord a b h
  rw [show edge a b = edge b a by simp [edge,min_comm,max_comm],ord b a h]
  exact adj_comm _ _ _

private lemma redLit (a b : Fin 8) :
    valueAt H R (red a b) ↔ R.Adj a b := by
  have ord (i j : Fin 8) (h : i.val ≤ j.val) : valueAt H R (red i j) ↔ R.Adj i j := by
    unfold valueAt red edge
    rw [min_eq_left h,max_eq_right h,if_neg (by omega),if_pos (by omega)]
    have ha : Fin.ofNat 8 ((64 + (i.val * 8 + j.val)) / 8) = i := by
      apply Fin.ext
      change (64 + (i.val * 8 + j.val)) / 8 % 8 = i.val
      omega
    have hb : Fin.ofNat 8 (64 + (i.val * 8 + j.val)) = j := by
      apply Fin.ext
      change (64 + (i.val * 8 + j.val)) % 8 = j.val
      omega
    rw [ha,hb]
  rcases le_total a.val b.val with h|h
  · exact ord a b h
  rw [show red a b = red b a by simp [red,edge,min_comm,max_comm],ord b a h]
  exact adj_comm _ _ _

private lemma lostLit (s : Nat) : valueAt H R (lost s) ↔ Missing H R s := by
  unfold valueAt lost
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

private lemma trivialCl (v : Nat → Prop) : Good v (1,1) := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

private lemma tinyMask {s : Nat} (small : s = 0 ∨ s = bit s.log2) : ¬ Missing H R s := by
  rintro ⟨T,count,_,_,_,inc⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne count a
  have one := inc a ha
  have two := inc b hb
  rcases small with empty|single
  · simp [empty] at one
  have singleton (i : Nat) (hi : s.testBit i = true) : s.log2 = i := by
    rw [single,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hi
    exact of_decide_eq_true hi
  exact ne (Fin.ext ((singleton _ two).symm.trans (singleton _ one)))

private lemma shrinkMask {s : Nat} (a b : Fin 8) (ne : a ≠ b) (m : Missing H R s) :
    Missing H R (omitBit s a) ∨ Missing H R (omitBit s b) ∨ H.Adj a b ∧ ¬ R.Adj a b := by
  obtain ⟨T,count,cl,maxi,ind,inc⟩ := m
  have shrink (d : Fin 8) (hd : d ∉ T) : Missing H R (omitBit s d) := by
    refine ⟨T,count,cl,maxi,ind,fun u hu => offBit (inc u hu) ?_⟩
    intro e
    exact hd ((Fin.ext e).symm ▸ hu)
  by_cases ha : a ∈ T
  · by_cases hb : b ∈ T
    · exact .inr (.inr ⟨cl ha hb ne,ind a ha b hb⟩)
    exact .inr (.inl (shrink b hb))
  exact .inl (shrink a ha)

private lemma baseMaximal (s : Nat) (a : Fin 8) :
    Good (valueAt H R) (baseKind s a 0 0 4) := by
  rw [baseKind]
  split
  · exact trivialCl _
  by_cases m : Missing H R s
  · obtain ⟨T,_,_,maxi,_,inc⟩ := m
    obtain ⟨b,hb,no⟩ := maxi a
    exact Or.inr ⟨edge a b,hasR _ (hasLink a (inc b hb) 8 b.isLt),
      fun h => no ((edgeLit H R a b).mp h)⟩
  exact Or.inr ⟨lost s,hasL _ (hasBit _),fun h => m ((lostLit H R s).mp h)⟩

private lemma basePair (s : Nat) (a b : Fin 8) :
    Good (valueAt H R) (baseKind s a b 0 5) ∧ Good (valueAt H R) (baseKind s a b 0 6) := by
  rw [baseKind,baseKind]
  split
  · rename_i h
    by_cases m : Missing H R s
    · rcases shrinkMask H R a b (by omega) m with sa|sb|⟨edgeAB,no⟩
      · have val := (lostLit H R _).mpr sa
        exact ⟨.inl ⟨_,hasL _ (hasR _ (hasBit _)),val⟩,.inl ⟨_,hasL _ (hasBit _),val⟩⟩
      · have val := (lostLit H R _).mpr sb
        exact ⟨.inl ⟨_,hasR _ (hasBit _),val⟩,.inl ⟨_,hasR _ (hasBit _),val⟩⟩
      exact ⟨.inl ⟨edge a b,hasL _ (hasL _ (hasBit _)),(edgeLit H R a b).mpr edgeAB⟩,
        .inr ⟨red a b,hasR _ (hasBit _),fun h => no ((redLit H R a b).mp h)⟩⟩
    have n := mt (lostLit H R s).mp m
    exact ⟨.inr ⟨_,hasBit _,n⟩,.inr ⟨_,hasL _ (hasBit _),n⟩⟩
  exact ⟨trivialCl _,trivialCl _⟩

private def FailSlots : Prop :=
  ¬ ∃ S : Finset (Fin 8), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
      ∀ T : Finset (Fin 8), 2 ≤ T.card → H.IsClique (T : Set (Fin 8)) →
        (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

private lemma baseOutside (fail : FailSlots H R) (s : Nat) :
    Good (valueAt H R) (baseKind s 0 0 0 7) := by
  rw [baseKind]
  by_cases m : Missing H R s
  · exact .inl ⟨lost s,hasL _ (hasBit _),(lostLit H R s).mpr m⟩
  have win (a b : Fin 8) (ha : s.testBit a.val ≠ true) (hb : s.testBit b.val ≠ true)
      (ab : R.Adj a b) (lt : b.val < a.val) :
      Good (valueAt H R) (bit (lost s) ||| outsideMask s 8,0) :=
    .inl ⟨red a b,hasR _ (hasOutside ha hb lt 8 a.isLt),(redLit H R a b).mpr ab⟩
  let S := univ.filter (fun a : Fin 8 => s.testBit a.val ≠ true)
  by_contra no
  apply fail
  refine ⟨S,?_,?_⟩
  · intro a ha b hb ab
    have offa := (mem_filter.mp ha).2
    have offb := (mem_filter.mp hb).2
    rcases lt_or_gt_of_ne ab.ne with lt|lt
    · exact no (win b a offb offa ab.symm lt)
    exact no (win a b offa offb ab lt)
  intro T count cl maxi
  by_cases hit : (S ∩ T).Nonempty
  · exact Or.inl hit
  right
  by_contra! miss
  apply m
  refine ⟨T,count,cl,maxi,miss,?_⟩
  intro a ha
  exact by_contra (fun h => hit ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩⟩)

private lemma baseFixed
    (cl : H.IsClique ({0,1,2,3} : Set (Fin 8))) (h0 : H.Adj 4 0) (h1 : H.Adj 4 1)
    (a b : Fin 8) (fix : a.val < b.val ∧ (b.val ≤ 3 ∨ (a.val ≤ 1 ∧ b.val = 4))) :
    H.Adj a b := by
  have mem (i : Fin 8) (hi : i.val ≤ 3) : i ∈ ({0,1,2,3} : Set (Fin 8)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rcases fix with ⟨ab,small|⟨low,four⟩⟩
  · exact cl (mem a (by omega)) (mem b small) (by omega)
  have e : b = 4 := by omega
  have f : a = 0 ∨ a = 1 := by omega
  rw [e]
  rcases f with rfl|rfl
  · exact h0.symm
  exact h1.symm

private lemma baseTriangle (tf : R.CliqueFree 3) (a b c : Fin 8) :
    Good (valueAt H R) (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) := by
  by_cases ab : R.Adj a b
  · by_cases ac : R.Adj a c
    · have bc : ¬ R.Adj b c := fun h => tf _ (is3Clique_triple_iff.mpr ⟨ab,ac,h⟩)
      exact .inr ⟨red b c,hasR _ (hasBit _),mt (redLit H R b c).mp bc⟩
    exact .inr ⟨red a c,hasL _ (hasR _ (hasBit _)),mt (redLit H R a c).mp ac⟩
  exact .inr ⟨red a b,hasL _ (hasL _ (hasBit _)),mt (redLit H R a b).mp ab⟩

private lemma byKind
    (cl : H.IsClique ({0,1,2,3} : Set (Fin 8))) (h0 : H.Adj 4 0) (h1 : H.Adj 4 1)
    (sub : R ≤ H) (tf : R.CliqueFree 3) (fail : FailSlots H R)
    (s : Nat) (a b c : Fin 8) (k : Nat) :
    Good (valueAt H R) (baseKind s a b c k) := by
  match k with
  | 0 =>
    rw [baseKind]
    split
    · by_cases ab : R.Adj a b
      · exact .inl ⟨edge a b,hasBit _,(edgeLit H R a b).mpr (sub ab)⟩
      exact .inr ⟨red a b,hasBit _,mt (redLit H R a b).mp ab⟩
    exact trivialCl _
  | 1 =>
    rw [baseKind]
    split
    · rename_i f
      exact .inl ⟨edge a b,hasBit _,(edgeLit H R a b).mpr (baseFixed H cl h0 h1 a b f)⟩
    exact trivialCl _
  | 2 =>
    rw [baseKind]
    split
    · exact baseTriangle H R tf a b c
    exact trivialCl _
  | 3 =>
    rw [baseKind]
    split
    · rename_i h
      exact .inr ⟨lost s,hasBit _,mt (lostLit H R s).mp (tinyMask H R h)⟩
    exact trivialCl _
  | 4 => exact baseMaximal H R s a
  | 5 => exact (basePair H R s a b).1
  | 6 => exact (basePair H R s a b).2
  | 7 => exact baseOutside H R fail s
  | _ + 8 => exact trivialCl _

/-- A counterexample supplies a truth assignment satisfying every base clause. -/
theorem slotBase (bad : ¬ Assignment61.slotsEight61) :
    ∃ v : Nat → Prop, ∀ code : Nat, Good v (base code) := by
  by_contra no
  apply bad
  intro H R cl h0 h1 sub tf
  by_contra fail
  apply no
  exact ⟨valueAt H R,fun code => byKind H R cl h0 h1 sub tf fail (code % 256)
    ⟨code / 256 % 8, Nat.mod_lt _ (by decide)⟩
    ⟨code / 2048 % 8, Nat.mod_lt _ (by decide)⟩
    ⟨code / 16384 % 8, Nat.mod_lt _ (by decide)⟩ (code / 131072)⟩

end SlotProof

/- Resolution with two natural numbers as the bit sets of literals.
A pivot removes only the positive occurrence on the left and the negative
one on the right, so soundness does not require trusting the certificate. -/
namespace SlotProof
def join (a b : Cl) (p : Nat) : Cl :=
  (omitBit a.1 p ||| b.1, a.2 ||| omitBit b.2 p)

private lemma keepLit {z i p : Nat} (yes : z.testBit i = true)
    (ne : i ≠ p) : (omitBit z p).testBit i = true := by
  simp [omitBit,bit,Nat.testBit_xor,Nat.testBit_and,yes,Nat.one_shiftLeft,Ne.symm ne]

lemma join_good {v : Nat → Prop} {a b : Cl} (ha : Good v a) (hb : Good v b) (p : Nat) :
    Good v (join a b p) := by
  by_cases h : v p
  · rcases hb with ⟨i,hi,vi⟩|⟨i,hi,vi⟩
    · exact .inl ⟨i,by simp [join,Nat.testBit_or,hi],vi⟩
    have ne : i ≠ p := fun e => vi (e.symm ▸ h)
    exact .inr ⟨i,by simp [join,Nat.testBit_or,keepLit hi ne],vi⟩
  rcases ha with ⟨i,hi,vi⟩|⟨i,hi,vi⟩
  · have ne : i ≠ p := fun e => h (e ▸ vi)
    exact .inl ⟨i,by simp [join,Nat.testBit_or,keepLit hi ne],vi⟩
  exact .inr ⟨i,by simp [join,Nat.testBit_or,hi],vi⟩

inductive Book
  | empty
  | node (c : Cl) (l r : Book)

namespace Book

def add (t : Book) (i : Nat) (c : Cl) : Book :=
  match t with
  | .empty => .node c .empty .empty
  | .node a l r =>
    if i ≤ 1 then .node c l r
    else if i % 2 = 0 then .node a (add l (i >>> 1) c) r
    else .node a l (add r (i >>> 1) c)

def fetch (t : Book) (i : Nat) : Cl :=
  match t with
  | .empty => (1,1)
  | .node a l r =>
    if i ≤ 1 then a
    else if i % 2 = 0 then fetch l (i >>> 1)
    else fetch r (i >>> 1)

def Valid (v : Nat → Prop) (t : Book) : Prop :=
  match t with
  | .empty => True
  | .node a l r => Good v a ∧ Valid v l ∧ Valid v r

variable {v : Nat → Prop} {t : Book} {c : Cl}
lemma add_ok (ht : Valid v t) (hc : Good v c) (i : Nat) : Valid v (add t i c) := by
  induction t generalizing i with
  | empty => exact ⟨hc,trivial,trivial⟩
  | node a l r il ir =>
    obtain ⟨ha,hl,hr⟩ := ht
    rw [add]
    split
    · exact ⟨hc,hl,hr⟩
    split
    · exact ⟨ha,il hl _,hr⟩
    exact ⟨ha,hl,ir hr _⟩

lemma fetch_ok (ht : Valid v t) (i : Nat) : Good v (fetch t i) := by
  induction t generalizing i with
  | empty =>
    by_cases h : v 0
    · exact .inl ⟨0,by simp [fetch,Nat.testBit_zero],h⟩
    exact .inr ⟨0,by simp [fetch,Nat.testBit_zero],h⟩
  | node a l r il ir =>
    obtain ⟨ha,hl,hr⟩ := ht
    rw [fetch]
    split
    · exact ha
    split
    · exact il hl _
    exact ir hr _

end Book
variable (B : Nat → Cl)

def loadCl (t : Book) (ref : Nat) : Cl :=
  if ref < 1048576 then B ref else t.fetch (ref - 1048576)

def proveLine (t : Book) (code : Nat) : Nat → Cl
  | 0 => loadCl B t (code % 2097152)
  | k+1 =>
    if code < 2097152 then loadCl B t code else
      let a := proveLine t (code >>> 31) k
      let b := loadCl B t (code % 2097152)
      let p := (code >>> 22) % 512
      if (code >>> 21) % 2 = 0 then join a b p else join b a p

def runProof (t : Book) (i : Nat) : List Nat → Cl
  | [] => t.fetch (i-1)
  | z::zs => runProof (t.add i (proveLine B t z 96)) (i+1) zs

variable {v : Nat → Prop} (base_ok : ∀ code, Good v (B code))
include base_ok
lemma load_ok {t : Book} (ht : Book.Valid v t) (ref : Nat) : Good v (loadCl B t ref) := by
  unfold loadCl
  split
  · exact base_ok _
  exact Book.fetch_ok ht _

lemma line_ok {t : Book} (ht : Book.Valid v t) (code k : Nat) :
    Good v (proveLine B t code k) := by
  induction k generalizing code with
  | zero => exact load_ok B base_ok ht _
  | succ k ih =>
    rw [proveLine]
    split
    · exact load_ok B base_ok ht _
    dsimp only
    split
    · exact join_good (ih _) (load_ok B base_ok ht _) _
    exact join_good (load_ok B base_ok ht _) (ih _) _

lemma run_ok {t : Book} (ht : Book.Valid v t) (i : Nat) (proof : List Nat) :
    Good v (runProof B t i proof) := by
  induction proof generalizing t i with
  | nil => exact Book.fetch_ok ht _
  | cons z zs ih =>
    rw [runProof]
    exact ih (Book.add_ok ht (line_ok B base_ok ht z 96) _) _

theorem refute (proof : List Nat) (cert : runProof B .empty 1 proof = (0,0)) : False := by
  have h := run_ok B base_ok (t := .empty) trivial 1 proof
  rw [cert] at h
  simp [Good] at h

end SlotProof

/- Kernel-checked resolution for the overlap geometry. -/
namespace SlotProof
set_option maxRecDepth 40000 in
def transcript : List Nat := [
0x20080c151088000a21000,
0x200414151088000620800,
0x200018051080000620800,
0x10060e138868001710c8000e21800,
0x2004241710c8000620800,
0x2000280710c0000620800,
0x10041613886800151088000a21000,
0x2000300710c0000a21000,
0x10021a0b886400151088000620800,
0x10001c03886000051080000620800,
0x20103c191108001222000,
0x30203d1a80004a390000a,
0x30403d1680003a390000a,
0x30603d0e800022390000a,
0x30443d1680003a3500009,
0x30643d0e8000223500009,
0x30683d0e8000222d00007,
0x200444191108000620800,
0x200048091100000620800,
0x20084c151088000a21000,
0x200c4c1710c8000e21800,
0x200050091100000a21000,
0x10022a0c888400151088000620800,
0x10002c04888000051080000620800,
0x10062e138868001710c8000e21800,
0x30205d2a8000ba5900018,
0x6080ba5900018,
0x30805d0e8000225900018,
0x6088ba5500017,
0x30845d0e8000225500017,
0x5110ba1d00004,
0x6110ba1d00004,
0x200060091100000e21800,
0x1002320c8884001710c8000620800,
0x100034048880000710c0000620800,
0x10043613886800151088000a21000,
0x5118da2d00007,
0x6118da2d00007,
0x100038048880000710c0000a21000,
0x8011d064442000b886400151088000620800,
0x8001e0244400003886000051080000620800,
0x30207d3a8001427900029,
0x6080fa7900029,
0x60c0fa7900029,
0x6088fa7500028,
0x60c8fa7500028,
0x4009080620800,
0x4011080a21000,
0x4019080e21800,
0x4021081222000,
0x28a0850230000a8060020,
0x4001100620800,
0x4011102a21100,
0x4019102e21900,
0x4021103222100,
0x28a489043000128060020,
0x20088c151088000a21000,
0x200c8c1710c8000e21800,
0x20108c191108001222000,
0x51411a0d00001,
0x51491a0d00001,
0x4001200a21000,
0x4009202a21100,
0x4019204e21a00,
0x28a891083000228060020,
0x200494151088000620800,
0x200c942710d0000e21800,
0x4021281222000,
0x51412a1500002,
0x61412a1500002,
0x51512a1500002,
0x200098051080000620800,
0x200c982710d0002e21900,
0x4021303222100,
0x5149321900003,
0x5151321900003,
0x10064e138868001710c8000e21800,
0x20109c191108001222000,
0x51413a1d00004,
0x51493a1d00004,
0x61493a1d00004,
0x51513a1d00004,
0x61513a1d00004,
0x4001400e21800,
0x4011404e21a00,
0x28aca1103000428060020,
0x2004a41710c8000620800,
0x2008a42710d0000a21000,
0x4021481222000,
0x51414a2500005,
0x51594a2500005,
0x61594a2500005,
0x2000a80710c0000620800,
0x2008a82710d0002a21100,
0x4021503222100,
0x5149522900006,
0x5159522900006,
0x6159522900006,
0x10045613886800151088000a21000,
0x2010ac191108001222000,
0x51415a2d00007,
0x51495a2d00007,
0x61495a2d00007,
0x51595a2d00007,
0x61595a2d00007,
0x2000b00710c0000a21000,
0x2004b01710c8002a21100,
0x5151623100008,
0x6151623100008,
0x5159623100008,
0x4021681222000,
0x51416a3500009,
0x51516a3500009,
0x61516a3500009,
0x51596a3500009,
0x10005c03886000051080000620800,
0x514972390000a,
0x515172390000a,
0x515972390000a,
0x2010bc191108001222000,
0x4001801222000,
0x28b0c1203000828060020,
0x30b0c1203000828060020,
0x2004c4191108000620800,
0x51418a4500012,
0x51618a4500012,
0x61618a4500012,
0x2000c8091100000620800,
0x5149924900013,
0x6149924900013,
0x6161924900013,
0x2008cc151088000a21000,
0x200ccc1710c8000e21800,
0x2000d0091100000a21000,
0x5151a25100016,
0x5161a25100016,
0x6161a25100016,
0x10026a0c888400151088000620800,
0x5141aa5500017,
0x5151aa5500017,
0x5161aa5500017,
0x6161aa5500017,
0x10006c04888000051080000620800,
0x5149b25900018,
0x5151b25900018,
0x5161b25900018,
0x6161b25900018,
0x10066e138868001710c8000e21800,
0x2000e0091100000e21800,
0x5159c26100021,
0x1002720c8884001710c8000620800,
0x5141ca6500022,
0x5159ca6500022,
0x5161ca6500022,
0x6161ca6500022,
0x100074048880000710c0000620800,
0x5149d26900023,
0x5159d26900023,
0x5161d26900023,
0x6161d26900023,
0x10047613886800151088000a21000,
0x100078048880000710c0000a21000,
0x1002780c8884001710c8002a21100,
0x5151e27100027,
0x5159e27100027,
0x5161e27100027,
0x6161e27100027,
0x8013d064442000b886400151088000620800,
0x5141ea7500028,
0x5151ea7500028,
0x6151ea7500028,
0x5159ea7500028,
0x6159ea7500028,
0x5161ea7500028,
0x6161ea7500028,
0x8003e0244400003886000051080000620800,
0x5149f27900029,
0x5151f27900029,
0x6151f27900029,
0x5159f27900029,
0x6159f27900029,
0x5161f27900029,
0x6161f27900029,
0x400a080620800,
0x4012080a21000,
0x401a080e21800,
0x4022081222000,
0x28c1050230000b0060040,
0x4002100620800,
0x4012102a21100,
0x401a102e21900,
0x4022103222100,
0x28c509043000130060040,
0x20090c151088000a21000,
0x200d0c1710c8000e21800,
0x20110c191108001222000,
0x51821a0d00001,
0x518a1a0d00001,
0x618a1a0d00001,
0x400a202a21100,
0x401a204e21a00,
0x28c911083000230060040,
0x200514151088000620800,
0x200d142710d0000e21800,
0x4022281222000,
0x51822a1500002,
0x51922a1500002,
0x61922a1500002,
0x200118051080000620800,
0x200d182710d0002e21900,
0x4022303222100,
0x518a321900003,
0x5192321900003,
0x10068e138868001710c8000e21800,
0x20111c191108001222000,
0x51823a1d00004,
0x518a3a1d00004,
0x618a3a1d00004,
0x51923a1d00004,
0x61923a1d00004,
0x400a402e21900,
0x4012404e21a00,
0x28cd21103000430060040,
0x2005241710c8000620800,
0x2009242710d0000a21000,
0x4022481222000,
0x51824a2500005,
0x519a4a2500005,
0x2001280710c0000620800,
0x2009282710d0002a21100,
0x4022503222100,
0x518a522900006,
0x519a522900006,
0x619a522900006,
0x10049613886800151088000a21000,
0x20112c191108001222000,
0x51825a2d00007,
0x518a5a2d00007,
0x618a5a2d00007,
0x519a5a2d00007,
0x619a5a2d00007,
0x5192623100008,
0x6192623100008,
0x519a623100008,
0x10029a0b886400151088000620800,
0x51826a3500009,
0x51926a3500009,
0x61926a3500009,
0x519a6a3500009,
0x619a6a3500009,
0x10009c03886000051080000620800,
0x518a72390000a,
0x519272390000a,
0x619272390000a,
0x519a72390000a,
0x619a72390000a,
0x20113c191108001222000,
0x30d141203000830060040,
0x401a880e21800,
0x51828a4500012,
0x51a28a4500012,
0x61a28a4500012,
0x4012902a21100,
0x518a924900013,
0x51a2924900013,
0x61a2924900013,
0x20094c151088000a21000,
0x200d4c1710c8000e21800,
0x401aa04e21a00,
0x5192a25100016,
0x51a2a25100016,
0x61a2a25100016,
0x1002aa0c888400151088000620800,
0x200d542710d0000e21800,
0x5182aa5500017,
0x5192aa5500017,
0x51a2aa5500017,
0x61a2aa5500017,
0x1000ac04888000051080000620800,
0x200d582710d0002e21900,
0x518ab25900018,
0x5192b25900018,
0x51a2b25900018,
0x61a2b25900018,
0x1006ae138868001710c8000e21800,
0x200160091100000e21800,
0x4012c04e21a00,
0x519ac26100021,
0x51a2c26100021,
0x61a2c26100021,
0x1002b20c8884001710c8000620800,
0x5182ca6500022,
0x519aca6500022,
0x619aca6500022,
0x51a2ca6500022,
0x61a2ca6500022,
0x518ad26900023,
0x519ad26900023,
0x51a2d26900023,
0x61a2d26900023,
0x1004b613886800151088000a21000,
0x1000b8048880000710c0000a21000,
0x1002b80c8884001710c8002a21100,
0x5192e27100027,
0x6192e27100027,
0x519ae27100027,
0x51a2e27100027,
0x8015d064442000b886400151088000620800,
0x5182ea7500028,
0x5192ea7500028,
0x6192ea7500028,
0x519aea7500028,
0x619aea7500028,
0x51a2ea7500028,
0x61a2ea7500028,
0x8005e0244400003886000051080000620800,
0x518af27900029,
0x5192f27900029,
0x519af27900029,
0x619af27900029,
0x51a2f27900029,
0x61a2f27900029,
0x30d581403001030060040,
0x4013080a21000,
0x401b080e21800,
0x4023081222000,
0x4023103222100,
0x20098c151088000a21000,
0x200d8c1710c8000e21800,
0x20118c191108001222000,
0x200d942710d0000e21800,
0x4023281222000,
0x200d982710d0002e21900,
0x1006ce138868001710c8000e21800,
0x20119c191108001222000,
0x2009a82710d0002a21100,
0x1004d613886800151088000a21000,
0x2011ac191108001222000,
0x2011bc191108001222000,
0x1006ee138868001710c8000e21800,
0x1004f613886800151088000a21000,
0x8017d064442000b886400151088000620800,
0x8007e0244400003886000051080000620800,
0x400c080620800,
0x4014080a21000,
0x401c080e21800,
0x4024081222000,
0x28e2050230000c0060080,
0x4014102a21100,
0x401c102e21900,
0x4024103222100,
0x28e609043000140060080,
0x200a0c151088000a21000,
0x200e0c1710c8000e21800,
0x20120c191108001222000,
0x51c41a0d00001,
0x51cc1a0d00001,
0x4004200a21000,
0x400c202a21100,
0x401c204e21a00,
0x28ea11083000240060080,
0x200614151088000620800,
0x200e142710d0000e21800,
0x4024281222000,
0x51c42a1500002,
0x51d42a1500002,
0x200e182710d0002e21900,
0x4024303222100,
0x51cc321900003,
0x51d4321900003,
0x10070e138868001710c8000e21800,
0x20121c191108001222000,
0x51c43a1d00004,
0x51cc3a1d00004,
0x61cc3a1d00004,
0x51d43a1d00004,
0x61d43a1d00004,
0x4014404e21a00,
0x28ee21103000440060080,
0x2006241710c8000620800,
0x200a242710d0000a21000,
0x4024481222000,
0x51c44a2500005,
0x51dc4a2500005,
0x2002280710c0000620800,
0x200a282710d0002a21100,
0x4024503222100,
0x51cc522900006,
0x51dc522900006,
0x61dc522900006,
0x10051613886800151088000a21000,
0x20122c191108001222000,
0x51c45a2d00007,
0x51cc5a2d00007,
0x61cc5a2d00007,
0x51dc5a2d00007,
0x61dc5a2d00007,
0x2002300710c0000a21000,
0x2006301710c8002a21100,
0x51d4623100008,
0x61d4623100008,
0x51dc623100008,
0x61dc623100008,
0x10031a0b886400151088000620800,
0x4024681222000,
0x51c46a3500009,
0x51d46a3500009,
0x61d46a3500009,
0x51dc6a3500009,
0x51cc72390000a,
0x61cc72390000a,
0x51d472390000a,
0x51dc72390000a,
0x61dc72390000a,
0x20123c191108001222000,
0x400c803222100,
0x28f241203000840060080,
0x30f241203000840060080,
0x200644191108000620800,
0x4014880a21000,
0x51c48a4500012,
0x51e48a4500012,
0x61e48a4500012,
0x4014902a21100,
0x51cc924900013,
0x61cc924900013,
0x51e4924900013,
0x61e4924900013,
0x200a4c151088000a21000,
0x200650191108002a21100,
0x51d4a25100016,
0x61d4a25100016,
0x51e4a25100016,
0x61e4a25100016,
0x10032a0c888400151088000620800,
0x200e542710d0000e21800,
0x51c4aa5500017,
0x51d4aa5500017,
0x61d4aa5500017,
0x51e4aa5500017,
0x61e4aa5500017,
0x51ccb25900018,
0x61ccb25900018,
0x51d4b25900018,
0x61d4b25900018,
0x51e4b25900018,
0x61e4b25900018,
0x10072e138868001710c8000e21800,
0x4014c04e21a00,
0x51dcc26100021,
0x61dcc26100021,
0x51e4c26100021,
0x61e4c26100021,
0x1003320c8884001710c8000620800,
0x51c4ca6500022,
0x51dcca6500022,
0x51e4ca6500022,
0x61e4ca6500022,
0x200a682710d0002a21100,
0x51ccd26900023,
0x51dcd26900023,
0x61dcd26900023,
0x51e4d26900023,
0x61e4d26900023,
0x10053613886800151088000a21000,
0x100138048880000710c0000a21000,
0x1003380c8884001710c8002a21100,
0x51d4e27100027,
0x61d4e27100027,
0x51dce27100027,
0x61dce27100027,
0x51e4e27100027,
0x61e4e27100027,
0x8019d064442000b886400151088000620800,
0x51c4ea7500028,
0x51d4ea7500028,
0x61d4ea7500028,
0x51dcea7500028,
0x61dcea7500028,
0x51e4ea7500028,
0x61e4ea7500028,
0x8009e0244400003886000051080000620800,
0x51ccf27900029,
0x61ccf27900029,
0x51d4f27900029,
0x61d4f27900029,
0x51dcf27900029,
0x61dcf27900029,
0x51e4f27900029,
0x61e4f27900029,
0x30f681403001040060080,
0x4015080a21000,
0x401d080e21800,
0x4025081222000,
0x401d102e21900,
0x4025103222100,
0x200a8c151088000a21000,
0x200e8c1710c8000e21800,
0x20128c191108001222000,
0x200e942710d0000e21800,
0x4025281222000,
0x200e982710d0002e21900,
0x10074e138868001710c8000e21800,
0x20129c191108001222000,
0x4015404e21a00,
0x200aa42710d0000a21000,
0x200aa82710d0002a21100,
0x4025503222100,
0x10055613886800151088000a21000,
0x2012ac191108001222000,
0x2012bc191108001222000,
0x10076e138868001710c8000e21800,
0x10057613886800151088000a21000,
0x801bd064442000b886400151088000620800,
0x800be0244400003886000051080000620800,
0x30fb01803002040060080,
0x401e080e21800,
0x4026081222000,
0x4016102a21100,
0x4026103222100,
0x200b0c151088000a21000,
0x200f0c1710c8000e21800,
0x20130c191108001222000,
0x401e204e21a00,
0x200f142710d0000e21800,
0x200f182710d0002e21900,
0x4026303222100,
0x10078e138868001710c8000e21800,
0x20131c191108001222000,
0x4016404e21a00,
0x200b242710d0000a21000,
0x4026481222000,
0x10059613886800151088000a21000,
0x20132c191108001222000,
0x20133c191108001222000,
0x200f4c1710c8000e21800,
0x1007ae138868001710c8000e21800,
0x200760191108002e21900,
0x1005b613886800151088000a21000,
0x801dd064442000b886400151088000620800,
0x800de0244400003886000051080000620800,
0x20138c191108001222000,
0x1007ce138868001710c8000e21800,
0x20139c191108001222000,
0x200ba42710d0000a21000,
0x1005d613886800151088000a21000,
0x2013ac191108001222000,
0x2013bc191108001222000,
0x1007ee138868001710c8000e21800,
0x1005f613886800151088000a21000,
0x801fd064442000b886400151088000620800,
0x800fe0244400003886000051080000620800,
0x7000f27900029,
0xe007e23807000fe40055c0e801145fae00fe,
0xe007d27807200fd4005581e80113df6e00fd,
0xe007b2b807400fb4005542e801135eee00fb,
0xe00772f807600f74005503e80112ddee00f7,
0xe006f33807800ef40054c4e801125bee00ef,
0x4007fc4f51e6fcbee00af6f9468be6600d0004c8011727c8051f12c0580065b8033e9e51de787d002009bdc016ecf28cd3cbc019800790022da394758e17400806777005d95803200a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300063a001b6164008b186800630390022b60a00178064008a91e80005d7ee00df,
0x4007fc4f51e6bcbee00af6b9468ae6600d0004c8011725d00019,
0xe0097370bea005e00cc00df70027879002198b94792e6700f0003f51de789d0021767a0020297400066af7006bd3ee00cf,
0x5f50037dc00ae6eb8023cbe01d8043d0019f0fa0038027a8f35e2f51a6bb5ca345733006800264008c4ca0160009500230abdc01ae5d00ac003a80117a5d0001983a002f1034005968e51d6385d002019ddc01765600c8028651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c0018e8006d8590022c61a0018c0e4008ad828005e0190022a,
0x1c012e6e00d400ba015800b8806a00ea003db20b0eea0bc2f98007e03b0090d4754a5fb8019e4b61f72ca2a3cb88b94792e6700f002cb51cf389d0022073a0029ee5400531508002a2e1000951bc07c0077b800f88e01c002f9000b052a0008538a8e6ea7551c5daed000a15d200139074005e02e80100ceee00bb2b006400164008b206800b283d002029edc017a4e00c4001c80115c050015c03a004073eb802f88c018000190022ab3dc01ce5c008c00388011925c80517,
0x10014e0f54679ee7b8019e1e51dc797c03b00,
0x198017ae00a70f20043f274007dc3f8011a23c8050f0ec056005db8035e9f511efd5ca3cd73380780167b8039cb80118057ee00df,
0xe005737807a005d00ac005e403b0075001492f8be600e0b0cda03d0198038ec3ee32f5c014f63a8cb9e4e800fc48d001f313e0046ad728d15dd151a3c19803400132004669720145d508002a2e1000951bc07c00f8a8c9f1f9518bf3fae007e5e200145074005e206800b2d1ca3ac70ba004033bb802ecac0190050ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180031d000db0b200458c34003181c80115b05000bc0320045567b8039cb80118007100232,
0x1e801bee004f17900b12cf28cd3e13615d48790021f90a003da1fc008d25351e5c99c03c00b3dc01cf4fb8033c3b01580176e00c7,
0x700479b803500330be8002e20153ccf8011a33ea3bcf8794771e77b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0a7dc019e8f20143c3b01580176e00c7,
0x17d000cf7002799ae00a76794669e5e00cc00de01e800790021f93a003ee2f201de03f8011c09f0023747900a1e1d80ac00bb7006399402c0012a0046d67b8039cb80118007100232a394758f074005e27351cdd85d002019ddc0176f8a8c9f18e8006d958032000b200458bb40028578800510de03e005ca0012efca8c5f9fd7003f40d00165a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a,
0x20156c5d51ab3b6ec3edb73dc00cf1b28ee6cbe01d801dee003e23807000be4002c1368001256ee00db2a805400154008e54e8002699c03c0089947927034005941e801014f6e00bd270062000e4008ae02800ae01d002039f5c017c4600c0000c8011524d00014,
0x20029e2680d000cd700539780330073d87dce1e40087e4e800fbd9ee00e7,
0x4004b42d8006db6ec3edb63e004751b28ee6e2651e49b0d000c660a00179034005941e801014f6e00bd270062000e4008ae02800ae24d000144da000495bb8036caa01500055002390fa0047677b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x66001e400538bd70053b9ec3ee733006801274007e04c8011009f0023c3bdc007c4700e0000e80101cfae00be23006000064008a97c8005859ee00e7,
0x190015ae009b0b20025a6e30d59db761f6db9ee00678d9477365f00ec01368001256ee00db,
0x800e885ea3abd8dd87db7394008ddb661a2da3d00010335c014e4bb802d59680078178033009a94796b4730fb1c3c8010fc9d001f792a003e9074005cc3f8011f1dee003e23807000be4002c16a800452e5000975ea00150c3400319828005e26d00024addc01b65500a8002a8011ca9d0004db3dc01ce6500b0004a8011e99c03c0089947927034005941e801014f6e00bd270062000e4008ae02800ae01d002039f5c017c4600c0000c8011524d00014,
0x800fb87ea3bdb93dc014edb28d16ea651a699980340065a001e05e00cc004c8006b879000d663e0047f1328f24e06800b2d0ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c8011524d000144da000495bb8036caa0150005500239,
0xe009b2b0064006e00d4002c800968b8806a06dd87db720b0fb823661e4dd82a38e133dc00cf61a8e78dc2800a2b808036073a0029ce34005246f01f001dee003e23807000be4002c1368001256ee00db2f8076010b40063206800b2c050015c03a004073eb802f88c018000190022a,
0x8077017c07a00f0b801c0df7002d95c03a000ba003a24130223c8660c47908c108f2598331e4a30463e3761f6d94cc1a4f87d4679edb28cd6d96800780790024167d4779f0e4006761a800ccc2d0018c2f807600c3400319828005e13c0390081a002ca0f40080a7b7005e9380310080a002b89b400092b77006d95402a00a7dc019e6500b0004a8011ec150016c832002e0d328c54da280082340807501bc07c000e4008ad268000a58ea2ae7a3987d8f074005d04f801201dee003e238070000740080e7d7005f1180300003200454be4002c02a8011cd9ee00e7,
0xe005b37807a005700e8005e403b005d001d1705460c31bb0fb6dc361f70b6ca335bb0d463c61e40087e46800f9485001ed0fe0048563a8ab9e8e61f63a850002f4da000495bb8036caa0150005500239b3dc01cf074005d1a6518a9b450010468100ea027c009006f01f001dee003e238070000740080e7d7005f118030005f200160064008a81c80115a4d00014,
0x7002d9bcc3da72b80740127b8029c2e8010d998034006d9466b65e00cc002d8006d899000d70f2001acc7c0090da6518a9b450010483a002e8d0201d404f801200de03e003bdc007c4700e0000e80101cfae00be23006000be4002c186800630390022b60a00178064008a9268000a26d00024addc01b65500a8002a8011ca9d0004d,
0x17d400df700279bae009b328058005600c8004a801170590012d135469a6dba8f36e3651e4dc4ca3c933380780093400051368001256ee00db,
0x4008c04b0160055ec23df32dc019f4f30fb3e8e61f63c3d0019f83a002e827c009159e519a7a3d0000b0e40460153b08f6eb77006dd7ee00df,
0xe008f370bea006500b000df7002d895001ff8794751e5700e8004f51e69cbee00af0ba00436db28d16da651a29998034000b6001b62640035d8f8012354ec23dba59477970b4006303e801004dee00b765a001e05e00cc003c80116a3d0000b0e4046005cc0091206800b2d0ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c8011524d000144da000495bb8036caa0150005500239,
0xe009b370bea005600c800df700238590012d32805800dbb0fb6c4a8002746ca3b9b53e0047c5f00ec01368001256ee00db,
0x3500375c01362e20154cac0190034ea235b0b20025adbb0fb6cef7001f11c0380003a004073eb802f88c018000190022a5f2001615bb8036caa0150005500239,
0x187b4f27b8029cdf7002d978033006d9468b66600d0003c403440990014f84600388e7b8019e31800e615c03a002f9877371aa8e26c2e800e8c6f0024953a0009c2580b000cb70063b2d000eea3987d8ec940038e0e800b9b20807480fe004911328f24cce01e000de03e003bdc007c4700e0017c8005840d0016507a004053db802f49c018800390022b80a002b80740080e7d7005f118030000320045493400051368001215402a000aa004725d00ac003a8012397002300,
0x7002d95c03a0037807a00174007445e403b046f00249705460c2db30cd6d9680078b86c3ee12f5c014f61a8c78ccc01a0049d001f891a003e7214007b84c8010f09602c00b1d455ce65b8031da6518a9d1cc3ec768a00209074005d1a0403a809f0024a1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800582850002f61a0018c0e4008ad828005e0190022a49a000289b400090aa01500055002392e8056001d40091ecf7007397002300,
0xb000cb700438950003b370bea00a3b0f68cdf7002dc8ea2aa783a002f05700e8024f7005385d0021b6da0025a6600d000bc0198005b000db132001ae1e4003598f80125970023003bdc007c4700e0017c8005830d000c660a00179034005941e801014f6e00bd270062000e4008ae02800ae01d002039f5c017c4600c0000c8011556ee00db2a805400154008e4ba0158007500247,
0x5800254008c0cb70063d5ee00d7,
0x780067c009204e800ba07d0017389a0035b07b0fb1c2f51d63d1f0024d,
0x580065b8021c4a8001d9b85f50051d87b466fb8016e4751553c1d001782b80740127b8029c2e8010db6d0012d330068005e00cc002d8006d899000d70f2001acc7c0093ab77006d95402a00,
0xc3dab37dc00af2bb802acbe01d80158032002a0a34001f4005cc2c8010dc2d0018729dc01a707b0fb1c2f51d63d4ca34d36b9468ae6600d001568003251f002301320045d5bb8036eaf7006ba5d00019,
0x8008089aa345767dc009ed7b8015cde2fa801bae009b2b006400164004b5b761f6dc6ca3b9b2f8076009b400092b77006da5d00019,
0x1469ae264008c68e61f63c5d001c083a002e61fc00944ca0160009500250899479266700f001268000a55ee00d7,
0x7002b9bc5f5002f8076006eb8023c3e8010cb5ca3457330068001ea8cf3c4c80118d3ee00cf32805800254008c28e61f63c3d0019f83a002e827c0094aaf7006ba5d00019,
0x580065b8023c4a800ffc3d0019f13d4792f17b8025cdc2fa801bee005b83a002f05700e8025f7005785d0021b6da0025a6600d000bc0198005b000db132001ae1e4003598f801299730024f4ba000321cc00930ba0158007500247addc01b65500a8002a8011cc0d00165a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a,
0xe005f37807a00df20157c5e402efd7ee00df,
0x3b000fa003ee5fb8019e4f61f73d9ee00e7,
0x70053c9d001f7330068001fa8ef6c4c800a556ee00db71d454ce5500a802a651e69855002556d900ab6d320154e8651ce183d002029edc017a4e00c4028261f60c050015c61a0018c0e4008ad828005e0baa356753a0009a5e00cc003c800a739f002563380780077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x3d0037dc009e2f20173d9e402a7d3ee00cf,
0xe800af7002585d0018737807a010ba8cf2c5e402e5d2ee00cb2a80540015400960ca016000950025765a001e02ea8d59c3c800a739f00256338078014328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc0320045454008800288012a29d0004d,
0x32002b5c01561640088a56800fe9985f4000bd475ce67c0095ac651af1b9ca3567172004ab4328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc032004556bb803aca80110005100254b3dc01cea740013646800f989f00259,
0x7002d95cc3aa737807a0127b8029cbc019800bc805db6d900ab66600d0003c800a48baa356313200294c34003181c80115b05000bc03200454a34000e94e80026d6ee00db,
0x3500375c01362e20152cac0190032ea3bcb0b20042b1b30f26e9770065994c2c7379d454eef7b801de16800c617c03b0081a002cb4328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc0320045454008800288012a15402a00,
0x1001f70fe004b817a8eb9ccf8012b49ec3ee7b1987dc6e728a99dc68012d95402a000aa004b4d728895da6518a9a6c8051b91a003e69320144c1c8011585100254b3dc01ced1400411a0403a809f002591bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0xa3567172004b0e7c00958ef7001f11c0380003a004073eb802f88c018000190022a5f200160a7400134ca016000950025d,
0x2004714728eb1e0e800bc40d00165a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a,
0x32002b5c01561640088a56800fedaee00eb,
0x66005eb8029c3c8010fc9d001f70fe004be17400980cc2fa0019f0025e3bdc007c4700e0000e80101cfae00be23006000064008a97c80058150022000a2004a967b8039cca016000950025d,
0x17d000cd7004599f0025637006a005600c801ce800a70b88054b0b2001d61ea8cf2d9751de5c2d0018c81a002cb4328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc032004554bb8032ca80110005100254,
0xe004b37807a005700e800ce2fa000bc8058b0ba0030e66b8029e17519e5b2d000f02f0066001e40087e4e800fb87f00262a5dc01965500a8002a8013099402c0012a004bb4328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc0320045454008800288012a59ee00e7,
0xe005737807a00d720155c5e402ebd5ee00d7,
0x640056b802ac2c800a8998c345775d477d6d7b8015e5651ed5d8ca3de337807a016bb803ad568003197c03b00,
0xf000cf7003589d0021e2b80740163b8038dd6619b585d002602998343e5eb8025c4d51a6b998c34d74fd4773f4730fb1e2e402cbc1c8058717e004cb1fb8027dc651ab19b803500172004c90b400630be01d8040d00165a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a2a00440014400952af7006b97402b000ea004c6a34000e55680031a5c80517,
0x61dd5c8ca3da395dc01565fc009905e402eb9580320017546ad616400545d77003595c03a000ba004c1034005941e801014f6e00bd270062000e4008ae02800ae01d002039f5c017c4600c0000c80115150022000a2004a957b8035d468001caad00063,
0x800d2c46a399388100d2113b0d34c4d01a000de03e00a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a,
0x80082346a315368100ea0d3b0f34c4f01e0019f00267332004d153a88b5d968007751cc3ec764a001c7074005cd90403a407f002664da0004a9320144c6f01f0050ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c8011505100254abdc01ae5d00ac003a8013197002300,
0xe004737807a005f00ec00ce2fa000bc805870fa002e666c009820f61f6385ea3ac7a3dc018e6500b0004a80134d0ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c80115150022000a2004a85d00ac003a8013197002300,
0x3d0017900ec06fb8015dc1518b135ca2257715460c6d320154dc7515338baa356773dc00cea24000d06f01f001dee003e238070000740080e7d7005f1180300003200454be4002c01c80115851002542e8056001d40098d4e8002928d0003b,
0xe009737006a0117288a5c5c402e9c4c8059317d47b4f27b8029ccc8013454ea22d7a3987d8f074005ccbc2f98007e03b003bdc007c4700e0000e80101cfae00be23006000064008a97c8005805100254abdc01ae5d00ac003a80131a4c80513,
0xc800ad700458590021585a0030e6517b000dc2fa8005ea3ad7a5d447b66fb8015ea661e69b5ca2257699462a6d1400411a0403a81985f40013c0780067c009acbe8013629d0005249900a26a34000ec6f01f0050ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c80115150022000a2004a957b8035cba01580075002632e0046015bb8036caa015000550026a,
0x3802649426880465001c725dc00eb18201a61ea61a3a934c296313406800e528c195c25183099ae008b72100ec8e0201d80dc2fa800be03d0071d454ce6fb8011dcf700338de03e0050a0005ea54001096a8004513c0390029dc01861ea8cf2e16800c3958032000b20042a17a8eb1e8651ce183d002029edc017a4e00c4028261f60c050015c61a0018c0e4008ad828005e52ee00cb2a00440014400950aa0150017c03b000fa002e707b0fb1e8f7006397402b000ea004c677b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0xe00b82109a0004a1344027061e5c104c087721dc00ec4bb801d650403543d8a2c767a9458eae630d599ca61ab28ba035006b200232d540044cdd70045b5080754330be8002780f000cf801373dee00772f8076005600c8003d519e5b19000d462a0019c1f4005cc2c8010ac2d0018762100e8907b0fb1c2f51d6394ee00c3a5dc019747b8031cca016000950026d2a805400154009a8ba015800750026353200090b84002546f01f0029500042278072014328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc0320045454008800288012a17002300,
0x8058f0ec056010fb8023cbb7004399402c0012a003e723a8ea9c5f51ed3a9cc1127255c00f2f928d5e5b280092b450010493dc014ed0201d40cc2fa0009e03c0033dc00d66e00d401d6800a88b88054751a00072a5400109728004b93c039002a00440014400950b80118005b000db61a0018cc14002f0bc01980079000d62b807401074005e02e403a2313000d4636001b0c7c009bc6f01f001dee003e23807000be4002c206800b283d002029edc017a4e00c4001c80115c050015c03a004073eb802f88c018000190022a,
0x615b5976e009771946ac66e00d4005c4035245ca3c979254734c274007ce4d51c53c8ea2aa75320009016c0036cbc0198032d000f00f2001acc3400319828005e41d001780b900e88c4c003518d8006c31f0026f1bc07c0077b800f88e01c002f9000b081a002ca0f40080a7b7005e9380310007200457014005700e80101cfae00be23006000064008a94e8002928d0003b0aa004e09740007d264028985100254,
0x20162c5f01e8042ea33cb0ed456d66fb8016e97511edb8d0014a6d9868b7534009a04d01a0019ae00a793a004e34328e70c1e801014f6e00bd270062014130fb0602800ae170023002f006600cb4003c03c8006b30d000c660a001785700e8002e403a2313000d4636001b0c7c009bc1c801158de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005856ee00db2a805400154009c13680012a4c80513,
0xa3aa793dc014f234007cccc2fa0009e03c0033dc00d6eb4009c94e8002928d0003b2a00440014400950b801180178033000f2001ac5700e8002e403a2313000d4636001b0c7c009bc1c801158de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005805500270,
0x380250862680012c4d1008a100d2842b801e8957003c89a034007d1868f4f930d1e48a61431904c0863269852c653b8030ccd70043ba8a2b6a749456d2e3a8adacba01580388a3162709460c21d20162dc0403b01b85f50017c07a006fb8012dd770035a89000345d200138a14000bd728004b93c039002e00460016c0036cbc01980325000e4652001d2c2400305968007815c03a0083a002f017201d11898006a31b000d81bc07c010340059617519e5d2ee00cb32805800254009cca801100051002542a805400154009c28651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a83c8006b31f0026f,
0x1c01684313400096268804d0c3cb4209810f642b801e8957003cc90806a47d186af4f930d5e45d01a8014ee00c3375c010e5d00ac003a800fbb69001296ca0024927b8029db0403ac1985f40013c0780067c009d03f51de5d2ee00cb32805800254009ccaa01500055002707ddc00f7074005e0ae01d0005c80744626001a8cb4003c0bc0198005b000db636001b01e4003598f80137970023005a20010cba4002706f01f002e50009727807201034005968651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a80110005100254,
0x2003fc27a8f34e5770055b4ca34532b00640153a88b5c4c80076059000eba394758ecbc0099c2e8013050ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c80115150022000a2004a893400054398013ad5ee00d7,
0x3801acae61d6bbad00152a9a004d0d730d15c4d01a0019b00276abdc01ae5d00ac003a80131950022000a2004a8934000552e8000c87300275,
0x3a002bdc00d617400889d6800a885b000db63e004eec34003181c80115b05000bc032004556bb803aca80110005100254,
0x1475581740098250402541985f400965879782780f000cf8013c2b10006a5e20014477b800f88e01c002f9000b09e54717b3db802f49c018800390022b03a004073eb802f88c018000190022a5ea0015054008800288012a07300275,
0x10026c2fe004d6a74001482a8013ca8d0003b,
0x28e69e4a51c52c9ee00a792100d486600d0005d51ab58990015275dc00d65700e8002e403a2313000d465a001e05e00cc002d8006db1b000d80f2001acc7c009e86f01f001dee003e238070000740080e7d7005f118030005f200160a54001098680063305000bc032004540f40080a7b7005e938031000720045654008800288012a2ad000640e6004eaa74001482a8013ca8d0003b,
0x1c01a65d00ac00a660d460750026382100d08c74003702d0190015ae00ab865455595328c74ea251a68cad001fe941009502640088e104024444cc3c93330be8012cb0f2f222800d389e03c0033e004f65500a8002a8013caf1000a21bc07c014130fb04ef7001f11c038005f200160c3400319828005e4f2a38bd5ea00151034005941e801014f6e00bd270062000e4008ae02800ae01d002039f5c017c4600c0000c801155aee00eb2a00440014400951268000a87300275,
0x7002b9bc03d002f807600d730d15c5e402c387d00173336004c107b0fb1c2f51d63d1ee00c72e8056001d40098e8651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a801100051002544ba000321cc009d4ca016000950027c,
0x3a002bdc00d617400889d6800a885b000db63e004fac34003181c80115b05000bc032004556bb803aca80110005100254,
0x1c012e6e17d400ba015801bee004b0ea004011728f25e0e800bc15c03a009bdc016e1fc006304e800c405d0021565a001e05e00cc0217519e585b000db0f2001ad4bb8032d8f8013715402a000aa004fd034005968651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a801100051002544ba000321cc009d4ca016000950027c,
0x7003c928551007c946af255b8032c9b7004e9b8035006ca0024b4b28cf2e3a800ee15c03a0017100a8e1e4003582e8013031f0027d5ca0012e4f00e4028651ce183d002029edc017a4e00c4028261f60c050015c61a0018c0e4008ad828005e150022000a2004a86500b0004a8013e1985f40085a00310d1400411a0403a80de03e003bdc007c4700e0000e80101cfae00be23006000be4002c00c80115465001ca84a002fc2780f000398013a99f0027f,
0x38015cbe01d801bc5f5000f900e906eb8022d9180074158032002e805600cac003b42c800758750022d6ba0023acbb0fb2c3d519e5d2ee00cb2a80540015400a0216800c41985f40013c0780067c009fcca016000950027c1bc07c014328e70c1e801014f6e00bd270062014130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c34003181c80115b05000bc0320045454008800288012a07300275,
0x51ab1b8ea336b0f20045a2e400955d77003587602b002b8074005dc009d82e8013030d000c607200456c14002f00c80115150022000a2004a81cc009d5468001caad00063,
0x740017400888af7003585aa326c75a002a4e82011a1d961a3e09a0340033600504ac4001a978800513f2a317e07200456feb801f88e01c0001d002039f5c017c4600c0000c801152f9000b0b5dc01d654008800288012a07300275,
0x8006fb22a35680f20045a2e400961508002a07300275,
0x38015cbe01d801bcc3da80fa00430d740047610403442a1000541bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0xa3ba80fa0038120201a822f7004b8baa356837186ad0c840037cbc0198007900285a9d445af57b8035cba01580075002849454715329a8e6ae5770055ba2a30692b006400e9a8c5ac2c800a8baee006ba394758e5700e8002e801302a1000541bc07c00a940015e8651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a801100051002540e6004eaab40018cca0160009500283,
0x4009603b015800baa357b2edc01aefbb801eeae51d6b95c03a0032805800bb28b0ec4a80141aad000634da0004cd730d15d2e8000cd4d002686d9846b6d330d14d86800630390022b60a00178064008a9268000a9730028165a001d82680d000cd8014307300275,
0x1c01773b28b2ecac0190046cc239b0b2004452b4007f616800c385f002878994732711400696204034809a034003360050c25400a0c6f01f001dee003e238070000740080e7d7005f1180300003200454be4002c01e801014f6e00bd270062000e4008aed770075950022000a2004a893400054398013a97300281,
0x3a002bdc00d617400889d6800a885b000db63e00510c34003181c80115b05000bc032004556bb803aca80110005100254,
0x2b002edc00ae1d4008b5ae8008e87aa33797cd462f6f128c1c5765161dbc08077012900950fbb801ecde61edc0bea3db89454755938a8eaf0ae01d00461001c50ba004c108201220cc2fa004b2c3cbc2f8bc6002780f000cf80144aad00063562000d4b840025578800510de03e003bdc007c4700e0017c800582c50007c5ca0012f3ca8e2f67b7005e93803100072004560740080e7d7005f1180300003200454bd4002a0a801100051002544da0004c5cc00a05268000a87300275,
0x7a002f201d80df7002db82a33686d9466b6a84001506f01f001dee003e238070000740080e7d7005f1180300003200454be4002c136800131730028149a0002a1cc009d4aa015000550028a,
0x1e801bee005717900b265f00ec022751a6987d00219a9d445af57b8035cba015800750022d0f600516e8a8c1a5ae51a2bb4ca345374d462d62640054956800322a500057a19473860f40080a7b7005e93803100a0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300061a0018c0e4008ad828005e0190022a0a2004a8934000552e8000c87300275,
0x8010007ea3bcb9bdc016ecb4003c0bc019800790022d,
0x1c01165600c800dc2fa80059000eb37dc00aecba8ef2e16800c617c03b000fa00432d74004769770065d5ee00d7,
0x7004b9b85f5008ba003806fb8012c3f51de5b2d000f02f0066001e400a38cc8013454ea22d7abdc01ae5d00ac003a80146d2ee00cb3280580025400a31d770035d1ca3ac72b807401034005968651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a8011000510025449a0002a1cc009d4aa015000550028a,
0x200516e8a8c1a5a651a29ba6a316b132002a4ebb801ad528002bb0d000c607200456c14002f00c80115150022000a2004a893400055568003207300275,
0x6a006eb8025c5c402e9c5ca3c9717d47b56274007fa57700559585f20083a002f257c00a40ba2b1801990026832dc019753b08f6cbc0198052d0028d0f20045b034005968651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a8011000510025449a0002a97400064b980140d6ee00db2a80540015400a29568003207300275,
0xc800ad700558588068495987b5704c005b4df7002bc16c3ec52f8076006600d0028b51ce387d002196ba0023a2640054a8f8014607b0029075dc00d60f40080a7b7005e938031000720045654008800288012a315000ce62100e883780f800ef7001f11c0380003a004073eb802f88c018002f9000b003200454ab400190398013ad5ee00d72e8056001d400a4616800c385f0028f,
0x1a801bae009b17100ba71b28f26c5f51ed589d001fe95dc0156664009a2a75116b9585f200a398758e57c00a4aaf7006b97402b000ea00522ab4001928651ce183d002029edc017a4e00c4028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c00186800630390022b60a00178064008a8a801100051002544da0004c5cc00a05268000a873002752a80540015400a2a16800c385f0028f,
0x1a00099000ec3360051c5d00ac019761f6587aa33cb0ea0051b4bb8032cca016000950029385a0030e17c00a3e06800b2d0ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c80115150022000a2004a81cc009d4aa015000550028a,
0x1c012f17400700ba015801b85f5000fd477961d400a34df70025d2ee00cb3280580025400a40ae01d0005c80744626001a8cb4003c0bc0198031b000d80f2001acc7c00a506f01f0050ca39c307a004053db802f49c01880504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c0180030d000c607200456c14002f00c80115150022000a2004a81cc009d4aa015000550028a,
0x5ec0037dc00ae65c00a38ba015800750022d6ba0023a1ea8cf6ab55186dd48a31d28d9847371a308e6aa061f6842d0018885200306d0201d422661e499985f4008920035910400688be2f18009e03c0033e0052b5bb8036caa015000550028a2e60050293400054398013a950022000a2004a94328e70e06800b2c090016007a004053db802f5868006313803100072004563780f8028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c001828005e0190022a,
0x62000e201a889d7004ec8aa3aa68ea003b8a64001206f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a0148003500296,
0x1c01765600c8027680100859001440ac05400e1b0a994ab8011f315000ce89a0035ac4201d102f8014bc65001c99354714e274007e24f700539780330033006801094006005d51ab39b8c35670f20029ce5a8a59c4c800a787d0023b73e004ad014005706f01f001dee003e238070000740080e7d7005f1180300003200454be4002c01a8014b29d0004e,
0xf4005e403b809ea3cd737dc00aef0a8a5c9a480084b5ca3457795460e62640053de75193bb9ee00677bdc00ee3780f800ef7001f11c0380003a004073eb802f88c018000190022a5f2001600d400a592e8001024d00014abdc01ae5d00ac003a8014c0590022c5b98446eb34002114e8002705202200,
0x403500ba03500905475486eb8026e4951c52c6ca3c9b13a003f125a8a69e16800c6c9ee00a783a002e703400588bc2f98007e03b002fe0053255158800cb70063a910003e1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b006a0052c9b4000914a8002217402b000ea005305600c8002c8011605202200,
0x61ab39bae009d73dc00ce4e00c400be01d800390021c8ea003b41f4008401f51ce3d76e00dd,
0x100ec02f80f401c1515321bee0057725460cad728d15dcb514b38990014f73dc00ce3780f800ef7001f11c0380003a004073eb802f88c018000190022a5f2001600d400a592e8001024d0001452a000885d00ac003a8014c05202200,
0x6a002e201a80dd7004bc82a3aa48b94792f24a8e2944e800fc496a29a793dc014f074005ccbc2f98007e03b002fe0053815400a69488001f0de03e004ba00040934000514a8002217402b000ea00530c24002fd8880064d1d0029ba294758ac54003328261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c001828005e0190022a53a0009c148088009a0148003500296,
0x1479ae27400881ae61a2b89a034003360053b47400a6e8a51d62b15000cca0987d8277b800f88e01c002f9000b080a002b80740080e7d7005f1180300060a00178064008a89a0148003500296b3dc01ce97400081268000a29d0004eabdc01ae5d00ac003a8014c05202200,
0x6a006eb8025c5c4035045ca3c9790545345074005ce04800af0de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005803500296,
0x10029717546ace6e30d59dcf70033c65001c82f8076001f400a7e4551d53445001a69354714e274007e14c800244050015c03a004073eb802f88c018000190022a4ba00040934000514e8002717402b000ea0053014808800bc019800790029e,
0x68002640053ccd70053b9ec3ee793a005405e00cc003c8014f1dee003e238070000740080e7d7005f1180300003200454be4002c2cf7007385202200,
0x1c01765600c80276801008590022c,
0x201ae27151c5cae50009b135469ae65b8031e8e801080de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005855ee00d7,
0x4035809aa34d7a3987d8f30a8a6c85d01a804caa2ab6375c013717308a5e2c6114b1580320083a002e7064005bc2c8010dcdac3bbe0fe0047d5bb8036cbf8014e15402a000aa005451b40074626800d6c49001a862100e8817c00a86af7006b97402b000ea005303780f800ef7001f11c0380003a004073eb802f88c018000190022a5f2001600d400a594e8002705202200,
0x17d400df7002d9bae009d2a8054004e00c4002a8011636d0012d0720026816a8cb75bb51d6ec75001deac9477b277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0aedc01ba4d00a4001a8014b15c03a00,
0xac00bb8014f8750023b0fe0054b154006da4551d53299000483bdc007c4700e0017c8005825d0002049a000281480880222800d34050015c03a004073eb802f88c018000190022a,
0x38026cac019001b85f5000b2004366fb80176b77006db7500134278072005500a8001d8006a03c807460aa005451b40074588403a205f002a6a89479a326a8e29c4e800fc49ee00a76ca0024ed1400414cc01a00325000e42f006600c6c003604c8006b879000d663e00548a74001386f01f00504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c01800305000bc032004544d00a4001a8014b05202200,
0x3100275c013a0e4008723a800ed1b85f50007d4738e6fb8011e8f7006397402b000ea0029ce7b8019cef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x38031cba0158051d002100ea0043e1f80ec00bf80154514a3ac562a001994130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c14002f00c8011559ee00e7,
0x20038d19c00a5c1f51cd3c9aa38a703a004073eb802f88c018000190022a,
0x4006da2b80152c45001a5a89471a35030fb4220403483650012868a0020cd04004084d01a00305000bc1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x14714b2428ea924b80155480806a017546acea74001354a80021a910003e1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0xc4009d7004e8390021c8ea003c00fc005d84e800ba41ee00872e8056001d400ab2bb7006e9340290006a0052d054005ba02800ae01d002039f5c017c4600c0000c8011549ee00a7,
0x15800750004d2edc008ea7b0d59cde2fa801bb002ad33200556e7b8019e1a800cc97c03b003bdc007c4700e0017c800580520220082a002dd014005700e80101cfae00be230060005e00cc019280072079002a93280580025400a9d828005e0190022a,
0x61f66d36e00cd86a00328cd4003e498610c903f001a962a0019b10201a422551c4989a0340089d4596733b08adccd70053c8d001f293a003ee1d80ac00bb70063d1cc3ec783a002e7024005783f801574dee00b72f0066001e400aa46f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a014800350029649a0002814808800ca01600095002a7,
0xe00797c946af24f00e40094288800b8806a207900e844cb803341d8006a30b000d5a694659ac44003286f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a0148003500296,
0x7a006fb8016c5e403b015402a00705452c4154008b1b680096b09000be0b600560e2a8d1c9e551839bcea337b9154754cbb288ced725119cc9aa38a755a000d2b328b0cd528002e2c50007e53a0009aa34000e9428001887602b0053200090b24002006f01f000350029649a0002814808800ca016003eee007b2b807400d940049e4f70053998034002e0046005e00cc021a800ccc150016ea49477934130fb04ef7001f11c038005f200161014005700e80101cfae00be23006000c9400391828005e0190022a,
0x80152d44a3cd18aa003714130fb04ef7001f11c038005f200160c14002f20a800b74050015c03a004073eb802f88c018000190022a,
0x72004fb801741e8010e37500134075462f4fab801e88428800112e00ae9714535d2c28eab25051dd4480806a07c186af06f17d4005d01a801bae00878720033b074005d20c800b809f002b22ea00562a840015158800352e1000955d2001383780f800ef7001f11c0380003a004073eb802f88c018002f9000b0aedc01ba4d00a4001a8014b170023000a4044006500b000ae01d001780330033006800d1400415b080090b21000df6ca0024ec9400391828005e0190022a,
0xe4001e403a113ee005d616001aadd4004d86f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a0148003500296,
0x2a002adc00b6154008b1b68009685b002b4378bea006eb8021cba01580075001f783a002e61fc00ace4f70053b650012733006800c9400390bc0198031b000d8132001ae1e4003598f8015795c03a0060a0017877b800f88e01c0001d002039f5c017c4600c0000c801152f9000b00a4044006500b0004a8015397002300,
0x7005914d0001121a0001c424000351f519a797803300,
0x56001d400134bb8012429f0023e,
0x7006397402b00a3a004201d40087c3f8015b87b002b63bdc007c4700e0000e80101cfae00be23006000064008a97c8005859ee00e7,
0x8015a3650012764a001c8c6c003604c8006b879000d663e005713228b2ca44514d133ee004f90100d406f17d4005d01a801bae009b2b0064001640086eb77006d95402a000aa005451b40074626800d6c49001a8812002ba17c00ad4ca01600095002a70a404400c14002f06f01f001dee003e238070000740080e7d7005f1180300003200454be4002c01a8014b17002300,
0x1580176e00470ea0009a6f17d4014f61ab39bb002ad73dc00ce66400aae1a800cc97c03b003bdc007c4700e0017c800584150016e80a002b80740080e7d7005f118030002f006600c9400391828005e0190022a,
0x72000f4007689f7002ec76c3edd37807a00dd4004ec5e403b0335000f9705452c4c5400335848006038aa336a13406800eaa8c1accd70053aad0006993a003eea34000e83b01580176e00c7a3987d8f074005cc3f8015d2a90005d1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0aedc01ba4d00a4001a8014b17803300,
0x72004fb801a01e403b53a0807682620003c4a400074888000e1090001b20a000342fa8f6892f8014fc090015e9154754c1fc00aca4d51c5389d001f893dc014ed940049da2800829980340013200294e3a8cdadd551835aad000682e8056001d400a614e8002728d0003b12c0580065c00aed92800721780330051200068a6400121828005e0de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c800581700230075dc00d65700e800a88015ca4d00014,
0x1c00aa4f00e400de01e8003d001da17900ec11db0fb75c1514b137500139715866d44b3066bcbd70053c9d002aa9694715b2528e2965851d56490a3aa497dc015f28201aa2404035035500115330068002ea8d59cdc61ab38990014f73dc00cea44000f9548002eab10006a1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0aedc01ba4d00a4001a8014b309000bf62a00198a74001395a80039a95000442e8056001d400a604b01600197002a9,
0x100134075462d4ddb0fb75d0403b4475001e017d47b4e274007e1548002e8de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c80058576e00dd268052000d400a594e8002741d00173,
0xd0004c800a799ae00a773d87dcf27400af8bc2f98007e03b002fe0057aeaa8c1ad56800340750029851a000770d40065c4b016004250017f32e0055308201a203d8015e0de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005859ee00e72e004600ebb801acae01d00151002b9,
0x3802763a800ed1380310007d473640e201aca604035809a03400335c014f27400ab05d51ab39b8c356753a0009ab24002006f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a0148003500296,
0x62004eb802741c8010e475001da07e002ec6e17d4020f61f639bee0047a3dc018e5d00ac003a8016039ee0067995477745f00ec01748004e1dee003e238070015db803749a014800350029682a002dd014005700e80101ceaa3abe9f5c017c4600c0000c801152f9000b0,
0xf400df700278bc807606794669ee0a8a5891e80007309000c021dc016ce2a8cda84d01a004d8a3ab6755460d666b8029e64801602ad0006993a003eee7c00959468001d07602b002edc018f4730fb1e0e800b987f002c1552000bab640023c6f01f001dee003e238070000740080e7d7005f1180300003200454be4002c01a8014b17803300,
0x188003900134275c013addb0fb74ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x1900059001502b5c015615a8aa9e5651dd5c8d001f383a002ec27c007801e800ed43500199,
0x1000c161586ac40e4004d0dd80161b76c3edd8ea0058927b8029ccc01a000990014a715466d4e3a8cdadd551835aad000680ea00580e7b8019e6551ddd17c03b0051200068aa400175748004e1dee003e238070015db803749a014800350029682a002dd014005700e80101ceaa3abe9f5c017c4600c0000c801152f9000b02f006600a34000ec4b01600197002c275dc00d65700e800a88015c97002300,
0x28cda9d560c35b8d0014a7120028e43b802d84d01a004d8a3ab6335c014f32400b024e800fbb9f00256552000bab640023cef7001f11c0380003a004073eb802f88c018000190022a5f2001605e00cc004b01600197002c2,
0x28f68643515528bc807680a9004c0e0a8c589d1518b505b0013607200268a24000d1548002ec050015c1bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0xe006c761464d84430824c82604498590015026184327124006a42b800293a08076888900b23102016414f61ed38be03d0037dc00ba4f00e40158800350de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c800581340290006a0052ca34000ee06800b141d00173,
0x800ed476c3edd07e00590dd400b1e4b514d3c4ea229793dc014f17a8d35db2800939980340013200294e2a8cda9c7519b5baaa306babdc01aeab4001a0ba01580075002c6a3987d8f074005cc3f80162a8d0003b50a000642580b000cb80161325000e42f006600aa400175828005e1dee003e23807000be4002c2bb7006e9340290006a0052c5c008c020a800b74050015c03a004073eb802f88c018000190022a75dc00d65700e800a88015c851002bf,
0xe00ac261842ae4430814c8260429b4ea225796147558d5288955a48008435ee005794100d50d1201545a0402a813803100378bea002e80d4001c8009a1bb002c36ed87dbb1d400b124f70053ab10006a1bc07c0077b800f88e01c002f9000b0aedc01ba4d00a4001a8014b4150016e80a002b80740080e7d7005f1180300003200454c340030d8a8006617c03b00,
0x800edc71001d48ee0058718201a60dc2d60009a034001bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x3801749e01c801bc03d0007a003b42f201d81ba8009d477002c3705452c42640051cdc61ab5335000fa715866d4ca4003a8bd801653aaa306b55a000d05d00ac003a800a739ee00672f807600aa4001746f01f001dee003e238070000740080e7d7005f1180300003200454be4002c09a014800350029675dc00d65700e800a88015c851002bf6120017ec5400331468001d89602c003320059665c00aa4b80118007b002c9,
0xa2b6a652001d0e2400b1c1c8009a320807481bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x800ed03f002c88ed87dbadd400b362751a69b6500127aedc01ba4d00a4014280019325000e364100e903780f800ef7001f11c0380003a004073eb802f88c018002f9000b00320045525a8a69c1a8014b41d00173,
0x187dbadd4004d23a800ee03aa316a8ca0038ee828ada2304034c38080460552000ba3780f800ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0xe005d37807a004f00e4005e403b403d001da745452d51dc00b0dba8009cb29000ea37186bce5eb8029e4e80167355001151320059f53a88b5dd551835d5ee00d755a000d05d00ac028e8010850d0020a0ea0043ec8201d203f80166199002cb51a000762580b000cb80154b15000cc6120017e1ec00b24288015f8de03e003bdc007c4700e0017c800581340290006a0052d67b8039cb8011804150016e80a002b80740080e7d7005f1180300003200454ebb801acae01d00151002b9,
0x200182c2b0d5881c8009a1bb002c36ed87dbaa24000d0ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x8007332aa356a0b6005682e201a80de61ed1482a39a2812002c00f40076a3b80168b8aa336a51200068aa4001746f01f001dee003e238070000740080e7d7005f118030005f2001601e4003598d8006c0190022a,
0x1002c38ea003b46e17d4001f51ce59bee004ba5dc01965500a8002a800a8b2d000eb3bdc007c4700e0000e80101cfae00be23006000064008a97c800583aee006b,
0x2b000ea0009a5db8021d4f61ed39b85f50093dc014e6fc00ad0cc01a0041d001766ca002460f201d084c8006003b000d4616001aac44003282c801698de03e003bdc007c4700e0017c80058170023002a2005725700e8020a800b74050015c03a004073eb802f88c0180031b000d8032004545e00cc003c8006b31f002d0,
0x70056130c215b221840b64130216e5851dd636ee005b92100d484e00c400aa015003690012b378bea002e80d4001c8009a0550015165a001d6ca400398dd80161b76c3edd0b5464dd1d400781d48016909d001f39154754d23a8ea9e4d51c53a9900048562000d4ae4001d06f01f001dee003eaedc01ba4d00a4001a8014b15c03a0086a00333054005ba02800ae19803400775468fcfeb801f88e01c0001d002039f5c017c4600c0017c800583650012764a001c81e400359828005e0190022a,
0x28d3763a80162534a32cd755460d6164005455680034057000520ea0009aa7c00b564f7005399803400aedc01ba4d00a4001a8014b1780330086a00333054005ba9251de4d04c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c01800325000e40f2001acc14002f00c8011528d0003b,
0x3802b098610ad910c205b209810b72c28eeb1b480094b6ee005b92100d48d9201565b0402ac13803100330b58006f17d4005d01a800390013437600586ddb0fb74aa01500474c1a9d8ca00391154006d83b515b58550015129dc00c711400695968007805b000d571a0029510201a418680062309000c0136005ac2580b000cb8016a524a3bc92f807600ac4001a86f01f00504c3ec13bdc007c4700e0017c800584050015c03a004073eb802f88c01800576e00dd268052000d400a58b8011803aee006b2b80740054400ae58d8006c325000e40f2001acc7c00b41828005e0190022a,
0xa800ab700258550015165a001d616c00ad0de2fa801bae00872e8056001d4007de4f70053b65001273300680077b800f88e01c0001d002039f5c017c4600c0017c800581700230075dc00d65700e800a88015cb1b000d82f006600c94003903c8006b31f002d060a00178064008aa0e800b987f002d7,
0x7003d1084d0007d1868f453b8030ccd70043ba8a296a2e80560043b802d9d0403b4074805899b187b6c6e17d4005f01e801bee004b2a805401164006e82a800a8c51001afa1987d86cb4003c02d8006ab29000e988100d20c3400311848006009b002d807a002f909a8cf26938016a2d90008f5d2001383780f8028261f609dee003e23807000be4002c202800ae01d002039f5c017c4600c001828005e035002962e004600ebb801acae01d00151002b9636001b0064008a8bc01980079000d663e005a10340058a0e800b987f002d7,
0x7004b9b85f5008b94452e6fb80174288002744d002c827807200a7a8e29c1e800ed498a3aa68ee005a2dd400b36448016938aa336a755460d6ab4001a0ba01580496a29a70ea003ef27b8029db2800939980340053200090aa400174ef7001f11c038005f2001604d00a4001a8014b4150016e80a002b80740080e7d7005f118030002f006600c94003903c8006b305000bc03200455074005cd428001928d0003b,
0x80161c75001da370b58000fc006e8cd70053c5ac2cb6932003ed274007de6d7005b076a2b6b219830d6ea28cdaa28800d7b2d000f071a00294e240051e204034830d000c4136005b42580b000cb8016c87f002d72f0066001e4003598f801683aee006b2b807400aa4001746f01f001dee003e238070000740080e7d7005f1180300003200454be4002c0b801180151002b9,
0x1c01166e17d400ac019001bee005d0b20042a4f00e402977006583d001da2a8054011db0fb742a801303750013a3300680077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0aedc01ba4d00a4001a8014b42d00187,
0x1c00ba4f00e400de01e8003d001da17900ec11dc00b0dc1518309b8c356370d854cae3b0a99dcb514b38de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c800581340290006a0052ca14000c1468001c85602a00,
0x8006db1f002dd6ea0027666c009802c8011085602a00b4d453d655b8032e9661f65b2d000f061a0018826c00b719a8007c83500296b5dc01d70b40061d8a80067310807441bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0xe009a2109a0011a400730877003b460806987b1868ec2680d000cd7004594ee00c3731452cc4530a194aa015001580320072100ec8152016102c403421b85f50017c07a0104c005b41e800b51bee004782d87d8a5d00ac01cb514b3d0cc3ec3a2e005501d4005398e8006b319000d261a001861ec00b796c80047835002962a2005730340058616800c3b15000ce62100e8817c00b6c6f01f001dee003e238070000740080e7d7005f118030005f200160064008a9cf7003397002300,
0x9a2004bb8019498610cd92ae009929dc01471bb8026dca51832c65001c8271862c4e2a8c998ac019003908076488900b22e0201d802c4034248cc3da3370bea002f80f4020961ed21bee005d9254734c4f00e4024d51c5383d001da53a000a4a540011caa01500476c3edd0aa004c127b8029dba8009d39aa347633006800a24000d1488001f299000485b20011f5db803749a01480035002962e00460054400ae606800b0c2d0018750a00064a34000ec4b01600197002df2f8076005e00cc01ed519bf3fae007e66a001f2c540033988403a205f002db1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x30fb66b37006cb6500123251822cc0ea8c599cd51833b90a2a6453a000a45500a8014c800241dee003e238070000740080e7d7005f1180300003200454be4002c09a0148003500296,
0x28c3aed461f754ad001fd952003f615c00b8632800e43a8a336a88a0034ae240051dc04023044080690136005c0aa400176d770075951002b962100e8817c00b6c6f01f001dee003e238070000740080e7d7005f1180300003200454be4002c1cf700339700230051a000762580b000cb8016f97c03b00,
0xa39ae96100d592eb802b82d01900110c20572b5c0156d7b8015c1e800ed4aca3dab37807a011dc00b0c5e403b21b8c356517546acae4a8c1954a80023855002606b2002366600d0015c8003a42d0018762a0019cc4201d106f01f001dee003e238070000740080e7d7005f118030005f200160064008a98c8006931d000d6,
0x800e646ae009a07a003b44230419c8a61433c77002c3731464cc5600c800dc2d60005900222336004c05530a9942b51532c608069871a00294e240051dc2800a309b002e355a000d05d00ac01cb514b38750014e63a001ac1ec00b89468001da850003212c0580065c00b7dcf7003397c03b00532000900d400a58b8011805aee00eb2a200572c540033988403a205f002db1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x4007c6476155385602a002adc019727b0fb9e96519e5b9d002de3bdc007c4700e0000e80101cfae00be23006000064008a97c8005842d00187,
0xe00c72e805601474008403a8010f87b002e5a1987d86c34003104d8016e59ee00e781a002c3074005cd9a8007b3308074c1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0xe005d278072006f30f6941e800ed496a29a752a0008f1db0fb764f70053855002606ea002746600d000ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x1002c337006a011d40077c5c40350455001b8905455485fb8019c4e800f9c92a38a592d4534ee7400b864751553a950004793dc014e154009801a8014b31080744822002d0a34000edc040230389001478c94473311400696204034809b002e750a000642580b000cb80173335000f666100e99074005ce0a800b587f002e42a2005725c008c006f01f001dee003e23807000be4002c00e80101cfae00be23006000064008aa12800be85f002db,
0x608b312ae00d9721454c85500a8002a8011105aa326e735868ed5930d365dd61a3f19b002e88c944732ea28cdaa22800d2b8900147701008c110201a404d80173bdaa337e2f006600aa4001755c8003a2d90008f7f5c00fc4d00a4001a8014b5aee00eb62100e89054005ae0e800b9b35000f666100e994930fb259280071b20807481bc07c01094005f4ef7001f11c0380003a004073eb802f88c018000190022a5f200160a14000c84b01600197002e60fe005c817c00b6ca88015c97002300,
0x1452cee5400b8dcf7003397c5f3002f6005ce0d400a5a0a800b5c1d0017366a001eccc201d306f01f001dee003e238070000740080e7d7005f118030005f200160064008a9428001931d000d62e805600ab4001a03a8010f87b002e9b3dc01cea34000ec4b01600197002e60fe005c817c00b6ca88015c97002300,
0x7003397c5f300739454ce5ec00ba02a801301dee003e238070000740080e7d7005f1180300003200454be4002c18e8006b07b002e971a0029426c00ba84b01600197002e60fe005c817c00b6ca88015c97002300,
0x8059517c07a0015a8a9f62b7004a9bee005d7edc00fa4b3065ac9c618b5978c336b27807200ebb801ac1e800ed15cc3add8ee00586f930d1e6b261a6cb750013b370b580066c00bae32800e3ba4a2b698c100d30e3400529c2800a309b002ea5ca00132ab4001a0ba015800750021f0f6005d2b14001fd468001da850003212c0580065c00b9a9261f64b35000f664a001c6cc201d3190403a407f002e484a002fa17c00b6ca88015cd9ee00e72e0046003780f800ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x2a002adc00b6154008b1b68009685b002b4,
0x400bb58d61ab31bc5f5005320009077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x56005db8025c3a8010045ca3c970fe00565074005d84e800cf83d001da87dc011f1dc00b0cdc8017739aa34766ca0024ed1400414cc01a002d90008f4ba000325700e8020a800b74050015c64a001c8c14002f1ed519bf3fae007e238070000740080e7d7005f1180300003200454be4002c26f7005b97803300,
0x56005dc008c43a8010051ca39c783a002ec1fc007781e800ed477002c3370bea014528eb162a800dc1bee004f62a0019ac740035c4e8010bb3d00101136005df4fb8033e8261f609dee003e23807000be4002c1828005e073002ec82a002dd014005700e80101cfae00be23006000064008aa6f7005b97803300,
0x8015907d001c013a003ff17b8025cdc801774bee00af2e8ac600e6a8d1d9b280093b4500105330068005cc00a9c4c8011709602c0032e005e0148088016c80047873002ec2b8074005e00cc019280072305000bc7b5466fcfeb801f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x40018c2b015002aea38ab2adc01170b40062a5451dd51b85f50007900e8522400b4a57700559bf002b4616001aaeaa8c9b8ac01900059002d3a494779309400601548002eab9000741bc07c014130fb04ef7001f4050015c60a001786600d001dd51a3f3fae007e238070000740080e7d7005f118030005f200160d940049d8d8006c0190022a,
0x1500156e004b0aa002a2cb4003ac2d8015a1bc5f500375c010e5d00ac003a8010041d001730fe005e4c6c003618f801611dee003e238070000740080e7d7005f118030005f2001601cc00bb26f7005b9780330075dc00d654400bc4ae01d00198034006ca0024ec9400391828005e0190022a,
0x3801c1e0403b814d000112520001e4340003882800060be03d002118211f0fa8cf3d1f519a79bee005d872003354728e71d9f51ce793c0390085a003104b1464001e800ed09ea3cdd265c019b1dc00b469a51966b7500136a294658ae2a8c9982c80169b1d002f2a49477930d40066618800c917c03b00532000903780f8028261f609dee003eaedc01ba4d00a4001a8014b073002ec2b807401044005a60a800b74050015c2a2005e2d940049d9280072305000bc735468ecf6a8cdf9fd7003f11c0380003a004073eb802f88c018000190022a5f200160b640023e9f70067973002f3,
0x2a002adc009615400545968007585b002b463586acc6f17d400dd7004b97402b000ea00401174007003f8017a299000483bdc007c1cc00bb26f7005b9780330075dc00d654400bc4ae01d003650012764a001c8c14002f1cd51a3b3daa337e7f5c00fc4700e0000e80101cfae00be23006000064008a97c800582d90008f,
0x4004ddbb7002e95ae00ab37807a012b4007f85e402c889f001c488e00391084005ec9a0148003500296,
0x7002e9bc5f5006ea0058e6eb8025e4b6165a97402b009ad4536e1d4008022e800e0455001b40fe005ed18c007509e01c80467001dc8e6003b60f40076a3b80168b8aa3063755460d6e3a8cdad568003228d0003b50a000642580b000cb8017ab65001273300680077b800f88e01c002f9000b0268052000d400a5839801764150016e80a002b80740080e7d7005f1180300064a001c8c14002f00c801154dee00b72f006600ebb801aca88017895c03a00,
0x1500055000632adc0096abb0d5acde2fa803aee006b,
0x1580176e00970ea004011728e65c3f800ef03d001da8ee005866e400be22a800db19402c0088a0034a25400549968007644080690136005eeebb801aca880178cdee00b72f0066003780f800ef7001f11c0380003a004073eb802f88c018000190022a5f20016097400064398017615c03a00,
0x1c00e04230423c826044790cc188f2998351e4a30463c9660cc7c3ee008f330068006500b0004c403480948059078100ee10e40066a16800c5443001a983a002ec4f00e4004f800f003d001da8ee005866e17d4005f01e801bee0057895471265f00ec022751d4b87d002198bd87daf57b8035e1a800cb97402b0086200321094005fc3a80116b5d0011d84100d101ec00be60a800b715c03a0080a002b83780f800ef7001f11c0380003a004073eb802f88c018000190022a5f200160934000552e8000c873002ec,
0xc8002c8010d95ae009baddc01b65500a8002a8015146d001d1,
0x4001655380038ab7000af12c0580015400980cb8016e150022000a2005f6bda8c1f5f851a3e3b0a336c72100ec86e17d4005f01e801bee005d7edc00fa4f00e4001e800ed476c3edd6ea002746600d00158800352f1000a2aedc01ba4d00a4001a8014b073002ec66a001f2c540033988403a205f002fa1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x700279bc5f500328058006ec00bec4a8011733d00101,
0x1473660f40076a6770059c76c3edd2998345f3128b2c4ac019003750013b53a000a6b328b0ce42800f605900222336004c0ab40018d468001c85602a0057d466de55b8032dce8016f19402c00aedc01ba4d00a4001a8014b3bee006f49a0002a5e00cc019a8007cb15000ce62100e891140069620403480de03e00a5987d96cb4003b216800c3daee00eb2a00440014400bf44d8017e05f002fa0e6005d877b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x805d117406a0151a8cf64dd80161d66a22dd8ea003bb4d30eb3632800e48bea3deb2bdc00d62740088dd6800a9097002feb5dc01d654008800288017ed2cc3ecb65a001d826c00bf19a8007cd24a33c9a0987d8301400571828005e576e00dd268052000d400a5839801764250017d85a0030ec540033988403a205f002fa1bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x4000ed476161989602c0032e0051cb3a8a8dcaa015002dea30770aa004c0f628d1d8cc01a002d90008f49a0002a974000668661f61b0d000c381a002c2f7b801ddcc514b33908076417c07a003780f8001a8014b319000d22a00440014400becdc2fa801bee00572f8076001f400866af7006b97402b000ea0045ad74004743d8017f873002ec3bdc007c4700e0000e80101cfae00be23006000064008a97c8005805f002fa,
0x10028e328058005500a8004a800a9198c347a0a900b08ebb801adf55193f3a8a2b6a82544528574006c02c4034e329000e788100d2026c00c0229800dd150022008e6003b60f400769c4514b1051002fb8ee00586e0201d80dc2fa800be03d0037dc00ae5f00ec022d51c4b87d002198bd87daf57b8035cba0158050cc3ec30ea0045ad74004758680061b09000bf0f6005ff034005842f8017d25d000190e6005d8ba400271fd7003f0de03e003bdc007c4700e0000e80101cfae00be23006000064008a97c8005803500296,
0x700539700230093a003ee1c4006543b01580437001e12edc012f1dc00b0c4f01e001985f40033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x3801749e01c803750013607900ea41640041da56112b319002ed6b586aec6f17d400dd8018107f002a56ca0024af6a8cdf8bc019802d90008f7f5c00fc4d00a4001a8014b34500104a89461a35030fb4220800d1340807501bc07c0077b800f88e01c002f9000b02b807401154006da22800d3c050015c03a004073eb802f88c018000190022a8b98792e97400081268000a0520220083a002f10340058c4f01e0019f00301,
0x1c014e5c008c024e800fb871001830fd477541d80ac0215514d5488a29a22edc01af28201aa2404035055ca31d717406a000e4004d0dd80161978c33dd6ed87dbb1d40077232800e5554c3cd584a002fed53089568a51d62c208068862a001981ec00c0e2e61e4ba5d0002049a0002814808801548002ed04c3ec180a002b8c14002f2bb7006e9340290006a0052c6617d00204800afb450010468100ea03780f800ef7001f11c0380003a004072aa8eaba5d61e5f4fae00be23006000064008a97c800582b90007483a002f10340058c4f01e0019f00301,
0x1001f70ec056001fc00778bb70043c77002c38aa0036d1140069e02800ae41d0017881a002c62780f0024f700539985f40033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x1500156e00c30aa0007253134001476081390ae007a2e80560043b802d9f461abd0750004353d4714f3628a6d9b480095d0cc3ec352d4714b2628a69a6851d5a329000e661a001852428ea926061e5805b002b490100d40c6b0d598de2fa800ba035003760060aa44000f94c800242c1000795a20010cba400270ae01d00419001728b200379124006b204800af951003046ca0024ad1400411a0403a80de03e0092d4534f27b8029ccc2fa001dee003e2f0066000d400a5a0e800bc40d0016313c0780067c00c05cd51a3b3daa337e7f5c00fc4700e0000e80101cfae00be23006000064008a97c800582d90008f,
0x1002b40b2002a0c6c0046dd551a3d35b0013f7d5c00f4deb8017884608129150004652d4754a15a8aa9642800f728500032378bd8002580b000cb801832910003e5d2001385700e8020a800b74050015c6ca0024ad1400411a0403a80de03e0092d4534f27b8029ccc2fa001dee003e238070000740080e7d7005f1180300003200454be4002c0bc019800350029683a002f10340058c4f01e0019f00301,
0x38030ca62680015402a00215c00f415201515f4518bd317000d95d2001385700e800a88018231ec3ec7a3dc018f074005e206800b189e03c0033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0xe4009f7002e83d0021c6ea002680ec00c20ba0158010ee00b60ea000873628a6d94b51c52cd0a3ab49214754930201ac240403503e0c3578378bea002e80d400dd80182a910003e5a20010cb8400256bb7006e934029008b200379124006b204800afb610012068100ea03780f8024b514d3c9ee00a7330be80077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b02f0066000d400a5a0e800bc40d00163a1a0041626c00c1c4f01e0019f00301,
0x1c00ba4f00e401ba8009a03c8075a075462f4dab80169f57003d108c102522a0008cf830b1e03f51dd5296a3aa52a98554ae828cda244800f8485001ee701008c0a14000c8de2f60009602c0032e0061226c00c1e4b514d3c9ee00a75220007ca8400151548002eae90009c268052000d400a58cc2fa0015c03a0082a002dd014005725551d574bac3cbe572000e9074005e206800b1978033006c200240d0201d404f01e0019f003011bc07c0077b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x1000430ed45758a5a8e29648403520ba035000b5465ba6ec00b0e4b514d3cb2a29aeac9467b31d4007724f5165bc390019c8ca003950c4006422e61e4b895001fc85200307094005fa104024425d000190e4046005cc00c2a6f7005b97803300aedc01ba4d00a4001a8014b544a30d1a8187da110400689a0403a80de03e003bdc007c4700e00222800d3c050015c03a004072aa8eaba5d61e5f4fae00be23006000064008a97c800582b90007483a002f10340058c4f01e0019f00301,
0x10005854e005465d00ac002b015004e6c10bd0ea0043e55b8016c857003d59ee00e76d9810b71730225db2800923e8c357a2e00460041b802f1b0403ac3688075a0e2003073c28eaf03f51dd503ea39aa855453553830f2e244514d14f6e00bd94100d5120201a809c018801bc5f50017406a000e4004d0dd80161b76c3edd8ea003b91940072a12800bfc20806880f600617164006f25551d57455001b62b807400aa4001755c8003a2e1000955d200138bc4002886f01f001dee003e238070015db803749a014800350029688a0034f014005700e80101cbac3cbe9f5c017c4600c0000c801152f9000b0892003590240057c4f01e0019f00301,
0x1467974bb8032e868010595402a00136005b815400980a801100051002fb328bd8006e17d400df7002e93c0390007a003b51db0fb75ba8009c335000f9aedc01ba4d00a4001a8014b1985f40085a0030ec540033988403a2355001136a100ea817c00c304f01e0019f003011bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x60c5590ee0076951477545f00ec01ec51a3b07d0021f7320029a1da8aea644800f848d001f390a003dc2580b00253514d5996e008b95dc01565600c800aa015000588068c0aa004c10cc00764a801100473001db0a2005f71dc00b0d548002ead90008f1bc07c000d400a584f01e001985f40033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b084a002fb0b40061c2f8018607b0030d,
0x1580075001f22edc018e1fc006764751553d1cc3ec78754555d074005d20c800b8055002a213c078012eb0f2f98e8006b4a8a29aa94100d502e80d4006f01f00035002968520030417c00c324f70053979001406f586afc6ec00c3acf70073bfae007e6b200236c64003483d801869985f40033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x38030cba0158014c4d0000e900a9242b802e9938007b958032000b20042a43b801da977006597c03b002a8054001f400b999b8016e055002602a00440014400c3ccc2fa0050cc3ec361a001870340058c4f01e003d8c35766b200236c64003496c80047ce8a29ba9c18797128201aa05d01a801bb0030eb3dc01ce1ec00c346f01f001dee003e238070000740080e7d7005f1180300003200454be4002c1708004a835002968d2003a10a4006082f8018619f00301,
0x3062ac877003b4aee00ab2f8076005600c8003e800b9859000e683d4554ecab069382a8013014ee00e32a0044016330d78c28800fc48d001f312c0580065c00c424f70053ca8a29aa2f20028128201aa19d61ab73d8c35766f586afc2e80d400dd801873590011b775468fcae4001d16c80047bfae007e1bc07c000d400a58cc2fa00429001820be00618c640034a8661f61b0d000c30f60061b0340058c4f01e0019f003013bdc007c4700e0000e80101cfae00be23006000064008a97c8005859ee00e7,
0x28e385c2800a2d86a29e30ec056016030fb82404035058ea2ae72edc018ee040050c5d01a8051d00211376005f615400a886f01f00035002960be006194330fb0d868006187b0030d81a002c62780f000cf801809dee003e238070000740080e7d7005f1180300003200454be4002c2cf7007389b00311,
0x1c8013ee007507a004384b3065281d800743d4a2c7564100a90e540052ebb7006e9340290006a0052cd540044da8403aa05f0030c13c0780067c00c046f01f001dee003e238070000740080e7d7005f118030005f200160064008a9848005f87b0030d,
0x1c00ba4f00e401ba8009a03c80756075462ecd6b80159ed7003b10c4d00029dc01865d00ac003a8018990ae00ba9d1453744530a2a6704035c4a0806a87a186ae86f17d4005d01a804a6a29ab375c01172bb802ad95800769580320065d87d9616400856977006597c03b002a8054001f400b982a80130150022000a2006246500b00168800432d90008f268052000d400a58cc2fa004250017d85a0030ed4201d506f01f00469001d08520030417c00c328661f61b0d000c30f60061b0340058c4f01e0019f003013bdc007c4700e0000e80101cfae00be23006000064008a97c8005809b00311,
0xe0055278072004b3065281e403ab320805486b5c00ac6f17d4005d01a80114c28ab0ed45756433062acba615d59bae008b95dc0156cac003b4ac0190032ec3ecb0b20042b4bb8032c9a014800350029685a0030ed540044da8403aa0de03e006120017f234007ccaa0150017c03b00951477541f4008428f51573855002602a004400144008802f801861985f4003bdc007c4700e0000e80101cfae00be23006000064008a97c8005858d0021e1360062367b8039c3d80186c89001f012e006282780f000cf80180aa90005d,
0x7004c938031002509a2000e4004d0ac0190012ee00756edc00ba16201a709e01c80473001db07a003b51dc00b0c9a01480035002968ca00395094005f4a77007195402a002f8076001f4008428f51573d8d0021e0f60061a6f17b001ea6163a99700315729454ca15400980a80110005100220b3dc01ce6617d0018a800673108074470a0028c25c00c504d80188b55001136a100ea817c00c304f01e0019f003011bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x1c8003d001da27dc00bb1db0fb74ef7001f11c0380003a004073eb802f88c018000190022a5f2001615db803749a0148003500296,
0x3802acac019004aca2bab0b2001c21d2015659360d26b66c1a5d66d446baddc00c5c5d01a801bb00316378bd80065c00c54a77007195002200b1a0043c1440088246800f9897003141360062367b8039cb8011801985f40085a0030ec540033988403a2355001136a100ea817c00c304f01e0019f003011bc07c0077b800f88e01c0001d002039f5c017c4600c0017c800580190022a,
0x540055c00a382a801301945ec002a0044006fb8015c28800ba17c03b0083d8792e1f4008662f61f6bd5ee00d72e8056001d4008b5ae8008ea5d000190e6006314330fb0d868006187b0030d0be006190340058ccc2fa0009e03c0033e0060277b800f88e01c0001d002039f5c017c4600c0000c801152f9000b0,
0x140001500319,
0x8001981500319,
0x7006f1150031a,
0x800f101e038008f587dbc47b8017abd8018e1150031a,
0x540055b8016c2a8011636d0012d,
0x7002e93402900278072000d4008ac1e403a103b000d4616001aadd4004d988800650590031e63600236d9400491ad8009f8190013c6f60063ad8400485908006f8de03e00,
0x7004e93402900270062000d2016081c40341c0b00164035460c607201d8dc4403b1475001da,
0x3802749a014801380310006900b040e201a1a05800b241b00175,
0x180011ae009e0320043b1e4007888a8018d57b0031c,
0x51933b9ea347771a00640f7b801de0761ed197c03b005b94586f23a8ea9c3e800fba9d0004d51a00078a2201c885f01e8001500319,
0x200640e3a8d1ce07800bc3cea337b83dc010ebb28acecba015800750032359945866a34000f144403913eee007b4da0004897400081268000a49ee00a7330068005e00cc006f01f000be03d0037e0063e14808800ae01d0001500319,
0x10004d0ec05600a7b0f69cbb70043c9ee00a7,
0x20064216c00c923a800ed03f0017681e002f107c00c945f01e801bf0031f1bc07c005700e80029011001780330082a002da07400c8a08800b499803400,
0x10013c03406000deb801788d801149150031a,
0x62000e4008709d7004ed76e00dd268052000d20160a3a800ed40b0016407e002ed03c005e20f801928be03d0037e0064e77400c98cc01a001780330023807001054005b40e8019141100169,
0x700581380310098100d600e201a485d51ab3c4b001cd73e004ac1f4007dd4e800268de03e00,
0x1d8007d001732fdc008f07b8021cba01580075003292518229e4130213c8660c27908c104f2998349e4b30653d9f70027918030000320027927b8029ccc800a137b0031d,
0x2b000ea003ee5db8021c3f800c2c1d00174812002bf0ac007404f01e0019f0032a8d6003cb1eb8027a4f70053918030002b006400664005080c8009e0590031e6f60063a5700e8018e8006b9150031a,
0x4008444f01e0051ec3de733e004ace728c99d4e80026d9ee00e7,
0xe009d268052004e00c4001a402c1038806928160030b12a8e24e15800e787d001738d54713713a8ea5c4e80108c1ec3ec78dd87b7717b8025e8f70063aeca2b3b2e8056001d400cb16651619b8ca286351a00078e2201d894440391475001da4da0004897400081268000a01d0032261a00188c740035c29011000de03e0017c07a013bb802ecac0190001500319,
0xa3bde0fa003ee1d80ac01bc800a1558c34d693d4596e5db8031ccd80192c5ca39978b2003754628e71a8e51ce3c1d001769bdc016f154006d40e8019157b0031c,
0x2004222780f0028f61ef399f002560ed456f6e728a99de6516398550022c69a00216db4004b5c65143185b0032d71100ec40fc00cb85f01e801bf0032b8a20035f10201a428a61f62d10c3ec41bc07c00fbb801ecae01d0059ee00e74ba00040934000520a800b681d00322822002d2c34003118e8006bb19000d362100888c5400334290110001500319,
0x28a8dd6f7001bacca2c332f807600a34000f03e40395288807224ba00040934000502a80050aab0009f5d5450769b400090290110001500319,
0x80108d1ee00c713e003885d40018a10402c428900036,
0x28fb1c6e403b051ee00c7705456d05d00ac003a80198ba2a2c787c5450f2f9a8a9f5ba8009db65001286c20024466c00c95fb7003ec63001cc83a002ec4f00e4001e8019846aa389b8ddc01365500a801558004f855000a15d545076bbb800ed368001217803300642001bec740035d9280072305000bb66a001f2c540033429011000be03d0037e0064e4700e0000e8019101500319,
0x5149b834805825bdc006f02c00590be01d8040f001780fa002e6b54002320f801928550022c330b44001680c800ad801990be03d0037e0064e77400cbd9a8007cb39000ff65a001e0c54003358c80069b0d000c413600651054005b48e01c0001d003222b807401044005a52e8001024d000140a404400b14001f8bc019802850031b,
0x2fa801bf0031f,
0xe00372f807600b728b0dc3e800fba9d0004d,
0x1c8003d0020227dc007b3db802f49c018800388062206e000c0bd4002b14580030ad50008c5560013e15400285755141da6d0002458a000fca84001580a8018ca850031b,
0x4004b42d0190036ec357b2b5c0076bb400cd83a8019a9dd0033493dc014e6600d001f77003da5d0002049a0002814808800bc019800ba03500,
0x51cd3c94a28a507900ea5054005b04f01e0019f0025673986acf2428ea914e80026a910004090100d403780f8005d01a8001500319,
0x1c008e5f00ec00ce01e0007d0017313a0042307b0fb1e8f7006397402b000ea0067127b8029da56112b199001426b60027edec00c74de2fa801780330063a001aece4003fd8c8006985202200,
0x80108d1ec35e713d4796eb728b0de4e8019aa9d0004d4ba000409340005029011004dee00b7,
0x4004b42d0190036ec357b2b5c0076bb400cd83a8019d1dd003391360066e2e80d400dd80199978033007ddc00f65700e802cf7007385202200,
0x3801dcbe01d803dca34775b94586e1f40087dce800a729d0004d,
0x7004e93803100268052000e201a081a402c1475001db816002c807400c88dc2fa80471001d813a002e903c005e20f61f63c310019084100d103780f8018e8006b0be03d00,
0xc8002c8011615ae003b0ae00098a2201c89768019829b0009207e002ecb6a8a0de0f70043adee00374ba0004093400050290110001500319,
0xe4009f7003e83c807227e946afaa2a8d5897a800550b9003360aa00142b9400265628003f2850031b,
0xa3edd8ea003b437201d82bb7006e83ea39c2705452c44d00a40280402e0034805c217546af6bb400cfdc5515b53aaa286b75d458f6dd4004e5b6619adb2d000f1652001d45ec00cfa8551c61c150016d03a00645044005a5f77003d95c03a004da00048c24002fccc01a0034ca345361a00186d54004558a8006650ea3ac717c07a0077400cf4df7002b97c03b000fa00420d728d15d8e8006b51ee00c72e8056001d400cf12e8001024d00014b3dc01ce1ec00cec290110001500319,
0x4004b42d0190036ec357b2b5c0076bb400cd85d01a801bb003403ba0067a6fb8015cbe01d8007d00210a3dc018e5d00ac003a8019e35ca34577ddc00f65700e802cf70073a5d0002049a00028148088018e8006b07b0033b,
0x180011ae009e032002791e4007a9bd8018ec390019d37987b45064005c204800afc8aa38a313c0780123b0fb8ccf8012b58ea3ae70fa0043ee7400539c6800a4a8d0003a5120006d67b8039c0e801911150031a,
0x1c008e6700f000be01d801bd0033d13a004221f4008428f70063b1d000d6,
0x1460ae064004f1af5163bb590011a0b20063cdec00c75ef7003bb4900338378bea005f00ec024f61f739bb003420fa0043ee74005383b01580177003432b80740167b8039d2e8001024d000140a404400c74003583d8019d89b00341,
0x780067b8019c4e8010897c03b00a3d87bce1f40087dce800a759ee00e7,
0xe003b5da00660561688001f51ccb99b0033e8bdc012e97400081268000a0520220017c07a006fc00c9c8e01c0001d00322,
0x3100275c013a0e4008ac9a6149d836a293b,
0x7006813402900a81479a04b4000b886800161290002d21200056414000a81a402e1500805c04fd4547e5500a8005d51abd8550022c6da0025ad0200940a62cd0005a032002b5c0076bb400d1cbd801a350aa38c38ea003c1154006e21a800cc97c03b00a1d4758e274008443e8010851ee00c75ca001325d00ac003a801a28be03d0037e0064f054005b48e01c0001d00322822002d2fbb801ecae01d0026d000244ba000409340005029011002c50007e61a00186c74003583d8019d89b003415fdc007e77400d108a8018d2850031b,
0x2004222780f0028f7006399ee00472e8b56005f00ec00de801a297b0033a0fa0043f67b8039c290110031d000d6,
0x8009685a032006dd86af656b800ed768019b0750034917406a006ec00d20ee801a209b003410f600676fbb801ecae01d0005202200,
0x8001ea850031b,
0x8002281500319,
0x80023a850031b,
0x8002781500319,
0x8002d01500319,
0x8002da850031b,
0x8003281500319,
0x8003801500319,
0x8003e81500319,
0x8003f2850031b,
0x8003fa850031b,
0x5141981500319,
0x8004581500319,
0x5141b81500319,
0x8004c01500319,
0x8005481500319,
0x5143081500319,
0x51830a850031b,
0x61ab0a850031b,
0x5143181500319,
0x5143281500319,
0x5143381500319,
0x5143481500319,
0x5143581500319,
0x5143681500319,
0x5143881500319,
0x5143a81500319,
0x5143b81500319,
0x5143c81500319,
0x5143d81500319,
0x5143e81500319,
0x5145081500319,
0x51c50a850031b,
0x5145181500319,
0x5145281500319,
0x5145381500319,
0x5145481500319,
0x5145581500319,
0x5145681500319,
0x5145881500319,
0x5145981500319,
0x5145a81500319,
0x5145b81500319,
0x5145d81500319,
0x5145e81500319,
0x8010ed7b0031c,
0x618ef57b0031c,
0x51cef57b0031c,
0x5116f57b0031c,
0x5196f57b0031c,
0x51d6f57b0031c,
0x519ef57b0031c,
0x51a6f57b0031c,
0x61a6f57b0031c,
0x61f6f57b0031c,
0x5147281500319,
0x5147381500319,
0x5147581500319,
0x7006e1150031a,
0x7006d1150031a,
0x7006c1150031a,
0x7006b1150031a,
0x7006a1150031a,
0x700681150031a,
0x700671150031a,
0x700661150031a,
0x700651150031a,
0x700631150031a,
0x700621150031a,
0x7004f1150031a,
0x7004d1150031a,
0x7004b1150031a,
0x7002f1150031a,
0x7002e1150031a,
0x7002d1150031a,
0x7002b1150031a,
0x28c99c2c80190b9ee00678ea003bce3400c80be01d8003ea39a38aa003706700f0020a800b6c850036b81e002f01f4005ce4751d5389d001f803a00645204007ac5f01e8041f0032593dc014e6e400cd0df8018f998034002b807401044005a5468001da9d0004e12e00694148088006f01f0017803300,
0x800b987e03b0083d87b4e6fc00cacbf70033c9ec3ee766a001f2ce4003fcce01e0032d000f037200672e740053d8a80066b19000d313a00440c34003104d801cb97803300b3dc01cea74001384b801a505202200,
0xe00572f8076006f400cf43e8010851ee00c7,
0x800fc09e03c0093d87dce67c00959ce800a759ee00e7,
0x28d15daf801cc899003432e8056001d400e698e8006b07b003984ba000409340005029011000970034a,
0x801c3934029002a8054015828cf601a402e9055000a1a8100ba152a8cf69777001d8ba03500ad6006f85600c8009460897904c082f2118205e6eb8021e3c800f40590031e8d20039cad4001cd5c8003baad000682e805601164006f8de61ed18bea3da3892003561d4007de0e800b9c190016f81a002c50240057a30800e187e03b002fdc004eafb800be20800d099c03c0091d4754e274007e24f7005395c03a0051a00076a64001294e800272950004412e0069414808800ee801cd97803300,
0x2001020d20174960403182cb0009117406a00b6c00d60dd7004badec3db72e8bd6002f80f4022e51e4bd4ac3bda37dc00b7074005ceb5801be95402a000fc07600de288d79b6511adb68a235a0aa001425fb8019dac8008e339000ff33807800d330d14d96800783490010a652001d2bbb800edce800a7b19000d313a00440c340031184800601585a2001340680066c00e726f7005b978033002b80740167b8039d2e8001024d000140a40440025c00d28ee801cd97002300,
0x3801c09e01c80108c108f2098111e4330623ca660d47928c118f07900e644b30663e1c800cebc0a347085a00318b2c00d5a0e800ba4190017058100e610340058d6751a3989e03c0079d844ee67b8019def7003bc35001992f8076001f40087dc0401b039d0014e71a0029367b8039d268000a05202200,
0x400e249a01480550a3ad406900ba5502017405d51ab392cc192f2098105e433060bdcf70033abee002f,
0x10021a075462f60f80e402b161efc3e5003675da0068f78b803e09f70038365001262118211e4130223c8660c47be0c33785ca0013253306a3c94608c7bc0807702598331e5ec00c961c800ceae10009658a006a70b4006306f51f6141d00174832002e0b0201cc206800b1c090015f13c0780067c00e7e8551c61c75001de86a003325f00ec02a551d6b50ea3ac70fa0042156a8e35e8f70063d5ee00d756a000e6ae4001dcba015800750039e8aa0036b144006be20402c80be03d0037e0064f054005b48e01c0043ee008f03a00645044005a5f77003d95c03a004da00048a64001294e800272950004412e0069477400e6d848005fb0d000c333006800d1400415828005d3510010f62200192d640046d8c8006935ca345763a001ac97400081268000a05202200,
0x28e7281e40399520805c8a554759c2f80f4029d801bf9bee005b6d9866b6ce4004019480075479001ea2a8054005eb8029e1c800ce855000845958446d274007e20c800b82cec22375b6006b02780f0016f61abb99ee00677bdc00ee5f00ec003e8010f95c03a00b3dc01ce9b4000914c80025309000bf632001a46600d001a651a29b0d000c36b9468ae97400081268000a0ba0350073986acea7400138290110031d000d6,
0x1003872098105e423040bc94608d795402a0026a001055830cf625a51dd6abea3baf2f5c014f2b28aeae16800c6055000845958446cb0201cc2a0402e8495001f593a003f1234007ce06800b1acec22375b6006b02f80f40230800e289e03c005bd86aee6fb8015ccf70033bdee0077842002f65f00ec003e8010851ee00c756a000e6ae4001dd568003417402b000ea00742e730d59c5d01a801bb003a097dc015ed728d15ccc01a0025d0002049a00028a34000ed4c8002529d0004e52a0008825c00d28290110031d000d6,
0xac00bb700638750021fa3a004201f80ec00bf7003399c03c0073a0029e274008804d801d107b0039d12e0069414808802cf7007397002300,
0x1c013a4e00c4009a01480475001da07100d040d2016081f51cd140ac3da2902003d62f80f400df8018f8de03e00,
0x40058e0761ed189e03c0037e0064e67b8009cee801d248aa38a32380700007400c88bc0198019803400,
0x290026e0070a0d20172ab85196e560c3cd8a554659c16400c7a90402e44390019d37987b462fa8f68e0c800b840d00163a76007171c4007644f01e001110001c20a0003467b8009d2f8019a9dd0033417406a006ec00e9618800c917c03b0091d4754e1f4007dd4e80026a8d0003a5120006c5700e80208800b4b6100121642001bf27b8029ccc01a0017803300,
0x52004db802741a402c11380310017c07a000e201a08df8018f8de03e00,
0x10004c0aa00458a2201c882d019000be03d005360069c56b800ecdf80193a9ee00273ba0074ebb400d1e3a800f019c03c00816002c85f00ec021a800cc83f0017613a002e903c005e03e800b9c150016d2380700107b8021c0e8019115c03a00822002d25e00cc013680012198034002e805600b94002643a801d32c500354,
0x4004b42d0190036ec357b2b5c0076bb400cd8ee8019a0ba03500376007501d400e99f77003d95c03a00,
0xc3da237e0064f02400578ee801d207e03b00915471464700e000bf801d281d00322,
0x190015ae002b0b20063cab4001a0de61ed1875001f781a002c41f80ec00bf700139dd00334376007546700f0024751d5389d001f853a0009ca34000ed448001b897003a993dc014e6600d000ae01d0017803300,
0xa32660b200642e2201d8a07800bc03ea39a783e0064b27b8029c0e801910be03d00,
0x402e503602900a55479b44db80376b5801bed74c34dd6f200284da4004b0cd801d639b0036017546acee7c00958ce01e000de03e0017c07a00a64001254e80026c94c3da552a00087054005b40e8019141100169,
0x30a5e89b7006ebeb003687c1856f15d30d375b661a2db690012c2edc018e66c00c95b0800903c080770a3a00423074005d1a0403a809f003ada6987d9b1d40076e1a800cb470a239c8620032108201621f77003d95c03a004da00048c740035d9480074b09000c003a006442f80f400df80195b39000ff632001a65e00cc01968007830d000c466a001f2c540033628800d7c40806901bc07c0026c00eaca8801d197002300,
0xa2b6b71a006bcebb801adc4403b119c03c0007d4738e274008468f7006397402b000ea0075c2f80f400df80195d14c3ec51bc07c005700e800bc0198031d000d765a001e0c34003119c8007fb19000d366a001f2c54003344d801d5951003a32e004601054005b40e8019141100169,
0x14801370038c06900b954c28eb329551d67520805c8a76007162ea8d59c886101b930c21372098106ee7b8019d6f7001ba9d0004d5aa0011aa540010d6c8004929900049,
0x1c8013ee006807900ed4e8201da0886104b908c10972098112e4a30465c6f51f63930c21b78b20037d1328f24e2f7004bd1ee00c793a003ef074005ce0c800b7c0d001622e8bd6001f80ec00bf801d84d4a2cb52b80740137b802dc5f01e80494c3da552a000866fc00c9c8e01c0019c03c008aa00371054005b40e8019141100169,
0x3801a0886104b908c10972098112e4a30465c9e01c803a0a33682618432f164006fa2651e4983c8072a54100e51074005ce0c800b7c0d001620fc0760117b8025cbf70033974c2b6a555466d4e740053dc4800a3b808046012e00762eac00d89d770035c55001b8338078005700e800bc0198024d0001463a001aeca4003a5848006032d000f061a00188ce4003fd8c80069b31000f46210088826c00eae0a800b6c110016917c07a006fc00c9c8e01c0001d00322,
0x2018dc1d0188001a03000275c017a1680c8008d7001f4f4c3cbd2b5c007667c00ec16f7001baf9000b55ea0015b2d30aeb5766159d97c5eb005b200124b540023566516198baa35e62edc018f66c00e0e4c61ed309500220a320041f474008460c800b809f003b286a0032d0c4006424a61ed2c208058853200092a540010d468001d15c03a00b3dc01ce5e00cc01268000a26d0002463a001aece4003fd8c80069b31000f46210088826c00eae0a800b6c110016917c07a006fc00c9c8e01c0001d00322,
0x400e1eb051e6c13402900a41467904a4000b484800159050002a06900b85402017013f5151f95402a0017546af6154008b1b680096b610011f0b40640056b800ed76801a3c75001de842002f6fbb801ed36800122fee003f17c07a006fc00c9c8e01c0001d00322,
0x390027dc00d04430825c846084b904c08972518232e0f201da9d0403b4130c21978b20037d1328f24c6f51f6141d00173832002df0340058a04800af07f003b45ca0013425400529d5801b138ea2b6b75dc00d742a8e30e2a800dc19c03c00a1d4758e274008462f7004bd1ee00c754a006a05d00ac003a801d98be03d0037e0064e77400ebe0a800b691c0380003a006445700e80208800b49780330049a00028c24003018e8006bb2d000f061a0018826c00eaca8801d197002300,
0x400ce03b0158034b0011a2edc018ed6c004fe4f70053d1d002110b20063cdec00c74cc2fa0009e03c00378bea0067c00be0ae01d001780330063a001aecb4003c1868006209b003ab,
0x28e71a8851d6251ac3bce07900e55402017029d801c00be03d008f2003d06fb8012ccd70053c59001be2a805401274007de0c800b7aab003510aa000c61f80ec015761ab597ee006775dc00d66700f000ae01d000ba03500,
0x1c00765600c801766159d8590031e599458665db8031cde61ef189500220a3a004234340082c4f801dbd8ea3ae773986acee330d58d4e80026a8d0003a2b80740167b8039d268000a26d0002461a00188c740035d8c80069b1080444,
0x19000590012d2b5c0076dbb0d5ed768019b0950014a71d456d6ebb801acce01e0009d00211a3dc018e5d00ac003a801dc1dd003b617406a006ec00ed59c8007fb2d000f0632001a6c34003104d801d5beee007b2b8074005c008c00a8801d197803300,
0x540055b8012c2a800a8b2d000ed0b6001aaca4003a584403a103f001e38f600720c6c0046c8c0180035b0013f03200278dec00c746f01f003aee006b,
0x51933b8d003200b2006420fa8e68a0761ed1c1ec3da7902003d62f80f400df801dd39f002568ea003c11c400760ce01e0049ee00a7330068005e00cc006f01f002890003653a0009b22a8e28c0e8019128d0003a,
0x1c8003c8077227dc00e0f2b801c88660c47908c108f2098111e53306a3c94608c792cc198f78100ee10e40067616800c641d0017817d47b45064005ca06800b1c090015f13e0077722a8e28e1a800ccc31001922f80760123a8ea9c3e800fba9d0004d51a00074a24000d8ae01d0049ee00a72f0066010fb8023ccc01a0011c0380082a002da07400c8a08800b48de03e00,
0x52000d2016089b7004e8be03d00270062006fc00ee81c4034119c03c008ea003b51c40074e05800b209d0016307e002ed03c005e20f7004397402b000ea007783780f800ae01d001780330033006801054005b40e8019141100169,
0x62000e4008709d7004ed76e00dd268052000d20160a3a800ed40b0016407e002ed03c005e20f801928be03d0037e0064e77400ef60a800b691c0380003a00645044005a4bc0198019803400,
0xe005d278072004d00a4001e403a10350022b616001aadd4004d81d80077059000eb,
0x540055b8032c2a402a352ca31cb07100d440da8a69a9251de4c2d0018c9154754d2428ea903e800fba99000495220008120201a824d801b741d00178,
0x2004053db802f41b800259380310052100c480e201a982d8008d34880752,
0x290006900a844db80175858006ab7500136,
0x4d10029dc01864bb802d4aa015004d4a2cb50a900a88c4b04518957003cbe4a2c79,
0x28aa9e46800f98548054612e0078725400db41b8002593803100a1987d8724201a914840312038806a661a00184c24002f82d801e113c0390007a007823780f80206800b1c9b0036e,
0xa39a607a004052428ea927b7005ea910003f270062000da8a6881c4035148aa3aa653200788e928ada4ba01580075003c0936006dd154006e60e800bc41900172a0946183054005ba06800b1c090015f80a002b62780f000cf8017c32d003bf63600236e1400d71b280092325000e36b60027e064004f1bd8018ec80806a0378bea01404008106f01f0015c03a006c200242c840037e4f70053998034002f0066002e80d401c0800a19bb003be,
0x3b002fdc004e1f4007dd4e80026c9ee00a7,
0x1000630ac05400abb0d5acab70025baee006b,
0x4008081f01c8013ee003d9edc017a4e00c4001c80115af5000a8,
0x32000b2001d656b800ad9761ab5aad0006654a006a01d400f19d770035835003c8,
0x7006595402a00a5946396152017129251864d12a30c507200268064003ee8b51a6ab76a3edd67547d9d4ec00dfeab519eed20805c81b900d411e40079e1c800cec75001de85a00319094006005f51ed2482a3aa40fa003eea440010208800b4c150016e,
0x1003936f20027a4700e0001c8010e01c8075b,
0x380023e0072607201d65bc8009eb670013607200268ddb801749e01c8003d003cb0fd477572bb802adb77002dc8ca29a36e2002605600c800aa615524850036a0b100d4920201a80ae01d0041100169aedc01ba4d00a40202800adc0d00163,
0x1c0001d0037823e0072606c00339bc8009f311000ca,
0x6000064004f08d7001f37b003932380700007201ccd7c8005b2cea233b12900940ae4001d5777001d8bea3da490547548ac4001b8ac800682908062460a0017216c00f358b8006cb6900129072004385700e80208800b4d76e00dd26805200ab4001a146801a5835003c8,
0x2012804b80044482a3aa45a60014aa420189179801ad05b003cd5edc007ac5c00365b4800949380310007200268ddb801749e01c8003d003ce63d47d8e37400f309a0148041d0017881a002c6ab4001a146801a5835003c8,
0x4d000215c00f443c00e39f4518bd518a31c6,
0x9a2004ab801e49770062be4c3579a294718ad940048d8a8006583b003d0278072004700e0001e800c781d0018e865467994cc00e30886101d904c083b2618427653b8028d777001dae90009d7c1456f0b9400264ac01900510805c45c20012cf028d1c162801a9858806240ad45548b0201cc14961ed248cc3da3902003d62f80f400df801e7d1ee00c755a000d05d00ac003a801e5492a29a6936006dd164006fe2a800dcc1d00178832002e5054005ba06800b1c090015f80a002b62780f000cf801e4d76e00dd51a006964d00a4001a801e41dd003c5702002862e80d400dd801df49ee00a76c2002426600d000ae01d00411001692e00460054400e8cbc01980321000df,
0x2006551ac007959c8007eb35000f763a001b65600c8023d801c805900151230060001580a8000c8009e156e004b6f60063ac3400311d77003595c03a00,
0xe009d270062004d00a4001c403410348058a816002c90ac0062607800c642ec3ecba5dc01965500a8002a8002f2aaa336a71100ec41f201da86f01f0001d00322,
0x2002780680c001bd801c091b00390,
0x2007a71d4007681f800c242080588,
0xe00c32a805400531344002a8001a92ee00b5255c00d2a2a8c5889c018804d4c3db52620003d4328e70c9e01c800390022b5aa0011497a8e65c1e403b1036a296a8bdc012ee928ada5c5515b53a0a2b682e8056001d400f5615800e7b850035b70100ec02f80f400df801e93ab0036275dc00d66700f000ae01d0017803300642001bec94003919480074b09000c065a001e0c34003122a800dac51001af88100d203780f8028251c6081d0032260a001774040081235800f2c7b003d4,
0x1001f70fe0033b27b8029e1d800f51985f400,
0x1003d38e94473a0fc007321a800cb460a239886200321082016205f01e803ab0036237e007a4ebb801acce801eb95c03a002f006600c9400391828005db29000e961200180cb4003c18680062455001b503a00645144006be20403480de03e008d6003cb1ec00f520c800b94090015f13e007ac26c00f44a8801d197002300,
0x9a2004bb80254957003c938031007c9466f20e4008ac9e01c803c50036429dc0186b94002689a614b1036a296207900ec4f0201dc1c0403b015402a0012a00294e2a8ada85f01e800550015171d456d6eac00d88df801e93aee006b68a0020c6717d0002d5196399ae0087a3dc018ea9400d40ba01580075003d883a002f14340082e06800b189f003d68aa0036a07400c88ae01d00170023002a2007465e00cc019280072305000bb652001d2c2400301968007830d000c48a20035f10201a406f01f0009b003d1,
0x8075207d4734cd2a8895a4851d52319003c053200092a4400102404035041900172812002bf26c00dba0e800bc40d00163,
0x7005ecf500202270062000fa8e6981b514d3299003c407100d4d24201a918d8006c05aa32c763d4758f47b8031dd2515b497402b000ea007b5154006e5b280092c9b0036e83a002f1064005ca0a800b73450010493dc014ed0201d428680105d050020681a002c70240057e02800adb5b0013f032002786617d0004f01e0037b0031d33e005f06f17d401c2801ae8ba03500376007b23780f800ae01d00170023002a2007465e00cc0028801dcb25000e460a00176cb4003c1868006209b003d1,
0xa356773dc00ce2e201700be01d80502a3ac40f900ed0c740036a8951c628dea3ec562a00196c44003228b61a6a83a03100aad467ba4eb802763a800f0435001968620032108201620cd801e329d0004d2f0066015db803749a01480035003c817c07a006fc00c9c8e01c0019c03c008aa00371054005b40e8019141100169,
0x3100275c013a0e4008723a800ed576e00dd,
0x1000cb62e001b40e80c4009d7001eaf5000aa0aa002a216a8cb1d8f51f63d0ca39c3a0947d82b94002686e403b009480460a3dc018ee0a8ada152801a817402b000ea007b8e8a8a5a9d5801b13aee006b338078005700e801908006fb05000bb652001d2c2400301968007830d000c480a002b82f80f400df8019391c0380027807201074005d81e801ee9340290006a00791054005b40e8019141100169,
0x1842764cb80335777001dd34a32cd2b006400b9288ce42c800a8aad0006354a000b01580a800ab70065baec3deba59473974928cf261a800cb4250017f862003205700e802d770075b2d000f061a001880f400f749a01480035003c8a0a0040cb1400d4d604039809f003de136007a254400e8cb8011800be03d0037e0064e4700e0000e801911dd003db,
0x40032d8b8006d03a03100,
0x20037315b80254cf7003592c4d10075a002a253b8030c2b80055155000ab255c0072bdb800f49c801f0158c32c70b54658ec7a8eb1e8f70063ae5000992e8056001d20162211801efac50035358100e614340082c4f801ef41d00176278072000f400f745f01e801bf0032782a002da4700e0000e8019115c03a00822002d25c008c00a8801d197803300136007a24d00a4001a801e41dd003db,
0x2688012ee00b5255c01933530f6d692519e4d04a30c18aa00367094005f202800ac17803300,
0x134000877005b10b0038d9b14736d4a28e7281e801f1118030000320025cdca8eb709c801f05730038563d86ace443080dc826041b930c213729dc00c6e7b8019d6f7001b97c03b000f900e515828f36151800304d0a2ab45b200122b5400230aa01500500805c0a4100b90a740013555801a88550006317c07a00d84004883b515b5aaec356b98187b606fc00f1ccd801e4baee006b8a20036310400684ce01e0015c03a00822002d25e00cc01908006f9340290017406a00b1400d4d6480040835003c8,
0xe00cba59833965500a800977005a855000639a987b6aabb0d5acdf801e3baee006b,
0xa8002a8002a956e00d9545834584a134402b261a6c94ee00e3565446784bb802d4cd70053d8ca3de35e547b793528f6d64e51ed397002300,
0xc203722600716b7b800de9c51de717c03b00,
0x400e14826041bd70c34dc5bd8796e66b8029e4e800fb87f003e6672001f94628c71998402a6510805c4a6100b9937b802de38800e98390021caedc01ba4d00a4001a801e429d0004d,
0x3800d49e61ce592cc19cb2f9877974bb8032caa01500055003e717e007ca67c00f916c5111b2d4a22355a144468a74001354c80024a9500043522000805c008c005d01a802c50035359200103154006ce32800e3471001d39e6006ef3db802f49c018800390021caedc01ba4d00a4001a801e4475001da,
0x3800f88c0180011c038000320023c07201ccdb1801e72f9000b159d446762fa8f6d0de61eda492c3cb45e20014abbb800ed684031a158c32c70b54658ec7a8eb1ccf70035d1ee00c79a545778eb28adad568003417402b000ea007d13cc00dde7b7005e93803100a49467920e4008723a800ed471001d38a20035d094005f0ae01d00178033000a2007735db803749a0148050500206a1a00417064005ca04800afc1d0017881a002c627c00f8d60403180ba0350071986ac6a3400d2c1a801e41bb003e13ba007b6cb4003c18680062329000e96120018026c00f44a8801d197002300,
0x28ef2c3e4039452ee00cb546000c05500a80155801a88550006317c07a00abb0d5acdf801e3baee006b,
0x2a000aa000b055b801655360d169284d10056d4467a4bb802d57b7001e938031006ca002500e4004d0a77007199ae00a76edc00bb6328f78e6a51edac9ca3da737807a005c008c009a01480035003c8,
0x38030caa8003694cc1a2c,
0xe00cba59477965500a8003e4039405500055,
0x1823cf6330f78c957003cd94c3de537dc00baf930d5e68a51d62b94c35656ea00268d940048d8a8006595c03a00,
0x1003ec565446785d4002b579801ad2f6e003d270062000e400fb9725119caa50034f542007da2fc00fad6a5111aad0a223453a0009aa540010d488002059ee00e72f00660014400ee59280072305000bb26805200b1400d4e828010341d0017881a002c64f00e4001e801f4c55001b933e007d54340082cae01d004150016e80a002b627c00f8d60403180ba0350071986ac6a3400d2c1a801e41bb003e13ba007b6cb4003c18680062329000e96120018026c00f44a8801d197002300,
0x801ad2f1000a55edc007ab42018d09c801f005aa32c763d4758f47b8031cba01580075003ef278072000f400fa60e800bc50d0020b81a002c627c00f8d604031838cc356317406a006ec00f8546801a5835003c83ba007b6cb4003c19480074b0d000c46120018026c00f44b801180151003a3,
0x2002bf02c006b04f01e0044b001cd33e004ac1f40087dce800a759ee00e7,
0x7a006fb8011c5e402c119c03c0006c0520102c005904e800b1937003dd81e002f05f00ec001f51ce3c1ec3ec70fa0042147b8031cba01580075003f18d6003cb1ec00f528a61f62b15000cc63a001ad054005b40e8019141100169,
0x1c00e44230423ca660d4790c5980087dc011e5eb8029de4618b92c900081330068004eb802748d801c83c08077058100e602640081a3a800f0c79001ea13c0780141a8e70ccf70033d0ec3de385a003190e4006761a800cc97c03b001bd47dcf63a8eb9e4e61ed387d0021f73a0029ce34005254e8002695c03a00b3dc01cec340030c5f01e801bf0032723807001064005c606800b2c050015c83a002ec0f400f749a01480035003c83ba007e5054005b40e8019141100169,
0x2001cacaa8ada80d018003aac306b23600720ebb801ae3c800f499c03c00,
0x7003894cc1a8f2518231e4b30663e1f70047bc50036468a0020a6600d001e0403b80990020613e007e8e228a589c0403b0506a39c385a003190e4006761a800cc97c03b001bd47d8f43a8eb1c3e8010851ee00c755a000d05d00ac003a801f9c1d0017681a002cb064005c49e01c8003d003dd17c07a00a3400d2c9a014801bf0032706a0079077400fca0a800b6c050015c2380700007400c88ae01d004110016960a00174c24002fd8680061b1d000d6,
0x1c017a4e00c4027a80101038806a206d453460fa8e68e45801b64850036a81a002c70140056c4f01e0048ec3ee333e004ad63a8eb9dce800a738d0014951a0007567b8039e40403500de03e00,
0x3c0013a002c667b8011e07800bc17c03b0083d87d8e1f4008428f7006397402b000ea007ec6f17d4018e8006b0ba03500,
0x1c0001c8075323e00726d3b8014caa2d500379001402e8b560053306abcad7005597ae00a797dc015ed640046ccc01a000990020b1bd47dcf2b28f6ae8751ef1c9ca3da737807a0167b8039c4f01e0019ee0067,
0x1003e8a19461874928c3242880096b2d000eb032001f6dbc00da0bc619e705aa32ce6754759cfa28d1ea9d801bfbeee007b84a003010140056e3c800f54390019d751462d4e830d5a190402a42c080730a11463854a28c72a90402e4429001855d144674b2201cc95480030518a31c6a2147589402017005f801fc42d0018c83a002f10340058ec751d73a9d0004d55a000cca9400d3d504031438ca296370a006bac14002e98680061b19000d22b8074002e80d40188800648390021caedc01ba4d00a4001a801e41dd003f7376007ea54400e8e0c800b94090015f13c0780067b8019cbe01d8007d0021fb3dc01ce5c008c01ce800a707b003f0,
0xa30cba5dc0196064003ecaa0150033b003e60aa007ce5e16ac00bb70063d1ca3ac75b200124b540023686801058950021e136007f34628c71a94518e5510a3ac4a4100b91402017005f801fc0390021c2b807400c44003258c8006931d000d6719452c6e1400d75828005d30d000c355a000cca9400d3d50403140ba03500aedc01ba4d00a4001a801e41dd003f7376007ea54400e8d4a80021a990004953a0009b63a8eb9e0c800b942900185812002bf074005e216800c640d0016313c0780067b8019cbe01d8039d0014e0fa0043f67b8039cb80118007b003f0,
0x1001392f5c014eddb801764e51ed39bc03d00,
0xe003d5ea0015a4e00c4016a80046976e00c7072007dc254007ce8e51863d0ca30c3a094618323a8ea9c0c8007dc9ee00a76754779c5e30cf39725119cd18a39c658a006a74228e70a8851d622c080730a0100b802fc00fee9d801bfb550011533006800c24002fd8880064b15000cc632001a4a9400d3d50403140ba0350026805200e328a58c1a801e41dd003f770a006ba6ec00fd4a8801d1b05000ba61a00186a540010d4e80026c050015b83a002f10340058e3c800f54390019d832002e50240057c4f01e0019ee00672f8076001f40087ecf700739700230073a0029c1ec00fc09e01c8003d003fa,
0xe003d5ea0015a4e00c400bb70063839003eea394758eb5400235728004d50500206a1a00416254008784d801fe13c0390007a007f42780f000cf7003397c03b00b1d475ce1f40087dce800a729500043b3dc01cec740035952801a7aa08062817406a004d00a401c6514b1835003c83ba007eee1400d74dd801fa951003a32e004600c14002e9868006187b003f0,
0x134400957005c92ee00c59c987b734528c31632800e34150016a,
0x4d000215c017443c00e3a7451cdd518a39c607a007fc4e00c4008c018000390012f0320025cdca8ef72b9801c2910c203b209810764c3084ed748004ece0a3cb85ca006b2bbb800ed704031c15803200aa1869a82680d00288402e2059000eb3360079215a8a99e5061ed40be03d0065d86ad65e30cdaca770031b9ee006737dc008eebb801ae28800d899c03c002b807401044005a58c8006931d000d626805200e328a58dc2801aeb05000ba61a00186ab4001981a801e41dd003f754a0069ea82018a05d01a801bb003f52f807601084005ec3e8010851ee00c7,
0x390027e007f60f400fe05e402e0502a34d0a8600714e730c99ca68000892d0001021a0001d104006894e80028108c102f2098105e4a3044bd1f51497d8ea3beb33dc00d6a5400d315c8003aab500352759456d6a4201891584031632d000eb2a8b54001680c8015f51d5795ae00ab9594535729400dbe5f70057ca0806a86aa0022a6600d0006f51f61c2d0018c83a002f1094006004c80105c0d0016380a002b627c00ffcbe01d8050ea3ac70fa0042147b8031cba01580075003fd55a000cce328a58c9a01480035003c83ba007eea9400d3d50403143850035d17406a006ec00fd58e8006b319000d262a00198c340030d828005d07b003f0b5dc01d654400e8cae01d0017002300,
0x7005e938031009ea004040e4008ac1b01480137003dd,
0x1003952a805400421340002a80031b690012c21dc016c53b8018d57519b5b29000e923006000e340052984800600190013c75dc00d62680d001bd8018e95002200335c014e6f00f400288011dc9ca3da79b147b6c2f201620be800c307f0018583a002ed164006ea11800c24090016007a008030ac0073e35800f2c150016d238070011ec00f500e8019115c03a0012c05800a74001356c80049a990004932e00801144006c608800b4978033000f20029ce7c00958ce01e0017002300,
0xe00d92a8054004a1344002a402ae14ee00636e60026a54008801bb7002e8510031e25dc016a4f30e68dc6514b1934029000b6001aac3400316b2519eccd500374a89461a321400da81a80101308807428ca0038d154006ce22800d1c050015851a000765e00cc0240403504f6e00bd,
0x7002e934029006ea002680d2015681d518ed36b00395ad60070c5500a80084268000550015129dc00c6ebb801aca80110038cc35630a20063cc3400308877005b11cc38a30b6007853628e6da4451cd1469001cc278072000f40100d8d8006c3850035c6ca002484600c00230800e117c03b009a1479695828ef600c8009e48ea3aa70fa003ef2428ea92a061f68139003e06f60063b27b8029e40403503608055868100aa0c7b0d59cde2fa801985ac00702002862e80d400dd80201178033000f20029ce7c0095a20800d099c03c002b8074005c008c01448001ba8d0003b12c058003780f8014e80026ad10008952200080b640024d4c8002499700400,
0x300023600724064004f0862680037b0031d2160072a6f00f400aa015000bc805980aa002a25d30adae31800e614ee00e375dc00d6da4004b22c800dd46b001e523807000540088002d51933c51001af65a001e0ca4003a41e80200c7b003d403a006441440053ec68010f38d0014a88100d20c340031184800601b85ac00338be8002680d000cd70053978033000f20029ce7b0fb9e4e51d53c8d001f313e00808a7400134ae01d0059ee00e72e0046002580b000cb802000de03e00,
0x400051278001005202200,
0x146ad62e400f0996801dfb1b0011b6ca00248c940038c2c800a435b0013f0320027815a8aa99bd8018ec88a3da237807a003780f801c7519b5b6100121,
0x514b58350022b65a0077e0ea8c5a98d8008dba4a3069755460d6d94004919280071b5b0013f03200278dec00c746f01f0036100121,
0x134400977006a92ae0069aa9461aae928c1a4ba015802a500350,
0x400e20862680010ae006aab187dacea28ada9c4514b135900117652001cac24002f40d802049340290006a000d653b8028d5951936550a32d42b006400164005202b5155348cc3da391187b446fc01021d0403b43808076017e0080f26c00dba4f70053d40a34d03300680026400529c7519b5baee006b2a20080cecb801b0886104b930c21972098112e97a8f25e2f7004b9780330064100e901e201a203f800e1423001c48b20037d154006e228800d8c41001a1338078005700e800b8011800de03e00a02004085d00ac0152801a82a9000615120006eab4001a03a80202a8d0003b12c0580065c010008e01c0013c03900812002c1064005c606800b2c050015c83a002ed054005b40e80191411001698c6003991ac007963d801ea03d00401,
0x4d00021e0071042b801aaac61f6b3a8a2b6a711452c4d640045d9480072b09000bd036008124d00a4001a80051af2a327c7e5c00f84430825c98610cb904c0897aa1469a853b8028dd0519b43e0a2b788b200375154006d688519621580320070100ec0f0201dc228402ca0590014817e0080e15a8aa9e4d801b749ee00a73300680026400529c7519b5baee006b2b8074005c008c01448001bd0100204542000acab4001a1468001d91c0380027807201024005820c800b8c1d0017682a002da07400c8a08800b483d0040191a003e62580b000cb80200321000df6c200240d0201d404f802050de03e008bdc012e5e00cc00ba0158007500405,
0x2680010b0039529dc0146da4004a4ac8009b83900134,
0x10004252e000a20d80a4009b7002eb750040c21e00724d94004908c018000190013c2a98554ea7a8ea9dbd8018ec9ee00a7378bd801164006fccc2fa0019f0040b2b8074005c008c00ba0158007500405238070004f00e4020c800b8c1d0017682a002da07400c8a08800b483d0040191a003e62580b000cb80200178033006c200240d0201d404f802050de03e00,
0x1c014e6600d0024e800fc099002200a40440054c01034bc0198059ee00e72e0046002580b000cb8020009f0040a,
0xc8002c800a895ae00ab75dc00d6540088002b51553851001f893dc014e5e400501bd8018ecaca39ab37807a0129400dbc5e402c81980340033a0038b094005fe50515d4442a23986b20023626201a621040344319000d20f60081d2020128246800f989f0040a8c600399074005da35800f2c150016d07a008031ec00f500e8019115c03a00822002d25c008c006f01f002ad000680ea0080aa34000ec4b0160019700400,
0x20029426c01021c7519b5b21000df,
0x400ad99f515b7cc8806b273a0029e0ea8c56cac0190031d000d7136006689b4000902c80096852022002a5c00d6efb801bc6f01f00118030006ca0024ad14004100c8009e37b0031d68100aa02e80d401d6802083a0a336870200286a8400158de2fa802ad0006851a00076aa400185448001baa500350,
0xa29a6922007980d20155a4d801b7150022000ad4554f074005e20c800b9051001f891a003e70340058e04800af89e03c0033e00822dbb0b1edd68020849ee00a76b60027ee828cda1b080090178033007ddc00f65700e800b8011800de03e00542000aca9400d415480030a890003755a000d01d401015468001db8100143330b5800d02015405d01a8009602c0032e00800dec00c74de2fa801bb0040f,
0xec003e800ad17ee006380d831125313400087801c44270036f215c01755628e75a5351cd5ce8a39ba,
0x70054938031002509a2000e400870977002ad76e00dd,
0x200084a5c001441b0148013700414261842aea7b0d59ca770031b5ee005773dc00ce4f30e68e4751dd597c03b0094a006df21400da83e403a54250017c80a002b120201a805d01a804aee00ab2b006400164003ad9761ab5baee006b,
0x7002e934029006ea002680d2015581d8008c856a2abe6b6008273a28e6ea3c800f193c0390007a0082b2bb802adaa8008a550a32d46a20021c5600c8019580076859000eb65d86ad6ebb801ad468001db450010468100aa02e80d4027d7005f11803000,
0x28c74c1c4035554ec22d7a89479a31328f24e5551d5751d00210a0a0040b0340058a5d51e5f07e03b005f20016e5fb8019d5c8003bb9cc356753200094a7400139268000a052022002a60082d1c4007627051e5c540a3cd08a2003626700f000ae01d00411001692e00460140400811708004b2c10007b55a000d0ba4002796480041a8900037abdc01ae5d00ac003a802029985ac0068a00208d02015427d7005f1180300003200278dec00c74de2fa8031d000d694100d502e80d401c661ab1b0d000c33760081ea34000ec4b01600197004008620032108201a203d802090de03e00,
0x1480136e005d06900aacdd4004d9ad801cb364807592198315607a8e2ac8e61c5597cc3bab0fd477572bb802acac0190048d001f3,
0xc1a5c6e60027ad8288d601c40353321000de,
0x100418951473544f00e4001e403ad07ea3bab95dc0156dac004f8ac019000590041929dc01c65400880028800fc49ac35e66a100aa927b0d79ecd801c1856a2ae7a3987d8f4630fb1ac661f71c1d00178832002e5234007ce06800b1c090015f13e0082ee330d58e504035431d000d6632001a4c340030c3d8020937b0031d68100aa06f17d400cc2d6000ba035003760081eab4001a1548003097402b000ea0080a3780f802cf70073970023005120006ea34000ec4b0160019700400,
0x800a8856a2aa70b40640127b8029cad700159980340013200294e3a8cdacbc019803aee006b,
0x400e28946089792cc192f2098105e433060bc846081794cc1a2fa8100ba0ad4001c55c8003b29d000522a8054002ea8d5ac2a800a8b2d000eb0b40640056b800ad5f700179340290006a00790ebb801acba015802a500350552000c2a24000dd568003428d0003b,
0x188013ae0039072001c04a1344019360ca592ee00d5aa9869aa5600c800a770031d150020d0b2001d65f4006783f800ceb2ea2b6b876007e8e3400529c4800a389a0340033600838c340030c3d8020daad000685ca001325d00ac009a01480035003c8278072002f80f4024661ed19bf0032723807000a34000ee06800b2c050015c03a006440f401005d77003599c03c00,
0xec00bf7003387c8076873946acee8c00d845c402ec3a6a296bac5475b837a8fb719680077b710012f64a001c15cc00de58e801f003a03100275c013b1e40078e3a800edc71001d48c100b30a74001343b8020ebaee006b2b8074005c008c004b016002c50035532e008004d00a4001a801e419c03c008aa0036b144006c60c800b8c1d0017682a002db044005a41e802008be03d0037e0064e4700e0000e801911dd0041a,
0x20183c1d0188001a030000b4064004eb800f48d7001f15ae003b47d4565ebd4002b17c8005a2eca2b3b,
0x20068a26c00e783b8020f87a033002f5c016f0fa88e7e6e51e5babea233f5aa0011cb640024e4e61ed3acd003568b94792eb730b0dd4a800222990004a53a0009c9b400091268000a25d004060a40440054c010785f01e8041d0017637e0064e4f00e4020a800b691c0380007a0080207400c8a3f7004f95c03a00822002d25c008c016480041a890003712c0580065c010017f7001f9dd0041a,
0x1000eb0b406400cbb0d5acad70015baee006b,
0x6400164004b4ad7001db6ec357b5d9452769b40009029011001530042155a000d0b9400265f77003d835003c8,
0x1d8017ee00670fa0043ee74005383d0198017b003c60ee008446616b000dd8021019c03c002b80740167b8039cb8011802c50035551a000762580b000cb802001dd0041a,
0x3000032001ca46b800e99560c259084d0002b00640043c00e202c80075d58c34d629dc01c6cba8adae8c51d6358d0021e71a00295424008218c8006930d000c3134068001ec0106ccd8020e3aee006b2b8074005c008c0246800f9c1d0017881a002c627c0108cce2f600459001ba8a20035f102016405f01e801bf003272380700007400c88ee8020d03d004012e805600ab4001a1468001dae90009e59200106a24000dc4b0160019700400,
0x10041f0f406600afa88cfd6a800472d9000932f5c014e6600d00166801ab2dcc2c3752a00088a64001294e8002749d001f8132004409b400091268000a25d004060a40440054c01090ae01d0059ee00e72e004600b240020d448001b89602c0032e00800bfb800fcee8020d09f004232380700007400c889e01c8003d00401,
0x198017b003c60f20040a6600d0003f01d800990020ba0d4758a5fb8019e8751d63d16a35e573946acf47a8d79c5c402ec562a3adc6e20025ec540032ecb618f3d730037963a007c00e80c4009d7004ec79001e38ea003b71c4007524e51d53c94a3aa58c100b30a74001354a8002187700425338bd8002f80f400df8019391c0380007a0080207400c8acf7007397002300268052000d400f20ee8020d48d001f390a003dc27c0108c4b0160019700400,
0x2007284f00e4008e01c0003d001d303a003a51ca8cf72b9801c2904c083b5ddc00765600c802a851f6a058806241ba00798dc4004c94980025c92a29a66a100aa8a6c00d3a4d801b7056a2aa753d4754f27b8029db080090178033002e0046004d00a4001a801e448d001f3832002e50240057e0e800bc40d0016313e00846d02015405d01a802e50009955a000d0ba4002796480041a89000378a200365044005a4de2f60019f00422330b58006ec01098ee8020d28d0003b12c05800b1400d54ae01d0019700400,
0x7001d11c03800231861aa07400606ab7006ac2ac188b2109a0004b13440087801c414ee00e3ab1879ad5430f352c661af1d190020ea2200419434008283f51dd5c2ea2bab255c00732bb802acac01900359001190b100c58d42015515980053857000aa5e6006b4bdb800f49c01880039001346edc00ba4d00a4001a801e40ba035002e805600b940026556800342e90009e59200106a24000dcde2f60019f00422330b5800a34000ec4b016002c500355,
0x4003859351f648dc806ac0b40640149a8c72e59801b895ae00aba5d86bd72db802b65661cd59380310085a003172928aea41c8010e4350019484a002f84c1784001f01c8013f004280f60084f6bb803acb801180576e00dd268052000d400f2206800b1c8d001f390a003dc2e80d4015680034455001b933e008446616b000dd802131dd0041a51a000762580b00162801aa997004002b807401054005ba02800ad89f00423,
0x3800ecac019002eca293b0b20063c9b400090290110015300429378bd80067c01089728004c95c03a0058a006aaa34000ec4b01600035003c83ba008346616b000dd8021319700400,
0x100ea60780e0001f01c8034ea235b23e007264fb80174de2f60036ea297b6f200282dd4004e8cf70033be4a34795ca001362640082cbe01d803a4c336954a0069e37a8fb1e8751d63b390010066a001f4cb4003c43e8010fb850014573a0029ca82018a18e8006b319000d262a00198c340030c3d0198017ae00a7a3d86bcf2728ea9d4e800268770042a330b58002e80d400dd8021341d0017891a003e70340058c4f802119340290006a00790774010684b0160019700400b3dc01ce5c008c01f77003d95c03a00,
0x33000f100d105eb8025e11800e245ca3c97,
0x8006e31ea345761a00184d7b8015c2d019001bc03d002b5c0156540088005e402c84ad001fe0a2003fe974000665f7005799803400,
0x540015400544ab7002585b003c265a0077ed94004919280071b1b0011b03200278d6c00e59bd8018e9bc03d0017900ee02ea8d5c1d770035bc2e00702a0044004230423c94608c7904c088f2598331e4330623ca660d478510019f87dc011eb04001e8ca016000950042d3300680026201a4221800e117c03b000fa0038117b8025db080090321000df2f0066005700e8008e01c0013c0390085a00310d0201d40ce800e2c208048886a0032f094005fa1c800ce4290018313e0085918c0073235800f2c7b003d483a002ed054005b40e801914110016907a008023780f8012e8000c8730042b,
0xe00702118211e4a30463c826044792cc198f2198311e53306a3de0403b843ee008f17c07a006500b000df7002b8950042d3300680110c00708be01d80098806980fa00432d74004743d802174390019c86a0032f0b40062214800c1c250017e13e0085918c007320e800bb13c039008d6003cb054005b48e01c0003d004018f6007a807400c88ae01d00411001694ba000321cc010ac6f01f0055ee00d7,
0x6163dbad004106da00822e828cda1f77003daa10005654a006a0e040050cde2fa8009602c00,
0x3b002fdc00ae1f400865ae8008ed5ee00d7,
0x802182a90005f55a000c82580b000ae01d0007900431378bea006ec010bcba015800730042b,
0x20077ed940049d8d8008d899000ec,
0x4004044d8019a052022002a6005f0cfb8013cca8021915c03a0065a00866c9400391828005e0190013c6b60027e1e4010c5bd8018e9bc5f5003760085e5d00ac006f01f000730042b,
0x400f301a402ab150022009258234c4ab803e42b51553c89001f091a003e6144007fd568003249ac2cb6bc9859f327b0b2dc4b016000730042b97dc015f074005e206800b1cdb00375,
0x1c01d76b30fbaca8011003ad00410552000bf2b4007f828800ffaad00064,
0x5155e854805449edc017ac4c003518d8006c139003e0072001eac7a8cd3d9b608a7a3d0000f255c01f37928b3e6725165c8950043667d4759f4fb8033cca8021ad64a33d9b4986bd31d4007862e61e4bc59001bfa89879a32928aea5b08009034500104a5987d974930fb2632800e54350019783a002f1064005ca8251860c850036a97dc015ed0201d4216800c44250017e81a002c70240057e02800ad9985f40013c0780067c010d19680219cdee00b764a001c8d6c004fdd0519b4178033000f200862c14002f00c8009e37b0031d90100d406f17d401c0800a18ba035003760085ea9400d41508002b17402b004ba000321cc010ac6f01f0050100204,
0xa3aa793dc014f234007ccb82b18009602c0053a0009a5e00cc003c801168730042b,
0x1000e6656001fc1680c8019d800a095ae00ab6f60063b2b28f6acde01e800bc80770785c00e0540088008460847928c118f2098111e4b30663c8660c4794cc1a8f0a20033f0fb8023cca8021c1980340013100d2110c007084f800ec463001cc85a00315074005d95680034c390019a278072011cc0078e35800f2c350019684a002ff054005b48e01c001770042f07a008031ec00f500e8019115c03a001bc07c00a34000e8be01d804210017b862003241f4008026f7005b978033000f20045a1cc010ac3b8021bc1100169,
0x2002a626c00cd02901100152e006b75986ad6ab400190ae01d0032d0043364a001c6064004f1908006fb5b0013f6f60063a1e4008b43b8021b9bc5f500376008723780f8003980215bbee006f,
0x20020226c00cd0290110033ee004f2a60078e6500b0004a8021d15c03a0065a00866c940038c0c8009e321000df6b60027edec00c743c8011687700437378bea006ec010e46f01f000730042b,
0x7005e938031009ea004040e201a881b514d183ea39a3916006d921400daa06800b1c050015b91d879662780f000cf8021dc80806a017406a006ec010e66751d5bcdee00b72f0066001e4008b56e8004a2cd0008551a000741dc010dc6f01f000730042b,
0x30887d1e80005a6d000240a40440054c00fd1c4514b1380807604fd4773f0e4006746f51f6b87d002196ba0023ac24002fc3d0198017ae0097abdc01aeab4001a0ba0158015c03a0051a006960d400f223f7004fc190017117c07a006fc00c9c8e01c001dd0043c8b94792f074005da0a800b681d00322822002d20f4010052e8000c8730042b,
0xe00b72f0066013730f6dc3c80116add000940ee0087b1728f25d2e8000c8730042b37e0064e4700e000ee8021e41d0017682a002da07400c8a08800b483d00401,
0x70015998034002b006400264008582c800a8d2ee00cb75dc00d65700e80039802159dd0043c,
0xd000cd700478990021787a0033e14808800a98021fd3ee00cf32805800252016402b5151b954c2a3788600352b7b800de25800de17c03b003398792f16a8e25c3e800e045ee00974ba00033074005da0a800b6c110016907a00802b328a4cd62801a9ac08073013e0087c2f80f400df8019391c0380003a0064493400054398021597402b0055a000d0a3400d2c1a801e41dd0043c,
0x1100152e006b0a2000deeb28d5ad5b51ab68b8805d076d858fa6717b0004b0160015c03a007edc00fa4f00e4005f01e801bf0032723807000ab4001a146801a5835003c83ba00878cb4003c58680061b35000fa62a00198dd4004e5aa80089542a38d1a8d473a753a8eb5dae8008ed5ee00d72e805600d34004301e80200b45001030f4066005ec01100398021581d00322,
0x1c01974b28fb2caa015000dc807600aa00288e0a8a5882d01900386a2963716006bc56b800edc7619b5aecc233b75dc00d65cc00fd4ae01d0042d0018859945266b1400d4d604039809f0043e17c07a006fc00c9c8e01c0001d0032249a0002a1cc010ad568003428d0034b06a00790774010f1848005fb2d000f161a001861e80cc00bd8022019500441,
0x3400335c011e2640085e1e800cfd3ee00cf,
0x100b802ea8d5ee8161e6836cc235b5d98467667c01108b9801fa950022000a20088665401106a151c68d46a39d3a9d475aecb4003c5ae8008eb4d0010c68a00206d0200d41868006187a033002f60088157b8035d568003417402b007ddc00f65700e80146801a583d0040159945266b1400d4d604039809f0043e17c07a006fc00c9c8e01c0001d0032206a00790774010f1268000a8730042b,
0x3b000fa004005fb800de6f7005b978033000f20045ab740025039802159dd0043c,
0x1000ec65d86ad62680d001d77003599b004212b8074001cc010ad568003428d0034b06a00790774010f0dd8022207500445,
0x10007812e006a8afb800bd638021115c03a000e600856a3400d2c1a801e41dd0043c376008881d401114290110015300446,
0x1458f6db30d16dd661ab58950015365a001d82680d000cd80223a6d000240a40440054c01119df70037beee007b2b8074001cc010ad568003428d0034b06a00790774010f0dd8022207500445,
0x28ead96c800484db003755a20011337b802dd4840312178033000b4064013230f2c83c8021895ae00ab912003e12b4007f8de2f6002c900083330b58002580b001448001c035003c83ba008785d00ac005d01a801bb004440ea0088b1730f25e0e800bc40d0016313c0780097400064398021599f00448,
0x38015cde01e8017c5e30017900e605cb8029d615111a49ca3aa75a587968a7400141ae51a2bc90a3aa452a00698c7400371484031230d000c20b40640056b802ac28800ff8990022390100941234007ce56800ff17402b0017406a006ec011103a80222daee00eb9a54536d36c00dd66f7005bc5cc3c9783a002f10340058d2e8000c8730042b8b20037f064005ca04800af89e03c0033e008900d400f20ee8021e4bee00af,
0x32000b100c4856b802ad4961ed24acc3dab822002d2ab4001a146801a5835003c83ba008782e80d400dd802220750044585a003102780f000cf802240730042b,
0x1500156e00cb0a900a894b28c32d898006a528a31ca032001a20e40032e9051f6431aa3ec662d47d8a37400f328d51a6b516a34d56c200242ab4001a146801a58ba03500376008881d401116104024442d001888aa00373054005ba02800ad99500449642001bf55a8cf763a800f0c350019784a002fd5db803749a0148055b0037e8f2003d50e40067214800c19bd0044b925459682540112a28800d9411001699a54536d36c00dd66f7005b978033008b98792f074005e206800b1a5d000190e600857164006fe0c800b94090015f13c0780067c011201a801e41dd0043c,
0x801c7910c203b261842765c308cec8660c1f904c083f2598327ebbb800ee88402e22dcc2a375f200166bd4002acac2d50005602a0017d47bd655b8032dd661ab5d2d0021665a001d826c01131748004fae50009a5994586625401128ae01d0024d000154ba000321cc010ad7f7001f934029002e805600a9400d415480030a890003855a000d0a3400d2c1a801e41dd0043c17406a006ec011103a8022289e03c0033e008916bb803acca8022497803300,
0x20171289518e305602a0017d47bd60e4003d4ab70065bacc356b66d4759b4b400859968007652500214a35869ad4db0d3744d01a0019b0044dab6006fd5db803749a014802ad0006851a006960d400f20ee8021e0ba03500376008881d4011162c800dfc1900172812002bf1d4007861a800cbc250017e8f2003d50e40067214800c189e03c000e60085667c01122d77007599500449,
0x10036e93d8355f2628a698a770039c910044b97dc015ef328a5cccc01a003c50036413200416f0201dc28761e69cacc3dab17c07a005f00ec006f51f6bd4ea3ad737e008621f400865ae8008eb4d0010c68a002061ec01138ae01d002ad0006851a006960d400f20ee8021e55ee00d72e8056001d40111616800c441900172812002bf1730f25e0e800bc40d0016313c0780097400064398021599f00448,
0x190015ae003b0b100c48bb400cd9498004415c03a0017406a006ec0111169801abad6a29375bd4567e9f30887d1e80005a6d000240a40440054c0113d7f7001f875004454ba000321cc010ac1a801e41dd0043c,
0x700579980340097a003fe264008b84b80228052022002a60089e2780f000cf802240730042b,
0x800ac85f00451,
0x800ae85f00451,
0x800b085f00451,
0x800bd05f00451,
0x800be85f00451,
0x800c105f00451,
0x800c385f00451,
0x32000b100d0856b802ae0961ed24acc3dab5220008215400982168022c05f00451,
0x20078416201a998d8008db650012417546ad00ec004f5ad8009f8190013c74600820dec00c74de8022cb71001336c2002422640052a4951cd338ea336b9354714eab4001a14e800292a90006153200098a34000ed448001b81d00322278072000f4010042a80130150022000a2005f6c840037d508002b2a500350662001e8c4201d106f01f0005f00451,
0x1900059002152b5c01174bb8032caa01500055002602a00440014400bec2f80228c2d00458,
0x1c00d657400799d68022d47b003d4338078011a40073ca801100051002fb12c0580065c0116c2f80228c2900457,
0x30ea90af8020e481001eb17c07a006fc00c9cee8022e19c03c0023807000a44001064951cd349aa38a753a000a4a34000ec0e801912990004c5120006e2580b000cb8022d855002602a00440014400bec1e8020085f00451,
0x10022b06c052000ec004f49b801ca37b0031d2380700007400c889e01c8003d00401,
0x134400977003292ae009972a006be4e40031d8a80065b05000b8338078004f00e4001e80200930c219b8ddc013719400726168022c42500456,
0x4d00021dc00ec42c00e19ec518bb568a31da,
0xa296370a006b6c340117d828005c03b00460268052000d4001ad59519b63d0c2c7429dc0146e0201d81c8403b248cc3da317c07a006fc01179d970036371001336a20021f5828d360826044d910c209b261843362640052a377004db8ea32672b00640016201a1209800c94330019a662001e90ea88a7988403a239f002568f6007a94830fb206f01f0017c03b003be0078c1f4007d83b8022ec9aa38a793dc014ec840037cbc0198019c03c008c2003891940072634800e791c0380003a006444f00e4001e8020095402a0053a000a4a34000ed6c80049a990004c5120006e2580b0002a80130150022000a2005f665c0116c2f80228c0d0045485a008b108401156148022bc2500456,
0x3b002fdc00ce1f40087dce800a759ee00e7,
0xe006773946ace5f00ec005c4035407c8076c94547354ecb801b05f51ed5cab00370209811364430826c98610cdcaee00ab8ddc01365600c8002c403464330019a8754453d1ec00f506f01f00465001c98d20039e4700e0000e8019113c0390007a008025500a8014e80029055002602a00440014400bed8e8006b2a9000615120006eab4001a03a8023107b0046133807800a34000ec4b016001970045b0be008a30b401162148022bc2500456,
0x32000b100c5e2ea8d5f1b88009795ae00ab03406000fcb0c5f81d018804acc3dab235c007c4eb800f55f700179bf003273ba008c6be4002d156800342f1000a55ea001581d4011883d80230ad90009353200098a34000ed448001bad1000895aa0011c2580b000cb8022da950034d5220008215400980ce01e00150022000a2005f64f00e4001e80200bfae007e2380700007400c8a168022c05f00451,
0x7003194cc1a8c2fa0032704201a102d51933c2100455,
0x400c74de01e803790013e17900b18164008882b01500156e00cb3280580025400529c780232b9f0025653a0009b6bb803ac6f01f0005f00451,
0x3d0017900ec86fc00c75c9801afb790013e62a0019ee5a8cdb42c801113b6c347d56a000e41580a8017a80055956e00cb5ca001346500b0004a800a538ea2b6b54a006a01d401199d770035c330019a2ba003cd0ea88a7a9661f65c7b003d41bc07c006700f00234800e7daee00eb2a00440014400bedfb7003e93c0390007a00802c14002ed968007830d000c46d200254d2400429848006009a03400336008c817c01146168022c42900457,
0x3801b0886104b904c08972618432eec28cdb22c800df455001b88bdc012eac201cb20e800b9c190016f82a002d65d17ac003f01d8017ee0067721464c8e728c99cce01e0013c0390007a008025e00cc014e800282950034c52100e482f80f400df8019391c0380003a006440d400f20ee80233b808046071a002942680d000cd8023205f00451,
0x801f031ea2a67275c006ae7b8019cbe01d8007c80728546000c04b1344016a800472aac3daa255c01b265b8032ca770071caaa33eab56007095928f364aa0150058cc3de3b1187bc54b400856928010985500222a1a004134240081c2d8023438d0014a7120028e6700f0009e01c8003d00401b5dc01d654008800288017d978033006ca0024ad1400419828005d89a03400336008c84d00a4001a801e42950034c52100e482f80f400df801939dd004672380700007400c8a148022b85f00451,
0x38019dce514b397c03b0072a006be1f201db1c8403b205f00451,
0x15000548058c2adc01970ca8fb329651f658dd0046aa654719aecc00d8e9b51e6ebb6a2c7d6ea0026ccd4003dd988007931d000db62a0019e6700f000a801100051002fb7edc00fa4f00e4001e80200b21000df64a001c8cb4003c186800623650012568a0020cc14002ec4d01a0019b0046417c07a006fc00c9c8e01c0001d00322aedc01ba4d00a4001a801e41dd0046732805800254011a6168022c05f00451,
0x7006595402a00a5a0042a1540088ad77007585f00451,
0x100c660680c0001d018802cea233b235c007c4eb800f57751e5d8baa35755f200168bd4002b256515d5aad000687ad456fb3bb802ec3a80235b75001366aa002285600c8002c802362d9000925aa0011a6500b0004a80234a990004b52a00698a4201c924661ed18be03d0051a006966fc00c9c1a801e41dd004676ca0024a4700e0000e80191150022000a2005f6fdb801f49e01c8003d0040168a0020cc14002ec4d01a0019b004642e0046010b4011602f80228c0d00454,
0xe00672f807600e728a99c3e800b4054805948258351914b06a70a770071d8cc3de317c07a006700f00230800e242100455,
0x515338548059673dc00cf16c0079cbe01d8007c8076c06e008d4c54003318e8006b05f00451,
0xec003e8010817ee0047a3dc018ec7400358ba0158007500462,
0xa237d769460daf530b1d55a80039b950035f52a00698ec4011bdc8403b22908072462a001981d401188b80118005f00451,
0x76001f4005a0bf801cb412c1a8c2189a00053b8038c857005d58ca3de39d147b742f4011c574800501970047023006000064004f1bd8018e9bd0046e2b00640016201a7219800cd473001e38754453d4330fb0e3d801ea0de03e008d20039e4700e0000e80191150022000a2005f6fdb801f49e01c8003d0040161a00188c7400359aa8008b315000cc6b200238c6400348ba0158038d0014a1340680066c011915480030a89000370ea008c41ec011b4b80118019c03c00842008ab034011502f80228c2900457,
0xa3ee8741456d0374011aad161874b21000dd765862dd69b0c7ac1d0188011ae003e775868fc4eb800f57c8005baf5000af7f5c00fcad4001cd4a801a62b900075562000dca4201c901a801e405f00451,
0xec00bf7003387d00210739464cf47b8031c2c802361950047353a000a0a5400d3148403924acc3dab94987b532830f6a05f01e801bf0032706a00790774011c9568003438d0014a701008c0a34000ec8e01c0001d00322278072000f401006d770075950022000a2005f62680d000cd80232315000cc63a001ac5d00ac01508002b2a5003500ea008c41ec011b4b80118019c03c000be008a30b401162128022b42100455,
0x1c01724a1344009c0188012ee007529dc01860e4008adea801b295402a0006d452ccf428b1d02a402c23908076482587d894330fb0c6f01f00158032000b2008d86500b0002f80228c0d00454,
0x600046b800f80c4030d83a031005f2001629ba8a4ec9d7001e835003c83ba008eabd4002b978800532b500073736006c0ac4001b94a801a639ee00675dd47376a4201c928951ce317c03b009ddc01762f80f4028d51c6387d002102b0064013930f6e4df8023851ee00c70b2008d8b9400268ca016000950047454a006a05d00ac01aa8008b351001100ea008c4c74003598c80069315000cc622001921ec011b5868006209a03400336008c84f00e400a80110011c0380007a0080214400bec0e8019119c03c008ca003925c008c002f80228c2500456,
0x72004fb801741e403a313402900636001b00d4008adba8009a31ec3567075462cee530d595cf8012b29d0004d52a00086c54003380c8009e37b0031d378bea00c4201d106f01f0005f00451,
0x608b792ae00d9769454da5500a8009a614d5855001fd95d87dd6eb401041d2515b4ca4a2ba955a000d0aa400185d0515b42a5003500ea008ef5928c3659a8007b325000e370a006b8064004f242801b5331000f46f60063b20201a8188403a2560c3ed8378bea003780f80230800e2465001c977dc00de6700f000b80118038100143642001bea24000dd468001db610012068100aa02e80d400dd8023b42d004580be008a30940115a028022942100455,
0x2006f006a8c3040f51c60c0500452,
0x4038783e0390047d4669e0780e0009f7002eb3ee004f23e007266f00f4005e402e050300479a0d4658b054005ae8b61de687e03b00a6d479bade4004f8bf70033b75001386d200254cd4003ddce51933b550011463a001b6d24004299280072345001060b2008d8e34005298680062309000c060a001766516b0004d01a0019b003c653a0009a6700f000b8011800ba03500376008ec5e00cc02bb7006e9340290006a00790774011e2d77007585f00451,
0x2004380ea8c70c1f51ce1d050047961a00188c14002ec4d01a0019ae00ab2b00640143a8cf2c2c8010ad2ec35eba0100b812b30f6ac5f01e800ba03500b5dc01d703401152168022c05f00451,
0x100ba150c00e285f51ed3904c082f2198305e423040bc9660c97928c112f2998345f074005e55c8003b29d0005256a000e25500a8015f7001795f0042193dc014e154009805d01a8028d0003b268052000d400f22068022a05f00451,
0x403a781e0380007c0720047c00e4c6f51f6e93ee005d0fc076011d400775bc8009f375001362fdc008e57c00f1db4800953650012563a001b6cb4003c1a4800853450010667dc009e164011b18680062309000c060a001766516b0004d01a0019b0047c37a008f6ab4001a15480030aa5003502e8056001d4011eabb7006e9340290006a00790774011e2d77007599c03c008ca003925c008c00dd8023b178033005120006ea34000ec2f80228c2500456,
0x3803549660c9793402900aa987daaafa8c9bc1a80115b55001138aa0036eeb4010401d8009e8190013c2be00822ad4001cd56800342a900061741456d0a9400d40ba0158037b0031d6dd87db61d4011dcde2fa80445001a677dc00de6700f000b80118038100143642001bea24000dd468001dc6d001d153a0009ca5400111a880087371001300b2004375bb8036caa01500055002a20a40440054c011f5b0800903408055017406a006ec011d82f80228c0500452,
0x14796f274007dd6e5149b87e03b005a98446a5fb8019d62801a9b9d0014f58100c602680d000cd801e319c03c002e0046002e80d400dd8023b4dee00b74ba0080ca54001102901100035003c8,
0x147b4e2f2017420e800b9d430038a0fc076004b3064bc9460897904c082f2198305e423040bca660d1797ee002757dc005f27b8029c9a01480035003c8,
0x51f618dc806b061a0018943b0d34c4d01a0019b0048098545770ad4001cd5c8003baad000682e8056001d4011fe71514dd035003c83ba008fd3ac00dda777005d958032000b20043753a8cf6eb77006d95402a0052a00088a64001294e80027055002a28da003a3134006b429011001530047d51a000766700f00230800e2469001cf2e0046002e80d400dd8023b1780330081a008a817c01146148022bc2100455,
0x28c72c1c80115d2ee00cb06d453565500a8025770055855002602b006400164011b2168022c05f00451,
0x8006030b0010a1340680066c01209a58008d524a30c994945752d6c004fc0c8009e4850036a6f60063b20201a803a8023bd20c3ec8378bea003780f8005d01a80321000df0b2008d90940115a028022942100455,
0x2006f00680c0000f01c0011b002b623e00726cfb8013cde01e800bc805c0a06008f33228b2ca8351962c89001ef82a002d745b0ef343f01d80536a3cdd2fdc00cede4004f9ba8009db9ca32676d200254cd4003dd8e8006db8cc356369200214c94003918680062309000c060a001762680d000cd801e329d0004d892003562e80d400bc01980158032000b2008d8a3400d2ebb7006e9340290006a007907740120cca0160009500481376008ec5c008c00ce01e0040900453,
0x28fb0d86800620dc806a0135469b14828cf2241514d156300387a0100b8122c00db28751963904c082f2118205e4a3044bc5f51ed5c8ec3aa783a002f2ae4001d94e800292b5000712a8054012bb802ad5f7001795f0042193dc014e1540098230800e20ba035002f0066005600c8002c802361340290054a006a0aa400185448001c2ad0006851a006960d400f20ee802419bb004763380780147b8031cba01580075004843280580025401204b80118040d00454842008ab0240114e168022c05f00451,
0x403a781e0380007c0720047c00e4c9f7002e8dea3ec30fc07600de4004f9ba8009dd0ec3ac72fdc008e57c00f1db480095335000f763a001b6cb4003c1a480085325000e461a00188c2400301828005d89a034003360090acfb8013cde8023dd1ee00c755a000d05d00ac003a80242576e00dd51a006964d00a4001a801e41dd004830b2008d86700f000b8011801bb0047632805800254012042f80228c0d00454,
0x1c01724a30453e72515dcb2d000ee27006200cd4003d99280071cc4a2cb107100d44064004f242801b548aa2baa67dc009edec00c76404035007500477378bea003780f800ce01e00445001a68ca003925c008c005d01a801bb0047632805800cc4003c9908006fcab0037095d459773bb802ecac019000590021baddc01b65500a8002a8015146d001d10a40440054c012184a80240c0500452852008af0b4011602f80228c2500456,
0x40035c4d51a6c31ea3ec7a4147d9158c00e1c6e40350104c082f2118207e4a3044be8f70063c82a2ba85f200168ae4001dd56800342ed0033656a000e65d00ac020e800b9875003350fc0760127a8f2dcbf7001babea233f94545354b728a4dd6c800482990004b51a006964d00a4001a801e42fee003f3ba0090f2ac00dc2575165dceee00bb2b0064001640086eb77006dad50008c5a20010ea5400d35488002095402a000aa005451b4007452e80203052022002a60090cb1400d51608003d19402c0012a0090337b802dd908006f978033008c2003885c008c005d01a801bb00476842008ab0a40115e168022c05f00451,
0xe00b5270062004b30653e6a5155a838806a266a001ed154006e245515533308074c832002df054005ae4d51e5b1785f3000fc0760136b0eef99f515b797ee00675f200164e728a99d6c80048bbee006f63a001ad3128f2c642801b5480806a01bc07c002e80d40162801aacfae00be23006000064004f1bd8018eb8cc356351a00076c340030d745119d2a9000610ea008c4b240020d448001b89602c0032e008e06f17d400dd8023b07b004882e0046006700f0002f80228c0500452,
0x440014400a88a98013005f00451,
0x10048a0ae009126616b000cb802381bc5f500338078005c008c00dd8023b07b00488,
0x61ab3a9d0005073dc00cea5400d30be01d80290807240fa004202f80f4028f700639bf0047063a001ac5d00ac003a8023105f00451,
0x803c0a05479a01f80ec02a1801c517ee006729a000224b400040948000790d0000e2120001a41400031ce5153395402a0047d4545e154012295f70017b4080550330b58002580b000cb802462ad00066719452c64d00a4001a801e41dd0048b54a006a05d00ac01c2801ae8750046263a001acc340030d828005d07b0048817406a006ec011d8b80118019c03c00,
0x400938295112b50ca31c363a001b2c6400350aa015003488055207200456154007f44b01600036a29eb95d86bd665c0120ed77007597402b00a0946183404008118a8006731080744b49461d36830fba1d0515b438100143941457512928aea642801b5480806a017406a001d4011dcce01e0052cc3ecb65a00866c940038c0c8009e321000df6b60027edec00c74de2fa801bb004671bc07c001cc01236068022a05f0045185a008b10940115a028022942100455,
0x7006dd6ca34db2a80540026400bf42a8015146d001d10a40440054c0123a9661f65b2d0043364a001c6d6c004fc0c8009e37b0031d378bea006ec0119d908006f99c03c000e60091a3780f8002f80228c2d00458,
0x1454dae928ada59a8007bbb6c347d5ea00150152016102c4034e325000e27edc00fa0da8a59e09800b6c73001e3134068004f00e401ca801afb850035b82e002ece7b8019e3d801ea19b0046407a0080207400c89c8403b23808076083d4792e5f00ec00dc2fa800be03d008bd87dae1f400864df80218d5ee00d72e8056001d4008b5ae8008eb1d000d662a00198c14002e83d8024799c03c004ba000321cc012346f01f0005f00451,
0x4008542d0190052ea34db2b5c01375bb8036c4c800a915402a0012c0580015401228cb8022d85f00451,
0xa2cbb95a003fb3bb802ec2b01500158032002adc0196164011b0ca0160052cc3ecb12a002a4cb4003b04d01a0019b0049175dc00d657400798a80110047b003d40a2005f66700f00234800e7c6cc239b2e6009211328f24d268000a8730048d0be008a30b401162068022a42900457,
0x30eade66514d9adca2a3706900aa457b801ad6661619b4aa305375a002a4a34000eda7611adcc4c2cb112c05800dba8f36c4d51a6d996e00cbaddc01b65500a8002a800fecaec35ebb5dc01d66700f00222800d325d000198d9847365cc012422651e49a4d0001590a006d520201a805d01a804dee00b72f0066014b30fb2d9680219b25000e303200278c840037dad8009fb7b0031d378bea006ec012486f01f000730048d0be008a30b401162028022940d00454,
0x7006dd6ca34db2a80540026400bf42a80151052022002a6009274b30fb2d9680219b25000e36b60027ec840037cce01e000de03e008d9847365cc012422651e49a4d000150e60091a064004f1bd8018e9bc5f5003760092417c01146168022c40d00454,
0xac003a8011697700431,
0x1004950f6009286f17d400dd802490730048d,
0x4007003f01d8045ec3db72fdc006e1cc01234ee8024b4dee00b7,
0xe006b75a002a45730ea5c4d01a0045ee0097336008b65d00ac004b5161b994c2c370ea00128b7c0125d4e800282950034c52100e482f80f400df80193950022002380700014400bec0e8019119c03c004ba000331328f24d268000a8730048d06a00790774012582f80228c0d00454,
0x15801770047c0ea0078c6700f000ee8024b1bb0049855a000c8a9400165548002f8730048d,
0xc39b2996006e730201ac09f7002eccee00b31bd47dad56c00df9ba5112e94cc1a4f6b2002351e40079a2c800de9580320059200102cd4003ddb28009431d000db69200214cfb8013caf801e38590046c58100c601440054d9680076325000e261a00188c2400300ca2d60009a03400336009326f4011ed5680032449001ab8d20039eefb801bcce01e0044ca3c9349a0002a1cc01236bb7006e9340290006a00790774012585d01a801bb004982f00660103401152148022bc0900453,
0xa3ec361a0018837201a804d51a6c520a33c89054534558c00e1e8751963d00805c0916006d8413020bc8460817928c112fa3dc018e2fa8f6ae0e800bcc8ec3aa7572000ecad4001c54e8002915402a0055a000d0aa40018552801a817402b0095dc015657c00f264f700538550048a0ea0078cafb800bcce01e00461001c426805200a24000e146801a5835003c83ba0092c2e80d400dd8024c178033002b006400164011b0ca016000950049a81a008a9084011560480229c2d00458,
0x2001281dc001a16f8024baaf0047b0e60091aa3400d2ebb7006e9340290006a0079077401258dd8024c17803300,
0x400dca63514d9cc0806b099dc016637a8fb34a660d27c350019867dc009e57c00f1e9b51e6eb750013666a001eed94004a18e8006db2d000ec64a001c4c34003104d01a0019b0049b2b006400164011b0ca016000950049a338078011140069a2651e49a4d000150e60091b5db803749a01480035003c83ba0092c2e80d400dd8024c1780330037a009390940115a068022a40500452,
0x700559580320095947b56164008485e402e8522a3cd8a85467b158c00e1c94800079090000d20a00018d84004811f51517b408055055a000c91840071039802469340290006a007902e80d400dd8024c1780330057dc005e6700f000ee8024b15402a000aa009150b4011602f80228c2100455,
0xa3ec361a0018837201a804d51a68482a2ba8a86007154020170251514d5104c082f2198305e423040bc9660c97928c113f2998345e2fa8f6ae55801b82f5000ac572000eead4001cd765159daad000682e8056012bb802ac3a8019ad0ea33cb2b00640127a8f2de97700658590046c5b94586eb5400235665161999402c0012a0093ca74001494c800262950034d2a805400154012295f7001799c03c0088200342974000657f7001f9340290051200070a3400d2c1a801e41dd004969bdc016e2e80d400dd8024c178033004da0004c5cc01275268000a8730048d81a008a908401156148022bc2d00458,
0xa29b298100d6132c00dcc6f51f6eccee00b38ea003badd4004d8a660d27958032002be0078ed94004a18e8006db3ee004f0b2008d8cb4003b1928007130d000c4328b58002680d000cd8024f9bd0049c33807801124006ae32800e4c4ca3c9349a0002a1cc01236bb7006e9340290006a00790774012585d01a801bb004982f00660103401152128022b40900453,
0x51e5bc9d003355b94586e1da8acbc4a8003c25d000199bdc016e5e00cc011e800058730048d53a000a415400a882901100153004a051a006960d400f20ee8024b05f00451,
0x68002640053ccd70017896a2c3f73d466deaf4012853e6110fa3d0000b4da0004814808800a9802503bee006f338078001cc012357f7001f9dd00496,
0x28f34e8680104d4ee00d30b4064005500a800a660d1795ae00ab0aa00914afb800bcce01e0034d0010c2e8056012b30f6ad56800340750022d51a00696a74001414a801a62908072417c07a006fc012543d802510730048d06a00790774012582f80228c2d00458,
0x1c01966500b0029651f65895001462a80540037201d91c351532854805c4725452cce5a8a59c5d51ab3b9b0036073dc00cf44a8e718b82d18051aa38c72f6009300f4010040e8019119c03c0062a00198c64003498e8006b51ea3cd76ba0023a5f00ec003e8010cd5ee00d72e8056001d4008b54e800282950034c52100e482f80f400df8024a87b004a206a0079077401259968007609a03400336009461cc01236168022c05f00451,
0x8003c052a223457d464de162018d04b5163a2c08063075986ad6b4b0d5d1c861ab20ba0350037600948cb4003b04d01a0019b004a377dc00de6700f0018880064b510010d55a000d0a3400d2d48403920be03d0037e0092af4a8a5d9ed801b33dee00772f8076001f400866af7006b97402b000ea0045ad74004741a801e41dd004966b2002301ec01288398024685f00451,
0xd0004c800a999ae002f12d458e2af28acbdc2801aebc6a2a7547a000166ec00bec2a80151052022002a60094af5a8a5ddef7003ba9d000502f807600a5400d303e8010ca9080724abdc01ae2f80f400ba015801bf004950ea0045ad7400475aa800893450010360a001741ec012881a801e41dd004960e60091aefb801bcce01e0005f00451,
0x134400957006c92ee0065ac987db2e5400d7db280091b15000cb076008c04c30864e34800e6465001c788a0034b18201661c8403b244080590ac100bb0f4201dd08e01c0013c039001bc07c01034011502f8022889f004a6,
0x4004d01d8009eb76e005d6f60063a6f00f4005e8025393c03900,
0x40015d538003383602900,
0x801afb96e006562a001964b1344001d8023012ae0099261843275830fb6234800e6465001c788a0034b1820166220402c811c0380003a006444f00e4001e80200c0d00454,
0x2002680ec004f5bb7002eb7b0031d37807a002f4012a89c801f03d0a357463d46acee428d5905c80254135004a955d4775713a88e6e577005594ee00a38ddc0136dc4004c0ac01900361001206a100ea816201a1188403a2340807500ee008b43780f801cf700339dee0027826002da5f00ec020b800bb07d0017375dc00d6b640024e0f5155395cc3aa753a000a4a640013246800f9a8d0003b5120006eb44002244b0160013c0390032e008b60f4010040e8019149ee00a72f0066005c008c00aa01500291000410aa009150b4011602f8022889f004a6,
0x2008605730ea9d568003429d00052552000c3234007cd468001da890003712c058001d4011dccb8024189f004a6,
0x72004fb800f41e800e9939003e08e5469b8c7a8fb1c4c80105d30a32cc1b900d4143b8030e8f700638590046ca414679120a8a6897a8005719402c00a0100b815cc00e1645801b6095001f317d47b4e53400044828000648ec3aa786200323074005e55a8003997402b0047d4565ea74001409a0148015f003c90ea0078cafb800bc1a801e41dd004ac17406a006ec012ad4a801a695402a0093dc014e15401228b8011801780330013e0094d084011560480229c0d00454,
0x805c417c07a0144a8e314df8018e8baa357da2d4738e1580a801bc8009f3750013663a001b6c540033d7a80055d1ee00c72adc0196164011b1728004d19402c0012a0043d63a8afad52801a817402b000ea008cc57400756195114e460a23988e6003c710201a423d801ea0de03e00b5dc01d65c008c01828005db0d000c403a0064414400bedfb7003e93c0390007a0080227c0129a108022a85f00451,
0x1003e0275c006ac7a8a99c962688039ee0067255c01b35930d364be01d8015402a008ca0038e1f201ca02a800fcc60a2398545466d053b8038e51519f444080590701008c0e340052ac68010f580804e02e0046005e00cc0292519e4d0500206278072000f4010049a014803a2c3de8b45453d40d400f2294519e550900208b56007096bb803ae90519e4500804c05aa006aeb4201cd05f01e801bf003273ba0095cda4004b19480074b09000c06c9446b2c9400391a280083305000bba59467974340082c4d01a0019b004ad2380700007400c882f80228c210045513e0094d0b401162148022bc2500456,
0x56005db8031c3a402e651ca38c7a66007194628e718826041d910c203b26184276ba40027d725119cd10805c455a000c6bbb800ec5d51ab42a90006054a0069e5717a8002b0150031d000db632001aa5600c80150801f6956e00cb0b2008d86500b0004a80257ac50035358100e60e8b0f7a05f01e805a2a29ea268052006fc00c9c1a801e41dd004ae238070000f4010040e8019117002300642001becb4003c18680062528a33caa12004114828cf228040260364a235964a001c8d1400419828005db690012c652001d2c2400302d5801c252ca33cba1a004162680d000cd80256daee00eb13e0094d0b401162108022ac2900457,
0x1500055001fd2adc01972bb0d7acca2d6001bb004b0a59467974340082c4d01a0019b004adb5dc01d617c01146168022c09f004a6,
0x1480136e005d06a00456dd4004e01d8008cb55001136a100ea8d6c004fc0c8009e0de03e006f60072677c00c9c8e01c0001d00322278072000f4010042f8022889f004a6,
0xe00c72e8056014728e31c3a402e6518a39c6a654739d442017129d801bd8baa35690ac05400e9b0f7a6b461a6d2a50034f2adc0196ce4003f6d3514f5d24a33c9a5146794a8400fb696519e5b1d000db65a001e0c64003559480074b25000e406a007914140081a848010450d0020b61a00188c2400301828005d9dc5f40013406800164011b0cd8022d9945ec0017c07a006fc012c81e80200851002fb03a006456bb803ae34800e842500456852008af0b4011604f8025305f00451,
0x52004db801741a8011593c03900076002320f201d59ba8009ab71001326b60027e064004f1a8403aa37b0031d378bea003780f8002f8022889f004a6,
0x100394278072004700e0001e800b381d00166,
0x18714a47c00e524b51cd393c03900,
0x400e508e01c0013d0017703900e2f054005a81f8025b490a2aa48220096aa5400d342f8022889f004a6,
0x1c8003d0016a27dc006b05b0461c962688012ae00d9ac9879b34940084ca770051938031006ca0024816c004c0ac800988390012f0320025cdcc012dc826041ba5ec2c375bdc006e5f00ec003e800b9b610012083d4554ed0201542404025048d001f35b200126b5400238de2f60009602c0017406a004d00a4024f70053978033002a805400a640012d4880020a9d0005006a00790774012d0dd80259a950034d0aa00915034011502f8022889f004a6,
0x134400977003a92ae00c97a986aeb4928e325aa80088b25000e0076008c04f00e4008e01c0003d001d303a003a51ca8cb72b9801c2930c213320981066f428d1d16c800482d50035759200102b1400d4e90402e4560805d85a100e68b0201cc05d01a801340290051a00696164011b02f8022889f004a6,
0x400f358b8008ab69001296ae002700e4004d1b080090b21000df,
0x2002d505c005dc1f01c8013ee005d6ea009746f00f4005e8025cacea22375bdc006e5f00ec003e800b9876a2bab29dc014707a8aa9c28800fc48d001f32680520127b8029cbc0198029d0005006a00790774012d14a801a6b90a326452200082e040050e5770055958032000b2008d82640082e87519e5d2ee00cb2a8054001540122a168022c09f004a6,
0x134400977003a92ae00c97a986aeb4928e325aa80088b25000e0076008c04f00e4008e01c0003d001d303a003a51ca8cb72b9801c29310001e20a000355830f360be01d8025f00335a414679053b8028c3e800b9876a2ba8a0100b812330f68e0f61ed3c81001eb17c07a002e80d4009a0148028d0034b93dc014e5e00cc014e8002836100121642001bf28a8a6aa55801b84aee00ab2b006400b54002354a801a6bd0a2c746a20021e2640082e87519e5d2ee00cb2a805400c4400329c8519320590046c70200286b64002484a8025d995004b88d2003a0a640012c1a801e41dd004b437600966a44001042a802454210045581a008a90a40115c4f8025342d00458,
0x201a8241801b50dea3edd90d4554b1d40076a0a800b5496c39a707c072004fb80175ba8025d1bd004bc1320041743a8cf2e97700658590046c32a00970a74001414a801a695402a0093dc014e15401228bc019800ba03500aedc01ba4d00a4001a801e41dd004b437600967014011484f8025342d00458,
0x2003fa1580a8025761af5956e00cba59467974340082cca2d60009a034003360097a6ec012cccf80258daee00eb2e00460017c01146168022c09f004a6,
0x2003aa57c0107230511cc472a3edc3b807c01102016406e403ba0be03d007a6006cb5cc00de8df801c9bd6a2b7d7edc00fade400505ba8009d355001156e2002664f00e4008e01c000990021e07a0080207400c8ac7515f59b8c35eb672001fccd4003e19880079d2d00215652001ccc9400385908006f05a032002b5c01572b28aeae46800f9daee00eb62a001981d401188b80118007b004be842008aa17c011444f8025342d00458,
0x1003c83b8bea000dc01230df802381bb0045b32805800254012fcb80118007b004be,
0xc0008d801c88190013c2109a0005530a99dbd801c990f0039673dc00ce6f00f400be01d800bd0046f0fa002d0ecb801b20960d46110c2093209811264c30864e195114e469001cc892003531140069639800f1c608069888100d211ec00f506f01f0031d000d62e8056001d401188288011059ee00e771a002944700e0000e8019113c0390007a0080308401156068022a09f004a6,
0x7a002f4011ccdf801939dd004c189d447371bb0b2ee777005d958032000b20042a4f00e4008e01c0052ea2beb29dc01c72828aea252515d4caca2bab07a0080207400c8ac68010f3808046090100941214007ba46800f99b85ac0012c058016bb803ad8a8006631d000d60ea008c45c008c004d01a003590011c33600980c64003483d8025f42d004580be008a308401156128022b09f004a6,
0x800a389700475715454cd44a8e3142a402c34e4c3db9836002eb45a8e71c9e01c80036a29668ca0038e07400c881e403b3390807648c100d306e17d4006f01f0030d000c3632001a4d44004418880064b550011662a0019907a8cb1e868010589a0340033600980164011b1728004cac50035358100e602f80f400df8023839b0036073dc00ce5f00ec003e8010851ee00c732a009845d00ac003a802311700230063a001ac1ec012f82f8022889f004a6,
0x100c260e80c4000d0180013ae003d235c007c4f00e4008e01c0024f0002507a0080207400c89375149daf9000b137200918bbb800ec1a801e41dd004c35ea00158b94002657880052ad50035758a006a6b4201cd1604039815cc3ac72b0064002f80f4028f700638590046c37e008e06540130a868010589a03400336009805d00ac003a802311700230063a001ac1ec012f82f8022889f004a6,
0x1c01324a1344009c01880135004a925dc00ea53b8038c1c80097aaea3bab2f807600f530b1d6c661f71b730045e0fa0043ee540052dc6800a4904c089b0ed457571bb8026e5770055958032000b100d190cc0076639800f193c039008f6007a80f401006cf70073970023000f60097d1940072a34800e815402a000aa009146617d00246800f989602c006aa00226064004f1bd8018e9bc5ec0033e00988d4201d506f01f0042d0045813e0094c17c01146148022bc2500456,
0x1900059000e12b5c0156c9b0d5a65660cd5ba6c196b,
0x4006ce2b5155a83e039009ad87dea4fb801d6eb7007a92d004c675d477d65f00ec003e801084a50036f54a0069f47a8ab9e50403542a08062871986ac76330d78dea61aba8ba035003760098ad540044c0c8009e4c4c3cb16f60063b214007ba46800f9a8d0003b5aa0011c6f17b00162801aa89602c00b5dc01d767b8039cb80118050cc3ec361a001861ec012f9a8403aa0de03e0052a0069a15401228cc2fa0019f004c484a008ac27c012982f80228c0d00454,
0x7003a93c039002589a2000f400808be01d8014ee00c3255c01733db802f43e403a417402b009c9879724e00c40191800740748054a7a986aeab940025d6a80045038806aa656001dad540044c1b514d5cab003700320027929400dbe5770055b7b0031d94100d50cbb0fb2cac019001bc5f50017406a014bb8032c2c802361bb0045b32a0098e5500a8002a8024535080754a1987d866617d0006f01f001700230061a001861ec012f8cf8026242d0045884a008ac17c011444f8025340d00454,
0xe0008f8019381d00322,
0x8009a03a031006edc00ba4eb800f49a01480035003c8,
0x14777a1f4008367b7005ed16c35e5270062013528aad64a515528390021c8aa00367054005aacb61cf383e0390027e00994bd4002bd5a80038aa50034f54100c50e730d59c5d01a801bb004c998987963214007b8de2f6002c50035512c05800c740035abb7006e9340290053a000a4a3400d2c1a801e409f004a6,
0x1580074805c82edc018f48a8c3240c8009751ca32c7a4d46396dca8fb720e800bb8390021c8e2003a7054005aab9801c283e039002098107e4fc013297c5119f2f4a233d5b200120b5400d5e8651f61ad0807341b900d502fa8f6aa51514d51bcc3daa572000eaad4001c655801b82a900060562000d8a9400d3e5770055aa0806282b0064002e80d40297700658590046c376008b66540132caa015000550048ab3dc01ce5c008c01868006187b004be33e00988bfb800febb7006e9340290006a0079077401322128022b42d0045881a008a817c011444f8025342900457,
0x401324de2f6001b85ac00,
0x2018cc0d0180003a03100235c007c4eb800f57c80058af5000aa5e200148b9400d65704031c035003c82380700007400c889e01c8003d00401,
0x8007003a0310064d477924eb802669360ce59284d1000fa004204bb801d4a770071d1ec3de77a946aeb6328d78dce51ab38b9004ce59d4446eb7b800decf700739700230063a001ad194007289a014803550011662a001981ec012fa8280103158032000b2008d814400bec9e01c8003d0040191987b46a3400d2d6a801abad08073453a000a0a5400d3148403920be03d0037e009920d400f20bc619e5d2ee00cb2a80540065401334ee8026419f004c4a1a004162680d000cd8026642d0045813e0094c17c01146068022a42500456,
0x1c018f47400840ba2f58007e03b00,
0x10014e0ec05600e7b0f79cbb70063d1ca32c783a002ed054005b608402c2057004cf2fa009a02f80f400df8026483d0040103a0064567b8039cb80118007b004bea1a004162680d0002c80236195004cd3360099877401320cf8026209f004a6,
0x10013407406200ddb0d5f49d7001ebf6e007d,
0x4005aa0b800bb83e0390027e009a507b0f69d4e800282f4c1a3d5aa006aea5400d324f5197394ee00e35a100e68a4201c92c661ef18be03d00b3dc01ce5c008c0286801058590046c32a0099a67c01311c661ab1b0d000c351a006960d400f20ee802642e5003595c100c702e80d400dd8026887b004be1340680066c013302f8022889f004a6,
0x76001f400840bf7002ad1ee00c72e8056001d4001009626880292c1a2c255c017253b8038d595111e4e4a23b9989879636330d78c28801514a5001fa90a003d9234007c49c01880057000aa5e6006b40e4004d17b80265376e005d2e0046004d00a4001a801e43550011662a001994340082cac019000590046c32a0099a77401320cf802622a0806285ca006b2b82018e03d8025f2c50035358100c602e80d400dd8026889a03400336009986f40134c2f8022889f004a6,
0x28ef2190402a407d0021fa45465981d80ac0299518e7176e00c7a76007014728cb1e3c800f24390019b83a002ee0e40087238800e9c310018f82a002d40f80e4009f8026a0ba03500376009a2164011b0ca80266d00804c0a1a004162680d000cd80266576e00dd268052000d400f20ee8026419f004c40f60097d67b8039cb80118009f004a6,
0x1452eef7b801ddea61aba97c03b005aa006ae1f400865684039a55ee00d717c07a005d00ac00df8024a8750022d6ba0023ad54004482f8022889f004a6,
0x76005fb800dc3e801002dca2c3753a000a41dc001a04a80032055000634ba00032a3400d2c1a801e44dee00b7,
0x800fe85602a0095d86bd655b8032ed77007585f00451,
0x10037eab1465ad5228c74a3c800f2459001bb892003555028d3401c8010e471001d38a20035d1040068280402e003e0390017d47b564fb801765770055b75004ba3300680026400858ac0190052f004d80b2008d82e80d400de8023daad004d72f0066001e401358398026ad76e00dd268052000d400f22168022c09f004a6,
0xc8002c8010a95ae00aba5d86bd72b4007f8cc2d60009602c00b5dc01d61cc013542f8022889f004a6,
0x8024a9bc5f5000f60096877c01364ca8026d073004d5,
0xac003a402e61770038fa66007184b3064ec8660c1d904c083b221840764c3084ecb86119dd10a32c45d20013e2ea8d5a5728004d2eee003b82100b08ab40018d54800302a50034f74d452d65717a8002b015002a1003ed75d87bd655b8032e804026050d0020ba5a0042ccb4003b04a80111b25000e22b0064002680d0002c8023619b0045bb5dc01d64d00a4016651499ac50035358100e602f80f400df802649b9004db49a0002a1cc013541a801e409f004a6,
0x66005eb800dc3c4030797cc3bdaa91469a4da4004ac0d0180003a03100ad60070d4240081d948007311ae003e275c007a423040bd1f5151785a032005f200164bd4002a95c8003b15402a0057dc005e56b802ac2a80245449001a933006800ba400281728004dc408059013200446aa40017e56800ff2a50005955a000c86717b0004b01600197004dc5b94526eb5400d5d684039a0be03d0037e009920d400f22d770075a5d000190e6009aa4700e0000e8019113c0390007a008026e40136c2f8022889f004a6,
0x288a5229800eb410805840f900ef02f80f401f1801b39bf003937cd854fa1580a801bc8009f375001362adc0196da4004b1b28009444080690a5a0042cca40039d928007109a034000b2008d866c0116c398026a851002fb2380700007400c89fb7003e93c039001bc07c011cc0078e3d801ea1df004dd07a008026e40136c4f8025305f00451,
0x14452914c0075a20402c807c8077c17c07a006fc00e4df9801b4b79001416ea00274ce4003f99a8007c41080684652001ccc94003842d0190015ae00ab330068002640088e56800ff09602c0032e009bd1cc0078e3d801ea0de03e003be009bafdb801f49e01c8011c0380007a0080214400bec0e801911b9004db0e6009ab6bb803ac4f8025305f00451,
0x1100153004df,
0x80203153004df,
0x8000a053004e0,
0x80012053004e0,
0x200a402f80228853004e0,
0x4006902f80228853004e0,
0x4006b42f80228853004e0,
0x4007042f80228853004e0,
0x40072c2f80228853004e0,
0x4007442f80228853004e0,
0x400a882f80228853004e0,
0x400bec2f80228853004e0,
0x2012104f80253053004e0,
0x4005d04f80253053004e0,
0x4005b04f80253053004e0,
0x18452b054013b8a98026fc45004e5,
0x1500055004ea,
0x80020855004ea,
0x801a6855004ea,
0x1a801bb004eb,
0x18452854c0137e2080272411004ec,
0x7006d955004f0,
0x20043617c01144298027056f004f5,
0x1900059004f6,
0x80065059004f6,
0x7005d959004f7,
0x400dda3680274cef004f9,
0xe00372f006600b728a4dcbe01d80078806285aa006ae1f201ce1515119c2d08073458100e60b8b0f6e05f01e804e2a29ba06a00790974013845d8027989f004a60be008a31840139e34802744eb004fa,
0xc335b2f5c014ed328d14ccc01a0049d001f81320044025a8b0edb77002daeee003b55a000cc5717880152801a799f0047054100c50c340030ecf70073835003c84da009c693401388298027009f004a62aa009e0564013dca98026f8bb004f3,
0x10020ba1d869a62680d0004f8025344d004e6,
0x20042226a8d372b9801c2d1ee00c78e2003af4c30ef308260417d10a32c4572000eead4001ccba0158017ee003757d4467f402017003a8019aadca2c3717d47b4e254007e24f70053999004fda9d467b6cc4003d0bc01980079004fc2e004600bfb800fc9a014802990004b53a000a00d400f20de8027d853004e013e0094d144013d20880276059004f652a009e42ec013cd2e80270c1d004edade009eb1b4013a5888027c291004f1,
0x20099667c011883d0198017ae00a70ed45757274007e246800f9caec2cbb330b58002580b000cb8027f59ee00e72e004600154013aa168022c053004e013e0094d3bc013e636802749bb004eb,
0x51dde87c807589edc017ad8c004a49c018804d4a2cb507200456bd4002b84a800fc036a29e756a000e327b0d79eca801c1494a2aa56d60027ca9400d3e8e61f63d14c3ec5b21455c921400da9bd8018eaa08062863a001acc5400332c061af0480806a0a2187d886f17d4003d8025a501002041bc07c0077c013fecf700739700230013e0094d154013bc2980270055004ea376009d7054013b82c8027b41d004ed80a008a42ec013ce0880276311004f8,
0x40002c298027007300500,
0x18443e9b40138ca98026fa3d00501,
0x2003ff2fb802bc4b5161d999004fd55a009af53a8cf6cbc01980079004d65dd4547e0d400f217f7001f8730050013e0094c14c013813680271d6f004f58da009d26ec013ad3e80281055004ea,
0x4012d0dd802759df00503,
0x17d400dd802759df00503,
0x20092a1cc014003d802821bd00505]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolution : runProof base .empty 1 transcript = (0, 0) := by
  decide +kernel

end SlotProof

/- A five-clique through a degree-nine vertex forces a four-clique in its link
with just two paths joining its vertices. Alternating along the paths gives
a set independent in the link itself meeting all maximal link cliques. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Each edge of a link contributes at both ends. -/
private lemma nineEven61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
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

private lemma nineStar61 (J R : SimpleGraph (Fin n)) (x : Fin n)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (A : Finset (Fin n))
    (adj : ∀ u ∈ A, J.Adj x u) (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ R.Adj u v) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ a ∉ ({x} : Finset (Fin n)), ∀ b ∉ ({x} : Finset (Fin n)), R.Adj a b → F.Adj a b) ∧
      (∀ a ∈ A, F.Adj x a) := by
  let F : SimpleGraph (Fin n) := {
    Adj a b := if a = x then b ∈ A else if b = x then a ∈ A else R.Adj a b
    symm := ⟨by
      intro a b h
      by_cases ax : a = x <;> by_cases bx : b = x <;>
        simp only [ax,bx,if_pos,if_neg,not_false_eq_true] at h ⊢
      · exact h
      · exact h
      · exact h
      exact h.symm⟩
    loopless := ⟨by
      intro a h
      by_cases ax : a = x
      · subst a
        exact J.irrefl (adj _ (by simpa using h))
      simp [ax] at h⟩ }
  have old (a b) (ax : a ≠ x) (bx : b ≠ x) : F.Adj a b ↔ R.Adj a b := by simp [F,ax,bx]
  have new (a) : F.Adj x a ↔ a ∈ A := by simp [F]
  have no (a b) (xa : F.Adj x a) (xb : F.Adj x b) (ab : F.Adj a b) : False :=
    ind a ((new _).mp xa) b ((new _).mp xb) ((old a b xa.ne.symm xb.ne.symm).mp ab)
  refine ⟨F,?_,?_,?_,fun a ha => (new a).mpr ha⟩
  · intro a b e
    by_cases ax : a = x
    · subst a
      exact adj _ ((new _).mp e)
    by_cases bx : b = x
    · subst b
      exact (adj _ ((new _).mp e.symm)).symm
    exact sub ((old _ _ ax bx).mp e)
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ax : a = x
    · subst a
      exact no b c ab ac bc
    by_cases bx : b = x
    · subst b
      exact no a c ab.symm bc ac
    by_cases cx : c = x
    · subst c
      exact no a b ac.symm bc.symm ab
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨(old _ _ ax bx).mp ab,(old _ _ ax cx).mp ac,(old _ _ bx cx).mp bc⟩)
  intro a ha b hb
  exact (old a b (by simpa using ha) (by simpa using hb)).mpr


private structure NineLink (J : SimpleGraph (Fin n)) (A U : Finset (Fin n)) : Prop where
  size : A.card = 9
  four : U.card = 4
  sub : U ⊆ A
  cl : J.IsClique (U : Set (Fin n))
  bound : (∑ y ∈ A, (A.filter (J.Adj y)).card) ≤ 27
  sep : ∀ y ∈ A, ∃ a ∈ A, ∃ b ∈ A, J.Adj y a ∧ J.Adj y b ∧ a ≠ b ∧ ¬J.Adj a b

variable {J : SimpleGraph (Fin n)} {A U : Finset (Fin n)}

private lemma NineLink.slot (H : NineLink J A U) (y) (hy : y ∈ A) :
    ∃ z ∈ A \ U, J.Adj y z := by
  obtain ⟨a,ha,b,hb,ya,yb,ne,no⟩ := H.sep y hy
  by_cases i : a ∈ U
  · exact ⟨b,mem_sdiff.mpr ⟨hb,fun j => no (H.cl i j ne)⟩,yb⟩
  exact ⟨a,mem_sdiff.mpr ⟨ha,i⟩,ya⟩

private lemma NineLink.contacts (H : NineLink J A U) (u) (hu : u ∈ U) :
    (A.filter (J.Adj u)).card = (U.card - 1) + ((A \ U).filter (J.Adj u)).card := by
  have eq : A.filter (J.Adj u) = (U.erase u) ∪ ((A \ U).filter (J.Adj u)) := by
    ext w
    by_cases i : w ∈ U
    · have iff : J.Adj u w ↔ w ≠ u := ⟨fun e => e.ne.symm,fun e => H.cl hu i e.symm⟩
      simp [i,H.sub i,iff]
    simp [i]
  have dis : Disjoint (U.erase u) ((A \ U).filter (J.Adj u)) := by
    apply Finset.disjoint_left.mpr
    intro w hw h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_of_mem_erase hw)
  rw [eq,card_union_of_disjoint dis,card_erase_of_mem hu]

/-- Separation bounds each of the four internal degrees below by four. The
five exterior degrees are at least two. Evenness forces every lower bound. -/
private lemma NineLink.tight (H : NineLink J A U) (y) (hy : y ∈ A) :
    (A.filter (J.Adj y)).card = if y ∈ U then 4 else 2 := by
  let d := fun w => (A.filter (J.Adj w)).card
  let l := fun w => if w ∈ U then 4 else 2
  have cost : (∑ w ∈ A, l w) = 26 := by
    rw [← sum_sdiff H.sub]
    have l1 : (∑ w ∈ A \ U, l w) = ∑ _ ∈ A \ U, 2 := by
      exact sum_congr rfl fun _ hw => if_neg (mem_sdiff.mp hw).2
    have l2 : (∑ w ∈ U, l w) = ∑ _ ∈ U, 4 := by
      exact sum_congr rfl fun _ hw => if_pos hw
    rw [l1,l2]
    simp [card_sdiff_of_subset H.sub,H.size,H.four]
  have low (w) (hw : w ∈ A) : l w ≤ d w := by
    unfold d l
    split
    next h =>
      obtain ⟨z,hz,wz⟩ := H.slot w hw
      have pos : 0 < ((A \ U).filter (J.Adj w)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,wz⟩⟩
      rw [H.contacts w h,H.four]
      omega
    obtain ⟨a,ha,b,hb,wa,wb,ne,_⟩ := H.sep w hw
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,wa⟩,b,mem_filter.mpr ⟨hb,wb⟩,ne⟩
  change d y = l y
  by_contra ne
  have gt := sum_lt_sum low ⟨y,hy,lt_of_le_of_ne (low _ hy) (Ne.symm ne)⟩
  obtain ⟨k,hk⟩ := nineEven61 J A
  have le := H.bound
  unfold d at gt
  omega

private lemma NineLink.inward (H : NineLink J A U) (z) (hz : z ∈ A \ U) (a b)
    (ha : a ∈ U) (hb : b ∈ U) (za : J.Adj z a) (zb : J.Adj z b) : a = b := by
  by_contra ne
  obtain ⟨c,hc,zc⟩ := H.slot z (mem_sdiff.mp hz).1
  have ca : c ≠ a := fun e => (mem_sdiff.mp hc).2 (e.symm ▸ ha)
  have cb : c ≠ b := fun e => (mem_sdiff.mp hc).2 (e.symm ▸ hb)
  have inc : ({c,a,b} : Finset (Fin n)) ⊆ A.filter (J.Adj z) :=
    insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,zc⟩)
      (insert_subset (mem_filter.mpr ⟨H.sub ha,za⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨H.sub hb,zb⟩)))
  have le := card_le_card inc
  rw [card_insert_of_notMem (show c ∉ ({a,b} : Finset _) by simp [ca,cb]),card_pair ne,
    H.tight _ (mem_sdiff.mp hz).1,if_neg (mem_sdiff.mp hz).2] at le
  omega

private lemma NineLink.unique (H : NineLink J A U) (a) (ha : a ∈ U) (u v)
    (hu : u ∈ A \ U) (hv : v ∈ A \ U) (au : J.Adj a u) (av : J.Adj a v) : u = v := by
  have one : ((A \ U).filter (J.Adj a)).card ≤ 1 := by
    have eq := H.contacts a ha
    rw [H.tight _ (H.sub ha),if_pos ha,H.four] at eq
    omega
  exact card_le_one.mp one u (mem_filter.mpr ⟨hu,au⟩) v (mem_filter.mpr ⟨hv,av⟩)

/-- The unique unmatched exterior vertex. -/
private lemma NineLink.centre (H : NineLink J A U) :
    ∃ z ∈ A \ U, (∀ u ∈ U, ¬J.Adj z u) ∧
      ∀ a ∈ A \ U, a ≠ z → ∃ u ∈ U, J.Adj a u := by
  have slot (a) (h : a ∈ U) := H.slot a (H.sub h)
  choose! f hf hit using slot
  have sub : U.image f ⊆ A \ U := image_subset_iff.mpr hf
  have inj : Set.InjOn f (U : Set (Fin n)) := by
    intro a ha b hb eq
    exact H.inward (f b) (hf _ hb) _ _ ha hb (eq ▸ (hit _ ha).symm) (hit _ hb).symm
  have size : ((A \ U) \ U.image f).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_of_injOn inj,card_sdiff_of_subset H.sub,H.size,H.four]
  obtain ⟨z,eq⟩ := card_eq_one.mp size
  have ⟨hz,no⟩ := mem_sdiff.mp (show z ∈ (A \ U) \ U.image f by simp [eq])
  refine ⟨z,hz,?_,?_⟩
  · intro a ha za
    exact no (mem_image.mpr ⟨a,ha,H.unique a ha _ _ (hf _ ha) hz (hit _ ha) za.symm⟩)
  intro a ha az
  have i : a ∈ U.image f := by
    by_contra absent
    have m : a ∈ (A \ U) \ U.image f := mem_sdiff.mpr ⟨ha,absent⟩
    exact az (mem_singleton.mp (eq ▸ m))
  obtain ⟨u,hu,rfl⟩ := mem_image.mp i
  exact ⟨u,hu,(hit _ hu).symm⟩

/-- Outside the four-clique there is a three-vertex path centred at z and a
remaining edge. Omit z and one endpoint c of that edge. Take every other
exterior vertex and the unique internal neighbour of c. -/
private lemma NineLink.select (H : NineLink J A U) :
    ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, ¬J.Adj a b) ∧ (∃ u ∈ U, u ∈ S) ∧
      ∀ a ∈ A \ U, a ∉ S → ∀ b ∈ A, J.Adj a b → b ∈ S := by
  let E := A \ U
  obtain ⟨z,hz,none,touch⟩ := H.centre
  let N := A.filter (J.Adj z)
  have sub : N ⊆ E := by
    intro a ha
    obtain ⟨i,za⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨i,fun j => none a j za⟩
  have two : N.card = 2 :=
    (H.tight _ (mem_sdiff.mp hz).1).trans (if_neg (mem_sdiff.mp hz).2)
  let L := (E \ N).erase z
  have size : L.card = 2 := by
    have iz : z ∈ E \ N := mem_sdiff.mpr ⟨hz,fun h => J.irrefl (mem_filter.mp h).2⟩
    unfold L
    rw [card_erase_of_mem iz,card_sdiff_of_subset sub,two]
    unfold E
    rw [card_sdiff_of_subset H.sub,H.size,H.four]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨cz,hc'⟩ := mem_erase.mp hc
  obtain ⟨ec,cn⟩ := mem_sdiff.mp hc'
  have zc : ¬ J.Adj z c := fun e => cn (mem_filter.mpr ⟨(mem_sdiff.mp ec).1,e⟩)
  obtain ⟨u,hu,cu⟩ := touch c ec cz
  let W := (E.erase z).erase c
  have casesW (a) (ha : a ∈ W) : a ≠ c ∧ a ≠ z ∧ a ∈ E :=
    ⟨(mem_erase.mp ha).1,mem_erase.mp (mem_of_mem_erase ha)⟩
  have absent (a) (ha : a ∈ W) : ¬ J.Adj u a :=
    fun e => (casesW _ ha).1 (H.unique u hu _ _ (casesW _ ha).2.2 ec e cu.symm)
  have loose (a) (ha : a ∈ W) (b) (hb : b ∈ W) (ab : J.Adj a b) :
      a ∈ L.erase c := by
    obtain ⟨ac,az,ea⟩ := casesW a ha
    obtain ⟨_,bz,eb⟩ := casesW b hb
    obtain ⟨v,hv,av⟩ := touch _ ea az
    let P := A.filter (J.Adj a)
    have j : v ∈ P := mem_filter.mpr ⟨H.sub hv,av⟩
    have k : (P.erase v).card ≤ 1 := by
      rw [card_erase_of_mem j]
      unfold P
      rw [H.tight a (mem_sdiff.mp ea).1,if_neg (mem_sdiff.mp ea).2]
    have ext (w) (ew : w ∈ E) (aw : J.Adj a w) : w ∈ P.erase v :=
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp ew).2 (e.symm ▸ hv),
        mem_filter.mpr ⟨(mem_sdiff.mp ew).1,aw⟩⟩
    refine mem_erase.mpr ⟨ac,mem_erase.mpr ⟨az,mem_sdiff.mpr ⟨ea,?_⟩⟩⟩
    intro i
    exact bz (card_le_one.mp k _ (ext b eb ab) _ (ext z hz (mem_filter.mp i).2.symm))
  have avoid (a) (ha : a ∈ W) (b) (hb : b ∈ W) (ab : J.Adj a b) : False :=
    ab.ne (card_le_one.mp (show (L.erase c).card ≤ 1 by rw [card_erase_of_mem hc,size])
      _ (loose a ha b hb ab) _ (loose b hb a ha ab.symm))
  refine ⟨insert u W,insert_subset (H.sub hu) (fun a ha => (mem_sdiff.mp (casesW a ha).2.2).1),
    ?_,⟨u,hu,mem_insert_self _ _⟩,?_⟩
  · intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|i <;> rcases mem_insert.mp hb with rfl|j
    · exact J.irrefl ab
    · exact absent _ j ab
    · exact absent _ i ab.symm
    exact avoid _ i _ j ab
  intro a ea out b hb ab
  have bad : a = z ∨ a = c := by
    by_contra! ne
    exact out (mem_insert_of_mem (mem_erase.mpr ⟨ne.2,mem_erase.mpr ⟨ne.1,ea⟩⟩))
  by_cases i : b ∈ U
  · rcases bad with rfl|rfl
    · exact (none b i ab).elim
    exact mem_insert.mpr (.inl (H.inward a ea b u i hu ab cu))
  have ne : b ≠ c ∧ b ≠ z := by
    rcases bad with rfl|rfl
    · exact ⟨fun e => zc (e ▸ ab),ab.ne.symm⟩
    exact ⟨ab.ne.symm,fun e => zc (e ▸ ab.symm)⟩
  exact mem_insert_of_mem (mem_erase.mpr ⟨ne.1,mem_erase.mpr
    ⟨ne.2,mem_sdiff.mpr ⟨hb,i⟩⟩⟩)

/-- A five-clique cannot pass through a degree-nine vertex with link degree
sum at most 27 under the separation and blocked extension assumptions. -/
theorem noHighFive61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (size : Q.card = 5) (cl : J.IsClique (Q : Set (Fin n)))
    (x : Fin n) (hx : x ∈ Q) (degree : (univ.filter (J.Adj x)).card = 9)
    (bound : (∑ y ∈ univ.filter (J.Adj x),
      ((univ.filter (J.Adj x)).filter (J.Adj y)).card) ≤ 27)
    (sep : ∀ x y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧
      J.Adj y b ∧ a ≠ b ∧ ¬ J.Adj a b)
    (blocked : ∃ D : Finset (Finset (Fin n)), (∀ t ∈ D, J.IsBigMaximalClique t) ∧
      ∀ x y, J.Adj x y → ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧
        (∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) ∧
        ∀ C : Finset (Fin n), x ∈ C → C.card ≤ 5 →
          ∀ F : SimpleGraph (Fin n), F ≤ J → F.CliqueFree 3 →
            (∀ a ∉ C, ∀ b ∉ C, R.Adj a b → F.Adj a b) →
            ∃ t ∈ D, (t ∩ C).Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, ¬ F.Adj a b) :
    False := by
  let A := univ.filter (J.Adj x)
  let U := Q.erase x
  have toA (a) (xa : J.Adj x a) : a ∈ A := mem_filter.mpr ⟨mem_univ _,xa⟩
  have adj (a) (ha : a ∈ A) : J.Adj x a := (mem_filter.mp ha).2
  have H : NineLink J A U := by
    refine ⟨degree,by unfold U; rw [card_erase_of_mem hx,size],?_,?_,bound,?_⟩
    · intro y hy
      exact toA y (cl hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm)
    · exact fun _ i _ j ne => cl (mem_of_mem_erase i) (mem_of_mem_erase j) ne
    intro y hy
    obtain ⟨a,b,xa,ya,xb,yb,ne,no⟩ := sep x y (adj y hy)
    exact ⟨a,toA _ xa,b,toA _ xb,ya,yb,ne,no⟩
  obtain ⟨S,sub,ind,⟨u,hu,us⟩,seen⟩ := H.select
  obtain ⟨D,req,block⟩ := blocked
  obtain ⟨R,le,tf,_,stop⟩ := block x u (adj u (sub us))
  obtain ⟨F,fle,free,retain,star⟩ := nineStar61 J R x le tf S
    (fun a ha => adj _ (sub ha)) (fun a ha b hb e => ind a ha b hb (le e))
  obtain ⟨t,td,non,miss⟩ := stop {x} (mem_singleton_self _) (by simp) F fle free retain
  have xt : x ∈ t := by
    obtain ⟨w,hw⟩ := non
    obtain ⟨wt,wx⟩ := mem_inter.mp hw
    exact mem_singleton.mp wx ▸ wt
  have tg := req t td
  have no (a) (ha : a ∈ t) : a ∉ S := fun i => miss x xt a ha (star a i)
  have mem (a) (ha : a ∈ t) (ax : a ≠ x) : a ∈ A := toA a (tg.1.1 xt ha ax.symm)
  have maximal (z) (all : ∀ y ∈ t, J.Adj z y) : False := by
    have ext : J.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      exact tg.1.1.insert (fun y hy _ => all y hy)
    exact J.irrefl (all _ (tg.1.2 ext (subset_insert _ t) (mem_insert_self _ _)))
  apply maximal u
  intro a ha
  by_cases ax : a = x
  · exact ax.symm ▸ (adj u (sub us)).symm
  by_cases i : a ∈ U
  · exact H.cl hu i (fun e => no a ha (e ▸ us))
  have j := mem a ha ax
  obtain ⟨b,hb,ab⟩ := H.slot a j
  exfalso
  apply maximal b
  intro y hy
  by_cases yx : y = x
  · exact yx.symm ▸ (adj _ (mem_sdiff.mp hb).1).symm
  by_cases ya : y = a
  · exact ya.symm ▸ ab.symm
  exact (no y hy (seen a (mem_sdiff.mpr ⟨j,i⟩) (no a ha)
    y (mem y hy yx) (tg.1.1 ha hy (Ne.symm ya)))).elim

end Assignment61

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n J V P q M degrees sep blocked Q clique
  obtain ⟨cl,sz⟩ := J.isNClique_iff.mp clique
  have eight : Assignment61.slotsEight61 := by
    by_contra bad
    obtain ⟨v,hv⟩ := SlotProof.slotBase bad
    exact SlotProof.refute SlotProof.base hv SlotProof.transcript SlotProof.resolution
  apply Assignment61.noLowFive61 eight J Q sz cl _ sep blocked
  intro x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q.erase x).card by rw [card_erase_of_mem hx,sz]; decide)
  have xy : J.Adj x y := cl hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
  rcases degrees x ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩⟩ with small|⟨big,cap⟩
  · exact small
  exact (Assignment61.noHighFive61 J Q sz cl x hx big cap sep blocked).elim
