import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
Simultaneous extension on the two four-cliques

Keep the exterior signing of the two nonadjacent vertices. Choose
complementary spoke sets at the three centres and make the internal
edges with two negative contacts positive. An extra central edge
covers both four-cliques without creating a positive triangle.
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

/-
# Five-centre extension across two four-cliques sharing a triangle

The central triangle has a choice of two complementary exterior spoke
sets at each vertex. The two nonadjacent tips keep the old exterior edges.
We arrange one positive central edge, avoiding both forced triangles at
its tips and mutually negative contacts with the remaining centre.
-/

namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma diamondContra61 {Q : Prop} (h : Q ↔ ¬ Q) : False := by tauto

private lemma pairDiamond61 (A B : Fin n → Prop) (a b c d : Fin n) :
    ∃ p q : Prop, ((A b ↔ p) ∨ (B a ↔ q)) ∧
      ¬ ((A c ↔ p) ∧ (B c ↔ q)) ∧ ¬ ((A d ↔ p) ∧ (B d ↔ q)) := by
  by_cases ha : A c ↔ A d
  · refine ⟨¬ A c, B a, .inr Iff.rfl, ?_, ?_⟩ <;> tauto
  by_cases hb : B c ↔ B d
  · refine ⟨A b, ¬ B c, .inl Iff.rfl, ?_, ?_⟩ <;> tauto
  by_cases choose : A c ↔ A b
  · refine ⟨A b, ¬ B c, .inl Iff.rfl, ?_, ?_⟩ <;> tauto
  refine ⟨A b, ¬ B d, .inl Iff.rfl, ?_, ?_⟩ <;> tauto

set_option maxHeartbeats 500000 in
/-- A label matching its chosen phase represents a negative spoke.
The only possible mutual negative between centres is the chosen pair. -/
lemma orientDiamond61 (T Q : Finset (Fin n)) (three : T.card = 3)
    (five : Q.card = 5) (inc : T ⊆ Q) (L : Fin n → Fin n → Prop) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ∃ p : Fin n → Prop,
      ((L a b ↔ p a) ∨ (L b a ↔ p b)) ∧
      (∀ t ∈ Q, t ∉ T → ¬ ((L a t ↔ p a) ∧ (L b t ↔ p b))) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (L x y ↔ p x) → (L y x ↔ p y) →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  let flat := fun z => ∀ u ∈ T, u ≠ z → ∀ v ∈ T, v ≠ z → (L z u ↔ L z v)
  obtain ⟨k,hk,prefer⟩ : ∃ k ∈ T, ∀ z ∈ T, flat z → flat k := by
    by_cases h : ∃ k ∈ T, flat k
    · obtain ⟨k,hk,p⟩ := h
      exact ⟨k,hk,fun _ _ _ => p⟩
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨k,hk,fun z hz f => (h ⟨z,hz,f⟩).elim⟩
  obtain ⟨a,b,ab,E⟩ := card_eq_two.mp (show (T.erase k).card = 2 by
    rw [card_erase_of_mem hk,three])
  have ma : a ∈ T.erase k := by simp [E]
  have mb : b ∈ T.erase k := by simp [E]
  obtain ⟨ak,ha⟩ := mem_erase.mp ma
  obtain ⟨bk,hb⟩ := mem_erase.mp mb
  have region (x) (hx : x ∈ T) : x = a ∨ x = b ∨ x = k := by
    by_cases h : x = k
    · exact .inr (.inr h)
    have m : x ∈ T.erase k := mem_erase.mpr ⟨h,hx⟩
    simp only [E,mem_insert,mem_singleton] at m
    exact m.imp_right Or.inl
  obtain ⟨c,d,_,H⟩ := card_eq_two.mp (show (Q \ T).card = 2 by
    rw [card_sdiff_of_subset inc,five,three])
  obtain ⟨pa,pb,pair,tc,td⟩ := pairDiamond61 (L a) (L b) a b c d
  have agree (ua : L a k ↔ pa) (ub : L b k ↔ pb) : L k a ↔ L k b := by
    apply fun h : flat k => h a ha ak b hb bk
    rcases pair with ea|eb
    · apply prefer a ha
      intro u hu un v hv vn
      have e := ea.trans ua.symm
      have ur := region u hu
      have vr := region v hv
      grind
    apply prefer b hb
    intro u hu un v hv vn
    have e := eb.trans ub.symm
    have ur := region u hu
    have vr := region v hv
    grind
  obtain ⟨pk,ka,kb⟩ : ∃ pk : Prop, ((L a k ↔ pa) → ¬ (L k a ↔ pk)) ∧
      ((L b k ↔ pb) → ¬ (L k b ↔ pk)) := by
    by_cases ua : L a k ↔ pa
    · refine ⟨¬ L k a, fun _ => ?_, fun ub => ?_⟩
      · exact fun e => (diamondContra61 e)
      have same := agree ua ub
      exact fun e => diamondContra61 (same.trans e)
    refine ⟨¬ L k b,fun h => (ua h).elim,fun _ => ?_⟩
    exact fun e => diamondContra61 e
  let p := fun x => if x = a then pa else if x = b then pb else pk
  have p1 : p a = pa := by simp [p]
  have p2 : p b = pb := by simp [p,ab.symm]
  have p3 : p k = pk := by simp [p,ak.symm,bk.symm]
  refine ⟨a,ha,b,hb,ab,p,by rwa [p1,p2],?_,?_⟩
  · intro t tq nt
    have m := mem_sdiff.mpr ⟨tq,nt⟩
    simp only [H,mem_insert,mem_singleton] at m
    rw [p1,p2]
    rcases m with rfl|rfl
    · exact tc
    exact td
  intro x hx y hy ne xy yx
  have ur := region x hx
  have vr := region y hy
  grind

/-- On each side of a two-colouring, any adjacent pair can be extended
to a clique with a common neighbour of the entire side. For bipartite
exteriors there is no adjacent pair to check. -/
private lemma colourDiamond61 (J R : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (sub : R ≤ J) (tf : R.CliqueFree 3)
    (shape : U.card = 4 ∨ ∃ l : Fin n → Prop,
      ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → (l a ↔ ¬ l b)) :
    ∃ l : Fin n → Prop, ∀ p : Prop,
      (∀ a ∈ U, ∀ b ∈ U, ¬ (l a ↔ p) → ¬ (l b ↔ p) → ¬ R.Adj a b) ∧
      (∀ a ∈ U, ∀ b ∈ U, (l a ↔ p) → (l b ↔ p) → J.Adj a b →
        ∃ d ∈ U, ∀ z ∈ U, (l z ↔ p) → J.Adj d z) := by
  rcases shape with four | ⟨l,h⟩
  · obtain ⟨A,B,ga,gb,part⟩ := bothSides61 J R U four sub tf
    refine ⟨fun a => a ∈ A,?_⟩
    intro p
    by_cases hp : p
    · simp only [hp,iff_true]
      refine ⟨fun a ha b hb x y => gb.2.2.1 a ((part a ha).mpr x) b ((part b hb).mpr y),?_⟩
      intro a _ b _ x y e
      obtain ⟨d,hd,adj⟩ := ga.2.2.2 a x b y e
      exact ⟨d,hd,fun z _ hz => adj z hz⟩
    simp only [hp,iff_false,not_not]
    refine ⟨fun a _ b _ x y => ga.2.2.1 a x b y,?_⟩
    intro a ha b hb x y e
    obtain ⟨d,hd,adj⟩ := gb.2.2.2 a ((part a ha).mpr x) b ((part b hb).mpr y) e
    exact ⟨d,hd,fun z hz u => adj z ((part z hz).mpr u)⟩
  refine ⟨l,?_⟩
  intro p
  constructor
  · intro a ha b hb u v e
    have ne := h a ha b hb (sub e)
    tauto
  intro a ha b hb u v e
  exact (diamondContra61 ((v.trans u.symm).trans (h a ha b hb e))).elim

private lemma hitDiamond61 (J : SimpleGraph (Fin n)) (Q U t : Finset (Fin n))
    (x : Fin n) (h : J.IsBigMaximalClique t) (one : t ∩ Q = {x})
    (mem : ∀ z, z ∈ U ↔ J.Adj x z ∧ z ∉ Q)
    (many : ∀ z ∈ U, ∃ w, J.Adj x w ∧ J.Adj z w)
    (l : Fin n → Prop) (p : Prop)
    (side : ∀ a ∈ U, ∀ b ∈ U, (l a ↔ p) → (l b ↔ p) → J.Adj a b →
        ∃ d ∈ U, ∀ z ∈ U, (l z ↔ p) → J.Adj d z) :
    ∃ z ∈ t, z ∈ U ∧ ¬ (l z ↔ p) := by
  have xt := (mem_inter.mp (show x ∈ t ∩ Q by simp [one])).1
  have ext (z) (zt : z ∈ t) (ne : z ≠ x) : z ∈ U := by
    refine (mem z).mpr ⟨h.1.1 xt zt ne.symm,fun zq => ne ?_⟩
    exact mem_singleton.mp (show z ∈ ({x} : Finset (Fin n)) from
      one ▸ mem_inter.mpr ⟨zt,zq⟩)
  have impossible (d) (all : ∀ z ∈ t, J.Adj d z) : False := by
    have big : J.IsClique (↑(insert d t) : Set (Fin n)) := by
      rw [coe_insert]
      exact h.1.1.insert (fun z hz _ => all z hz)
    exact J.irrefl (all d (h.1.2 big (subset_insert d t) (mem_insert_self _ _)))
  by_contra! no
  obtain ⟨b,bt,bx⟩ := exists_mem_ne h.2 x
  have bu := ext b bt bx
  by_cases more : ∃ c ∈ t, c ≠ x ∧ c ≠ b
  · obtain ⟨c,ct,cx,cb⟩ := more
    have cu := ext c ct cx
    obtain ⟨d,du,adj⟩ := side b bu c cu (no b bt bu) (no c ct cu) (h.1.1 bt ct cb.symm)
    apply impossible d
    intro z zt
    by_cases zx : z = x
    · exact zx.symm ▸ ((mem d).mp du).1.symm
    have zu := ext z zt zx
    exact adj z zu (no z zt zu)
  obtain ⟨d,xd,bd⟩ := many b bu
  apply impossible d
  intro z zt
  by_cases zx : z = x
  · exact zx.symm ▸ xd.symm
  have zb : z = b := by_contra fun ne => more ⟨z,zt,zx,ne⟩
  exact zb.symm ▸ bd.symm

/-- Add the selected central edge and all edges forced by a pair of
negative spokes. No tip can complete a triangle on the selected edge. -/
private lemma coreDiamond61 (J : SimpleGraph (Fin n)) (T Q : Finset (Fin n))
    (inc : T ⊆ Q) (joined : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y)
    (tips : ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → x ∈ T ∨ y ∈ T)
    (a b : Fin n) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) (E : Fin n → Fin n → Prop)
    (choose : E a b ∨ E b a)
    (apart : ∀ t ∈ Q, t ∉ T → ¬ (E a t ∧ E b t))
    (unique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y → E y x →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ K : SimpleGraph (Fin n), K ≤ J ∧ K.CliqueFree 3 ∧ K.Adj a b ∧
      ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y →
        (E x y → E y x → K.Adj x y) ∧ (K.Adj x y → E x y ∨ E y x) := by
  let K : SimpleGraph (Fin n) := {
    Adj x y := x ∈ Q ∧ y ∈ Q ∧ J.Adj x y ∧
      ((E x y ∧ E y x) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    symm := ⟨by
      rintro x y ⟨hx,hy,xy,h⟩
      refine ⟨hy,hx,xy.symm,?_⟩
      rcases h with e|⟨xa,yb⟩|⟨xb,ya⟩
      · exact .inl e.symm
      · exact .inr (.inr ⟨yb,xa⟩)
      exact .inr (.inl ⟨ya,xb⟩)⟩
    loopless := ⟨fun _ h => h.2.2.1.ne rfl⟩ }
  have pair {x y} (tx : x ∈ T) (ty : y ∈ T) (xy : K.Adj x y) :
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
    xy.2.2.2.elim (fun h => unique _ tx _ ty xy.ne h.1 h.2) id
  have leaf {x y} (ny : y ∉ T) (xy : K.Adj x y) : E x y := by
    rcases xy.2.2.2 with e|⟨_,rfl⟩|⟨_,rfl⟩
    · exact e.1
    · exact (ny hb).elim
    exact (ny ha).elim
  have two {x y z} (tx : x ∈ T) (ty : y ∈ T)
      (xy : K.Adj x y) (xz : K.Adj x z) (yz : K.Adj y z) : False := by
    have nz : z ∉ T := by
      intro hz
      have r := pair tx ty xy
      have s := pair tx hz xz
      have ne := yz.ne
      grind
    have hurt := apart z xz.2.1 nz
    rcases pair tx ty xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hurt ⟨leaf nz xz,leaf nz yz⟩
    exact hurt ⟨leaf nz yz,leaf nz xz⟩
  have some {x y} (xy : K.Adj x y) := tips x xy.1 y xy.2.1 xy.2.2.1
  refine ⟨K,fun _ _ h => h.2.2.1,?_,⟨inc ha,inc hb,joined _ ha _ (inc hb) ab,
    Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
  · intro t tri
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp tri
    rcases some xy with tx|ty
    · rcases some yz with ty|tz
      · exact two tx ty xy xz yz
      exact two tx tz xz xy yz.symm
    rcases some xz with tx|tz
    · exact two tx ty xy xz yz
    exact two ty tz yz xy.symm xz.symm
  intro x xq y yq xy
  refine ⟨fun u v => ⟨xq,yq,xy,Or.inl ⟨u,v⟩⟩,fun e => ?_⟩
  rcases e.2.2.2 with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h.1
  · exact choose
  exact choose.symm

-- The gluing argument follows fiveExtend61 in FiveChoice61. The core
-- here only needs to contain one edge between two universal centres.
set_option maxHeartbeats 700000 in
private lemma glueDiamond61 (J R : SimpleGraph (Fin n)) (T Q : Finset (Fin n))
    (D : Finset (Finset (Fin n))) (inc : T ⊆ Q)
    (joined : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (P E : Fin n → Fin n → Prop)
    (le : ∀ x ∈ Q, ∀ z, P x z → J.Adj x z)
    (avoid : ∀ x ∈ Q, ∀ a b, P x a → P x b → ¬ R.Adj a b)
    (tag : ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → ∀ z ∉ Q,
      J.Adj x z → J.Adj y z → (P x z ↔ ¬ E x y))
    (hit : ∀ x ∈ Q, ∀ t ∈ D, t ∩ Q = {x} →
      (∃ z ∈ t, z ∉ Q ∧ P x z) ∨ ∃ u ∈ t, ∃ v ∈ t, u ∉ Q ∧ v ∉ Q ∧ R.Adj u v)
    (K : SimpleGraph (Fin n)) (kle : K ≤ J) (kt : K.CliqueFree 3)
    (a b : Fin n) (ha : a ∈ T) (hb : b ∈ T) (ab : K.Adj a b)
    (signs : ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y →
      (E x y → E y x → K.Adj x y) ∧ (K.Adj x y → E x y ∨ E y x)) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ x ∉ Q, ∀ y ∉ Q, R.Adj x y → F.Adj x y) ∧
      ∀ t ∈ D, (t ∩ Q).Nonempty → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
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
    have adj := kle ((core hx hy).mp xy)
    rcases (signs x hx y hy adj).2 ((core hx hy).mp xy) with h|h
    · exact (tag x hx y hy adj z hz xg yg).mp p h
    exact (tag y hy x hx adj.symm z hz yg xg).mp q h
  refine ⟨F,?_,?_,fun a ha b hb => (old ha hb).mpr,?_⟩
  · intro x y e
    by_cases hx : x ∈ Q
    · by_cases hy : y ∈ Q
      · exact kle ((core hx hy).mp e)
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
  · have inside (i) (ht : i ∈ T) : i ∈ t := by
      have ext : J.IsClique (↑(insert i t) : Set (Fin n)) := by
        rw [coe_insert]
        exact tg.1.1.insert (fun j hj ne => joined i ht j (incl hj) ne)
      exact tg.1.2 ext (subset_insert i t) (mem_insert_self _ _)
    exact ⟨a,inside a ha,b,inside b hb,(core (inc ha) (inc hb)).mpr ab⟩
  have adj := tg.1.1 xt yt xy
  obtain ⟨z,zt,hz⟩ := not_subset.mp incl
  have xz := tg.1.1 xt zt (fun e => hz (e ▸ hx))
  have yz := tg.1.1 yt zt (fun e => hz (e ▸ hy))
  by_cases p : P x z
  · exact ⟨x,xt,z,zt,(mid hx hz).mpr p⟩
  by_cases q : P y z
  · exact ⟨y,yt,z,zt,(mid hy hz).mpr q⟩
  have yx : E x y := by_contra fun h => p ((tag x hx y hy adj z hz xz yz).mpr h)
  have ex : E y x := by_contra fun h => q ((tag y hy x hx adj.symm z hz yz xz).mpr h)
  exact ⟨x,xt,y,yt,(core hx hy).mpr ((signs x hx y hy adj).1 yx ex)⟩

set_option maxHeartbeats 800000 in
/-- Extend the exterior signing across the diamond. A centre needs at
most one exterior vertex in common with each other member of Q. Its
exterior link may have order four or be bipartite of any order. -/
theorem diamondExtend61 (J R : SimpleGraph (Fin n)) (T Q : Finset (Fin n))
    (D : Finset (Finset (Fin n))) (three : T.card = 3) (five : Q.card = 5)
    (inc : T ⊆ Q) (joined : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y)
    (tips : ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → x ∈ T ∨ y ∈ T)
    (many : ∀ x ∈ T, ∀ z ∉ Q, J.Adj x z → ∃ w, J.Adj x w ∧ J.Adj z w)
    (few : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → ∀ z ∉ Q, ∀ w ∉ Q,
      J.Adj x z → J.Adj y z → J.Adj x w → J.Adj y w → z = w)
    (shape : ∀ x ∈ T, let U := (univ.filter (J.Adj x)) \ Q
      U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → (l a ↔ ¬ l b))
    (sub : R ≤ J) (tf : R.CliqueFree 3) (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (kept : ∀ t ∈ D, (∀ x ∈ T, x ∉ t) → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ x ∉ Q, ∀ y ∉ Q, R.Adj x y → F.Adj x y) ∧
      ∀ t ∈ D, (t ∩ Q).Nonempty → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
  let U := fun x => (univ.filter (J.Adj x)) \ Q
  have mem (x z) : z ∈ U x ↔ J.Adj x z ∧ z ∉ Q := by simp [U]
  choose! l good using fun x hx => colourDiamond61 J R (U x) sub tf (shape x hx)
  let mark := fun (f : Fin n → Fin n → Prop) x y => ∃ z ∈ U x, J.Adj y z ∧ f x z
  have spec (f : Fin n → Fin n → Prop) (x) (hx : x ∈ Q) (y) (hy : y ∈ Q)
      (xy : J.Adj x y) (z) (hz : z ∉ Q) (xz : J.Adj x z) (yz : J.Adj y z) :
      mark f x y ↔ f x z := by
    refine ⟨?_,fun h => ⟨z,(mem x z).mpr ⟨xz,hz⟩,yz,h⟩⟩
    rintro ⟨w,m,yw,h⟩
    obtain ⟨xw,hw⟩ := (mem x w).mp m
    have eq : z = w := by
      rcases tips x hx y hy xy with tx|ty
      · exact few x tx y hy xy.ne z hz w hw xz yz xw yw
      exact few y ty x hx xy.ne.symm z hz w hw yz xz yw xw
    exact eq.symm ▸ h
  obtain ⟨a,ha,b,hb,ab,p,first,apart,unique⟩ := orientDiamond61 T Q three five inc (mark l)
  let E := fun x y => if x ∈ T then (mark l x y ↔ p x) else ¬ mark R.Adj x y
  let P := fun x z => if x ∈ T then z ∈ U x ∧ ¬ (l x z ↔ p x) else R.Adj x z
  have together : E a b ∨ E b a := by simpa only [E,if_pos ha,if_pos hb] using first
  have split : ∀ t ∈ Q, t ∉ T → ¬ (E a t ∧ E b t) := by
    simpa only [E,if_pos ha,if_pos hb] using apart
  have only : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y → E y x →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x tx y ty
    simpa only [E,if_pos tx,if_pos ty] using unique x tx y ty
  obtain ⟨K,kle,kt,kab,signs⟩ :=
    coreDiamond61 J T Q inc joined tips a b ha hb ab E together split only
  refine glueDiamond61 J R T Q D inc joined sub tf req P E ?_ ?_ ?_ ?_
    K kle kt a b ha hb kab signs
  · intro x _ z h
    by_cases tx : x ∈ T
    · rw [show P x z = _ from if_pos tx] at h
      exact ((mem x z).mp h.1).1
    exact sub (show R.Adj x z from (if_neg tx : P x z = R.Adj x z) ▸ h)
  · intro x _ u v hu hv uv
    by_cases tx : x ∈ T
    · simp only [P,if_pos tx] at hu hv
      exact (good x tx (p x)).1 u hu.1 v hv.1 hu.2 hv.2 uv
    simp only [P,if_neg tx] at hu hv
    exact tf _ (is3Clique_triple_iff.mpr ⟨hu,hv,uv⟩)
  · intro x hx y hy xy z hz xz yz
    by_cases tx : x ∈ T
    · simp only [P,E,if_pos tx,spec l x hx y hy xy z hz xz yz,
        (mem x z).mpr ⟨xz,hz⟩,true_and]
    simp only [P,E,if_neg tx,spec R.Adj x hx y hy xy z hz xz yz,not_not]
  intro x hx t td one
  by_cases tx : x ∈ T
  · have adj (z) (m : z ∈ U x) := many x tx z ((mem x z).mp m).2 ((mem x z).mp m).1
    obtain ⟨z,zt,m,nz⟩ := hitDiamond61 J Q (U x) t x (req t td) one (mem x)
      adj (l x) (p x) (good x tx (p x)).2
    left
    refine ⟨z,zt,((mem x z).mp m).2,?_⟩
    simpa only [P,if_pos tx] using And.intro m nz
  have eq (u) (ut : u ∈ t) (hu : u ∈ Q) : u = x :=
    mem_singleton.mp (show u ∈ ({x} : Finset (Fin n)) from one ▸ mem_inter.mpr ⟨ut,hu⟩)
  obtain ⟨u,ut,v,vt,e⟩ := kept t td (fun y ty yt => tx ((eq y yt (inc ty)) ▸ ty))
  by_cases hu : u ∈ Q
  · obtain rfl := eq u ut hu
    have nv : v ∉ Q := fun h => e.ne (eq v vt h).symm
    exact .inl ⟨v,vt,nv,by simpa only [P,if_neg tx] using e⟩
  by_cases hv : v ∈ Q
  · obtain rfl := eq v vt hv
    exact .inl ⟨u,ut,hu,by simpa only [P,if_neg tx] using e.symm⟩
  exact .inr ⟨u,ut,v,vt,hu,hv,e⟩

/-- A five-vertex diamond satisfying the exterior link conditions
contradicts the blocked extension hypothesis of the local reduction. -/
theorem diamond61 (J : SimpleGraph (Fin n)) (T Q : Finset (Fin n))
    (three : T.card = 3) (five : Q.card = 5)
    (inc : T ⊆ Q) (joined : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → J.Adj x y)
    (tips : ∀ x ∈ Q, ∀ y ∈ Q, J.Adj x y → x ∈ T ∨ y ∈ T)
    (few : ∀ x ∈ T, ∀ y ∈ Q, x ≠ y → ∀ z ∉ Q, ∀ w ∉ Q,
      J.Adj x z → J.Adj y z → J.Adj x w → J.Adj y w → z = w)
    (shape : ∀ x ∈ T, let U := (univ.filter (J.Adj x)) \ Q
      U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → (l a ↔ ¬ l b))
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
  obtain ⟨D,req,block⟩ := blocked
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (show 1 < Q.card by omega) x
  obtain ⟨R,sub,tf,keep,stop⟩ := block x y (joined x hx y hy yx.symm)
  have many (i) (_ : i ∈ T) (z) (_ : z ∉ Q) (iz : J.Adj i z) : ∃ w, J.Adj i w ∧ J.Adj z w := by
    obtain ⟨w,_,iw,zw,_⟩ := sep _ _ iz
    exact ⟨w,iw,zw⟩
  obtain ⟨F,le,free,preserve,meet⟩ := diamondExtend61 J R T Q D three five inc joined tips
    many few shape sub tf req (fun t ht miss => keep t ht (miss x hx))
  obtain ⟨t,ht,non,miss⟩ := stop Q (inc hx) five.le F le free preserve
  obtain ⟨a,ha,b,hb,ab⟩ := meet t ht non
  exact miss a ha b hb ab

end Assignment61

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro n J V sep blocked T Q shape
  obtain ⟨three,five,inc,joined,tips,few,parts⟩ := shape
  exact Assignment61.diamond61 J T Q three five inc joined tips few parts sep blocked
