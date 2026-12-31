import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
-- Credit: @ThatServerGuy

/-!
Reindex each link and restrict its exterior signing. The two opposite-end tests for a vertex of degree eight use kernel-checked resolution certificates.
-/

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

/- Finite projection on the opposite side of a pair of centres. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical

def pairSlots61 (k : Nat) (large : Bool) : Prop :=
  ∀ (H R : SimpleGraph (Fin 8)) (U : Finset (Fin 8)),
    R ≤ H → R.CliqueFree 3 → (∀ a ∈ U, ∀ b ∈ U, ¬ R.Adj a b) →
    (∀ a : Fin 8, a.val < k → (a ∈ U ↔ a.val ≤ 1)) →
    (∀ a b : Fin 8, a.val < b.val → b.val < k →
      ((H.Adj a b ↔ a.val = 0 ∧ (b.val = 1 ∨ (k = 4 ∧ b.val = 2 ∧ R.Adj a b))) ∧
        (R.Adj a b → a.val = 0 ∧ k = 4 ∧ b.val = 2))) →
    (R.Adj (Fin.ofNat 8 (k-1)) (Fin.ofNat 8 k) ∧ Fin.ofNat 8 k ∈ U) →
    (∀ i : Fin 8, i.val < 2 →
      let t := Fin.ofNat 8 (k+1+i.val)
      H.Adj i t ∧ ¬ R.Adj i t ∧ ¬ H.Adj (Fin.ofNat 8 (1-i.val)) t ∧ t ∉ U) →
    (large = false → ∀ i, ¬ H.Adj 7 i) →
    (large = true → H.edgeFinset.card + k ≤ 13) →
    ∃ S : Finset (Fin 8), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
      (∃ i : Fin 8, i.val < k ∧ ¬ (i ∈ S ↔ i.val ≤ 1)) ∧
      ∀ T : Finset (Fin 8), 2 ≤ T.card → H.IsClique (T : Set (Fin 8)) →
        (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) →
        (∃ i ∈ T, k ≤ i.val) → (U ∩ T).Nonempty →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

end Assignment61

/- What an exterior signing forces at the opposite endpoint. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}
abbrev f (n : ℕ) := Finset (Fin n)

def Free (R : SimpleGraph (Fin n)) (P : f n) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ¬ R.Adj a b

def Works (R : SimpleGraph (Fin n)) (N : f n) (D : Finset (f n)) (P : f n) :=
  P ⊆ N ∧ Free R P ∧ ∀ T ∈ D, (T ∩ P).Nonempty

structure Data (J R : SimpleGraph (Fin n)) (N B U : f n) (D : Finset (f n)) : Prop where
  sub : R ≤ J
  tf : R.CliqueFree 3
  bn : B ⊆ N
  good : Works R N D U
  rigid : ∀ P, Works R N D P → P ∩ B = U ∩ B
  masks : ∀ T ∈ D, T ⊆ N ∧ 2 ≤ T.card ∧ ¬ T ⊆ B ∧ J.IsClique (T : Set (Fin n)) ∧
    (∀ a ∈ N, ∃ b ∈ T, ¬ J.Adj a b) ∧ Free R T

variable {J R : SimpleGraph (Fin n)} {N B U : f n} {D : Finset (f n)}
variable {t a b : Fin n}

lemma obstruction (h : Data J R N B U D) (ht : t ∈ B) (nt : t ∉ U)
    (iso : ∀ z ∈ B, ¬ J.Adj t z) : ∃ m ∈ N, m ∉ B ∧ m ∈ U ∧ R.Adj t m := by
  by_contra! none
  have old := h.good
  have safe : Free R (insert t U) := by
    have clear (x) (hx : x ∈ U) (rx : R.Adj t x) : False :=
      none x (old.1 hx) (fun e => iso x e (h.sub rx)) hx rx
    intro a ha b hb
    rcases mem_insert.mp ha with rfl|haU <;> rcases mem_insert.mp hb with rfl|hb
    · exact R.irrefl
    · exact clear _ hb
    · exact fun e => clear _ haU e.symm
    exact old.2.1 a haU b hb
  have extra : Works R N D (insert t U) := by
    refine ⟨insert_subset (h.bn ht) old.1,safe,?_⟩
    intro T hT
    obtain ⟨x,hx⟩ := old.2.2 T hT
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩⟩
  have mem : t ∈ insert t U ∩ B := mem_inter.mpr ⟨mem_insert_self _ _,ht⟩
  rw [h.rigid _ extra] at mem
  exact nt (mem_inter.mp mem).1

lemma needed (h : Data J R N B U D)
    (ha : a ∈ B) (hb : b ∈ B) (au : a ∈ U) (bu : b ∈ U) (ab : J.Adj a b)
    (only : ∀ z ∈ B, J.Adj a z → ¬ R.Adj a z → z = b) :
    ∃ w ∈ N, w ∉ B ∧ w ∉ U ∧ J.Adj a w ∧ ¬ R.Adj a w ∧ ¬ J.Adj b w := by
  obtain ⟨us,ind,hit⟩ := h.good
  have fails : ¬ Works R N D (U.erase a) := by
    intro ok
    have mem : a ∈ U ∩ B := mem_inter.mpr ⟨au,ha⟩
    rw [← h.rigid _ ok] at mem
    exact notMem_erase _ _ (mem_inter.mp mem).1
  have nf : ¬ ∀ T ∈ D, (T ∩ U.erase a).Nonempty := by
    intro hT
    exact fails ⟨(erase_subset _ _).trans us,fun x hx y hy =>
      ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),hT⟩
  push Not at nf
  obtain ⟨T,hT,miss⟩ := nf
  have uniq (z) (hz : z ∈ T) (uz : z ∈ U) : z = a := by
    by_contra ne
    exact (not_nonempty_iff_eq_empty.mpr miss) ⟨z,mem_inter.mpr ⟨hz,mem_erase.mpr ⟨ne,uz⟩⟩⟩
  obtain ⟨z,hz⟩ := hit T hT
  have atT : a ∈ T := uniq z (mem_inter.mp hz).1 (mem_inter.mp hz).2 ▸ (mem_inter.mp hz).1
  obtain ⟨sub,_,_,cl,maxi,red⟩ := h.masks T hT
  obtain ⟨w,hw,nb⟩ := maxi b (h.bn hb)
  have ne : w ≠ a := fun e => nb (e.symm ▸ ab.symm)
  have aw := cl atT hw ne.symm
  have nr := red a atT w hw
  have wu : w ∉ U := fun eu => ne (uniq w hw eu)
  exact ⟨w,sub hw,fun wb => wu ((only w wb aw nr).symm ▸ bu),wu,aw,nr,nb⟩

end Lateral151

/- Removing one endpoint x from the link at v. The exterior demands through
v that have no old edge away from v must be hit by a new edge at v. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

noncomputable def oldMasks (D : Finset (f n)) (R : SimpleGraph (Fin n)) (x v : Fin n) :=
  (D.filter (fun t => v ∈ t ∧ x ∉ t ∧ Free R (t.erase v))).image (fun t => t.erase v)

lemma mem_oldMasks (D : Finset (f n)) (R : SimpleGraph (Fin n)) (x v : Fin n) (T : f n) :
    T ∈ oldMasks D R x v ↔ ∃ t ∈ D, v ∈ t ∧ x ∉ t ∧ Free R (t.erase v) ∧ t.erase v = T := by
  simp only [oldMasks,mem_image,mem_filter,and_assoc]

lemma oldBound (J : SimpleGraph (Fin n)) (x v : Fin n) (xv : J.Adj x v)
    (bound : (∑ a ∈ univ.filter (J.Adj v),
      ((univ.filter (J.Adj v)).filter (J.Adj a)).card) ≤ 27) :
    let N := (univ.filter (J.Adj v)).erase x
    let B := N.filter (J.Adj x)
    (∑ a ∈ N, (N.filter (J.Adj a)).card) + 2*B.card ≤ 27 := by
  intro N B
  have out : x ∉ N := notMem_erase _ _
  have eq : univ.filter (J.Adj v) = insert x N :=
    (insert_erase (mem_filter.mpr ⟨mem_univ _,xv.symm⟩)).symm
  have count : (∑ y ∈ N, ((insert x N).filter (J.Adj y)).card) =
      (∑ y ∈ N, (N.filter (J.Adj y)).card) + B.card := by
    unfold B
    rw [card_filter (J.Adj x),← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [filter_insert,J.adj_comm y x]
    split
    · rw [card_insert_of_notMem (fun h => out (mem_filter.mp h).1)]
    simp
  rw [eq,sum_insert out,filter_insert,if_neg (J.irrefl (v := x)),count] at bound
  change B.card + _ ≤ 27 at bound
  omega

lemma oldData (J R : SimpleGraph (Fin n)) (D : Finset (f n)) (x v : Fin n)
    (req : ∀ t ∈ D, J.IsBigMaximalClique t) (sub : R ≤ J) (tf : R.CliqueFree 3)
    (hit : ∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b)
    (xv : J.Adj x v)
    (two : ∀ w, J.Adj v w → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj w)).card) :
    let N := (univ.filter (J.Adj v)).erase x
    let B := N.filter (J.Adj x)
    let U := N.filter (R.Adj v)
    (∀ P, Works R N (oldMasks D R x v) P → P ∩ B = U ∩ B) →
    Data J R N B U (oldMasks D R x v) := by
  intro N B U rigid
  have memN (a) (ha : a ∈ N) : J.Adj v a := (mem_filter.mp (mem_of_mem_erase ha)).2
  have inc (t : f n) (td : t ∈ D) (vt : v ∈ t) (xt : x ∉ t) : t.erase v ⊆ N := by
    intro a ha
    obtain ⟨av,i⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun ax => xt (ax ▸ i),
      mem_filter.mpr ⟨mem_univ _,(req t td).1.1 vt i av.symm⟩⟩
  refine ⟨sub,tf,filter_subset _ _,⟨filter_subset _ _,?_,?_⟩,rigid,?_⟩
  · intro a ha b hb ab
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,ab⟩)
  · intro T hT
    obtain ⟨t,td,vt,xt,free,rfl⟩ := (mem_oldMasks _ _ _ _ _).mp hT
    obtain ⟨a,ha,b,hb,ab⟩ := hit _ td xt
    have done (y) (hy : y ∈ t) (vy : R.Adj v y) : (t.erase v ∩ U).Nonempty := by
      have i : y ∈ t.erase v := mem_erase.mpr ⟨vy.ne.symm,hy⟩
      exact ⟨y,mem_inter.mpr ⟨i,mem_filter.mpr ⟨inc t td vt xt i,vy⟩⟩⟩
    by_cases av : a = v
    · exact done b hb (av ▸ ab)
    by_cases bv : b = v
    · exact done a ha (bv ▸ ab.symm)
    exact (free _ (mem_erase.mpr ⟨av,ha⟩) _ (mem_erase.mpr ⟨bv,hb⟩) ab).elim
  intro T hT
  obtain ⟨t,td,vt,xt,free,rfl⟩ := (mem_oldMasks _ _ _ _ _).mp hT
  have big := req t td
  have stop (a) (av : J.Adj a v) : ∃ b ∈ t.erase v, ¬ J.Adj a b := by
    by_contra! all
    have sees (y) (hy : y ∈ t) : J.Adj a y := by
      by_cases yv : y = v
      · exact yv.symm ▸ av
      exact all y (mem_erase.mpr ⟨yv,hy⟩)
    have ext : J.IsClique (↑(insert a t) : Set (Fin n)) := by
      rw [coe_insert]
      exact big.1.1.insert (fun y hy _ => sees y hy)
    exact J.irrefl (sees _ (big.1.2 ext (subset_insert _ t) (mem_insert_self _ _)))
  obtain ⟨w,hw,no⟩ := stop x xv
  have inside := inc _ td vt xt
  refine ⟨inside,?_,fun small => no (mem_filter.mp (small hw)).2,?_,
    fun a ha => stop a (memN a ha).symm,free⟩
  · obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt (two w (memN w (inside hw))))
    obtain ⟨m,wz⟩ := mem_filter.mp hz
    obtain ⟨a,ha,absent⟩ := stop z (mem_filter.mp m).2.symm
    exact one_lt_card.mpr ⟨w,hw,a,ha,fun e => absent (e ▸ wz.symm)⟩
  exact fun _ i _ j ne => big.1.1 (mem_of_mem_erase i) (mem_of_mem_erase j) ne

end Lateral151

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

/- Opposite projections with four common and three further vertices. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical

def auxSlots61 (path : Bool) : Prop :=
  ∀ H R : SimpleGraph (Fin 7), R ≤ H → R.CliqueFree 3 →
    (∀ a b : Fin 7, a.val < b.val → b.val < 4 →
      (H.Adj a b ↔ a.val = 0 ∧ (b.val = 1 ∨ (path = true ∧ b.val = 2)))) →
    (path = false → ¬ R.Adj 0 1) →
    ∃ S : Finset (Fin 7), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
      (3 ∈ S ∨ (if path then 1 ∉ S ∨ 2 ∉ S else 2 ∉ S ∧ (0 ∉ S ∨ 1 ∉ S))) ∧
      ∀ T : Finset (Fin 7), 2 ≤ T.card → H.IsClique (T : Set (Fin 7)) →
        (∀ a : Fin 7, ∃ b ∈ T, ¬ H.Adj a b) →
        (∃ i ∈ T, 4 ≤ i.val) →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

end Assignment61

/- Clause generation on seven labels using the original bit-mask language. -/
namespace SlotProof.Aux

def allowed (path : Bool) (s : Nat) : Prop :=
  s.testBit 3 = false ∨
    if path then s.testBit 1 = true ∨ s.testBit 2 = true
    else s.testBit 2 = true ∧ (s.testBit 0 = true ∨ s.testBit 1 = true)

instance allowedDec (path : Bool) (s : Nat) : Decidable (allowed path s) := by
  unfold allowed
  cases path <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

def units (path : Bool) (s a b : Nat) : Cl :=
  if s = 1 ∧ path = false then (0,bit (red 0 1))
  else if a < b ∧ b < 4 then
    if a = 0 ∧ (b = 1 ∨ (path = true ∧ b = 2)) then (bit (edge a b),0)
    else (0,bit (edge a b))
  else (1,1)

def clauses (path : Bool) (s a b c : Nat) : Nat → Cl
  | 0 => if a < b then (bit (edge a b), bit (red a b)) else (1,1)
  | 1 => units path s a b
  | 2 => if a < b ∧ b < c then (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) else (1,1)
  | 3 => if s < 16 ∨ s = bit s.log2 then (0,bit (lost s)) else (1,1)
  | 4 => if s.testBit a then (1,1) else (0,bit (lost s) ||| linkRow s a 7)
  | 5 => if a < b then
      (bit (edge a b) ||| bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s))
    else (1,1)
  | 6 => if a < b then
      (bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s) ||| bit (red a b))
    else (1,1)
  | 7 => if allowed path s then (bit (lost s) ||| outsideMask s 7,0) else (1,1)
  | _ => (1,1)

def auxBase (path : Bool) (code : Nat) : Cl :=
  clauses path (code % 256) ((code / 256 % 8) % 7) ((code / 2048 % 8) % 7)
    ((code / 16384 % 8) % 7) (code / 131072)

end SlotProof.Aux

/- Kernel-checked ordinary resolution on the two low opposite projections. -/
namespace SlotProof.Aux

set_option maxRecDepth 40000 in
def traceEdge : List Nat := [
0x80000821000,
0xc0000c21800,
0x88002821100,
0xc8002c21900,
0xd0004c21a00,
0x70007a3c6000f,
0x4008880620800,
0x2880450230000a4060010,
0x4000900620800,
0x51089a0c60003,
0x7000994d00005,
0x5110aa1460005,
0x7000a92d00004,
0x5108b21860006,
0x5110b21860006,
0x7000b10d00002,
0x5100ba1c60007,
0x5110ba1c60007,
0x6110ba1c60007,
0x50c0c80c21800,
0x5100ca2460009,
0x5118ca2460009,
0x50c8d02c21900,
0x5108d2286000a,
0x5118d2286000a,
0x6118d2286000a,
0x5108da2c6000b,
0x6118da2c6000b,
0x6110e2306000c,
0x5110ea346000d,
0x6110ea346000d,
0x6118ea346000d,
0x5108f2386000e,
0x5110f2386000e,
0x6110f2386000e,
0x5118f2386000e,
0x6118f2386000e,
0x5100fa3c6000f,
0x5108fa3c6000f,
0x50d0f84c21a00,
0x5110fa3c6000f,
0x5118fa3c6000f,
0x6118fa3c6000f,
0x4009080620800,
0x28a0850230000a8060020,
0x1c004253400014968000212900003,
0x51411a0c60003,
0x51491a0c60003,
0x7001194d00005,
0x28a891083000228060020,
0x1c00484b400010868000110420001,
0x5081280821000,
0x51512a1460005,
0x7001292d00004,
0x5151321860006,
0x51413a1c60007,
0x5089382821100,
0x51493a1c60007,
0x51513a1c60007,
0x61513a1c60007,
0x50c1480c21800,
0x51594a2460009,
0x50c9502c21900,
0x514952286000a,
0x615952286000a,
0x515162306000c,
0x615162306000c,
0x615962306000c,
0x51416a346000d,
0x51516a346000d,
0x61516a346000d,
0x61596a346000d,
0x514972386000e,
0x614972386000e,
0x515172386000e,
0x615172386000e,
0x615972386000e,
0x51417a3c6000f,
0x51497a3c6000f,
0x51517a3c6000f,
0x61517a3c6000f,
0x51597a3c6000f,
0x61597a3c6000f,
0x28b0c1203000828060020,
0x30b0c1203000828060020,
0x3800c0a68000292d000042520000643400008848000090420001,
0x4009880620800,
0x1c006253400014968000212900003,
0x4001900620800,
0x1c006453400014868000110900001,
0x7001994d00005,
0x1c00684b400010868000110420001,
0x5081a80821000,
0x7001a92d00004,
0x7001b10d00002,
0x50c9d02c21900,
0x50c1e80c21800,
0x5089f02821100,
0x400a080620800,
0x28c1050230000b0060040,
0x4002100620800,
0x51821a0c60003,
0x518a1a0c60003,
0x7002194d00005,
0x28c911083000230060040,
0x51822a1460005,
0x51922a1460005,
0x7002292d00004,
0x508a302821100,
0x5192321860006,
0x7002310d00002,
0x5082380821000,
0x51823a1c60007,
0x508a382821100,
0x518a3a1c60007,
0x51923a1c60007,
0x30cd21103000430060040,
0x619a4a2460009,
0x619a52286000a,
0x519262306000c,
0x619262306000c,
0x519a62306000c,
0x619a62306000c,
0x51826a346000d,
0x51926a346000d,
0x619a6a346000d,
0x518a72386000e,
0x618a72386000e,
0x519272386000e,
0x519a72386000e,
0x619a72386000e,
0x51827a3c6000f,
0x518a7a3c6000f,
0x618a7a3c6000f,
0x51927a3c6000f,
0x619a7a3c6000f,
0x28d141203000830060040,
0x30d141203000830060040,
0x380140a68000292d000042520000643400008848000090420001,
0x1c00a253400014968000212900003,
0x4002900620800,
0x1c00a453400014868000110900001,
0x7002994d00005,
0x1c00a84b400010868000110420001,
0x5082a80821000,
0x7002a92d00004,
0x7002b10d00002,
0x5082b80821000,
0x50c2c80c21800,
0x5082e80821000,
0x28d581403001030060040,
0x30d581403001030060040,
0x380180a68000292d000042520000643400008848000090420001,
0x1c00c253400014968000212900003,
0x1c00c453400014868000110900001,
0x7003194d00005,
0x1c00c84b400010868000110420001,
0x7003292d00004,
0x7003310d00002,
0x3801c0a68000292d000042520000643400008848000090420001,
0xe002f33006800af2010bc4c40237bbee006f,
0x28d59c5c402abb9ee00676bd446be5c008c003880050a9c8042712c0580065b8013d9e8004417b0005663a000e85600c8002c401382c080030230060004e00c40186800338388017060a000c8062001c1bf7002fbc3000a0,
0xc35703760000cd0400224cc01a000988044f67dc009e6500b0004a80050bc3000a0,
0x40014d5f700179770008f33006800d328d14c4c40233a9c8042749900a26c340019c1c400b830500064031000e05500a8002a8005139ee00672e0046001c40028d60400183c3000a0,
0xc35703760000cd0400224cc01a003c3000a0,
0x806144a5454681680c801698002e15b0005a2f2000f6c42011104d80052b330007c66e0010acfb8013cca01600095000a40aa00144b02000c1648002c91803000031000e04e00c4001c400b83c3000a0,
0x80047955000512e805600ab2010ac3a4028d8730002a4de000509fb8007cdc61ab82bee002f699468a6d0400224cc01a002c08003061a000ce0e2005c18280032018800704ba000249320144c28800533c3000a0,
0x402a8342c357017406a006eb8007d3e800159730009c719008c626c0029d2e8000924c80513581000605400880028800533c3000a0,
0x1000562f006600564001e43c401a832080448,
0xa800ab80034054805472e8b5600c7c002219f700278ba03500,
0x2018d02d019002d30005c2b6000b45e4002a8b801180071000a968586ae02e80d4004d80052bc3000a0,
0x2000f0162018b1908003a87a03300,
0x100c681680c801698002e15b0005a,
0x4001a0aa0150017402b000a900a8e1d200d80b82d18031f000880f4066005ec002b45d51ab8382c34706820011466c00018dc80055b330007c66e0010a26c002959f7002799402c0012a0015054008800288005330d00067270062000e2005c160400182c90005923006000c14001900c400383c3000a0,
0x2000f0162018f9908003a87a03300,
0x6400162018d8ad8002d2db0005f2f20015eccc002001d018802fae003e,
0x8000f265000140a10088e982018618f8004407a033004edc003a5ec002b49c800581b8c357017546ae0b24001648c0180024500007268052000d4002b84d80052ac08003067600108cfb8013c0c400383c3000a0,
0xa233e5b14546c9640003d5c80024854805450a10088a1c4002a558800563170007e2f60015a2e80d401998003fb3700085270062006ec000181c400a81990008a68600162cec002104d80052b3ee004f49200012b02000c1648002cafae003e23006000062001c01a800573c3000a0,
0x20003e54c00271328000b17002300,
0x1000202e60013895400030a801100051000a10e6001669db800749c018801b803500071002a02e201541a16163838c80463701008c09140001c4b016003c3000a0,
0x20007855c002314f8002917402b00,
0x2000905dc002314a8001a95402a00,
0x402ae857000b60ee0016aadc0013c5d51ab82bee002f689468a2d0400224cc01a00099000b451900846a12010844b01600197000b26edc00ba4d00a4001a800572450000758100060c14001900c400383c3000a0,
0x1000625d2000c0bc2018f1704031c05b0007d64a000ec1e80cc019b8004297b000ad071002c04e4002c1c1516380baa35705f5c007ccfb8013cca016003c3000a0,
0x20008ca94000f42a402a3aa08062863e001101e80cc015b7001697b000ad272001602e80d400dd800031990008a68600170a14000b19f7002799402c00,
0x5109f2f08063c5720009216c001e15880056321000750f4066005ec002b49c800582fae003e,
0x1868e066c00019c08004b9b80350017200174ccc001f19b700269340290006a00172cec002119f7002799402c0023006000c140019098010803c3000a0,
0x100aa0d0b0d5c05d01a803c3000a0,
0x20002654c002692f8001517002300,
0x400070b98004d26f000292a004400142011b4398005ea7ee001f3720017893400029c240230a448051112e00176062001c160400182c90005976dc00da4c008400188005bbc3000a0,
0x20008e55c0023d528001f17402b00,
0x400120bb80047a95000352a8054001520157c3b8005fab6e002d27006200d320154c1c400b037ee005f,
0x100a3a1dc002d42b8005b2b70004f51a000604d00a4001a8006027700027509008429fb8007da2402a889602c0037186ae02ea8d5c15f70017997000a5705468e0d0400224cc01a00099000be260042000c4002dd60400183c3000a0,
0x400079328000a050804474c100c30c7c002203d0198024500007,
0x6400162018d0ad8002b2d30005c2f2001849db800749a614992cb000b8676001084600c0012480004b048044167dc009e6500b0005d51ab81b8c3570582000a84e00c4001c400b83c3000a0,
0x2000fa162018f5928003b07a03300,
0x6400162018d4ad8002c2d70005e2f20018806c0030d7b7001eb3700085270062000e2005c18240220b3ee004f32805800b128b0c52280003a850002d02a001822ea8d5c1608002a3c3000a0,
0x2018d02d019002d30005d2b6000b0b5c00178bc80061276e001d,
0xa800ab80034150022000a9004c05d00ac00284022385b0007d0e9006c0c7c00220b82d180325000760f406600c12011059f70027b0c80443,
0x4002c19d8004211803000,
0x190015b0005b0b100c6eb32018cc0d800642dee00372f20018ecdc002181d0188013b000c6591452644d00a4001a8006299b00006705458e06e30d5c05d51ab824900009582000a8cfb8013cca016002c4a2c3148a0000ea14000b40a80060bc3000a0,
0x10004556d4587aac4002b13a80061015000c117406a006ec00018cc800453330007f67600108062001419f7002799402c005edc007a4e00c4001c400a8343000c9,
0x4031a05a032005a6000b856c00160bc800650ba03500270062004600c000dd8000303880150031000a066400229a180064ac4a2c3148a0000ea14000b40a8006099402c00,
0x100a8c1580a8018d800381570008e61a000ced22885481c400b030880542,
0x4013005b0007d0ac05400cdb80134ab800459340290006a001985d00ac003a401b031f0008864a000ec1e80cc019f7002793002100,
0x6400162018d0ad8002b2d30005c,
0xc800ad8002c0588063558900c620680c0008d800672d70005e,
0x640056c0016c2c4031bacc8063303600190b22018c81d0188013b000cf5bdc006e5e400335c1516380baa3570582000a8cfb8013cca016003c3000a0,
0x52000d2015089b8003630b0006d6290088ac420111029011001530009a2e0046001c200d418d800419745ab000f4066004c0084019d800420188005067dc009e2e80d401c261ab09bb0000633200114d0c0034018800659140280032805800c12011054280016815000c1,
0x80632596001900e80c4009d80067979000d117406a006ec000180c400281990008a686001a00c40032d9f70027ac100054328058004500a0000a80060b0480441,
0x20000c6630d1c0dc8005e3c3000a0,
0x22000a10088e54c002718f800441705a300719008c6cfb8013ccd800031b80350017100c60b0c0034dc040230097000d2,
0x80006a550000c2e805600144002843a40198073000b34edc003a9140001c9a0148003480130,
0x2001385440008cb8011802688061a0e1008961ec001e99780043b110006907406200ccc001f19b8004313b000d52f2001a8e320118d9f70027a7ae001e230060004500a0000a800609b80350017100c60b0c0034dc040230097000d2,
0xac003a40198177000100e600048962018582d8006b27ae001e230060004500a0000a8006083a03100276001aa5e400350dc01a800b880630586001a6e0201181c640231897000d2,
0xe00174ba000245d00ac002880050874803300e60017a9320184c0d8006b9305a100074062004ec00354bc8006a19b000064fdc003e6e00d4005c403182c3000d3701008c0e1201185c640231897000d2,
0x20004654c00271348000c97002300,
0x400094b98004d2590000f2a00440014400284398006ca7ae001e2300600006200140982b0801b9000bc685858e04dc002d1608002a997000d8719008c6924000248a01400015000c1701008c0e12011844b800693c3000a0,
0x440014201194a98004d3970009e709008c225c003489801080031000da,
0x6000062018448d800082470000c2e8056001d200cc12b800101785a3004ee0004e66c000193f7000f9b80350017100c60b0c0034dc04023007202300,
0x180011ae001e031000a06e4002f1a1616382c10005532e001b89e4000892c800078508046d4d2000341c808c00b98006dbb6e006d260042000c400369c040230097000d2492000124500a0000a80060bc3000a0,
0x400295608002a19402c00,
0x40010cab80045aa0806282e8b56001e80cc008a014003410008917406a004d00a4015980024abb0004e57dc005e6600d0004c8006e815000c1,
0x1000966ca0012adc201571b0402ac057000b60ee0016aa14000b40a80060abee002f3300680025c003784c8006eb76e005d,
0x806250b406400a5c000e4ad80018a9ee0027,
0x400238ba01580155000510e900660ab2010ac8a01400015000c157dc005e6600d0004b8006f099000dd,
0x88002840213953000e153dc004e5c008c0038800713490008d035460a2d1c00380bc8006fab70004f268052000d2004c14640211a450000768200112afb800bc4b8006f2c3000a517406a006ec00018cc01a00099000dd,
0x540055c002382a402ab348805526b6001260dc0037cba2d5801140280002a0018225c003784c8006e8ba03500,
0x62000e2018889d8001b28b000375290084a152008c0290110029b000382a600134a7b8009c0a80060897000de5860014a2e80d4009801080031000e32f2001c86ec00018cc01a00099000dd,
0x2a000a900aac55c00239a4402a9097000de132001bad6c0024c8a01400015000c1,
0x40022caa8002613402900552000800d400398ba0158007480330541008504500a001a080044abb0004e57dc005e054003044b8006f2c3000a517406a006ec00018cc01a00099000dd,
0x20005c5600c800a801100058806250a10084aa5c000d89c0188003900063035460c2c1b0d585c380072970023000e2001ce5e4003909801080031000e3702001302e80d400dd800032850002d02a001826600d0004b8006f099000dd,
0x2001164d00a400aa8001e035000e653e000a45d00ac008a01400015000c157dc005e6600d0005d51ab82c10005532e001d0d04002244c8006ebc3000a0,
0x1c004e5c008c014e40213871000a333006800b0400154bc01980078803600ee001d2a320108c4b8006f382c2c7032e001d0d04002244c8006ebc3000a0,
0xa800ab80047054805442e8ac600c4c001b4b980070b490008d612000ca0680c0018d8004111ae001e675468bc9e400088a801100051000ea2f0066009a40005c3c401b0260805180ee001d2a320108d2480004b7ae005e2280500005400304cc01a00382c2c703720017825c003785d51ab82c10005532e001d0d04002244c8006ebc3000a0,
0x2000600d400399478007497402b0050a0005a054003045d51ab82c10005532e001d0d04002244c8006ebc3000a0,
0x1002c00e80c4001b8001d13b0003653dc004e6600d0009801080031000eb2f0066001e200d803b80076382c2c7032e001d0d04002244c8006ebc3000a0,
0x4001001a800732a0804282e8ac6001c808c00b980076aab0004b5290084a152014702980011273000215760009cafb800bccc01a00015000c117546ae0b0400154cb8007434100089062001d69a40005d304028c077000ec12e001bc264003752480004bc3000a0,
0x563002ee0011c5cc003b4aa01500294806250a900a8816c001b98980036b490008d612000ca0680c0018d8004111ae001e675468bc9e4003b83c401b0077000ec17546ae06e4002f1c1616382c10005532e001d025c00379a080044899000dd6f5c00bc4500a0000a80060bc3000a0,
0x1000011000ef,
0x80004011000ef,
0x70037111000f0,
0x1000682a805400540088002a40130050804460b600102c34001998d80038b3b0008467dc009e6500b001844022109b000de,
0x3800f49c018802f48063d07100c3c16c002059d7002711402800029000c006c003ccba01580074803602e0b4600e0b0d1c13d8001319b000064fdc003eb04001503d0198031f0008867dc009e6500b001948003bb0880442136001bc444003c1e180050011000ef,
0x80030ad50005d58a000aebc2018f1684031a037000495620015816c001ad5d700173330007c60a000c84600c0003d01980111000f0,
0x2000de4500a0018c80037014805410b100c7ac1c003100d8007aaf6e003d2e004600c5c001cd9b80042938031000e1006a00e200540cc61a381745ab0068586ae0e0400260dd8007a30880442582000a826c003783d0198031f0008867dc009e6500b00088800783c3000a0,
0x290026dc009a0d2015099a8003e30b00066,
0x10006f22805000c64001b40a4003030900065036001eec3c001d0ba015803310007b0b100c381d200d818840222273000212e0b4600e0b0d1c02980014a7b000263360000c9fb8007d608002a31f0008867dc009e6500b000980108026d0001b062001ec99400055304030c07a03300136001bc444003c1e180050011000ef,
0x10006c26805200c52015141a402a38160280022e000dec64001b5848003281b000f761e000e815a8a991988003d858802506210088814808800a98004cb930009d2e0046001c200d40ba2d580342c3570702001306ec003e09801080031000f663e001101e80cc01608002a09b000de67dc009e6500b00088800783c3000a0,
0x190015b0005b0b100c6eb32018cc0d800642c880632074062004ec0033d6f7001b979000f9582000a826c003799f7002799402c00,
0x1868e066c00019c08004b9b803500172001f4b0400150ca016003c3000a0,
0x8800a98004d85080466711008c4e6c0027c8880078097000fb,
0x80011953000994d2000304c008400188007e1705a3004f60004c66c000193f7000f9b80350017100c60b0c0034d304030c380804600f406600444003c00880077897000fb,
0x400130ab800462bae002e689460a24600c0008880078245000f1,
0x500045c0022c0a402aa955000470ae0008ca92018a40d8007f3570009256e0009e4d00a401548001f8348013051100844afb800bd5040314097000fb,
0x2000944dc00231588002115402a00,
0x2000e4c34003dd8a800353310007b62100a8815c004015d70017344a305123006000c7c002219f70027aa080628260042000c4003fcba2d5800ba035003760000cb0c00295a08004499803400132001fa1e80cc008880078245000f1,
0xc4009d700168388062b56a0008cabc001415f70017aa480629,
0x80049134029006a900aaa0d20151c0b01400117000936b1442acc64001b5a8402aa310805440ae00204c24001940d8008093002100062001fe5d16ac005d01a801bb000065860014ad0400224cc01a00099000fd63e001101e80cc019f70027897000fb,
0x2001a6b02018c1c040230097000fb,
0x402aa05602a006a60012255c00231ab80049097000fb,
0x5192ea750001e6c9460b2994000542c40312050804246c100ab098201461498002207602b002ee0020aacc001255d70017344a305123006000d0201541bb7002e93402900022001de25c003ec8880078245000f1,
0x2a000a900aa855c0022da9800481140280002900aa2d1c00415a0402a8097000fb,
0x440054c0026c284021217002300526000681c200cc14b8002407602b002ee0020ee230d5898480032a84806210360020cadc0013c9a014800348013051100844afb800bc8880078097000fb,
0x402ab05602a006b60012855c0023daf7002b897000fb,
0x310007100c444ec000cd458001ba91000322e00460015201538384019829b0004d0ec056005dc00425a651829b4880552575c005c0dc004199d800421180300067dc009e5e40040c980108024d0000a062002106ec0001961800529980340013200208444003c04b8007da45000f1,
0x1500054805562ae0011cd6c0024c8a014000148055369e002120d80a4009b80083897000fb,
0x310007100c464ec000d9478001da95000350a90046014808800a98004c970023000e100660a7c0014c3b015801770010b691442a4c2400195424031081b0010a260042000c400421c08004c1bb0000657dc005eb0c00294cc01a000990010468100aa05e40040c8880078097000fb,
0x1880038806122760001a92c0003d2a8000617402b000a1008dc1d200cc12d8001287202300268052005cc003f01a4009817900103586001a6e040025d3d8001327ee001f1340680066c00018dc01a800b90010c48a001e225c003eddd80079011000ef,
0x10000b2b0064005500a8002c4030a054802304a60001c14c000492d80008a5ee00172f200206b0c0034dc08004b89a034003360000c6e00d4005c8008624d0000a0620021a044003bd2280078897000fb,
0x400264b8011801510001d0e100660982014603b015801770010e4e6000424c0084001880086a7b00026586001a69fb8007dc08004b9b80350017200218444003c04b8007d811000ef,
0x8002a9970010f,
0x4002f04b8007dac100110,
0x7000f9b900111,
0x4000980880077a7f00112,
0x8055206c05200d2c0042c9b80083897000fb,
0x200096152014795d7001703700106230060006600d0004c40230382c2c7068100aa01d80ac00bb8008a27b0011312e001f6444003c0cb80087bc3000a0,
0x88002840213153000e153600070a34000bc0a4003001b0011555200082a2201088b82b18029f0005357dc005e6600d0004c40230178033000f1006c01d80ac00bb8008a382c2c7068100aa025c003eccb80087bc3000a0,
0x3100071002c04ec000cc1b80083118030003300680026201180b82b180178033000f1006c0e0b0b1c1a0402a8130021005210084814c00089348000c260805180ec056005dc00450188008b111000f012e001f69ec0044ccb80087bc3000a0,
0x8001b1380310052a0006a0e20188d424031081b0011751e00076152014713980010930021000620022c5e00cc003c401b029f000532e0ac6001d80ac00bb8008a2bee002f3300680026201181c1616383408055012e001f69ec0044ccb80087bc3000a0,
0x8004b8b900118,
0x146ae0b0400441e1800500b900118,
0x1468e0b0400441e18005038100119,
0x52000d2014489b80006978033004960001e954000303c401a80508046e4b60004a1c808c009c01880173000fc071002a025c003ecdc80088a45000f16860023426c0046ddd8007927b00113,
0x2001325c008c00a88000e870803504c100c304c0084013980010b8100119222001e0d0c004684d8008da7b00113,
0x8000595402a002b006400152014502c401282530000e0a60002496c000452f7000b978033000f20023a93400028188008e1b90011112e001f6d0c004680880077a45000f1,
0x15801770011e,
0x158c00cb800879770011e,
0x2014604b8007d8770011f,
0x4003f04d8008d97100120,
0x4000540880077a6100121,
0x108003100122,
0x40009d3f8008903100122,
0x40007d3b80092a6500123,
0x8004c911000f02e200240e0400464988009215100126]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolveEdge :
    runProof (auxBase false) .empty 1 traceEdge = (0,0) := by
  decide +kernel

set_option maxRecDepth 40000 in
def tracePath : List Nat := [
0xc0000c21800,
0x88002821100,
0xc8002c21900,
0xd0004c21a00,
0x70007a3c6000f,
0x4008880620800,
0x4010880a21000,
0x2880450230000a4060010,
0x4000900620800,
0x288449043000124060010,
0x51009a0c60003,
0x51089a0c60003,
0x4000a00a21000,
0x288851083000224060010,
0x5110aa1460005,
0x6110aa1460005,
0x7000a92d00003,
0x200058051080000620800,
0x5110b21860006,
0x7000b10d00001,
0x5108ba1c60007,
0x5110ba1c60007,
0x288c61103000424060010,
0x5100ca2460009,
0x5118ca2460009,
0x50c8d02c21900,
0x5108d2286000a,
0x6108d2286000a,
0x5118d2286000a,
0x6118d2286000a,
0x5108da2c6000b,
0x6108da2c6000b,
0x5118da2c6000b,
0x50d0e04c21a00,
0x5118e2306000c,
0x5110ea346000d,
0x5118ea346000d,
0x50c8f02c21900,
0x5108f2386000e,
0x50d0f04c21a00,
0x5110f2386000e,
0x5118f2386000e,
0x6118f2386000e,
0x5100fa3c6000f,
0x6100fa3c6000f,
0x5108fa3c6000f,
0x6108fa3c6000f,
0x5110fa3c6000f,
0x5118fa3c6000f,
0x4009080620800,
0x4011080a21000,
0x28a0850230000a8060020,
0x1c004253400010968000192900002,
0x4001100620800,
0x28a489043000128060020,
0x51491a0c60003,
0x7001194d00004,
0x4001200a21000,
0x51412a1460005,
0x51512a1460005,
0x7001292d00003,
0x200098051080000620800,
0x5089302821100,
0x5149321860006,
0x6151321860006,
0x7001310d00001,
0x51413a1c60007,
0x61413a1c60007,
0x51493a1c60007,
0x51513a1c60007,
0x50c1480c21800,
0x51414a2460009,
0x51594a2460009,
0x61594a2460009,
0x50c9502c21900,
0x514952286000a,
0x51415a2c6000b,
0x50c9582c21900,
0x51495a2c6000b,
0x50d1604c21a00,
0x515162306000c,
0x515962306000c,
0x615962306000c,
0x51416a346000d,
0x50d1684c21a00,
0x51516a346000d,
0x61516a346000d,
0x61596a346000d,
0x5089702821100,
0x50c9702c21900,
0x514972386000e,
0x50d1704c21a00,
0x515172386000e,
0x515972386000e,
0x615972386000e,
0x50c1780c21800,
0x51417a3c6000f,
0x61417a3c6000f,
0x50c9782c21900,
0x51497a3c6000f,
0x51517a3c6000f,
0x28b0c1203000828060020,
0x30b0c1203000828060020,
0x4009880620800,
0x4011880a21000,
0x1c006253400010968000192900002,
0x7001994d00004,
0x4001a00a21000,
0x7001a92d00003,
0x2000d8051080000620800,
0x7001b10d00001,
0x50c1c80c21800,
0x50d1e04c21a00,
0x50d1e84c21a00,
0x50c9f02c21900,
0x400a080620800,
0x4012080a21000,
0x28c1050230000b0060040,
0x4002100620800,
0x28c509043000130060040,
0x51821a0c60003,
0x518a1a0c60003,
0x7002194d00004,
0x4002200a21000,
0x51822a1460005,
0x61822a1460005,
0x51922a1460005,
0x7002292d00003,
0x200118051080000620800,
0x508a302821100,
0x518a321860006,
0x618a321860006,
0x6192321860006,
0x7002310d00001,
0x51823a1c60007,
0x61823a1c60007,
0x518a3a1c60007,
0x618a3a1c60007,
0x51923a1c60007,
0x61923a1c60007,
0x28cd21103000430060040,
0x30cd21103000430060040,
0x50c2480c21800,
0x51824a2460009,
0x519a4a2460009,
0x619a4a2460009,
0x50ca502c21900,
0x518a52286000a,
0x618a52286000a,
0x619a52286000a,
0x51825a2c6000b,
0x518a5a2c6000b,
0x50d2604c21a00,
0x519262306000c,
0x619262306000c,
0x519a62306000c,
0x619a62306000c,
0x50c2680c21800,
0x51826a346000d,
0x50d2684c21a00,
0x51926a346000d,
0x61926a346000d,
0x519a6a346000d,
0x50ca702c21900,
0x518a72386000e,
0x50d2704c21a00,
0x519272386000e,
0x519a72386000e,
0x619a72386000e,
0x51827a3c6000f,
0x50ca782c21900,
0x518a7a3c6000f,
0x51927a3c6000f,
0x519a7a3c6000f,
0x28d141203000830060040,
0x30d141203000830060040,
0x400a880620800,
0x4012880a21000,
0x1c00a253400010968000192900002,
0x7002994d00004,
0x4002a00a21000,
0x7002a92d00003,
0x200158051080000620800,
0x7002b10d00001,
0x50cad02c21900,
0x50d2e04c21a00,
0x50d2f04c21a00,
0x28d581403001030060040,
0x30d581403001030060040,
0x400b080620800,
0x4013080a21000,
0x1c00c253400010968000192900002,
0x7003194d00004,
0x4003200a21000,
0x7003292d00003,
0x200198051080000620800,
0x7003310d00001,
0x50c3480c21800,
0x50c3580c21800,
0x50cb582c21900,
0x50d3604c21a00,
0x50c3680c21800,
0x50cb702c21900,
0x400b880620800,
0x1c00e253400010968000192900002,
0x2001d8051080000620800,
0x7003b10d00001,
0xe002f33006800af2010bc4c40237bbee006f,
0x51ab38b88062873dc00cea8a88ce0b801180071000d05390084e2580b000cb70027b3d000ad63a00116b02000c03d019802e3000715e6000e6beb800f9688003630d0007a65a00130c9400249828003b17b0006f5b2000dc4600c0000c800673db000cf,
0x16001970000512a001a06600d000395119c0988063854100c506e30d5c05d51ab8340802500b6001a2b02000c03d0198017b0006f5c6000e2bcc001cd7d7001f118030005b2000dcb44001b01c800663c2a307158a000d006400339ed80067bc7000cd,
0x4001182a402aba8c8042353e000c02580b0015f700179970000533006800d7b8015c4c4031c2b90005e2e8056006e30d5c05d51ab807480370681006a0a64000f9604001807a033002f6000deb8c001c57980039afae003e23006000b64001b968800363c2a307158a000d006400339ed80067bc7000cd,
0x30a58c9b7000eb84a356137006a002e2018a1c780060aa2a23384ea0004a5c008c003880069a550000f2a00440014400349868003d1380310007200198a14000c96040018305000760f4066005ec001bd7180038af3000735f5c007c4600c0000c800672d90006e5a2000d891400019e380066bdb000cf,
0x2a002ae00166154000ccba2d580286c35613760000ae1a8b1c4ca016003c7000cd,
0x6400164002fdc351a3895ae002b2a00440015c000f16261018aac8042b0a10084aa12010844b8006aa970004553e000c044b800b95f70017ab90005c33006800aa40012c4c4031c2a0806285120006ca64000f96040018305000765c6000e2bcc001cd7d7001f2d10006c268052000d400351a251828b40803500f4066005ec001bd6c80037118030000320019c91400019e380066bdb000cf,
0x61618a848042132e0000a25c00354cc01a00098806184c6000449cc000993d7000f114c287158d46ae2f028d5c0dc01a800b9000d6689460a2d0200d412880006a590001258100060c14001d83d0198017b0006f5b2000dc4600c0000c8006724500006268052000d400351e380066bdb000cf,
0xe001d4ea000484e00c4002840223839000b1135468e2d1a8d5c58f51ab3ac4c283153a00088e130a1848b7000f1b803500701006c02e2018a03b5159c39ee0067545446709e4000a9328000ca61000172e0046001c40035c9a01480035000d448a0000c964000494c8001f2c08003060a000ec1e80cc00bd80037ae3000715e6000e6beb800f88c01800019000ce5b2000dcb44001b1e380066bdb000cf,
0x2a000a900aae55c002d1af7002b89602c002e80560065c000143a401b81b8c3571785460e2d328854d6261018b0c8054350a00064d130814489700172b90005c55200096a82018a1448001b2990003e23006000d0200d41828003b3c7000cd,
0x190015ae002b0b20017ee1c0030156800278570003c2a004400a92010a542402108508042d12e001aaa5c001155b800321340290006a001b2d13081454f80030112e002e57dc005eae400170cc01a00170c233855200096262018e15040314289000365320007cb02000c1828003b2e3000715e6000e6beb800f9688003613002100062001b0d0200d403d0198017b0006f5b2000dc4600c0000c800673db000cf,
0x18586291201445424021089602c00,
0x44001440001ca980060246c2831709850c245b800793c800142690001a4c100c305c168c004d01a0019b0000532a001b6b1a8c1c5e051ab8381000bc37006a002e400369a0401a8249000094b200024b02000c1828003b07a033002f6000deb64001b88c01800019000ce260042000c400361e380066bdb000cf,
0x10000748e0002014808800a98006025700015709850c297c000c48b7000f27ee001f37006a00e0200d805c40314076a2b38545446709e4000a9308000b970023000e2001b84c008400188006c2e3000715e6000e61e80cc017d7001f17b0006f60a000ec4600c0016c800372d10006c58100060064003392c800093db000cf,
0xc8002c8005f95ae002b0ae000ba540088015640215aa88042a0a2001a0aec001855f70017815000dd,
0xb56005ec001a8bb8005c1580320027006200d64002dc2c8003a83900074035460c2c1b0d585c08005e9bb000053280580025400379c351a389980340022805000a14000d00a8006ebc7000cd,
0x2b002ee001701d200dc1ac8005bbc2c3071034060004500a0000a8006ebc7000cd,
0x2015604b0160007602b0032dc009cd8c002e8bb8005c339000a66e5462bcd64002dda88005ab19000810720016206a8c1c48861038b46c357178186ae0e130d584dd7000f119000e04f2000509a4000699440225260806186090088226c0037d6251418a45000064920001296400049428001a37ae005e2280500005400375a0401a83c7000cd,
0x310007100c544eb800b5558002cab48042d56100858aec001855f70017815000dd,
0x1000b4699460a65500a801a4402a905480556,
0xe002d27006200ad4001581c8005f05480556,
0x32000b100c5856b800ad598002daad0004f,
0x8005c359000e42e805600e1c003003a4028d1710002b4d600050964000488a01400015000dd,
0xac003a402a5177000b86560014cd64002dd8c8004081a03000235c003ccea8d1793c80073037000e52a004400144003884b016002bb0006132e0000aafb800bccc01a0037ae005e22805000a94001215040314015000dd,
0x100c62b1c003800d0180011ae001e4f2000509a400069304030c09b000e749200012964000488a01400015000dd,
0xc4009d700168388062e56a000ac16a8c9582a402ab34880552,
0x100ab41d80ac01b58005d977000b86b2001d20dc00394a801100051000e24b200024deb801788a014002a50004854100c50aec001855f70017815000dd,
0x5ab002f6000d45dc002e09c01880359000b7072000e85600c8000d51828b06a345158945062164002c922800039140280068d450e2f030d5c00a8006ebc7000cd,
0x1c005a4e00c4015a8002b0388062e0a900a8c16a8c9598d51a2b19803400,
0x4000d4ac01900138031000b2000ea0e4002f98361ab0b87000c02e1846b0c8201521b18005c9785ab000ec05600dac002ecbb8005c359000ec691468a4c22015081b80072950022000a2001d6aec001855f70017998034004920001296400049428001a37ae005e22805000a94001215040314015000dd,
0x1000816360014806a8c145984022624500007,
0x1c005a4e00c4015a8002a0388062e56100c5816c0029d9480049b088054206e001ca54008800288007733ae004e32805800aec001844a800752bee002f22805000a94001215040314015000dd64100890443081458240220b4080350,
0xa800ab700258548054665a0012ec6c002999480049b0880542,
0x200142162018f19b70026af2a293e268052000d4003c17d7001f118030002a004400062018c428800772c6c3471675868bc6516b000cd80077a79000284d200034e130d5859240224b20804484c100c30c12011044d80076b46a287178186ae06ec003a09801080031000e1681006a0924000252c80009285000346f5c00bc4500a0000a8006ebc7000cd,
0x145062b1c0037d2280003015000dd,
0x20017c0e80c401c351a3893ae002d06e000b6b128a0c55a40216ab08042c48a0000eaec001855f700179980340002a001ba4c00840018800793c7000cd,
0x4002dc0d0180035aa335e235c003cdeb801788a01400015000dd,
0xc8002c8005f95b000390ae0008ca34000e14f70013b87000c006a001cc5c4000ad3d8007a150022000a2001e6a92010a44b01600197000054b200024a14000d00a8006e978033000f2001e26600d0009801080031000f2,
0x2018981d0188029aa2136275c005ab6c001bd685151a2b50005623006000152015580c8005b85b000a76b5466bccea8d1793c800732a4804294a20001adeb801788a01400015000dd2f0066006600d0009801080031000f22a004400144003acdd8007ab41000af65200126c22015099080046879000f1,
0x4003c19d8005533ee004f,
0x1000352b0064004e00c4002c8003a8390007460d840a25c308d788970027339000a66b20016ec64002040d8007b99402c0012a001ecca40024d84402a1285000346f5c00bc4500a000bc019803210008d0f2001e26600d0009801080031000f268d450e2f030d5c00a8006e950022000a2001d66ec003d5a080057bc7000cd,
0xc800ad700158588062455a0009ea4c001415240214aa080428566000b6aec001855f70017815000dd,
0xa2a360a900a88b6c001bd898003e91803000,
0x1900058806252b600072a5c00160b8611af177000b86720014cca40024dac8005bb1900081612000ee06c003e98b80051b36e004d32805800254003e55b800322c8a293251a000704d00a4001a8007c150022000a2001d66ec003d49801080031000f257dc005ed04002bccc01a00249000094b200024a14000d1bd7002f1140280002a001ba5e00cc019080046879000f1,
0x20016e0680c001ad8005c11b000142e8056001d201469358001427b000f44b2000244500a0000a8006e97803300,
0x1c00d654008801d640235851000d0,
0x188003880636275c005ab6c001bd5a8002b118030000a900aac064002dc2d5192f35aa335e4f2001ccdeb801788a01400015000dd2f006600da308d68b9800603848046169100aa4ca40024d84402a13210008d,
0xb580066c003f8a8011000508046d76dc00da4c008400188007e9bb000fc549008522580b0003c8007889b000fb,
0x4001a89c018801590008c58a000d00e4003318640221bc7000cd,
0x32002b6000d4162018dc0d800439390008a07600112c64002096251418b1480445621008889140001c0a8006eadee0037,
0x10008c2b6000d4c34001e89c01880039000be70e001805c308d799c80053359000b763200102b12018c40d8007b950022000a2002024c008400188008031f000ae67dc009e654003fd9480049b08805426f5c00bc4500a0000a8006e978033006420011a1e4003c5824022089b000fb,
0x2001e89e4000acdc2d600173000c0336001f2540088002840236bb6e006d260042000c4003f5c24023089602c004b2000241e4003c44d8007d83500102,
0x2000d6b33084ccac800462c4a283161900886914000181901080015000dd,
0x188013b0006a07100c6eb12018c40d8007d159000a20b600142c5c0028d9b700269310010463e0015ccfb8013cca80081ac8a293251a000704d00a4001a8008132480449136001f6b7b800dcbc01980079000f14920001296400049428001a015000dd,
0x1100153000e50a2001a00d4001a01901080133000ea12e000cca94001255d80030abee002f58d468e2e128c1840c8005bb5b000b82e8056001d200cc08a014002850003402a001bae04002f4dd800029980340032a000ce262018c16180082bc7000cd,
0x20000e148088012380006153000f749e001c60c2004c04b8003319500067,
0x402168520220056e000c854c003e41a80083b210008d0f20020c064002dd5f70017b5b000b8330068005d00ac004b80033098806300e900660b0c004148a01400015000dd,
0x4000f4bc800549300210027006200c64002041840213839000be03406000a7c0018dc351a3891ae001e56a000aab128a0c4dc80075a948042548a0000e5c008c01a080057b3aa345e6f5c00bc4500a0000a8006ea790002a4b200024afb800bccc01a003c7000cd,
0x4002fc2d01900057000652b5c0056ab400139c351a38a8c8042358a000d0afb800bccc01a003c7000cd,
0x2015683b0158036b000bb2ee00170d64003a498010800310010a2a004400144004252c8000937ae005e228050001c40042152800242a080628576000c2afb800bccc01a00015000dd,
0x10006a2f20013a5600c801888003e05900075035460a2c1a8d14599800529380310058a000d0914000181c800588320210068d450e24cc003b5e061ab81bb00005328058002540042d9d51a2f341000af33006800deb801788a01400015000dd4f2000541c4004212c800093c7000cd,
0x22002a6001821420119dc640231b9ee0067,
0x88002840232953000c072e001864c0084001880086b8480461,
0x100a901d80ac01918004c976e00476660013cc720111d8a40222b10804443280580025400438b80118007100108,
0x4001a8bc2d580158032002ee000f6162018d0dd7000f954c2a355a54506a9f4000c12a80007950022000a20021eb5c001c97b7001ea6d0002066e001584e00c40172800382650001907200198b14001a18640221a450000606404200054003759f7002799402c0012a0021c5c008c0038800843c7000cd,
0xac003a401b01770007b705450c25530a8d5c3800602550000f2a004400b5c001c82880087af6e003d66e001584e00c4017280038039000cc58a000d0c320110d2280003015000dd60900882cfb8013cca016000950010e2e0046001c40042098800883c7000cd,
0x8054c6660013c1d80ac019b700269770008026985276bbb800ecac01900059000b20ad454c8d1b0d5c5c08005ebc7000cd,
0x1006c01d80ac01c1514309770008670d868e2444000b4cd80002a7ee001f372002249b40007d725161cb92a286563200104b128a0c5328000cb1480445621008889140001c8a014002790002a4b200024a94001200a8006eb0880542609008826500b0004a80087397000c3262002205c008c00188008889b0010c5c144670a82018a038800843c7000cd,
0x201865338000f81a030004de0006046b800793f7000f9b8c356170e001805400880028800898310011126200220c12011044d800861140280050a0006805400374b8011802790002a4b200024b8288ce1504031407100108,
0x20000a6500b000dc80075894804250a404400a5c00154a980072ab700064576000c2afb800bda0800579980340054a00090a82018a00a8006e83500114,
0x200156cd40043d8e40223b3ee004f3280580025400438b80118007100108,
0x402a43230009b0ec05600ccc00278ad7001d9770008066dc009abb2884ec9801080031001165c945872994000658a40222a45000073280580025400438b80118007100108,
0x4000bd3f7000fa750002437186ac6994000658640221a450000606404200e3c00304a80110017002300,
0x4002e1ac8005b97402b00034060001d200d808d7000f382a286137186ac2e1c00300988008c150022000a20022ec12011044d8008aaad0004f51a000704d00a4001a8008a2a50004854100c504500a001428001a015000dd2e0046009e4000a8388008425900012,
0x1080031000062660018091a8a0c4a8011002c6a34710a2001d6d04002bc0a8006ebc7000cd,
0x4001a8ac019001390008458945062164002c9884022224500007,
0x8001c28f0011806a001ee4cc00300a8011000510011b6360010ec7c002b99f70027b46a2c7132805800254004384d8008d384a30617020017a064002dcdd8007a35aa335e6420011a5e00cc003c8008ca85000346f5c00bc4500a0000a8006e970023004f2000541c4004212c800093c7000cd,
0x3800b4980108013803100061002600e2018a81b800322ab0005d56a000aa152008c14a4021289700066576000c2afb800bccc01a000988063058600238a94001215040314015000dd,
0x402ad07602b006d6001765dc002e1ac8007493002100061002600dc00394a8011000510011d54a00090a82018a12c8000937ae005e2280500025c001995d80030abee002f33006800262018c1618008e015000dd,
0x1462b6dbb8016c1c40311364a30594da0003e5500a801458001fa65000190610084e152008c148402122450000712e000ccd828cd61a080057a61000170320016ed6a8cd79bd7002f114028004f200054964000494d80021a9ee00272f0066001e400478b8011800710010833006800262018c1618008e015000dd,
0xc8002c4031215b0003952600080a34000e01a8007b950022000a20023ea6c0010c0c8005ba9ee00276b5466bcc8400234bc019800790011e330068006540019c4c403182c30011c4f2000545c008c0038800842590001250a00068deb801788a01400015000dd,
0x10002a0e2001e69eb800784b01600118c305132e0000ad04002bccc01a0025900012228050006e00d401a351ab8ac4a283148a0000e054003745c800903c7000cd,
0x1180071000e02e60021c46b800784b016002790002832e0000a9a400068cc61a28a60806186090088226c00485a351ab8ac4a283148a0000e924000252c800091140280002a001ba6e00d4005c800903c7000cd,
0xac003a4028d177000b84d600050d64002dd3d7000f01aa3061231860c2964000488a014002850003402a001ba6e00d401c08005e0b900120,
0xc0000c8005b91ae001e6b6001709e4000acba2b180259000122280500005400374dc01a800b900120,
0x700159580320055a0009e164001d41a80091b06a356170e001804c0084015240214831000f250a00068054003744b016001710012432e0000a6600d000dc01a800b900120,
0x1080031000062660018091b0c145c26183091ae001e4f2000541c400494b880092346a287132e0000af028d1c1a080057998034004b2000244500a001428001a015000dd37006a00e04002f05c800903c7000cd,
0x146ae2d130c1456251418b408005048900c220680c0008d7000f279000284d200034982018604d80093150022000a200244924000252c800091140280002a001ba6e00d4005c800903c7000cd,
0x100005331868a26500b001a351ab88950010e60900882b128a0c44d80090a450000702a001ba5c4000ad3d8007a0790012737006a002e4004812c800093c7000cd,
0x80003246c34510640420066c000149980060346a2c7132805800e128a1844a80087304804411360024c5400880028800941710002b4f6001e81e40049d2c80009015000dd37006a00e04002f05c800903c7000cd,
0x4002ddad8005c01a030002e80560046b800783a401982790002b0e4046005cc004384d01a0019b0000532a000ce25c0019961800949b803500172002404500a0000a8006ea5900012,
0x10000110012a,
0x800040110012a,
0x700371110012b,
0xa3471709860c2b12880c5c040030284806210340600046b800b80b80030abee002f33006800f1c0033408800951110012b,
0x2000b4ac4001414c4021329080424,
0x2000b4ac4001414c8001f2910003a,
0x80035179000a9270062005600c8018c80040839000b10b20016406a8c1859d70027346a287170d440e2f030d5c1c08005e9bb0000532805800254004bccc01a00341000af22805000a14000d162514188150013022200256f1c0033408800952450012c,
0x3100275c005a0e4002f95a8002a0370005b,
0x2000d45e4002389c0188032300094072000e8cac0029d8361ab0b3ae004e3760000a6500b0004a4021215803200526000a0162018b159800991300210070d468e20c4004c56251418a850003422805000054004c15d800972a08062833006800444004ade380066a450012c,
0x46005cc003143840217399000c4575c005c06a8c1848c618309110012b,
0xac6005cc00314bb80059b99000c4689860a20680c0008880095a450012c,
0x8006201aa30517360018ad1c002ccb8011801750005f0e10085caeb800b88c8009a95402a000aa00066a1c004d0cc01a00341000af5310084c2580b00122800961110012b,
0x400315cc51ab317002300632001021c2010b80d51830abb0006150a00068e04002f14c402131110012b,
0xa4001a800191370013650e0026805c004dd5f70017b81000bc12c0580065c00014dc01a8019803400,
0x8009a95402a0026805200154000cc1a80019286c3061,
0x1480137000b306a00064d128c1454351830819000c47360018a5500a800b8011800548051d0e1008505d40017c3b8002f2a300130575c005c464004e54c8001f198034006820015e2580b00122800961110012b,
0x1c00365500a80136800108548051c2b0064001c2010b03b80029059000b256600264d1a8a1c55d800308150013a4e60004e9dc000b926800061300210006200270a42010904b0160027b0002c70d440e265c000153f7000fbc0a3570702001786e00d401a080057abee002f33006800f1c0033522800960110012a,
0x1800019000c423600084e6c003154c8001f1110012b,
0x1000b3268052005500a8001a800190550006950d86ac2b1b0d5c4dd80002b86a2c7132805800252010a039011801730013c689468a25d40017d5180098304805415320007c6600d001e380066a450012c,
0xe00272e004600a740010c384021729880426,
0x20017c0e80c4001b8002293b0003d53dc004e5c008c0038402162b300132260042000c4004f94a8001da9080424,
0x100081035460c2c6c002a1c08005eb3ae004e3760000a6500b0004a8009fb86a347158945062a14000d08a014000150013d2f0066001e4004cd5d800970bb0013b33006800444004ade380066a450012c,
0x20000a6530b1c4dc61ab8b84c306158900c62a12018840d018003c7000cd,
0x4004f0b801180178033000e1008501e2018a151800982bae002e23200282e0201181a2402a89110012b,
0x1180173000c50e1008dce6201199dd800969110012b,
0xe001b2b0064006e16b000aa015000588063e32dc009a154000cd7d7001f1340290066a0013ea1a8c1848c01800035000be032001880ea8c5b9cd80065bb08046c66100898e0201180cd800a11300210057200260a82018a1368000f831001434ca0003098201861dd800968110012a,
0x4002819b70026b2480549328b58001d80ac00dd7000d977000b32b0064005500a8002c4031f134029000aa00066beb800f81a8005f3150007d50d460c24600c0001d518b3019000c47360018a5c008c0038800a226d0001f4ca000309820186188402222990003e701008c0d1201545c84023219b00142260042000c40050c88800958110012a,
0x805194ce0003e1d80ac01377000d977000b32b0064006e16b000aa015000588063632dc009a154000cd6d800379340290066a0013ea1a8c1848c01800035000be032001880ea8c5b9cd80065ab900130761008d8a82010a1c04023034480551336002844c00840018800a197803300662001381e40051588402223bb0012d,
0xe001b370b58005600c800cb7002695402a000b100c6c4d00a4002a80019adb0006f06a0017ccd40027d435183091803000075462cc06400311cd80062a6d000212e0046001c400519988004e178033000f20028a9340003098010800310014370d440e2f030d1c0cd800a139080464701008c0c42011104d800a02990003e22200256914004b1e3800668110012a,
0x46001c200d40b980062b42c305173200188d1c005040d0180011ae002e57200260a82018a08880095a450012c,
0x1c009a4c0084019a8004f934029000610089c062018841a8001933ae004e50d86ac24530a185c08005e9110012b,
0x380134980108013402900061002a00d20150c1d80044b0f0008b66a00142c54001fc2c80059342c357068d458e2f0a881c5c2800a4872023002e600278c7c002b99280048b310009c2f0066001e400521c08005e9bb000056210088826c0050182402a0b3ee004f328058002540051de3800668110012a,
0x61430b808006022dc009c06c002a99f700279110012b,
0x700269340290066a0013e4c0084001a8005f019000810610089c0ec002958d800523308044c,
0x1580074805482edc008ec8c002658e80043b33000a4,
0x100a92c9c002803b01580336e004d2ee001004d00a4009801080034805420610088cc2c002098d800a6b150007d03200188e6c00314b8011800710014c67600296e1a8b1c5a261a2899b0014a328058002540051d82402a0b108044413600280444004ade380066a450012c,
0x62000e2018889d70016a8b0003f56a000a8a6c001695d80030abee002f,
0x4031383a03100035460ca16a8c9949d8001eb850013f53dc004ee5c0030cbc01980170023000f100c501c2010b151800282b30014f576000c2afb800bd4a8001da9080424,
0x2a000a900aa855b8006da98005d1b85ac004da0003ed830d161b9510af196e004e4c900c32982018619c80054b210008e0f4066005ec001a8ac019001380310063200102164001d41c8003a01aa306160d450c2e1b0d1c4cd800a81300210006200286e4201191c040230285000346f5c00bc4500a0008880095bc7000cd,
0x10006a270062005e4002581c80058b0880442,
0x33002f6000d41e200d409c8004ab43000ee641008905600c8019580053859000b2,
0x2000d45e4002589c0188030900077072000e806a8c1858351430a8500034,
0x4031507a03300076001065ec0046d88402222aaa2c3a5d5450769b40008526800062eee003b4d20003a1c40054d2480005031001526560014eceb80138ca0160009500151228050005600c8002c800592c4a283102a0029c26c0050122800961110012b,
0x2b000e900a985dc002199980052319001550ae00078a5a8c995c2800aa397000c32e0046001c40054c9801080031001526560014e5600c8002c80059346c35717020017aa14000d19d7002719402c0012a002a2b128a0c44d800a01140280002a0029c444004ade380066a450012c,
0x2015203b01580323000992ee0010cccc002919d700271110012b,
0x7001daecc2b3b2ee001005600c8016651499934029000b100c2c9b40007d26800061300210006900a84c54001f41d800418308044661600104064002058d800aba5b0002a4ca000325c008c0038800a6386c34714f60005866c000153f7000f9b900156675c009c6500b0004a800a8ac4a28312280500005400539884022209b0014048a00258f1c0033408800951110012b,
0x30000320018846b800b9cd80065ab900130761008d8a82010a08880095bbb0012d,
0x7000d958032002a805400162018502a4028aa53000234ae0004a9b40008438800aca73000274ee0005c9340003018800a189602c0032e0000a26c005013d8001627ee001f37006a002e40056122800960110012a,
0x32002b5c003616201851368000fa53000224c900a32982014603b01580177000b32a805400154001a49a014802c6a307106a0017cd14003b80c8006203aa316e67546adce6c0032d5c800983b08046c54100850d04002c1c351038bc0c3470336002b4e04002f1398001383100143136002809ec000b13f7000f9b803500172002b0f1c00335dd800968110012a,
0x1c00365600c800aa01500058806140a900a2a94c0008d2b80012a6d000210e2002b69cc0009d3b8001724d0000c0620028626c005013d8001627ee001f37006a002e40056122800960110012a,
0x4001a8bc2d18015803200270062005cc003142c8003a8390007458985062e640031183800a5916e004e03600154cfb8013c8880095a450012c,
0x540055b8006cac01900055000694da0003e16201859635183883080446075462cc064003118d51ab339b000c54b60005499400064b8011800710014c676002ba6500b0004a800ae386a2071781868e066c00569c851ab22990003e52200074c42011104d800a0381000bc4f6000589fb8007cdc01a800b90015878e0019a444004ad22800960110012a,
0xa800ab7000d854805144da0003e94c00089324030ca60806180f4066005ec001a89c01880039000be70d464ca06a8c1b41b514b7397000ca56a000a8ce40054dd8402362b08042c2b006400164002c9a351ab8ac4a283152a00076a42010900a800af273000274f6000589fb8007cdc01a800b90015876dc00da4c00840018800a189b001407760025a044004a9e380066a450012c,
0x1500054805142adc003694c0008d36800108710015f4e60004e9340003018800a189b001404f6000589fb8007cdc01a80158032000b200164d1a8d5c562514188150015e172002b0914004b1e3800668110012a,
0x4005519580053b86c3471675c009c66c00014ca01600095001602b006400164002c9a351ab8ac4a28312280500005400579c08005e1b803500172002b0914004b08880095bc7000cd,
0x8055306c05200d3c002d09b8005995402a000a900460d12015444b800332c300161,
0x11801730013c0e1006605e16ac003b015801770016217406a006ec00014ca80033ac300161,
0x66001e2018a0bd8009f2a30012f12e000cc2e80d400dd8000299500067586002c2aec001840a800b1abee002f,
0x80071836029006b6001704dc002cda2800590190007c2ea000a616a8c9918961ab22b30014f726002a093400030980108003100164228050000540058dc08005e8ba035003760000a6540019d4840212097000662a805400152008c161800b0a450012c,
0x28a9958a8003eb850014c03200188cea8d5b9cd80065b97000ca572000bcec2011b03a40198195000670a9004602e2018c188402223b6e006d260042000c40050c4d01a0019b0016512e000ccb0c005854c8001f3bb0012d,
0x640016201850ad7000da53000234da000425500a8002a4011824d0000c4e60004e9ec000b13f7000f9b80350017100c600c40050c4d01a0019b0016512e000ccb0c0058408800952450012c,
0x200148c64002059d7002701aa306d22805000ad4001500a800b33b08046c56100858cc20113039800b3bb6e006d260042000c40050c4d01a0019b0016532a000ce25c0019961800b09110012b,
0x110005100168,
0x8000705100168,
0x40003d228009605100168,
0x7003595100169,
0x10013970d440e265c00015e051ab8381000bc37006a002e4004b88d70017198034006820015ef1c0033408800951110012b,
0x4002ccaa01500134029000aa000660d4000c94351018ac6a357117100c50d128c1443d01980019000c42f600278e6c00314cc01a00341000af546002605d40017d5d800b6a990003e02200254f1c0033522800961110012b,
0x1000b32a8054004d00a4002a800198350003250d86ac2d128d145c351038b048054178186ae02e80d400dd8000299402c00129008501c808c00b9800b71750005f54600260aec005b54c8001f198034006820015e914004b1e3800668110012a,
0x4002d89a01480354a205506900aa4c54001f9a85112a34aa225663200102c44001f1ad8005c01a0300022a000c446b800b95c8002f17402b0057dc005e044004a828800b41110012b,
0x200260aeb800b95040314118030000f40660006400310bd8009e39b000c52e0046001c200cc03b800b80ba035003760000a6540019c4b800332c30016f6820015e6600d0014c8001f1110012b,
0xc4009d7000e838806124ea0004892c00069324028ca60805180ec056005dc002ccaa01500134029000aa000660d4000c84d800b885100168,
0x1000cb76200192e6400311c8800613bb0012d,
0x38012d968004b9945ac00651008946ec005c8195109d26aa293a5c185670982014603b01580177000b32a8054004d00a4002a800198350003250d460c2e1a881c5e061a383448055133600284e02011815480025a89000365d54447cbeb800f88c0180001900173741008d026c005c55c800982a0804282a2002d2f1c00334088009505100168,
0x800b926b0002950d440629ec000b16351ab8a7ee001f689868a26e00d400cd7001730500076172002e84600c0000c800b9ab900130741008d0a82010a04d800b88510016802200254f1c0033522800961110012b,
0x1c00966516b001968004c1bb0017207100c6c16c00269355149d2eaa223e5b54467cc920152590402a43330009f5c185670ae40017c3b01580336c345d2ee00166ddb80174aa01500134029000aa000660d4000c94351830b86a2071781868e0d1201544cd800a12990003e701008c026c005c5308000ba75000255f5c007c4600c0000c8006239b000c52e0046001c4005d4a8800b48510016878e0019a044004a88880095a550016b,
0x3800749c018801340290007100c240d20144d258000ea4f000214d6000529bc000c13d8001627ee001f37006a002e4005d93a8001287100175136002e2144005a008800952550016b,
0x84001840225132e004d6560014ecd400279988004c859000bf62900a8ac4201511904022409b00171,
0x80037978033005b14426c1e201868184022503b000986560012ecbb8012caa0150005500178268052000d4003dc8c018002990003e5a144468a44000e99280047b2080448136002e29ac000a53d8001627ee001f676002bae1a8b1c5a261a28b04805413360000a6500b0004a800bb9510016978e0019a914004b028800b40110012a,
0x20014cca40024d8c80040b0900077036002f2cec00575c351638b44c34513360000a6500b0004a800bbb2080448136002e2c1201505e380066a450012c,
0x2a002adc009615201535968004c336e004d07100c644c3084d9655111b0770005e26805200b6c001bd5d70017035000f723006000a64000f84d800b8ad0a2234522000746500b0004a800bbb250008f60900a82544005a428800b41110012b,
0x62004ec001b41c403192d4c28355954446c45b801396d80037b39000a823200110c64002040d800bdb1f000ae2f0066001e4005214c8001f09b001715a144468a44000e99f7002799402c0012a002ee954005ac28800b41110012b,
0x2888d964403192db0006f076001305e16ac019770025977000b32a8054004d00a4008c018000550003306a00064062018c54361ab0ac6c357170d458e2d130d144cd800be381000bd376002f4c940023d82402a0a990003e32805800254005dd904022409b001710a2002d0544005a5e380066a450012c,
0x10006f2f006600b62884d83c4030d0308044a07600130cac0025d977002595402a000aa00066a1a8c1859280048118030005320007cb42888d1488001d32080448136002e29ac000a53d8001627ee001f70d440e2f030d1c0cd800029b80350032805800254005ddc08005e0b90017d2a2002d2044004a9e38006685100168,
0x800523310009963200102c44001f00d800bf33b0015d70d440e2f030d1c0cd80002b81000bc37006a002e4005f5904022409b0017132805800254005dde3800668110012a,
0x40015cab8003daa5000492e8056001d201521918007ba850003206c05200ada8b0f49b7000eaf6e003d270062000e201849868003ca4b0001d611008849ac000a4198001727b0002c4fdc003e6500b000b801180275000252a2002d2144005a008800952550016b,
0x20011ac8c005f03c800a4381000bd3760030006400311cd80062970023000e2002fe254005dc4d800b89110012b,
0x2018d82d8004d03b000945b54467cc8201521998004fb2b00097572000be1d80ac019b61a2eb2ee004b2ee00166ddb80174aa01500134029000aa000660d4000c94361ab0b86a2c71689868a266c00604dd800c02990003e136002e26500b0004a800bba750002560a000ecbeb800f88c01800019000c47360018a5c008c0038800bf9510016978e0019a914004b08880095a550016b,
0x7000e93803100268052000e2018481a8003424b0001d58d46ae29ac000a5a261a288330002e4f60005866c000153f7000f9b80350017200304c14001d80c8006239b000c54ea0004a5c008c0038800bf99402c0012a002ee26c005c5e3800668510016848a00258044004a88880095a550016b,
0x2001804c008400b88000f0308013049100a2425c001993580014a7b0002c4fdc003e6e00d4005c403182c300183136002e2544005a428800b40110012a,
0x66005ec000443c4030d138c3163075462c6a34000e09a014800350018471e00190e928ada5c251ab0a850017264a00120d128c145828003b019001732e805600e82011a03a401983208044812e000ccd04002c0cd80002995000674d6000529ec000b13f7000f9b80350017100c60b0c0060c4d800b8a550016b75e002d8914004b028800b40110012a,
0xe001d270062004d00a4001c40309034805134960003a93c000853a80012871001854d6000529bc000c13d8001627ee001f37006a002e2018c04b800332c300183136002e2954005ac28800b40110012a,
0x140001500186,
0x8001a01500186,
0x7002f11500187,
0x4002e1ac8007191500187,
0x800c517402b0049a000161d20146924402890110012a,
0x6400164002fcad700158570005655a0009eadc001915f7001795100169,
0x288959ad8005c319000812e80560006c0062c3a4028d3488055206e00318a9400121504021426b0002912c058009ec000b0cb80002a7ee001f0a2002d04540061c0a800c30110012a,
0x1008442580b00019510ab28b0004b32dc009cd6c002e15040314339000a92e8b56001e80cc01558002697b0006a55dc0056d428c950ac019001380310063200102164001d41c8003a01aa306160d86ac2e04002f4cc01a00341000af70d468e2444004ac8a800c3815001862a2002d2944005a942800c43c7000cd,
0x8001c958c32552f006600d14002c5ab8005b07880628074062005d400129518002393ae001d54e00318a34000e09a01480034805120660003692c000693580014a75000254c20002e5c008c004b0160027b0002c0e20031a65c000153f7000f9b90018e33006800e1a8d1c4a8800b4a550016b50a00310144005a008800953c7000cd,
0x56005dc002e03a4028d358a215606e000980c2010a9504021411500187,
0xa4001a40289136e001d4960003a9d40009438800c82ab0004d55dc00569ac000a5a85192a1580320027006200c64002044b0160027b0002c0b2000ea0e4001d00d51830997000054fdc003ec1a8d585c08005e1b8035001720031ee1a8d1c4cc01a00341000af4aa002d605400618a8800b4851001684a2002d4044004a942800c43c7000cd,
0x10000c49e003140c2004c16151018896a2c3117406a006ec00014ca61618ac70019133006800914004b142800c40110012a,
0x80020957000b35120006e4d00a4001a800c9344a30516820015e5d00ac014d8002f2bb0006157dc005e6600d001228009601500186,
0x8055206e001cad2a889583d800543190008103600326d6c002e1528002497402b00576000c2afb800bc4b51618b3ae004e17406a006ec00014ca61618ac70019133006800544005a428800b41150018750a00310914004b0888009581500186,
0x66005ec000e43c40317158c325d0b5464ba0ea8c58dbb7002ea8d0003826805200d928c1641a8007bb84a3061576000c2afb800bdc08005eb20805486c100ab025a8b0c45d01a801bb00005329858626600d001328000ca750002571e001825c008c0038401980770019458544062b1c00644a8800b4a850018802200254954005ad228009601500186,
0x10015763200102c44001f00d800ca970023000e1006601dc006505d01a801bb0000532985862b0a880c563800c89980340022a0030e914004b142800c40110012a,
0x20000a6e30d5c0cc61a38194c2c7068100aa0e0201181604031809b00196,
0x20010a56c001a9848003c13803100,
0x10006b2b006400b328a0cd26800058588063659100c64922018481d800cc2db0006f636001505e00cc008c0180033ae004e328058002540065de151838ac4a283158100c6005400618088009509b0019622a0030e444004ad22800963c7000cd,
0x100c340e80c401358001493ae001d4f5c003c6e30d5c1a0401a81340290006a001eec82011208c0180019402c0012a0032ef0a8c1c56251418ac0806304ea0004899400061304030c07b001991360032c144005a08a800c39510016902200254914004b00a800c33c7000cd,
0x20010cc6400660ba015801790008e0e900a90c8c003dc1c400a8037000e506404200aeb800b89980060198c347070986ac2d0b0d5c1c08005e9bb001802e0046001c40066952800242a0806280f6003326500b0004a800cbbc2a307160a000ec4600c0016251418ac080630222002564540061ca8800b4a85001881360032c05400619e380066a450012c,
0x16b000dd7000e99b0018c268052000d201549a58005ca75000246c1866b099201865304030c07a033002f6000d45600c8009c0188005900075072000e8c1a8a185c351038aa5000487820032ea82010a1a0402a83808046012c05800daa88978cb70027339000a665200126c82011216251418ac080630612000eec64002040d800cd851001681360032c05400619e3800668110012a6f600312444004ac8a800c3a450012c,
0x16b000dd7000e99b0018c268052000d2015582b80028b5aa235e54900c52a82018a1596161e339000a90f406600bca8a0f4bd800352f6e003d2b0064004e00c4002c8003a8390007460d450c2e1a881c5e0800cbb808046012c0580065c0055d3880011a75000252e0046001c4006718c80040b110007c03600336b128a0c5604031837b0018902a0030cf1c00334088009509b0019622a0030e944005a92a800b5a450012c,
0x1a800b90019d,
0x8005e0b90019d,
0x7000f9b90019e,
0x4000b0088009527f001a0,
0x4000c028800b427f001a0,
0x4000a428800b427b001a1,
0x1000142e8056009640004c3a4028d2488051222a0030e6e40067828800b426b001a3,
0x400300b88000f1300210049100c240c2011881d518b1b8aa306351a000700d400691c7800643a5000c6741008d02580b000bc01980197000050f1006a06630d1c1a151ab811803000785440e2e128c184a8800b4a6b001a31360032ca1400621d7800b61b90019e7020033e2e40067408800953c7000cd,
0x2001805c4000789801080248805120610026025c00198a8800b4a6b001a3,
0xcc00bd800088788061a271862c60ea8c58d468001c1340290006a0034ce3c00321d2515b497402b000e900660b0c00695928004832080448709460c2954005acdc800cf26b001a31360032ca1400621d7800b63810019f,
0x8000e133000c04c20002e5c008c0038800d3b84a30614d600346544005a542800c43810019f,
0x8003b81b001a8,
0x8004081b001a8,
0x198017ae00170f100c3097400058ba015802630001a49a000161d20146924402890110012a4d600346144005a04d800cb1b90019e,
0x80060130021002e20003c0c2005412440309342c2c70075462c6f0a881c5468001c38f000c7751452d40d4006add04023409602c0032dc009cce4002999480049b20804482a2002d29ac0068c4d800cb3810019f78e0019a044004a9d7800b61150018722200256c64006a984800d4a8500188,
0x806190f40660099c00090bd80035276e001d270062005600c8001c8003a059000bf60d450c2e1c006b02b8002eaa90004c268052000d4006ad50402142c4c2c3112c05800aea8d5b8cb70027339000a665200126c82011200d800d409b001960a2002d06e400679c0800cf8150018648a00258a14006205c800cebbb0012d222002564540061d8c800d5309001a9,
0x1180071001ad,
0x8000b871001ad,
0x4000952a800b5871001ad,
0x40008537800d1071001ad,
0x40007135800d1a61001af,
0x40006d35800d1a61001af,
0x100c2626c006580d800d424f001b1,
0x2001805c4006b8a8800b4931001b2,
0x1880039001b4,
0x1450c205400619c0800cfb87001b5,
0x1c003a6e4006793a800d8139001b6,
0x8003ab07001b7,
0x1480137001b8,
0x1900059001b9,
0x4001a019800d9837001ba,
0x800d5837001ba,
0x800aa015001867020033eb14006f1c3800da959001bb,
0x1600095001bd,
0x4002998c800d5329001be,
0xe004e22a0030e444004acca800dfb39001c0]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolvePath :
    runProof (auxBase true) .empty 1 tracePath = (0,0) := by
  decide +kernel

end SlotProof.Aux

/- Semantic verification of the two auxiliary projections. -/
namespace SlotProof.Aux
open Finset SimpleGraph
open scoped Classical
variable {path : Bool}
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

private def Missing (H R : SimpleGraph (Fin 7)) (s : Nat) : Prop :=
  ∃ T : Finset (Fin 7), 2 ≤ T.card ∧ H.IsClique (T : Set (Fin 7)) ∧
    (∀ a : Fin 7, ∃ b ∈ T, ¬ H.Adj a b) ∧
    (∃ i ∈ T, 4 ≤ i.val) ∧
    (∀ a ∈ T, ∀ b ∈ T, ¬ R.Adj a b) ∧ ∀ a ∈ T, s.testBit a.val = true

private def valueAt (H R : SimpleGraph (Fin 7)) (i : Nat) : Prop :=
  if i < 64 then H.Adj (Fin.ofNat 7 (i / 8)) (Fin.ofNat 7 (i % 8))
  else if i < 128 then R.Adj (Fin.ofNat 7 ((i-64) / 8)) (Fin.ofNat 7 ((i-64) % 8))
  else Missing H R (i-128)

variable (H R : SimpleGraph (Fin 7))

private lemma decode (i j : Fin 7) (h : i.val ≤ j.val) :
    Fin.ofNat 7 (edge i j / 8) = i ∧ Fin.ofNat 7 (edge i j % 8) = j := by
  unfold edge
  rw [min_eq_left h,max_eq_right h]
  constructor
  · apply Fin.ext
    change (i.val*8+j.val)/8%7 = i.val
    omega
  · apply Fin.ext
    change (i.val*8+j.val)%8%7 = j.val
    omega

private lemma edgeLit (a b : Fin 7) :
    valueAt H R (edge a b) ↔ H.Adj a b := by
  have ord (i j : Fin 7) (h : i.val ≤ j.val) : valueAt H R (edge i j) ↔ H.Adj i j := by
    have lim : edge i j < 64 := by unfold edge; omega
    rw [valueAt,if_pos lim,(decode i j h).1,(decode i j h).2]
  rcases le_total a.val b.val with h|h
  · exact ord a b h
  rw [show edge a b = edge b a by simp [edge,min_comm,max_comm],ord b a h]
  exact adj_comm _ _ _

private lemma redLit (a b : Fin 7) :
    valueAt H R (red a b) ↔ R.Adj a b := by
  have ord (i j : Fin 7) (h : i.val ≤ j.val) : valueAt H R (red i j) ↔ R.Adj i j := by
    have lim : edge i j < 64 := by unfold edge; omega
    rw [valueAt,red,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
      (decode i j h).1,(decode i j h).2]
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

private lemma tinyMask {s : Nat} (small : s < 16 ∨ s = bit s.log2) : ¬ Missing H R s := by
  rintro ⟨T,count,_,_,⟨i,hi,large⟩,_,inc⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne count a
  have one := inc a ha
  have two := inc b hb
  rcases small with empty|single
  · have bound : s < 2 ^ 4 := empty
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (bound.trans_le (Nat.pow_le_pow_right (by decide) large))).symm.trans (inc i hi))
  have singleton (i : Nat) (hi : s.testBit i = true) : s.log2 = i := by
    rw [single,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hi
    exact of_decide_eq_true hi
  exact ne (Fin.ext ((singleton _ two).symm.trans (singleton _ one)))

private lemma shrinkMask {s : Nat} (a b : Fin 7) (ne : a ≠ b) (m : Missing H R s) :
    Missing H R (omitBit s a) ∨ Missing H R (omitBit s b) ∨ H.Adj a b ∧ ¬ R.Adj a b := by
  obtain ⟨T,count,cl,maxi,outside,ind,inc⟩ := m
  have shrink (d : Fin 7) (hd : d ∉ T) : Missing H R (omitBit s d) := by
    refine ⟨T,count,cl,maxi,outside,ind,fun u hu => offBit (inc u hu) ?_⟩
    intro e
    exact hd ((Fin.ext e).symm ▸ hu)
  by_cases ha : a ∈ T
  · by_cases hb : b ∈ T
    · exact .inr (.inr ⟨cl ha hb ne,ind a ha b hb⟩)
    exact .inr (.inl (shrink b hb))
  exact .inl (shrink a ha)

private lemma baseMaximal (path : Bool) (s : Nat) (a : Fin 7) :
    Good (valueAt H R) (clauses path s a 0 0 4) := by
  rw [clauses]
  split
  · exact trivialCl _
  by_cases m : Missing H R s
  · obtain ⟨T,_,_,maxi,_,_,inc⟩ := m
    obtain ⟨b,hb,no⟩ := maxi a
    exact Or.inr ⟨edge a b,hasR _ (hasLink a (inc b hb) 7 b.isLt),
      fun h => no ((edgeLit H R a b).mp h)⟩
  exact Or.inr ⟨lost s,hasL _ (hasBit _),fun h => m ((lostLit H R s).mp h)⟩

private lemma basePair (path : Bool) (s : Nat) (a b : Fin 7) :
    Good (valueAt H R) (clauses path s a b 0 5) ∧ Good (valueAt H R) (clauses path s a b 0 6) := by
  rw [clauses,clauses]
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

private def FailSlots (path : Bool) : Prop :=
  ¬ ∃ S : Finset (Fin 7), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
      (3 ∈ S ∨ (if path then 1 ∉ S ∨ 2 ∉ S else 2 ∉ S ∧ (0 ∉ S ∨ 1 ∉ S))) ∧
      ∀ T : Finset (Fin 7), 2 ≤ T.card → H.IsClique (T : Set (Fin 7)) →
        (∀ a : Fin 7, ∃ b ∈ T, ¬ H.Adj a b) →
        (∃ i ∈ T, 4 ≤ i.val) →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

private lemma baseOutside (fail : FailSlots H R path) (s : Nat) :
    Good (valueAt H R) (clauses path s 0 0 0 7) := by
  rw [clauses]
  by_cases good : allowed path s
  swap
  · rw [if_neg good]
    exact trivialCl _
  rw [if_pos good]
  by_cases m : Missing H R s
  · exact .inl ⟨lost s,hasL _ (hasBit _),(lostLit H R s).mpr m⟩
  have win (a b : Fin 7) (ha : s.testBit a.val ≠ true) (hb : s.testBit b.val ≠ true)
      (ab : R.Adj a b) (lt : b.val < a.val) :
      Good (valueAt H R) (bit (lost s) ||| outsideMask s 7,0) :=
    .inl ⟨red a b,hasR _ (hasOutside ha hb lt 7 a.isLt),(redLit H R a b).mpr ab⟩
  let S := univ.filter (fun a : Fin 7 => s.testBit a.val ≠ true)
  by_contra no
  apply fail
  refine ⟨S,?_,?_,?_⟩
  · intro a ha b hb ab
    have offa := (mem_filter.mp ha).2
    have offb := (mem_filter.mp hb).2
    rcases lt_or_gt_of_ne ab.ne with lt|lt
    · exact no (win b a offb offa ab.symm lt)
    exact no (win a b offa offb ab lt)
  · simpa [allowed,S] using good
  intro T count cl maxi outside
  by_cases hit : (S ∩ T).Nonempty
  · exact Or.inl hit
  right
  by_contra! miss
  apply m
  refine ⟨T,count,cl,maxi,outside,miss,?_⟩
  intro a ha
  exact by_contra (fun h => hit ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩⟩)

private lemma baseTriangle (tf : R.CliqueFree 3) (a b c : Fin 7) :
    Good (valueAt H R) (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) := by
  by_cases ab : R.Adj a b
  · by_cases ac : R.Adj a c
    · have bc : ¬ R.Adj b c := fun h => tf _ (is3Clique_triple_iff.mpr ⟨ab,ac,h⟩)
      exact .inr ⟨red b c,hasR _ (hasBit _),mt (redLit H R b c).mp bc⟩
    exact .inr ⟨red a c,hasL _ (hasR _ (hasBit _)),mt (redLit H R a c).mp ac⟩
  exact .inr ⟨red a b,hasL _ (hasL _ (hasBit _)),mt (redLit H R a b).mp ab⟩

private lemma byKind
    (sub : R ≤ H) (tf : R.CliqueFree 3)
    (shape : ∀ a b : Fin 7, a.val < b.val → b.val < 4 →
      (H.Adj a b ↔ a.val = 0 ∧ (b.val = 1 ∨ (path = true ∧ b.val = 2))))
    (neg : path = false → ¬ R.Adj 0 1) (fail : FailSlots H R path)
    (s : Nat) (a b c : Fin 7) (k : Nat) :
    Good (valueAt H R) (clauses path s a b c k) := by
  match k with
  | 0 =>
    rw [clauses]
    split
    · by_cases ab : R.Adj a b
      · exact .inl ⟨edge a b,hasBit _,(edgeLit H R a b).mpr (sub ab)⟩
      exact .inr ⟨red a b,hasBit _,mt (redLit H R a b).mp ab⟩
    exact trivialCl _
  | 1 =>
    rw [clauses,units]
    split
    · rename_i h
      exact .inr ⟨red 0 1,hasBit _,mt (redLit H R 0 1).mp (neg h.2)⟩
    split
    · rename_i h
      split
      · rename_i pos
        exact .inl ⟨_,hasBit _,(edgeLit H R a b).mpr ((shape a b h.1 h.2).mpr pos)⟩
      rename_i no
      exact .inr ⟨_,hasBit _,fun p => no ((shape a b h.1 h.2).mp ((edgeLit H R a b).mp p))⟩
    exact trivialCl _
  | 2 =>
    rw [clauses]
    split
    · exact baseTriangle H R tf a b c
    exact trivialCl _
  | 3 =>
    rw [clauses]
    split
    · rename_i h
      exact .inr ⟨lost s,hasBit _,mt (lostLit H R s).mp (tinyMask H R h)⟩
    exact trivialCl _
  | 4 => exact baseMaximal H R path s a
  | 5 => exact (basePair H R path s a b).1
  | 6 => exact (basePair H R path s a b).2
  | 7 => exact baseOutside H R fail s
  | _ + 8 => exact trivialCl _

theorem allAuxSlots61 (path : Bool) : Assignment61.auxSlots61 path := by
  intro H R sub tf shape neg
  by_contra fail
  have ok (code : Nat) : Good (valueAt H R) (auxBase path code) :=
    byKind H R sub tf shape neg fail (code % 256)
      ⟨(code / 256 % 8) % 7, Nat.mod_lt _ (by decide)⟩
      ⟨(code / 2048 % 8) % 7, Nat.mod_lt _ (by decide)⟩
      ⟨(code / 16384 % 8) % 7, Nat.mod_lt _ (by decide)⟩ (code / 131072)
  cases path
  · exact SlotProof.refute _ ok _ resolveEdge
  exact SlotProof.refute _ ok _ resolvePath

end SlotProof.Aux

/- From labelled auxiliary projections to arbitrary seven-vertex sets. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma oppositeTransport61 (J R : SimpleGraph (Fin n))
    (N B : f n) (D : Finset (f n)) (masks : ∀ T ∈ D,
      T ⊆ N ∧ 2 ≤ T.card ∧ ¬ T ⊆ B ∧ J.IsClique (T : Set (Fin n)) ∧
      (∀ a ∈ N, ∃ b ∈ T, ¬ J.Adj a b) ∧ Free R T)
    (e : Fin 7 → Fin n) (inj : Function.Injective e) (cover : univ.image e = N)
    (early : ∀ i : Fin 7, i.val < 4 → e i ∈ B)
    (S : Finset (Fin 7)) (safe : Free (R.comap e) S)
    (hit : ∀ T : Finset (Fin 7), 2 ≤ T.card → (J.comap e).IsClique (T : Set (Fin 7)) →
        (∀ a : Fin 7, ∃ b ∈ T, ¬ (J.comap e).Adj a b) →
        (∃ i ∈ T, 4 ≤ i.val) →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, (R.comap e).Adj a b) :
    Works R N D (S.image e) := by
  have all (i) : e i ∈ N := by rw [← cover]; exact mem_image_of_mem _ (mem_univ i)
  have sur (u) (hu : u ∈ N) : ∃ i, e i = u := by
    rw [← cover] at hu
    obtain ⟨i,_,hi⟩ := mem_image.mp hu
    exact ⟨i,hi⟩
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact all i
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact safe i hi j hj
  intro T td
  obtain ⟨tn,two,out,cl,maxi,free⟩ := masks T td
  let A := univ.filter (fun i => e i ∈ T)
  have inside (i) (hi : i ∈ A) : e i ∈ T := (mem_filter.mp hi).2
  have back (i) (hi : e i ∈ T) : i ∈ A := mem_filter.mpr ⟨mem_univ _,hi⟩
  have image : A.image e = T := by
    ext u
    constructor
    · intro hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact inside i hi
    intro hu
    obtain ⟨i,rfl⟩ := sur u (tn hu)
    exact mem_image.mpr ⟨i,back _ hu,rfl⟩
  have size : 2 ≤ A.card := by
    rw [← image] at two
    exact two.trans card_image_le
  have acl : (J.comap e).IsClique (A : Set (Fin 7)) :=
    fun i hi j hj ne => cl (inside i hi) (inside j hj) (inj.ne ne)
  have am (i : Fin 7) : ∃ j ∈ A, ¬ (J.comap e).Adj i j := by
    obtain ⟨u,hu,no⟩ := maxi (e i) (all i)
    obtain ⟨j,rfl⟩ := sur u (tn hu)
    exact ⟨j,back j hu,no⟩
  obtain ⟨u,ut,ub⟩ := not_subset.mp out
  obtain ⟨i,rfl⟩ := sur u (tn ut)
  have late := le_of_not_gt (fun h => ub (early i h))
  rcases hit A size acl am ⟨i,back i ut,late⟩ with ⟨j,hj⟩|⟨p,hp,q,hq,edge⟩
  · obtain ⟨js,ja⟩ := mem_inter.mp hj
    exact ⟨e j,mem_inter.mpr ⟨inside j ja,mem_image_of_mem _ js⟩⟩
  exact (free _ (inside p hp) _ (inside q hq) edge).elim

/-- The two projections excluded in the low opposite link. -/
theorem noLow61 (path : Bool) (J R : SimpleGraph (Fin n))
    (N B : f n) (D : Finset (f n)) (sub : R ≤ J) (tf : R.CliqueFree 3)
    (bn : B ⊆ N) (sn : N.card = 7)
    (masks : ∀ T ∈ D, T ⊆ N ∧ 2 ≤ T.card ∧ ¬ T ⊆ B ∧ J.IsClique (T : Set (Fin n)) ∧
      (∀ a ∈ N, ∃ b ∈ T, ¬ J.Adj a b) ∧ Free R T)
    (a b c t : Fin n) (eq : B = {a,b,c,t}) (size : B.card = 4)
    (ab : J.Adj a b) (ac : J.Adj a c ↔ path = true) (at' : ¬ J.Adj a t)
    (bc : ¬ J.Adj b c) (bt : ¬ J.Adj b t) (ct : ¬ J.Adj c t)
    (nr : path = false → ¬ R.Adj a b) :
    ∃ P, Works R N D P ∧ (t ∈ P ∨ (if path then b ∉ P ∨ c ∉ P else c ∉ P ∧ (a ∉ P ∨ b ∉ P))) := by
  obtain ⟨x,y,z,_,_,_,rest⟩ := card_eq_three.mp (show (N \ B).card = 3 by
    rw [card_sdiff_of_subset bn,sn,size])
  let e : Fin 7 → Fin n := ![a,b,c,t,x,y,z]
  have cover : univ.image e = N := by
    have whole : B ∪ (N \ B) = N := union_sdiff_of_subset bn
    rw [rest,eq] at whole
    have all : (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
    rw [← whole,all]
    ext u
    simp [e]
    tauto
  have inj : Function.Injective e := by
    have hi : Set.InjOn e (↑(univ : Finset (Fin 7)) : Set (Fin 7)) :=
      Finset.card_image_iff.mp (by rw [cover,sn]; simp)
    exact fun p q h => hi (mem_univ _) (mem_univ _) h
  have early (i : Fin 7) (hi : i.val < 4) : e i ∈ B := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> simp [e,eq]
  have tf' : (R.comap e).CliqueFree 3 := by
    intro T hT
    obtain ⟨u,v,w,uv,uw,vw,_⟩ := is3Clique_iff.mp hT
    exact tf _ (is3Clique_triple_iff.mpr (show R.Adj (e u) (e v) ∧
      R.Adj (e u) (e w) ∧ R.Adj (e v) (e w) from ⟨uv,uw,vw⟩))
  have shape (i j : Fin 7) (ij : i.val < j.val) (hi : j.val < 4) :
      (J.comap e).Adj i j ↔ i.val = 0 ∧ (j.val = 1 ∨ (path = true ∧ j.val = 2)) := by
    change J.Adj (e i) (e j) ↔ _
    have cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [e,ab,ac,at',bc,bt,ct]
  obtain ⟨S,safe,projection,hit⟩ := SlotProof.Aux.allAuxSlots61 path
    (J.comap e) (R.comap e) (fun _ _ h => sub h) tf' shape nr
  refine ⟨S.image e,oppositeTransport61 J R N B D masks e inj cover early S safe hit,?_⟩
  have mem (i) : e i ∈ S.image e ↔ i ∈ S := by simp [mem_image,inj.eq_iff]
  change e 3 ∈ S.image e ∨ (if path then e 1 ∉ S.image e ∨ e 2 ∉ S.image e
    else e 2 ∉ S.image e ∧ (e 0 ∉ S.image e ∨ e 1 ∉ S.image e))
  simpa only [mem] using projection

end Lateral151

/- Two auxiliary tests that rule out a low opposite endpoint. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma pairEdit (J R : SimpleGraph (Fin n)) (x : Fin n)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (A : Finset (Fin n))
    (adj : ∀ u ∈ A, J.Adj x u) (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ R.Adj u v) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ a b, a ≠ x → b ≠ x → (F.Adj a b ↔ R.Adj a b)) ∧
      (∀ a, F.Adj x a ↔ a ∈ A) := by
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
  refine ⟨F,?_,?_,old,new⟩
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

private lemma pairJoin (J R : SimpleGraph (Fin n)) (x v : Fin n)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (xv : J.Adj x v) (P Q : f n)
    (p : P ⊆ (univ.filter (J.Adj v)).erase x) (pfree : Free R P)
    (q : Q ⊆ (univ.filter (J.Adj x)).erase v) (qfree : Free R Q) :
    ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
      (∀ a ∉ ({x,v} : f n), ∀ b ∉ ({x,v} : f n), R.Adj a b → F.Adj a b) ∧
      (∀ a ∈ P, F.Adj v a) ∧ (∀ b ∈ Q, F.Adj x b) ∧ (Disjoint P Q → F.Adj x v) := by
  obtain ⟨L,ll,lt,keep,star⟩ := pairEdit J R v sub tf P
    (fun _ ha => (mem_filter.mp (mem_of_mem_erase (p ha))).2) pfree
  let W := if Disjoint P Q then insert v Q else Q
  have casesW (a) (ha : a ∈ W) : (a = v ∧ Disjoint P Q) ∨ a ∈ Q := by
    unfold W at ha
    split at ha
    next h => exact (mem_insert.mp ha).imp_left (fun e => ⟨e,h⟩)
    exact .inr ha
  have nbr (a) (ha : a ∈ W) : J.Adj x a := by
    rcases casesW a ha with ⟨e,_⟩|i
    · exact e.symm ▸ xv
    exact (mem_filter.mp (mem_of_mem_erase (q i))).2
  have avoid (a) (ha : a ∈ W) (b) (hb : b ∈ W) (ab : L.Adj a b) : False := by
    rcases casesW a ha with ⟨e,d⟩|i <;> rcases casesW b hb with ⟨k,d'⟩|j
    · exact ab.ne (e.trans k.symm)
    · exact Finset.disjoint_left.mp d ((star b).mp (e ▸ ab)) j
    · exact Finset.disjoint_left.mp d' ((star a).mp (k ▸ ab.symm)) i
    exact qfree a i b j ((keep a b (mem_erase.mp (q i)).1 (mem_erase.mp (q j)).1).mp ab)
  obtain ⟨F,le,free,old,live⟩ := pairEdit J L x ll lt W nbr avoid
  refine ⟨F,le,free,?_,?_,?_,?_⟩
  · intro a ha b hb ab
    simp only [mem_insert,mem_singleton,not_or] at ha hb
    exact (old a b ha.1 hb.1).mpr ((keep a b ha.2 hb.2).mpr ab)
  · intro a ha
    exact (old v a xv.ne.symm (mem_erase.mp (p ha)).1).mpr ((star a).mpr ha)
  · intro b hb
    apply (live _).mpr
    unfold W
    split
    · exact mem_insert_of_mem hb
    exact hb
  intro d
  exact (live _).mpr (by simp [W,d])

private lemma pairOne (R F : SimpleGraph (Fin n)) (D : Finset (f n)) (x v : Fin n)
    (N P : f n) (work : Works R N (oldMasks D R x v) P)
    (star : ∀ a ∈ P, F.Adj v a)
    (keep : ∀ a ∉ ({x,v} : f n), ∀ b ∉ ({x,v} : f n), R.Adj a b → F.Adj a b)
    (T : f n) (td : T ∈ D) (xt : x ∉ T) (vt : v ∈ T) (miss : Free F T) : False := by
  have out (a) (ha : a ∈ T.erase v) : a ∉ ({x,v} : f n) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => xt (e ▸ mem_of_mem_erase ha),(mem_erase.mp ha).1⟩
  have mask : T.erase v ∈ oldMasks D R x v := by
    refine (mem_oldMasks _ _ _ _ _).mpr ⟨T,td,vt,xt,?_,rfl⟩
    intro a ha b hb ab
    exact miss _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)
      (keep a (out a ha) b (out b hb) ab)
  obtain ⟨a,ha⟩ := work.2.2 _ mask
  obtain ⟨mt,mp⟩ := mem_inter.mp ha
  exact miss _ vt _ (mem_of_mem_erase mt) (star a mp)

/-- If one side can realize the stated small projections, any compatible
choice on the opposite side must select precisely a and b in the common link.
For a negative centre edge it suffices to leave only b uncovered, since
the clique on the two centres and b could be enlarged by a. -/
lemma slotMasks (J R : SimpleGraph (Fin n)) (D : Finset (f n)) (x v : Fin n)
    (req : ∀ t ∈ D, J.IsBigMaximalClique t)
    (xv : J.Adj x v)
    (two : ∀ w, J.Adj v w → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj w)).card) :
    let N := (univ.filter (J.Adj v)).erase x
    let B := N.filter (J.Adj x)
    ∀ T ∈ oldMasks D R x v, T ⊆ N ∧ 2 ≤ T.card ∧ ¬ T ⊆ B ∧ J.IsClique (T : Set (Fin n)) ∧
      (∀ a ∈ N, ∃ b ∈ T, ¬ J.Adj a b) ∧ Free R T := by
  intro N B
  have memN (a) (ha : a ∈ N) : J.Adj v a := (mem_filter.mp (mem_of_mem_erase ha)).2
  have inc (t : f n) (td : t ∈ D) (vt : v ∈ t) (xt : x ∉ t) : t.erase v ⊆ N := by
    intro a ha
    obtain ⟨av,i⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun ax => xt (ax ▸ i),
      mem_filter.mpr ⟨mem_univ _,(req t td).1.1 vt i av.symm⟩⟩
  intro T hT
  obtain ⟨t,td,vt,xt,free,rfl⟩ := (mem_oldMasks _ _ _ _ _).mp hT
  have big := req t td
  have stop (a) (av : J.Adj a v) : ∃ b ∈ t.erase v, ¬ J.Adj a b := by
    by_contra! all
    have sees (y) (hy : y ∈ t) : J.Adj a y := by
      by_cases yv : y = v
      · exact yv.symm ▸ av
      exact all y (mem_erase.mpr ⟨yv,hy⟩)
    have ext : J.IsClique (↑(insert a t) : Set (Fin n)) := by
      rw [coe_insert]
      exact big.1.1.insert (fun y hy _ => sees y hy)
    exact J.irrefl (sees _ (big.1.2 ext (subset_insert _ t) (mem_insert_self _ _)))
  obtain ⟨w,hw,no⟩ := stop x xv
  have inside := inc _ td vt xt
  refine ⟨inside,?_,fun small => no (mem_filter.mp (small hw)).2,?_,
    fun a ha => stop a (memN a ha).symm,free⟩
  · obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt (two w (memN w (inside hw))))
    obtain ⟨m,wz⟩ := mem_filter.mp hz
    obtain ⟨a,ha,absent⟩ := stop z (mem_filter.mp m).2.symm
    exact one_lt_card.mpr ⟨w,hw,a,ha,fun e => absent (e ▸ wz.symm)⟩
  exact fun _ i _ j ne => big.1.1 (mem_of_mem_erase i) (mem_of_mem_erase j) ne

theorem lowBlock (J R : SimpleGraph (Fin n)) (D : Finset (f n)) (x v a b c t : Fin n)
    (req : ∀ T ∈ D, J.IsBigMaximalClique T)
    (sub : R ≤ J) (tf : R.CliqueFree 3) (xv : J.Adj x v)
    (stop : ∀ C : Finset (Fin n), x ∈ C → C.card ≤ 2 →
      ∀ F : SimpleGraph (Fin n), F ≤ J → F.CliqueFree 3 →
        (∀ i ∉ C, ∀ j ∉ C, R.Adj i j → F.Adj i j) →
        ∃ T ∈ D, (T ∩ C).Nonempty ∧ ∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j) :
    let N := (univ.filter (J.Adj v)).erase x
    let N' := (univ.filter (J.Adj x)).erase v
    let B := N.filter (J.Adj x)
    let choice := fun W : f n => ∃ P, Works R N' (oldMasks D R v x) P ∧ P ∩ B = W
    (∀ w, J.Adj v w → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj w)).card) →
    (univ.filter (J.Adj v)).card = 8 →
    B = {a,b,c,t} → B.card = 4 →
    J.Adj a b → ¬ J.Adj b c → ¬ J.Adj a t → ¬ J.Adj b t → ¬ J.Adj c t →
    (J.Adj a c → choice {b} → choice {c} → False) ∧
    (¬ J.Adj a c → ¬ R.Adj a b →
      (∃ L ⊆ ({a,c} : f n), choice L) →
      (∃ L ⊆ ({b,c} : f n), choice L) →
      (∃ L ⊆ ({a,b,c} : f n), choice L ∧ c ∈ L ∧ (a ∈ L ∨ b ∈ L)) → False) := by
  intro N N' B choice two low eq four ab bc at' bt ct
  have ia : a ∈ B := by simp [eq]
  have ib : b ∈ B := by simp [eq]
  have sz : N.card = 7 := by
    unfold N
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,xv.symm⟩),low]
  have test (flag : Bool) (ac : J.Adj a c ↔ flag = true) (nr : flag = false → ¬ R.Adj a b) :=
    noLow61 flag J R N B (oldMasks D R x v) sub tf (filter_subset _ _) sz
      (slotMasks J R D x v req xv two) a b c t eq four ab ac at' bc bt ct nr
  have member (w) (vw : J.Adj v w) (xw : J.Adj x w) : w ∈ B :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨xw.ne.symm,mem_filter.mpr ⟨mem_univ _,vw⟩⟩,xw⟩
  have reject (P) (wp : Works R N (oldMasks D R x v) P) (W) (hw : choice W)
      (a b : Fin n) (ia : a ∈ B) (ab : J.Adj a b)
      (good : (∀ w ∈ W, w ∉ P) ∨ (∀ w ∈ B, w = b ∨ w ∈ P ∨ w ∈ W)) : False := by
    obtain ⟨Q,wq,eq⟩ := hw
    obtain ⟨F,le,free,keep,vstar,xstar,pos⟩ :=
      pairJoin J R x v sub tf xv P Q wp.1 wp.2.1 wq.1 wq.2.1
    obtain ⟨T,td,non,miss⟩ := stop {x,v} (by simp)
      (card_le_two.trans (by decide)) F le free keep
    have present : x ∈ T ∨ v ∈ T := by
      obtain ⟨w,m⟩ := non
      obtain ⟨i,j⟩ := mem_inter.mp m
      simp only [mem_insert,mem_singleton] at j
      rcases j with e|e
      · exact .inl (e ▸ i)
      exact .inr (e ▸ i)
    have xt : x ∈ T := by
      by_contra no
      exact pairOne R F D x v N P wp vstar keep T td no (present.resolve_left no) miss
    have vt : v ∈ T := by
      by_contra no
      have rev : ∀ i ∉ ({v,x} : f n), ∀ j ∉ ({v,x} : f n), R.Adj i j → F.Adj i j := by
        rw [pair_comm]
        exact keep
      exact pairOne R F D v x N' Q wq xstar rev T td no xt miss
    have proj (w) (wb : w ∈ B) : w ∈ W ↔ w ∈ Q := by rw [← eq]; simp [wb]
    rcases good with dis|cover
    · apply miss x xt v vt
      apply pos
      apply Finset.disjoint_left.mpr
      intro w hp hq
      have vw := (mem_filter.mp (mem_of_mem_erase (wp.1 hp))).2
      have xw := (mem_filter.mp (mem_of_mem_erase (wq.1 hq))).2
      exact dis w ((proj w (member _ vw xw)).mpr hq) hp
    have cl := req T td
    have sees (w) (wt : w ∈ T) : J.Adj a w := by
      by_cases wx : w = x
      · exact wx.symm ▸ (mem_filter.mp ia).2.symm
      by_cases wv : w = v
      · exact wv.symm ▸ (mem_filter.mp (mem_of_mem_erase (mem_filter.mp ia).1)).2.symm
      have wb := member w (cl.1.1 vt wt (Ne.symm wv)) (cl.1.1 xt wt (Ne.symm wx))
      rcases cover w wb with e|hp|hw
      · exact e.symm ▸ ab
      · exact (miss v vt w wt (vstar w hp)).elim
      exact (miss x xt w wt (xstar w ((proj w wb).mp hw))).elim
    have larger : J.IsClique (↑(insert a T) : Set (Fin n)) := by
      rw [coe_insert]
      exact cl.1.1.insert (fun w hw _ => sees w hw)
    exact J.irrefl (sees _ (cl.1.2 larger (subset_insert _ T) (mem_insert_self _ _)))
  constructor
  · intro ac left right
    obtain ⟨P,hP,alt⟩ := test true (by simp [ac]) (by simp)
    have pb : b ∈ P := by
      by_contra h
      exact reject P hP _ left a b ia ab (.inl (by simpa using h))
    have pc : c ∈ P := by
      by_contra h
      exact reject P hP _ right a b ia ab (.inl (by simpa using h))
    have pt : t ∈ P := alt.resolve_right (by simp [pb,pc])
    apply reject P hP _ left b a ib ab.symm
    right
    intro w hw
    rw [eq] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [pb,pc,pt]
  rintro ac nr ⟨A,aSub,ca⟩ ⟨B',bSub,cb⟩ ⟨C,_,cc,cin,sel⟩
  obtain ⟨P,hP,alt⟩ := test false (by simp [ac]) (fun _ => nr)
  have ifNot (no : c ∉ P) : a ∈ P ∧ b ∈ P := by
    constructor
    · by_contra na
      apply reject P hP _ ca a b ia ab
      left
      intro w hw
      have h := aSub hw
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    by_contra nb
    apply reject P hP _ cb a b ia ab
    left
    intro w hw
    have h := bSub hw
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have pt : t ∈ P := by
    rcases alt with z|z
    · exact z
    simp only [Bool.false_eq_true,if_false] at z
    obtain ⟨pa,pb⟩ := ifNot z.1
    exact (z.2.elim (fun h => h pa) (fun h => h pb)).elim
  rcases sel with mem|mem
  · apply reject P hP _ cc a b ia ab
    right
    intro w hw
    rw [eq] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [mem,cin,pt]
  apply reject P hP _ cc b a ib ab.symm
  right
  intro w hw
  rw [eq] at hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> simp [mem,cin,pt]

end Lateral151

/- The common geometry of a blocked eight- or nine-vertex link. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat}

def Unmet (H R : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  2 ≤ T.card ∧ H.IsClique (T : Set (Fin n)) ∧
  (∀ a : Fin n, ∃ b ∈ T, ¬ H.Adj a b) ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ R.Adj a b

def Missing (H R : SimpleGraph (Fin n)) (s : Nat) : Prop :=
  ∃ T, Unmet H R T ∧ ∀ a ∈ T, s.testBit a.val = true

def Choice (H R : SimpleGraph (Fin n)) (v : Fin n) (Y : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), v ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
    (∀ T, Unmet H R T → v ∉ T → (S ∩ T).Nonempty) ∧
    S ∩ univ.filter (H.Adj v) = Y

structure Core (H R : SimpleGraph (Fin n)) : Prop where
  size : n = 8 ∨ n = 9
  sub : R ≤ H
  tf : R.CliqueFree 3
  nf : H.CliqueFree 4
  lower : ∀ v, 2 ≤ (univ.filter (H.Adj v)).card
  upper : ∀ v, (univ.filter (H.Adj v)).card + 3 ≤ n
  sep : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ a ≠ b ∧ ¬ H.Adj a b
  hard : ∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) →
    ∃ T, Unmet H R T ∧ Disjoint S T

def edge (a b : Nat) : Nat := min a b * 9 + max a b
def red (a b : Nat) : Nat := 81 + edge a b
def lost (s : Nat) : Nat := 162 + s
def hi (i : Nat) : Nat := 674 + i

def valAt (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) (i : Nat) : Prop :=
  if i < 81 then ∃ a b : Fin n, edge a b = i ∧ H.Adj a b
  else if i < 162 then ∃ a b : Fin n, red a b = i ∧ R.Adj a b
  else if i < 674 then Missing H R (i-162)
  else ∃ a, high a ∧ hi a.val = i

lemma hasBit (i : Nat) : (bit i).testBit i = true := by
  simp [bit,Nat.one_shiftLeft]

lemma hasL {x i : Nat} (y : Nat) (h : x.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma hasR (x : Nat) {y i : Nat} (h : y.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma trivialCl (v : Nat → Prop) : Good v (1,1) := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

variable (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

private lemma sameEdge (a b c d : Fin n) (size : n = 8 ∨ n = 9)
    (eq : edge a b = edge c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge at eq
  omega

lemma edgeLit (a b : Fin n) (size : n = 8 ∨ n = 9) :
    valAt H R high (edge a b) ↔ H.Adj a b := by
  have lim : edge a b < 81 := by unfold edge; omega
  rw [valAt,if_pos lim]
  refine ⟨?_,fun e => ⟨a,b,rfl,e⟩⟩
  rintro ⟨c,d,h,e⟩
  rcases sameEdge c d a b size h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma redLit (a b : Fin n) (size : n = 8 ∨ n = 9) :
    valAt H R high (red a b) ↔ R.Adj a b := by
  have lim : edge a b < 81 := by unfold edge; omega
  rw [valAt,if_neg (by unfold red; omega),if_pos (by unfold red; omega)]
  refine ⟨?_,fun e => ⟨a,b,rfl,e⟩⟩
  rintro ⟨c,d,h,e⟩
  rcases sameEdge c d a b size (Nat.add_left_cancel h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma lostLit (s : Nat) (hs : s < 512) :
    valAt H R high (lost s) ↔ Missing H R s := by
  unfold valAt lost
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

lemma highLit (i : Fin n) : valAt H R high (hi i) ↔ high i := by
  unfold valAt hi
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,h,eq⟩
  exact (Fin.ext (Nat.add_left_cancel eq) : j = i) ▸ h

end SlotProof.Geo

/- Local restrictions at an edge with three or four common neighbours. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical

def PairRules {n : Nat} (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) : Prop :=
  ∀ v a b c t : Fin n,
    let B := univ.filter (H.Adj v)
    let pick := Choice H R v
    ((B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ B.card = 4 ∧ c ≠ a)) →
    H.Adj a b → (c ≠ a → ¬ H.Adj b c) → ¬ H.Adj a t → ¬ H.Adj b t → ¬ H.Adj c t →
    ((H.Adj a c → R.Adj a c) → pick {a} → (c = a → pick {b}) →
      (c ≠ a → pick {b,c}) → (c ≠ a → ¬ H.Adj a c → pick {a,t}) → False) ∧
    (c ≠ a → ¬ high v → H.Adj a c → pick {b} → pick {c} → False) ∧
    (c ≠ a → ¬ high v → ¬ H.Adj a c → ¬ R.Adj a b →
      (∃ L ⊆ ({a,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({b,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({a,b,c} : Finset (Fin n)), pick L ∧ c ∈ L ∧ (a ∈ L ∨ b ∈ L)) → False)

end SlotProof.Geo

/- Transporting demands and independent projections through a labelled link. -/
namespace SlotProof.Geo
open SimpleGraph Finset
open scoped Classical
variable {n d : ℕ}

structure Star (J R : SimpleGraph (Fin n)) (D : Finset (Finset (Fin n))) (x : Fin n) : Prop where
  sub : R ≤ J
  tf : R.CliqueFree 3
  nf : J.CliqueFree 5
  req : ∀ t ∈ D, J.IsBigMaximalClique t
  two : ∀ v u, J.Adj v u → 2 ≤ ((univ.filter (J.Adj v)).filter (J.Adj u)).card
  upper : ∀ y, J.Adj x y → ((univ.filter (J.Adj x)).filter (J.Adj y)).card + 3 ≤
    (univ.filter (J.Adj x)).card
  sep : ∀ y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
      a ≠ b ∧ ¬ J.Adj a b
  stop : ∀ C : Finset (Fin n), x ∈ C → C.card ≤ 2 →
      ∀ F : SimpleGraph (Fin n), F ≤ J → F.CliqueFree 3 →
        (∀ i ∉ C, ∀ j ∉ C, R.Adj i j → F.Adj i j) →
        ∃ A ∈ D, (A ∩ C).Nonempty ∧ ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j

structure LinkFrame (J : SimpleGraph (Fin n)) (x : Fin n) (e : Fin d → Fin n) : Prop where
  inj : Function.Injective e
  eq : univ.image e = univ.filter (J.Adj x)

variable {J R : SimpleGraph (Fin n)} {D : Finset (Finset (Fin n))} {x : Fin n} {e : Fin d → Fin n}

lemma LinkFrame.near (f : LinkFrame J x e) (i : Fin d) : J.Adj x (e i) := by
  have h := mem_image_of_mem e (mem_univ i)
  rw [f.eq] at h
  exact (mem_filter.mp h).2

lemma LinkFrame.sur (f : LinkFrame J x e) (a : Fin n) (h : J.Adj x a) : ∃ i, e i = a := by
  have ha : a ∈ univ.filter (J.Adj x) := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [← f.eq] at ha
  simpa using ha

lemma LinkFrame.size (f : LinkFrame J x e) : (univ.filter (J.Adj x)).card = d := by
  rw [← f.eq,card_image_of_injective _ f.inj,card_univ,Fintype.card_fin]

lemma LinkFrame.link (f : LinkFrame J x e) (v : Fin d) :
    (univ.filter ((J.comap e).Adj v)).image e =
      (univ.filter (J.Adj x)).filter (J.Adj (e v)) := by
  rw [← f.eq,filter_image]
  rfl

lemma demand (s : Star J R D x) (f : LinkFrame J x e)
    (t : Finset (Fin n)) (td : t ∈ D) (xt : x ∈ t) (fr : Lateral151.Free R (t.erase x)) :
    Unmet (J.comap e) (R.comap e) (univ.filter fun i => e i ∈ t) := by
  have big := s.req t td
  have misses (a) (xa : J.Adj x a) : ∃ b ∈ t.erase x, ¬ J.Adj a b := by
    by_contra! all
    have sees (y) (hy : y ∈ t) : J.Adj a y := by
      by_cases yx : y = x
      · exact yx.symm ▸ xa.symm
      exact all y (mem_erase.mpr ⟨yx,hy⟩)
    have ext : J.IsClique (↑(insert a t) : Set (Fin n)) := by
      rw [coe_insert]
      exact big.1.1.insert (fun y hy _ => sees y hy)
    exact J.irrefl (sees _ (big.1.2 ext (subset_insert _ t) (mem_insert_self _ _)))
  have label (b) (hb : b ∈ t.erase x) := f.sur b
    (big.1.1 xt (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm)
  let T := univ.filter fun i => e i ∈ t
  have mem (i) : i ∈ T ↔ e i ∈ t := by simp [T]
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (t.erase x).card by
      rw [card_erase_of_mem xt]; have := big.2; omega)
    obtain ⟨i,rfl⟩ := label u hu
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt (s.two _ _ (f.near i)))
    obtain ⟨xa,ua⟩ := mem_filter.mp ha
    obtain ⟨b,hb,miss⟩ := misses a (mem_filter.mp xa).2
    obtain ⟨j,rfl⟩ := label b hb
    refine one_lt_card.mpr ⟨i,(mem i).mpr (mem_of_mem_erase hu),j,
      (mem j).mpr (mem_of_mem_erase hb),?_⟩
    rintro rfl
    exact miss ua.symm
  · exact fun i hi j hj ne => big.1.1 ((mem i).mp hi) ((mem j).mp hj) (f.inj.ne ne)
  · intro i
    obtain ⟨b,hb,miss⟩ := misses (e i) (f.near i)
    obtain ⟨j,rfl⟩ := label b hb
    exact ⟨j,(mem j).mpr (mem_of_mem_erase hb),miss⟩
  intro i hi j hj
  exact fr _ (mem_erase.mpr ⟨(f.near i).ne.symm,(mem i).mp hi⟩)
    _ (mem_erase.mpr ⟨(f.near j).ne.symm,(mem j).mp hj⟩)

private lemma geoStar61 (J R : SimpleGraph (Fin n)) (x : Fin n)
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


theorem liftCore (s : Star J R D x) (f : LinkFrame J x e) (sz : d = 8 ∨ d = 9) :
    Core (J.comap e) (R.comap e) := by
  have eq (i) : (univ.filter ((J.comap e).Adj i)).card =
      ((univ.filter (J.Adj x)).filter (J.Adj (e i))).card := by
    rw [← f.link,card_image_of_injective _ f.inj]
  refine ⟨sz,fun _ _ h => s.sub h,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact s.tf _ (is3Clique_triple_iff.mpr ⟨show R.Adj (e a) (e b) from ab,show R.Adj (e a) (e c) from ac,bc⟩)
  · intro t ht
    obtain ⟨cl,size⟩ := (J.comap e).isNClique_iff.mp ht
    have near (z) (hz : z ∈ t.image e) : J.Adj x z := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact f.near i
    have on : J.IsClique (↑(t.image e) : Set (Fin n)) := by
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact cl hi hj (fun h => ne (congrArg e h))
    apply s.nf (insert x (t.image e))
    refine J.isNClique_iff.mpr ⟨?_,?_⟩
    · rw [coe_insert]
      exact on.insert (fun z hz _ => near z hz)
    rw [card_insert_of_notMem (fun hx => J.irrefl (near x hx)),card_image_of_injective _ f.inj,size]
  · intro i
    exact (s.two _ _ (f.near i)).trans_eq (eq i).symm
  · intro i
    exact (congrArg (fun z => z+3) (eq i)).trans_le ((s.upper _ (f.near i)).trans_eq f.size)
  · intro i
    obtain ⟨a,b,xa,ya,xb,yb,ne,ab⟩ := s.sep _ (f.near i)
    obtain ⟨j,rfl⟩ := f.sur _ xa
    obtain ⟨k,rfl⟩ := f.sur _ xb
    exact ⟨j,k,ya,yb,fun h => ne (congrArg e h),ab⟩
  intro S safe
  have near (z) (hz : z ∈ S.image e) : J.Adj x z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact f.near i
  have ind : Lateral151.Free R (S.image e) := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact safe i hi j hj
  obtain ⟨F,sub,tf,keep,star⟩ := geoStar61 J R x s.sub s.tf (S.image e) near ind
  obtain ⟨t,td,⟨z,hz⟩,miss⟩ := s.stop {x} (by simp) (by simp) F sub tf keep
  have xt : x ∈ t := (mem_singleton.mp (mem_inter.mp hz).2) ▸ (mem_inter.mp hz).1
  have fr : Lateral151.Free R (t.erase x) := by
    intro i hi j hj r
    exact miss _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
      (keep _ (by simpa using (mem_erase.mp hi).1) _ (by simpa using (mem_erase.mp hj).1) r)
  refine ⟨_, demand s f t td xt fr, Finset.disjoint_left.mpr ?_⟩
  intro i hi it
  exact miss x xt _ (mem_filter.mp it).2 (star _ (mem_image_of_mem e hi))

end SlotProof.Geo

/- The projection conditions depend only on the link at its chosen root. -/
namespace SlotProof.Geo
open SimpleGraph Finset
open scoped Classical
variable {n d : ℕ} {J R : SimpleGraph (Fin n)} {D : Finset (Finset (Fin n))} {x : Fin n}
  {e : Fin d → Fin n}

noncomputable def shared (J : SimpleGraph (Fin n)) (x v : Fin n) :=
  ((univ.filter (J.Adj v)).erase x).filter (J.Adj x)

def options (J R : SimpleGraph (Fin n)) (D : Finset (Finset (Fin n))) (x v : Fin n)
    (W : Finset (Fin n)) : Prop :=
  ∃ L, Lateral151.Works R ((univ.filter (J.Adj x)).erase v)
    (Lateral151.oldMasks D R v x) L ∧ L ∩ shared J x v = W

lemma shared_image (f : LinkFrame J x e) (v : Fin d) :
    (univ.filter ((J.comap e).Adj v)).image e = shared J x (e v) := by
  rw [f.link]
  ext z
  simp only [mem_filter,mem_univ,true_and,shared,mem_erase]
  exact ⟨fun h => ⟨⟨h.1.ne.symm,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

lemma liftChoice (s : Star J R D x) (f : LinkFrame J x e) (v : Fin d) (W : Finset (Fin d))
    (h : Choice (J.comap e) (R.comap e) v W) : options J R D x (e v) (W.image e) := by
  obtain ⟨S,no,fr,hit,eq⟩ := h
  refine ⟨S.image e,⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨fun e' => no (f.inj e' ▸ hi),mem_filter.mpr ⟨mem_univ _,f.near i⟩⟩
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact fr i hi j hj
  · intro T hT
    obtain ⟨t,td,xt,vt,old,rfl⟩ := (Lateral151.mem_oldMasks _ _ _ _ _).mp hT
    obtain ⟨i,hi⟩ := hit _ (demand s f t td xt old) (fun h => vt (mem_filter.mp h).2)
    obtain ⟨si,ti⟩ := mem_inter.mp hi
    exact ⟨e i,mem_inter.mpr ⟨mem_erase.mpr ⟨(f.near i).ne.symm,(mem_filter.mp ti).2⟩,
      mem_image_of_mem _ si⟩⟩
  rw [← eq,← shared_image f v,Finset.image_inter _ _ f.inj]
  rfl
end SlotProof.Geo

/- All pair restrictions for an arbitrary injective labelling. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n d : ℕ} {J R : SimpleGraph (Fin n)} {D : Finset (Finset (Fin n))} {x : Fin n}
  {e : Fin d → Fin n}

def Restricted (J R : SimpleGraph (Fin n)) (D : Finset (Finset (Fin n))) (x : Fin n) :=
  ∀ v a b c t, J.Adj x v →
    let B := shared J x v
    let choose := options J R D x v
    ((B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ c ∉ ({a,b,t} : Finset (Fin n)))) →
    J.Adj a b → (J.Adj a c → R.Adj a c) → (c ≠ a → ¬ J.Adj b c) →
    (∀ z ∈ B, ¬ J.Adj t z) →
    choose {a} → (c = a → choose {b}) → (c ≠ a → choose {b,c}) →
    (c ≠ a → ¬ J.Adj a c → choose {a,t}) → False

theorem liftPairs (s : Star J R D x) (f : LinkFrame J x e)
    (lo : ∀ y, J.Adj x y → 8 ≤ (univ.filter (J.Adj y)).card)
    (restrict : Restricted J R D x) :
    PairRules (J.comap e) (R.comap e) (fun i => 9 ≤ (univ.filter (J.Adj (e i))).card) := by
  intro v a b c t B pick shape ab bc at' bt ct
  let choose := options J R D x (e v)
  have image (W) (hw : pick W) : choose (W.image e) := liftChoice s f v W hw
  have bx : B.image e = shared J x (e v) := shared_image f v
  have four (ca : c ≠ a) : shared J x (e v) = {e a,e b,e c,e t} ∧
      (shared J x (e v)).card = 4 ∧ e c ∉ ({e a,e b,e t} : Finset (Fin n)) := by
    obtain ⟨eq,sz,_⟩ := shape.resolve_left (fun h => ca h.2)
    have im : shared J x (e v) = {e a,e b,e c,e t} := by rw [← bx,eq]; simp
    have count : (shared J x (e v)).card = 4 := by rw [← bx,card_image_of_injective _ f.inj,sz]
    refine ⟨im,count,?_⟩
    intro old
    have sup : shared J x (e v) ⊆ ({e a,e b,e t} : Finset (Fin n)) := by
      rw [im]
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl <;> first | assumption | simp
    have size : ({e a,e b,e t} : Finset (Fin n)).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    have := (card_le_card sup).trans size
    omega
  have iso (z) (hz : z ∈ shared J x (e v)) : ¬ J.Adj (e t) z := by
    rw [← bx] at hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have cases : i = a ∨ i = b ∨ i = c ∨ i = t := by
      rcases shape with ⟨m,_⟩ | ⟨m,_⟩ <;> simp only [m,mem_insert,mem_singleton] at hi <;> tauto
    intro adj
    rcases cases with rfl|rfl|rfl|rfl
    · exact at' adj.symm
    · exact bt adj.symm
    · exact ct adj.symm
    exact J.irrefl adj
  have sh : (shared J x (e v) = {e a,e b,e t} ∧ e c = e a) ∨
      (shared J x (e v) = {e a,e b,e c,e t} ∧ e c ∉ ({e a,e b,e t} : Finset (Fin n))) := by
    by_cases ca : c = a
    · obtain ⟨eq,_⟩ := shape.resolve_right (fun h => h.2.2 ca)
      exact .inl ⟨by rw [← bx,eq]; simp,congrArg e ca⟩
    exact .inr ⟨(four ca).1,(four ca).2.2⟩
  have aux (ca : c ≠ a) (low : ¬ 9 ≤ (univ.filter (J.Adj (e v))).card) :=
    Lateral151.lowBlock J R D x (e v) (e a) (e b) (e c) (e t) s.req s.sub s.tf (f.near v)
      s.stop (s.two _) (by have := lo _ (f.near v); omega) (four ca).1 (four ca).2.1
      ab (bc ca) at' bt ct
  refine ⟨?_,?_,?_⟩
  · intro ac left single both last
    refine restrict _ _ _ _ _ (f.near v) sh ab ac (fun ne => bc (fun e' => ne (congrArg e e')))
      iso ?_ ?_ ?_ ?_
    · simpa using image _ left
    · intro eq
      simpa using image _ (single (f.inj eq))
    · intro ne
      simpa using image _ (both (fun eq => ne (congrArg e eq)))
    intro ne miss
    simpa using image _ (last (fun eq => ne (congrArg e eq)) miss)
  · intro ca low ac left right
    have hb : choose {e b} := by simpa using image _ left
    have hc : choose {e c} := by simpa using image _ right
    exact (aux ca low).1 ac hb hc
  rintro ca low ac nr ⟨L,ll,lc⟩ ⟨M,mm,mc⟩ ⟨T,tt,tc,cin,sel⟩
  refine (aux ca low).2 ac nr ⟨L.image e,?_,image _ lc⟩
    ⟨M.image e,?_,image _ mc⟩ ⟨T.image e,?_,image _ tc,mem_image_of_mem _ cin,?_⟩
  · simpa using image_mono (f := e) ll
  · simpa using image_mono (f := e) mm
  · simpa using image_mono (f := e) tt
  exact sel.imp (mem_image_of_mem e) (mem_image_of_mem e)

end SlotProof.Geo

open SimpleGraph Finset Assignment61 SlotProof.Geo
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro n V J W D x A E P q sub tf nf req two bound sep stop lo rule d L F e inj eq sz
  have star : Star J W D x := ⟨sub,tf,nf,req,two,bound,sep,stop⟩
  have frame : LinkFrame J x e := ⟨inj,eq⟩
  have core := liftCore star frame sz
  refine ⟨core.sub,core.tf,core.nf,core.lower,core.upper,core.sep,core.hard,?_⟩
  apply liftPairs star frame lo
  intro v a b c t xv B choose sh ab ac bc iso left single both last
  let I := fun L : Finset V => ∀ j ∈ L, ∀ k ∈ L, ¬ W.Adj j k
  let M := (D.filter fun T => x ∈ T ∧ v ∉ T ∧ I (T.erase x)).image fun T => T.erase x
  have cv (Y) (hy : choose Y) :
      ∃ S, S ⊆ (P x).erase v ∧ I S ∧ (∀ T ∈ M, (T ∩ S).Nonempty) ∧ S ∩ B = Y := by
    obtain ⟨S,⟨le,free,hit⟩,eq'⟩ := hy
    refine ⟨S,le,free,?_,eq'⟩
    intro T ht
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
    obtain ⟨ad,xa,va,fA⟩ := mem_filter.mp hU
    exact hit _ ((Lateral151.mem_oldMasks _ _ _ _ _).mpr ⟨U,ad,xa,va,fA,rfl⟩)
  exact rule v a b c t xv sh ab ac bc iso (cv _ left) (fun h => cv _ (single h))
    (fun h => cv _ (both h)) (fun h g => cv _ (last h g))
