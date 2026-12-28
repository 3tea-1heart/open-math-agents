import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
Opposite spoke patterns in the two-centre extension problem

A failed pair extension forces the same two spokes in every solution
on the opposite side. Adding the isolated common vertex, then removing
each forced vertex separately, gives three distinct exterior labels.
This leaves four finite projection tests. The resolution proofs of
these tests are verified by the Lean kernel.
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

/- Numeric coding of opposite projections and the sequential edge bound. -/
namespace SlotProof.Paired
def linkRow (s a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => linkRow s a i ||| (if s.testBit i then bit (edge a i) else 0)

def positiveRow (s a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => positiveRow s a i ||| (if s.testBit i then 0 else bit (red a i))

def outsideMask (s : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => outsideMask s a ||| (if s.testBit a then 0 else positiveRow s a a)

def old (a : Nat) : Nat := 384 + a
def tally (i j : Nat) : Nat := 392 + 10*i + (j-1)
def numEdge (i : Nat) : Nat :=
  i + (if i < 7 then 1 else if i < 13 then 3 else if i < 18 then 6 else
    if i < 22 then 10 else if i < 25 then 15 else if i < 27 then 21 else 28)

def selected (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => selected s i ||| (if s.testBit i then bit (old i) else 0)

def allow (k s : Nat) : Prop :=
  s.testBit 0 = true ∨ s.testBit 1 = true ∨ s.testBit 2 = false ∨ (k = 4 ∧ s.testBit 3 = false)

instance allowDec (k s : Nat) : Decidable (allow k s) := by unfold allow; infer_instance

def special (k : Nat) (large : Bool) (a b : Nat) : Nat → Cl
  | 0 => if (a = 0 ∧ b = 1) ∨ (a ≤ 1 ∧ b = k+1+a) then (bit (edge a b),0) else (1,1)
  | 1 => if (a < b ∧ b < k ∧ ¬(a = 0 ∧ b = 1) ∧ ¬(a = 0 ∧ k = 4 ∧ b = 2)) ∨
      (a ≤ 1 ∧ b = k+1+(1-a)) ∨ (large = false ∧ a < 7 ∧ b = 7) then
      (0,bit (edge a b)) else (1,1)
  | 2 => if a = k-1 ∧ b = k then (bit (red a b),0) else (1,1)
  | 3 => if (a < b ∧ b < k ∧ ¬(a = 0 ∧ k = 4 ∧ b = 2)) ∨
      (a ≤ 1 ∧ b = k+1+a) then (0,bit (red a b)) else (1,1)
  | 4 => if a ≤ 1 ∨ a = k then (bit (old a),0) else (1,1)
  | 5 => if (2 ≤ a ∧ a < k) ∨ a = k+1 ∨ a = k+2 then (0,bit (old a)) else (1,1)
  | 6 => if a < b ∧ b < 8 then (0,bit (red a b) ||| bit (old a) ||| bit (old b)) else (1,1)
  | 7 => if k = 4 then (bit (red 0 2),bit (edge 0 2)) else (1,1)
  | 8 => if b < bit k then (0,bit (lost b)) else (1,1)
  | 9 => (selected b 8,bit (lost b))
  | 10 => if a < 28 then (bit (tally a 1),bit (numEdge a)) else (1,1)
  | 11 => if 0 < a ∧ a < 28 ∧ 1 ≤ b ∧ b ≤ 10 then
      (bit (tally a b),bit (tally (a-1) b)) else (1,1)
  | 12 => if 0 < a ∧ a < 28 ∧ 1 ≤ b ∧ b < 10 then
      (bit (tally a (b+1)),bit (tally (a-1) b) ||| bit (numEdge a)) else (1,1)
  | 13 => if large = true ∧ 0 < a ∧ a < 28 ∧ b = 13-k then
      (0,bit (tally (a-1) b) ||| bit (numEdge a)) else (1,1)
  | _ => (1,1)

def regular (k s a b c : Nat) : Nat → Cl
  | 0 => if a < b then (bit (edge a b), bit (red a b)) else (1,1)
  | 2 => if a < b ∧ b < c then (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) else (1,1)
  | 3 => if s = 0 ∨ s = bit s.log2 then (0,bit (lost s)) else (1,1)
  | 4 => if s.testBit a then (1,1) else (0,bit (lost s) ||| linkRow s a 8)
  | 5 => if a < b ∧ s.testBit a = true ∧ s.testBit b = true then
      (bit (edge a b) ||| bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s))
    else (1,1)
  | 6 => if a < b ∧ s.testBit a = true ∧ s.testBit b = true then
      (bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s) ||| bit (red a b))
    else (1,1)
  | 7 => if allow k s then (bit (lost s) ||| outsideMask s 8,0) else (1,1)
  | _ => (1,1)

end SlotProof.Paired
namespace SlotProof
def pairBase (k : Nat) (large : Bool) (code : Nat) : Cl :=
  if code / 131072 = 1 then
    Paired.special k large (code / 256 % 32) (code % 256) (code / 8192 % 16)
  else Paired.regular k (code % 256) (code / 256 % 8) (code / 2048 % 8)
    (code / 16384 % 8) (code / 131072)
end SlotProof

/- Truth assignments for the opposite link. -/
namespace SlotProof.Paired
open Finset SimpleGraph
open scoped Classical

structure Data (k : Nat) (large : Bool) where
  H : SimpleGraph (Fin 8)
  R : SimpleGraph (Fin 8)
  U : Finset (Fin 8)
  hk : k = 3 ∨ k = 4
  sub : R ≤ H
  tf : R.CliqueFree 3
  ind : ∀ a ∈ U, ∀ b ∈ U, ¬ R.Adj a b
  oldU : ∀ a : Fin 8, a.val < k → (a ∈ U ↔ a.val ≤ 1)
  graph : ∀ a b : Fin 8, a.val < b.val → b.val < k →
      ((H.Adj a b ↔ a.val = 0 ∧ (b.val = 1 ∨ (k = 4 ∧ b.val = 2 ∧ R.Adj a b))) ∧
        (R.Adj a b → a.val = 0 ∧ k = 4 ∧ b.val = 2))
  tip : R.Adj (Fin.ofNat 8 (k-1)) (Fin.ofNat 8 k) ∧ Fin.ofNat 8 k ∈ U
  row : ∀ i : Fin 8, i.val < 2 →
      let t := Fin.ofNat 8 (k+1+i.val)
      H.Adj i t ∧ ¬ R.Adj i t ∧ ¬ H.Adj (Fin.ofNat 8 (1-i.val)) t ∧ t ∉ U
  iso : large = false → ∀ i, ¬ H.Adj 7 i
  cap : large = true → H.edgeFinset.card + k ≤ 13
  fails : ¬ ∃ S : Finset (Fin 8), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
    (∃ i : Fin 8, i.val < k ∧ ¬ (i ∈ S ↔ i.val ≤ 1)) ∧
    ∀ T : Finset (Fin 8), 2 ≤ T.card → H.IsClique (T : Set (Fin 8)) →
      (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) →
      (∃ i ∈ T, k ≤ i.val) → (U ∩ T).Nonempty →
      (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, R.Adj a b

variable {k : Nat} {large : Bool} (d : Data k large)

def Missing (s : Nat) : Prop :=
  ∃ T : Finset (Fin 8), 2 ≤ T.card ∧ d.H.IsClique (T : Set (Fin 8)) ∧
    (∀ a : Fin 8, ∃ b ∈ T, ¬ d.H.Adj a b) ∧
    (∃ i ∈ T, k ≤ i.val) ∧ (d.U ∩ T).Nonempty ∧
    (∀ a ∈ T, ∀ b ∈ T, ¬ d.R.Adj a b) ∧ ∀ a ∈ T, s.testBit a.val = true

def edgeIndex : Sym2 (Fin 8) → Nat :=
  Sym2.lift ⟨fun i j => edge i j, fun i j => by simp [edge,min_comm,max_comm]⟩

noncomputable def portion (i : Nat) : Finset (Sym2 (Fin 8)) :=
  d.H.edgeFinset.filter (fun e => edgeIndex e ≤ numEdge i)

def valueAt (i : Nat) : Prop :=
  if i < 64 then d.H.Adj (Fin.ofNat 8 (i / 8)) (Fin.ofNat 8 i)
  else if i < 128 then d.R.Adj (Fin.ofNat 8 (i / 8)) (Fin.ofNat 8 i)
  else if i < 384 then Missing d (i-128)
  else if i < 392 then Fin.ofNat 8 (i-384) ∈ d.U
  else (i-392)%10 + 1 ≤ (portion d ((i-392)/10)).card

lemma hasBit (i : Nat) : (bit i).testBit i = true := by
  simp [bit,Nat.one_shiftLeft]

lemma hasL {x i : Nat} (y : Nat) (h : x.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma hasR (x : Nat) {y i : Nat} (h : y.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma hasLink {s i : Nat} (a : Nat) (hi : s.testBit i = true)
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

lemma hasPositive {s i : Nat} (a : Nat) (hi : s.testBit i ≠ true)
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

lemma hasOutside {s a b : Nat} (ha : s.testBit a ≠ true) (hb : s.testBit b ≠ true)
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

lemma offBit {s i j : Nat} (inS : s.testBit j = true) (ne : i ≠ j) :
    (omitBit s i).testBit j = true := by
  simp [omitBit,Nat.testBit_xor,Nat.testBit_and,bit,Nat.one_shiftLeft,
    ne,inS]

lemma trivialCl (v : Nat → Prop) : Good v (1,1) := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

lemma edgeLit (a b : Fin 8) :
    valueAt d (edge a b) ↔ d.H.Adj a b := by
  have ord (i j : Fin 8) (h : i.val ≤ j.val) : valueAt d (edge i j) ↔ d.H.Adj i j := by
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

lemma redLit (a b : Fin 8) :
    valueAt d (red a b) ↔ d.R.Adj a b := by
  have ord (i j : Fin 8) (h : i.val ≤ j.val) : valueAt d (red i j) ↔ d.R.Adj i j := by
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

lemma lostLit {s : Nat} (hs : s < 256) : valueAt d (lost s) ↔ Missing d s := by
  unfold valueAt lost
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

lemma oldLit (a : Fin 8) : valueAt d (old a) ↔ a ∈ d.U := by
  unfold valueAt old
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rw [show Fin.ofNat 8 a.val = a by apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt]

lemma countLit {i j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 10) :
    valueAt d (tally i j) ↔ j ≤ (portion d i).card := by
  unfold valueAt tally
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [show (392 + 10*i + (j-1) - 392) / 10 = i by omega]
  rw [show (392 + 10*i + (j-1) - 392) % 10 + 1 = j by omega]

end SlotProof.Paired

/- The ordinary link constraints and obstruction to changing projections. -/
namespace SlotProof.Paired
open Finset SimpleGraph
open scoped Classical
variable {k : Nat} {large : Bool} (d : Data k large)

lemma omitSmall {s : Nat} (hs : s < 256) (a : Nat) : omitBit s a < 256 := by
  apply lt_of_le_of_lt _ hs
  apply Nat.le_of_testBit
  intro i hi
  by_contra h
  simp [omitBit,Nat.testBit_xor,Nat.testBit_and,Bool.eq_false_iff.mpr h] at hi

private lemma tinyMask {s : Nat} (small : s = 0 ∨ s = bit s.log2) : ¬ Missing d s := by
  rintro ⟨T,count,_,_,_,_,_,inc⟩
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

private lemma shrinkMask {s : Nat} (a b : Fin 8) (ne : a ≠ b) (m : Missing d s) :
    Missing d (omitBit s a) ∨ Missing d (omitBit s b) ∨ d.H.Adj a b ∧ ¬ d.R.Adj a b := by
  obtain ⟨T,count,cl,maxi,outside,hitU,ind,inc⟩ := m
  have shrink (w : Fin 8) (hd : w ∉ T) : Missing d (omitBit s w) := by
    refine ⟨T,count,cl,maxi,outside,hitU,ind,fun u hu => offBit (inc u hu) ?_⟩
    intro e
    exact hd ((Fin.ext e).symm ▸ hu)
  by_cases ha : a ∈ T
  · by_cases hb : b ∈ T
    · exact .inr (.inr ⟨cl ha hb ne,ind a ha b hb⟩)
    exact .inr (.inl (shrink b hb))
  exact .inl (shrink a ha)

private lemma baseMaximal {s : Nat} (hs : s < 256) (a : Fin 8) :
    Good (valueAt d) (regular k s a 0 0 4) := by
  rw [regular]
  split
  · exact trivialCl _
  by_cases m : Missing d s
  · obtain ⟨T,_,_,maxi,_,_,_,inc⟩ := m
    obtain ⟨b,hb,no⟩ := maxi a
    exact Or.inr ⟨edge a b,hasR _ (hasLink a (inc b hb) 8 b.isLt),
      fun h => no ((edgeLit d a b).mp h)⟩
  exact Or.inr ⟨lost s,hasL _ (hasBit _),fun h => m ((lostLit d hs).mp h)⟩

private lemma basePair {s : Nat} (hs : s < 256) (a b : Fin 8) :
    Good (valueAt d) (regular k s a b 0 5) ∧ Good (valueAt d) (regular k s a b 0 6) := by
  rw [regular,regular]
  split
  · rename_i h
    by_cases m : Missing d s
    · rcases shrinkMask d a b (by omega) m with sa|sb|⟨edgeAB,no⟩
      · have val := (lostLit d (omitSmall hs a)).mpr sa
        exact ⟨.inl ⟨_,hasL _ (hasR _ (hasBit _)),val⟩,.inl ⟨_,hasL _ (hasBit _),val⟩⟩
      · have val := (lostLit d (omitSmall hs b)).mpr sb
        exact ⟨.inl ⟨_,hasR _ (hasBit _),val⟩,.inl ⟨_,hasR _ (hasBit _),val⟩⟩
      exact ⟨.inl ⟨edge a b,hasL _ (hasL _ (hasBit _)),(edgeLit d a b).mpr edgeAB⟩,
        .inr ⟨red a b,hasR _ (hasBit _),fun h => no ((redLit d a b).mp h)⟩⟩
    have n := mt (lostLit d hs).mp m
    exact ⟨.inr ⟨_,hasBit _,n⟩,.inr ⟨_,hasL _ (hasBit _),n⟩⟩
  exact ⟨trivialCl _,trivialCl _⟩

private lemma baseOutside {s : Nat} (hs : s < 256) :
    Good (valueAt d) (regular k s 0 0 0 7) := by
  rw [regular]
  by_cases admissible : allow k s
  swap
  · rw [if_neg admissible]
    exact trivialCl _
  rw [if_pos admissible]
  by_cases m : Missing d s
  · exact .inl ⟨lost s,hasL _ (hasBit _),(lostLit d hs).mpr m⟩
  have win (a b : Fin 8) (ha : s.testBit a.val ≠ true) (hb : s.testBit b.val ≠ true)
      (ab : d.R.Adj a b) (lt : b.val < a.val) :
      Good (valueAt d) (bit (lost s) ||| outsideMask s 8,0) :=
    .inl ⟨red a b,hasR _ (hasOutside ha hb lt 8 a.isLt),(redLit d a b).mpr ab⟩
  let S := univ.filter (fun a : Fin 8 => s.testBit a.val ≠ true)
  by_contra no
  apply d.fails
  refine ⟨S,?_,?_,?_⟩
  · intro a ha b hb ab
    have offa := (mem_filter.mp ha).2
    have offb := (mem_filter.mp hb).2
    rcases lt_or_gt_of_ne ab.ne with lt|lt
    · exact no (win b a offb offa ab.symm lt)
    exact no (win a b offa offb ab lt)
  · have hk := d.hk
    rcases admissible with h|h|h|⟨eq,h⟩
    · refine ⟨0,by omega,?_⟩
      simp [S,h]
    · refine ⟨1,by omega,?_⟩
      simp [S,h]
    · refine ⟨2,by omega,?_⟩
      simp [S,h]
    · refine ⟨3,by omega,?_⟩
      simp [S,h]
  intro T count cl maxi outside hitU
  by_cases hit : (S ∩ T).Nonempty
  · exact Or.inl hit
  right
  by_contra! miss
  apply m
  refine ⟨T,count,cl,maxi,outside,hitU,miss,?_⟩
  intro a ha
  exact by_contra (fun h => hit ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,ha⟩⟩)

private lemma baseTriangle (a b c : Fin 8) :
    Good (valueAt d) (0,bit (red a b) ||| bit (red a c) ||| bit (red b c)) := by
  by_cases ab : d.R.Adj a b
  · by_cases ac : d.R.Adj a c
    · have bc : ¬ d.R.Adj b c := fun h => d.tf _ (is3Clique_triple_iff.mpr ⟨ab,ac,h⟩)
      exact .inr ⟨red b c,hasR _ (hasBit _),mt (redLit d b c).mp bc⟩
    exact .inr ⟨red a c,hasL _ (hasR _ (hasBit _)),mt (redLit d a c).mp ac⟩
  exact .inr ⟨red a b,hasL _ (hasL _ (hasBit _)),mt (redLit d a b).mp ab⟩

lemma regularGood {s : Nat} (hs : s < 256) (a b c : Fin 8) (t : Nat) :
    Good (valueAt d) (regular k s a b c t) := by
  match t with
  | 0 =>
    rw [regular]
    split
    · by_cases ab : d.R.Adj a b
      · exact .inl ⟨edge a b,hasBit _,(edgeLit d a b).mpr (d.sub ab)⟩
      exact .inr ⟨red a b,hasBit _,mt (redLit d a b).mp ab⟩
    exact trivialCl _
  | 1 => exact trivialCl _
  | 2 =>
    rw [regular]
    split
    · exact baseTriangle d a b c
    exact trivialCl _
  | 3 =>
    rw [regular]
    split
    · rename_i h
      exact .inr ⟨lost s,hasBit _,mt (lostLit d hs).mp (tinyMask d h)⟩
    exact trivialCl _
  | 4 => exact baseMaximal d hs a
  | 5 => exact (basePair d hs a b).1
  | 6 => exact (basePair d hs a b).2
  | 7 => exact baseOutside d hs
  | _ + 8 => exact trivialCl _

end SlotProof.Paired

/- The counter records how many edges in lexicographic order have been reached. -/
namespace SlotProof.Paired
open Finset SimpleGraph
open scoped Classical
variable {k : Nat} {large : Bool} (d : Data k large)

private lemma numberCorrect {i : Nat} (hi : i < 28) :
    numEdge i < 64 ∧
      (0 < i → numEdge (i-1) < numEdge i) ∧
      edge (Fin.ofNat 8 (numEdge i / 8)).val (Fin.ofNat 8 (numEdge i)).val = numEdge i := by
  have all : ∀ a : Fin 28, numEdge a < 64 ∧
      (0 < a.val → numEdge (a.val-1) < numEdge a) ∧
      edge (Fin.ofNat 8 (numEdge a / 8)).val (Fin.ofNat 8 (numEdge a)).val = numEdge a := by
    decide
  exact all ⟨i,hi⟩

private lemma current {i : Nat} (hi : i < 28) (e : valueAt d (numEdge i)) :
    ∃ z ∈ portion d i, edgeIndex z = numEdge i := by
  obtain ⟨lt,_,eq⟩ := numberCorrect hi
  unfold valueAt at e
  rw [if_pos lt] at e
  let z := s(Fin.ofNat 8 (numEdge i / 8),Fin.ofNat 8 (numEdge i))
  have ez : edgeIndex z = numEdge i := eq
  exact ⟨z,mem_filter.mpr ⟨mem_edgeFinset.mpr e,ez.le⟩,ez⟩

private lemma earlier {i : Nat} (pos : 0 < i) (hi : i < 28) :
    portion d (i-1) ⊆ portion d i := by
  intro z hz
  obtain ⟨mem,le⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem,le.trans ((numberCorrect hi).2.1 pos).le⟩

private lemma growth {i : Nat} (pos : 0 < i) (hi : i < 28) (e : valueAt d (numEdge i)) :
    (portion d (i-1)).card < (portion d i).card := by
  obtain ⟨z,hz,eq⟩ := current d hi e
  apply card_lt_card
  apply (ssubset_iff_of_subset (earlier d pos hi)).mpr
  refine ⟨z,hz,fun h => ?_⟩
  exact ((numberCorrect hi).2.1 pos).not_ge (eq ▸ (mem_filter.mp h).2)

lemma countFirst (a b : Nat) :
    Good (valueAt d) (special k large a b 10) := by
  rw [special]
  split
  · rename_i hi
    by_cases e : valueAt d (numEdge a)
    · obtain ⟨z,hz,_⟩ := current d hi e
      exact .inl ⟨tally a 1,hasBit _,(countLit d (by decide) (by decide)).mpr
        (card_pos.mpr ⟨z,hz⟩)⟩
    exact .inr ⟨_,hasBit _,e⟩
  exact trivialCl _

lemma countKeep (a b : Nat) :
    Good (valueAt d) (special k large a b 11) := by
  rw [special]
  split
  · rename_i h
    obtain ⟨pos,hi,one,ten⟩ := h
    by_cases p : valueAt d (tally (a-1) b)
    · have lower := (countLit d one ten).mp p
      exact .inl ⟨_,hasBit _,(countLit d one ten).mpr
        (lower.trans (card_le_card (earlier d pos hi)))⟩
    exact .inr ⟨_,hasBit _,p⟩
  exact trivialCl _

lemma countAdd (a b : Nat) :
    Good (valueAt d) (special k large a b 12) := by
  rw [special]
  split
  · rename_i h
    obtain ⟨pos,hi,one,ten⟩ := h
    by_cases p : valueAt d (tally (a-1) b)
    · by_cases e : valueAt d (numEdge a)
      · have lower := (countLit d one ten.le).mp p
        have step := growth d pos hi e
        exact .inl ⟨tally a (b+1),hasBit _,(countLit d (by omega) (by omega)).mpr (by omega)⟩
      exact .inr ⟨_,hasR _ (hasBit _),e⟩
    exact .inr ⟨_,hasL _ (hasBit _),p⟩
  exact trivialCl _

lemma countEnd (a b : Nat) :
    Good (valueAt d) (special k large a b 13) := by
  rw [special]
  split
  · rename_i h
    obtain ⟨big,pos,hi,eq⟩ := h
    have bound := d.cap big
    have hk := d.hk
    by_cases e : valueAt d (numEdge a)
    · have upper : (portion d a).card ≤ d.H.edgeFinset.card := card_le_card (filter_subset _ _)
      have step := growth d pos hi e
      have no : ¬ valueAt d (tally (a-1) b) := by
        rw [countLit d (by omega) (by omega)]
        omega
      exact .inr ⟨_,hasL _ (hasBit _),no⟩
    exact .inr ⟨_,hasR _ (hasBit _),e⟩
  exact trivialCl _

end SlotProof.Paired

/- Verification of the clauses encoding the prescribed common vertices and witnesses. -/
namespace SlotProof.Paired
open Finset SimpleGraph
open scoped Classical
variable {k : Nat} {large : Bool} (d : Data k large)

private abbrev pt (a : Nat) := Fin.ofNat 8 a
private lemma pt_val {a : Nat} (ha : a < 8) : (pt a).val = a := Nat.mod_eq_of_lt ha

private lemma edgeAt {a b : Nat} (ha : a < 8) (hb : b < 8) :
    valueAt d (edge a b) ↔ d.H.Adj (pt a) (pt b) := by
  simpa only [pt_val ha,pt_val hb] using edgeLit d (pt a) (pt b)

private lemma redAt {a b : Nat} (ha : a < 8) (hb : b < 8) :
    valueAt d (red a b) ↔ d.R.Adj (pt a) (pt b) := by
  simpa only [pt_val ha,pt_val hb] using redLit d (pt a) (pt b)

private lemma oldAt {a : Nat} (ha : a < 8) : valueAt d (old a) ↔ pt a ∈ d.U := by
  simpa only [pt_val ha] using oldLit d (pt a)

private lemma rowAt {a : Nat} (small : a ≤ 1) :
    d.H.Adj (pt a) (pt (k+1+a)) ∧ ¬ d.R.Adj (pt a) (pt (k+1+a)) ∧
      ¬ d.H.Adj (pt (1-a)) (pt (k+1+a)) ∧ pt (k+1+a) ∉ d.U := by
  have val := pt_val (show a < 8 by omega)
  simpa only [val] using d.row (pt a) (by omega)

private lemma commonAt {a b : Nat} (ab : a < b) (bk : b < k) :
    (d.H.Adj (pt a) (pt b) ↔ a = 0 ∧ (b = 1 ∨ (k = 4 ∧ b = 2 ∧ d.R.Adj (pt a) (pt b)))) ∧
      (d.R.Adj (pt a) (pt b) → a = 0 ∧ k = 4 ∧ b = 2) := by
  have hk := d.hk
  have va := pt_val (show a < 8 by omega)
  have vb := pt_val (show b < 8 by omega)
  simpa only [va,vb] using d.graph (pt a) (pt b) (by omega) (by omega)

lemma fixedEdge (a b : Nat) : Good (valueAt d) (special k large a b 0) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    refine .inl ⟨edge a b,hasBit _,(edgeAt d (by omega) (by omega)).mpr ?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨low,rfl⟩
    · exact (commonAt d (show 0 < 1 by decide) (by omega)).1.mpr ⟨rfl,.inl rfl⟩
    exact (rowAt d low).1
  exact trivialCl _

lemma fixedNonedge (a b : Nat) : Good (valueAt d) (special k large a b 1) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    refine .inr ⟨edge a b,hasBit _,mt (edgeAt d (by omega) (by omega)).mp ?_⟩
    rcases h with ⟨ab,bk,no,other⟩|⟨low,rfl⟩|⟨small,_,rfl⟩
    · intro e
      obtain ⟨z,o⟩ := (commonAt d ab bk).1.mp e
      rcases o with one|⟨four,two,_⟩
      · exact no ⟨z,one⟩
      exact other ⟨z,four,two⟩
    · have mid := (rowAt d (show 1-a ≤ 1 by omega)).2.2.1
      rwa [show 1-(1-a) = a by omega] at mid
    exact fun e => d.iso small _ e.symm
  exact trivialCl _

lemma fixedRed (a b : Nat) : Good (valueAt d) (special k large a b 2) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    obtain ⟨ha,hb⟩ := h
    subst a
    subst b
    exact .inl ⟨red (k-1) k,hasBit _,(redAt d (by omega) (by omega)).mpr d.tip.1⟩
  exact trivialCl _

lemma fixedNotRed (a b : Nat) : Good (valueAt d) (special k large a b 3) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    refine .inr ⟨red a b,hasBit _,mt (redAt d (by omega) (by omega)).mp ?_⟩
    rcases h with ⟨ab,bk,no⟩|⟨low,rfl⟩
    · exact fun e => no ((commonAt d ab bk).2 e)
    exact (rowAt d low).2.1
  exact trivialCl _

lemma fixedOld (a b : Nat) : Good (valueAt d) (special k large a b 4) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    have small : a < 8 := by omega
    refine .inl ⟨old a,hasBit _,(oldAt d small).mpr ?_⟩
    rcases h with low|rfl
    · have va := pt_val small
      exact (d.oldU _ (by omega)).mpr (by omega)
    exact d.tip.2
  exact trivialCl _

lemma fixedNotOld (a b : Nat) : Good (valueAt d) (special k large a b 5) := by
  rw [special]
  split
  · rename_i h
    have hk := d.hk
    have small : a < 8 := by omega
    refine .inr ⟨old a,hasBit _,mt (oldAt d small).mp ?_⟩
    rcases h with ⟨two,common⟩|rfl|rfl
    · have va := pt_val small
      rw [d.oldU _ (by omega)]
      omega
    · exact (rowAt d (show 0 ≤ 1 by omega)).2.2.2
    exact (rowAt d (show 1 ≤ 1 by omega)).2.2.2
  exact trivialCl _

lemma fixedIndependent (a b : Nat) : Good (valueAt d) (special k large a b 6) := by
  rw [special]
  split
  · rename_i h
    have ha : a < 8 := by omega
    have hb : b < 8 := h.2
    by_cases left : valueAt d (old a)
    · by_cases right : valueAt d (old b)
      · have no := d.ind _ ((oldAt d ha).mp left) _ ((oldAt d hb).mp right)
        exact .inr ⟨red a b,hasL _ (hasL _ (hasBit _)),mt (redAt d ha hb).mp no⟩
      exact .inr ⟨old b,hasR _ (hasBit _),right⟩
    exact .inr ⟨old a,hasL _ (hasR _ (hasBit _)),left⟩
  exact trivialCl _

lemma fixedOptional (a b : Nat) : Good (valueAt d) (special k large a b 7) := by
  rw [special]
  split
  · rename_i four
    by_cases e : valueAt d (edge 0 2)
    · have hadj := (edgeAt d (show 0 < 8 by decide) (show 2 < 8 by decide)).mp e
      obtain ⟨_,bad|⟨_,_,r⟩⟩ := (commonAt d (show 0 < 2 by decide) (by omega)).1.mp hadj
      · omega
      exact .inl ⟨red 0 2,hasBit _,(redAt d (by decide) (by decide)).mpr r⟩
    exact .inr ⟨_,hasBit _,e⟩
  exact trivialCl _

lemma lostExtra (a b : Nat) (hb : b < 256) :
    Good (valueAt d) (special k large a b 8) := by
  rw [special]
  split
  · rename_i h
    refine .inr ⟨lost b,hasBit _,fun l => ?_⟩
    obtain ⟨T,_,_,_,⟨i,hi,ik⟩,_,_,inside⟩ := (lostLit d hb).mp l
    rw [bit,Nat.one_shiftLeft] at h
    have no := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) ik))
    exact Bool.false_ne_true (no.symm.trans (inside i hi))
  exact trivialCl _

private lemma hasOld {s i : Nat} (hi : s.testBit i = true)
    (t : Nat) (lt : i < t) : (selected s t).testBit (old i) = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [selected]
    by_cases eq : i = t
    · subst t
      rw [if_pos hi]
      exact hasR _ (hasBit _)
    exact hasL _ (ih (by omega))

lemma lostHits (a b : Nat) (hb : b < 256) :
    Good (valueAt d) (special k large a b 9) := by
  rw [special]
  by_cases m : valueAt d (lost b)
  · obtain ⟨T,_,_,_,_,⟨i,hi⟩,_,inside⟩ := (lostLit d hb).mp m
    obtain ⟨iu,it⟩ := mem_inter.mp hi
    exact .inl ⟨old i,hasOld (inside i it) 8 i.isLt,(oldLit d i).mpr iu⟩
  exact .inr ⟨_,hasBit _,m⟩

end SlotProof.Paired

/- A failed opposite projection satisfies the paired base clauses. -/
namespace SlotProof.Paired
variable {k : Nat} {large : Bool} (d : Data k large)

lemma specialGood (a b : Nat) (hb : b < 256) (t : Nat) :
    Good (valueAt d) (special k large a b t) := by
  match t with
  | 0 => exact fixedEdge d a b
  | 1 => exact fixedNonedge d a b
  | 2 => exact fixedRed d a b
  | 3 => exact fixedNotRed d a b
  | 4 => exact fixedOld d a b
  | 5 => exact fixedNotOld d a b
  | 6 => exact fixedIndependent d a b
  | 7 => exact fixedOptional d a b
  | 8 => exact lostExtra d a b hb
  | 9 => exact lostHits d a b hb
  | 10 => exact countFirst d a b
  | 11 => exact countKeep d a b
  | 12 => exact countAdd d a b
  | 13 => exact countEnd d a b
  | _ + 14 => exact trivialCl _

lemma allGood (code : Nat) : Good (valueAt d) (pairBase k large code) := by
  rw [pairBase]
  split
  · exact specialGood d _ _ (Nat.mod_lt _ (by decide)) _
  exact regularGood d (Nat.mod_lt _ (by decide))
    ⟨code / 256 % 8, Nat.mod_lt _ (by decide)⟩
    ⟨code / 2048 % 8, Nat.mod_lt _ (by decide)⟩
    ⟨code / 16384 % 8, Nat.mod_lt _ (by decide)⟩ (code / 131072)

end SlotProof.Paired

namespace SlotProof

theorem pairSound (k : Nat) (large : Bool) (hk : k = 3 ∨ k = 4)
    (bad : ¬ Assignment61.pairSlots61 k large) :
    ∃ v : Nat → Prop, ∀ code : Nat, Good v (pairBase k large code) := by
  by_contra h
  apply bad
  intro H R U sub tf ind oldU graph tip row iso cap
  by_contra fail
  let d : Paired.Data k large := ⟨H,R,U,hk,sub,tf,ind,oldU,graph,tip,row,iso,cap,fail⟩
  exact h ⟨Paired.valueAt d,Paired.allGood d⟩

end SlotProof

/- Adapted from SlotResolve with ten-bit pivots. Resolution with two natural numbers as the bit sets of literals.
A pivot removes only the positive occurrence on the left and the negative
one on the right, so soundness does not require trusting the certificate. -/
namespace PairProof
open SlotProof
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
      let a := proveLine t (code >>> 32) k
      let b := loadCl B t (code % 2097152)
      let p := (code >>> 22) % 1024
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

end PairProof

/-
Resolution certificates for the opposite projections of the two-centre test.
The first digit of each suffix is the number of slots before padding with
an isolated vertex. The second counts the common neighbours of the centres.
-/
namespace PairProof
open SlotProof

set_option maxRecDepth 40000 in
def transcript73 : List Nat := [
0x380001c22007,
0x390003c22107,
0x3a0005c22207,
0x3b0007c22307,
0x3c0009c22407,
0x3d000bc22507,
0x3e000dc22607,
0x1a0014e24203,
0x2c0036022800060e28300,
0x2c1036062810060e28300,
0x210003022104,
0x280001422005,
0x51a0014e24203,
0x55a0014e24203,
0xa180b20c30003,
0x800120122000400620001,
0x320146102a4006082a200,
0x8031504f00008,
0xa1116249000102510001102822102,
0x8021804f00008,
0xa23182206000824060010,
0x8001a0122000400620001,
0x8051a03620105,
0xc1a1e2590001314e24203,
0x801210362010500620001,
0x320246142a5006082a200,
0xa1025285000192910001a00822002,
0x8022804f00008,
0x8042901220004,
0xa282b01422005,
0xc1a2d2950001b14e24203,
0x320306142a5006102a400,
0x320346142a5006102a4006082a200,
0xa28352d10002101422005,
0xc23382c100020,
0xa213a03022104,
0x8044101220004,
0xa30412046000130060040,
0xa32442106000430060040,
0xa304521430005,
0x8054603620105,
0xa314621830006,
0x8024804f00008,
0xa33482206000830060040,
0x8044901220004,
0x8005001220004,
0xc34502406001030060040,
0x800520122000400620001,
0x320546102a4006082a200,
0xc315625900013,
0xa325625900013,
0xc345625900013,
0x8025804f00008,
0x8005a0122000400620001,
0x8055a03620105,
0x320606142a500,
0x8016003620105,
0x801610362010500620001,
0xa286101422005,
0xc356128500019,
0x8046501220004,
0xa32652950001b,
0xa35652950001b,
0x8026804f00008,
0x8046901220004,
0xc1a6d14e24203,
0x8027804f00008,
0xa3881204600014006008001c22007,
0xa3982208600024006008003c22107,
0xa3a84210600044006008005c22207,
0xa1085405000444110004600822002,
0xa3b88220600084006008007c22307,
0xc1a8c411000464210004814e24203,
0xa188d4150004743100049,
0xa3c90240600104006008009c22407,
0xa2192409000454410004b03022104,
0xa3a94251000114410004b05c22207,
0xa11964490004c4510004d02822102,
0xa3b984410004b07c22307,
0xa3da028060020400600800bc22507,
0xa28a1405000444810005001422005,
0xa3aa42910001a4810005005c22207,
0xa10a5485000514910005200822002,
0xa3ba84810005007c22307,
0xa2bad49500053,
0xc2bad49500053,
0xa3cb02c1000204810005009c22407,
0xc23b84c100057,
0xc2bb84c100057,
0xa3ec030060040400600800dc22607,
0xa30c1405000445010005a,
0xa32c4411000465010005a,
0xa3bc85010005a07c22307,
0xa34d44510004d,
0xa31d64590004e,
0xc31d64590004e,
0xc35e0481000505010005a,
0xc35e148500051,
0xa32e549500053,
0xe00e81310000b12826102110260041082600210426001,
0xe00e51310000b12d0000a,
0xe00d61150000c10d00009,
0xe00c8134261051310000b128261021150000c110260041082600210426001,
0xe00b8128261021082600210426001,
0xe00ad1310000b,
0xe007815d0000313d000021282610211d000011082600210426001,
0xe007517d0000413d0000212d0000a,
0xe006d19d0000513d000021310000b,
0xe006919d0000515d0000313d000021310000b12826102,
0xe006819d0000515d0000313d000021310000b1282610211d00001110260041082600210426001,
0xe006519d0000517d0000413d000021310000b12d0000a,
0xe005e1bd0000611d000011150000c,
0xe005a1bd0000615d0000311d000011150000c10826002,
0xe00581bd0000615d0000313d00002134261051282610211d000011150000c1082600210426001,
0xe00561bd0000617d0000411d000011150000c10d00009,
0xe00491bd0000619d0000515d0000313d00002134261051310000b12826102,
0xe00481bd0000619d0000515d0000313d00002134261051310000b1282610211d000011150000c110260041082600210426001,
0xe00461bd0000619d0000517d0000411d000011150000c1102600410d00009,
0xe003a1dd0000715d0000311d0000110826002,
0xe00381dd0000715d0000313d000021282610211d000011082600210426001,
0xe002d1dd0000719d0000513d000021310000b,
0xe002b1dd0000719d0000515d00003,
0xe00291dd0000719d0000515d0000313d000021310000b12826102,
0xe00281dd0000719d0000515d0000313d000021310000b1282610211d00001110260041082600210426001,
0xe001e1dd000071bd0000611d000011150000c,
0xe00181dd000071bd0000615d0000313d00002134261051282610211d000011150000c1082600210426001,
0xe000b1dd000071bd0000619d0000515d00003,
0x22001530006e051000433a1000403e30006a,
0x10008005602a001570007105aa325e37b00070,
0x31000388062a07aa33e813b000782ab000245a3000642e1000231510000d173000652eb0007759500063158032004a100054059000802a10001c585000625050005b0ba03500581000611bb0007d118030000190003636b000812790001826900016,
0x10007519402c00320804480950004109aa34752d500022255000121510000d072023003a700042173000653950003e595000633850003c30500026585000625050005b1bb0007d118030000190003636b00081279000182690001615402a00055000823d70006b3b70006c,
0x100037076a2be809602c005a30006419700067150022005210005d051000353210002b05b000833630007215402a0005500082581000610ba035001bb0007d118030000190003636b000812790001826900016,
0x10004a00d00084,
0x100056177000664b7000695590005f1380310043500085,
0x8062a0ba035002ab0001e1bb0007f22d0000f2288060a03b000862af0007a5510005e1980340007b0002c0990002d3230007532700074158032005110005c00d00084,
0x10006013b0007b5510005e1980340055b000662a50001d099000411745630009602c001970008707202300158032005110005c3a70006d,
0x10007b198034002a50001d0990004109602c0019700087158032003a70006d138031000390003a3870003e3970006f17100088,
0x1000865510005e19803400,
0x2c00661b0003811b0007e3830003b1b90003c3050002509b0008a2610001507100089138031000390003a3870003e3970006f17100088158032005110005c60228000,
0x100031353000326182c10660628100,
0x10003f3970006f0b9000291710005831b000344e30006819b0007c1390008c31500028118030000190003034b000334a10005435b000732a10001c1750000e05602a001570008b1580320031100027,
0x1000684e1000591182c0061770007661b0003819402c003830003b0950003d3050002509b0008a3190002a138031000390003a3870003e4610004f3970006f261000141710000d052022001530008d5110005c311000271580320060228000,
0x10002b05b0008e,
0x10008005b0008e,
0x2a0005500090,
0x10007215500091,
0x10003505b0008e36300092,
0x220005100093,
0x10006d15100094,
0x10006e15100094,
0x100075155000913210008f15100094,
0x2c0019700097,
0x30000190002e11b0007d342a23581b803500279000180710001d0b880558269000172a70001f077000552b7000794b70006943500085097000983210008f36300092,
0xc2b6817700073381000393590008c03a031003a3000963210008f,
0x1000991390009a,
0x340019b0009b,
0x10002f19b0009b,
0x100041097000983a70009509b0009c,
0xa23583210008f363000923410009d0710009e]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolution73 :
    runProof (pairBase 3 false) .empty 1 transcript73 = (0,0) := by
  decide +kernel

set_option maxRecDepth 40000 in
def transcript74 : List Nat := [
0x2c0046022800061228400,
0x2c1046062810061228400,
0x290003422105,
0x300001822006,
0x5630017224304,
0x8051101620005,
0x320246142a5006082a200,
0x320286142a50060c2a300,
0x320446182a6006082a200,
0x320486182a60060c2a300,
0xc345431100009,
0x320606182a6006142a500,
0x320646182a6006142a5006082a200,
0xc2c743910000d,
0xa3881204600014006008001c22007,
0xa3982208600024006008003c22107,
0xa3a84210600044006008005c22207,
0xa3885214300054110001101c22007,
0xa3c90240600104006008009c22407,
0xa38914410001301c22007,
0xa3da028060020400600800bc22507,
0xa29a2409000104810001503422105,
0xa3aa4291000074810001505c22207,
0xa3ba82a1000084810001507c22307,
0xa19aa489000164a10001802c22103,
0xa1aac491000174a10001804c22203,
0xa11ae4a9000194b10001a02822102,
0xa3ec030060040400600800dc22607,
0xa30c14050000f5010001c01822006,
0xa3ac4311000095010001c05c22207,
0xa30c5415000125110001e01822006,
0xa3bc83210000a5010001c07c22307,
0xa1acc5110001e5210002004c22203,
0xa18cd5150001f5310002100c22003,
0xc34d15050001d,
0xa3de03810000c5010001c0bc22507,
0xa3ae43910000d5810002405c22207,
0xa3cf45910002509c22407,
0xe00f412c2610310c2600310426001,
0x1000265d300027,
0xe00d114c262031350000312c2610312826102,
0xe00cd535000221350000313100002,
0x2c001970002a,
0x1000051970002a,
0x10000e3d3000281970002a,
0x1000060970002b,
0x1000142450002e,
0xe00ae4b90001b1190000411100001,
0x10000b3530002d19b00030,
0x1000234450002f19b00030,
0x805140970002b25300031,
0x1000291750002c54500032,
0x2a000550003315700034]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolution74 :
    runProof (pairBase 4 false) .empty 1 transcript74 = (0,0) := by
  decide +kernel

set_option maxRecDepth 40000 in
def transcript84 : List Nat := [
0x230017224304,
0x2c0046022800061228400,
0x2c1046062810061228400,
0x290003422105,
0x300001822006,
0x5630017224304,
0x5a30017224304,
0x8051101620005,
0x8061203a20106,
0xa201320c30003,
0x8051501620005,
0x8061603a20106,
0xa111602822102,
0xa221621830006,
0xc2318220600082406001017224304,
0xa18192610000f00c22003,
0xa2019224300092610000f,
0xa191a2610000f02c22103,
0xa201b22c3000b,
0xa1a1c2610000f04c22203,
0xc231d2343000d17224304,
0xa111e02822102,
0xa211e2383000e,
0xa201f23c3000f,
0xc231f23c3000f17224304,
0x800220162000500620001,
0xa292320c3000303422105,
0x320246142a5006082a200,
0xa11262890001a2910001c02822102,
0x320286142a50060c2a300,
0xa192a2890001a2a10001e02c22103,
0xa182b2a90001f00c22003,
0x3202c6142a50060c2a3006082a200,
0xa112e2a90001f2b10002102822102,
0x8033007300001,
0xa2c302406001028060020,
0xc2c302406001028060020,
0x8003401620005,
0xc2c342910001c,
0x800360162000500620001,
0xa293603422105,
0xa2c362990001d,
0xc2c362990001d,
0xa2c3a2a90001f,
0xc2c3a2a90001f,
0xc223e2b900022,
0xc233e2b90002217224304,
0x8014103a2010600620001,
0x320446182a6006082a200,
0xa3045214300053110003101822006,
0x320486182a60060c2a300,
0xa1849305000303210003300c22003,
0x3204c6182a60060c2a3006082a200,
0xa184d315000323310003500c22003,
0x8035007300001,
0xa34502406001030060040,
0xc34502406001030060040,
0x8055101620005,
0xa345130500030,
0xc345130500030,
0x8055501620005,
0xc34582610000f32100033,
0xa345932500034,
0xc345932500034,
0xa225d33500036,
0xc235d3350003617224304,
0xa345d33500036,
0xc345d33500036,
0x320606182a6006142a500,
0xa30613810004501822006,
0xa29623810004503422105,
0x320646182a6006142a5006082a200,
0x320686182a6006142a50060c2a300,
0x8046907300001,
0xa18693a10004900c22003,
0x8046a07300001,
0xa196a3a10004902c22103,
0x3206c6182a6006142a50060c2a3006082a200,
0xc106d3b10004e,
0xa116e3b10004e02822102,
0xa347439100048,
0x8018100620001,
0x8058101620005,
0x8008200620001,
0x8068203a20106,
0x8058501620005,
0x8068603a20106,
0x3208860c2a300,
0x8048807300001,
0xa3b882206000840060080,
0xc3b882206000840060080,
0xa188900c22003,
0xa198a02c22103,
0x3208c60c2a3006082a200,
0xa1a8c04c22203,
0xa3a8c2303000c,
0xa1a8d04c22203,
0xa118e02822102,
0xa1a8e04c22203,
0xa3a8e2383000e,
0xc3a8e2383000e,
0xa3c902406001040060080,
0x8059101620005,
0x8069203a20106,
0x8059501620005,
0x8069603a20106,
0xc239817224304,
0x8059901620005,
0xa189900c22003,
0xc239917224304,
0xc239a17224304,
0xc239e17224304,
0x320ac6142a50060c2a3006082a200,
0xc3dac2b100021,
0xa29ae03422105,
0xa39ae2b900022,
0xa3dae2b900022,
0xc3dae2b900022,
0x806b203a20106,
0x800b401620005,
0x320c06182a600,
0xc3ec03006004040060080,
0x801c103a2010600620001,
0x805c101620005,
0xa30c101822006,
0xc3ec130500030,
0x320c86182a60060c2a300,
0xa18c900c22003,
0xc3ec932500034,
0x320cc6182a60060c2a3006082a200,
0xc38cd33500036,
0xa3ecd33500036,
0xc3ecd33500036,
0x805d101620005,
0x805d501620005,
0x805d901620005,
0x320e86182a6006142a50060c2a300,
0x804e807300001,
0x804e907300001,
0x320ec6182a6006142a50060c2a3006082a200,
0xe00ed13100003,
0xe00e91310000312826102,
0xe00e813100003128261021110000210426001,
0xe00d91350000412826102,
0xe00d813500004128261021142600510426001,
0xe00d51350000412c26103,
0xe00d114c262031350000412c2610312826102,
0xe00d014c262031350000412c26103128261021142600510c2600310426001,
0xe00cd1350000413100003,
0xe00c9135000041310000312826102,
0xe00be11900005,
0xe00b41382610612c261031190000510c2600310426001,
0xe00b214c262031190000510c26003,
0xe00b014c262031382610612c26103128261021190000510c2600310426001,
0xe00ae1190000511100002,
0xe009e1190000511426005,
0xe0099138261061350000412826102,
0xe0098138261061350000412826102119000051142600510426001,
0xe0095138261061350000412c26103,
0xe0094138261061350000412c26103119000051142600510c2600310426001,
0xe009214c26203119000051142600510c26003,
0xe009114c26203138261061350000412c2610312826102,
0xe008e119000051142600511100002,
0xe007412c2610310c2600310426001,
0xe006e11100002,
0xe006d13100003,
0xe00683a10004913100003128261021110000210426001,
0xe005d13500004,
0xe00591350000412826102,
0xe004d335000361350000413100003,
0xe003e11900005,
0xe002e2b9000221190000511100002,
0x3400000620001,
0x36101623000ad,
0x38101623000ad,
0x3620164b000ae,
0x36301673000b0,
0x384010162000569b000b1,
0x3840201620005,
0x3840301620005,
0x365026c7000b2,
0x366026ef000b5,
0x36702717000b6,
0x3680273f000b7,
0x36902767000b8,
0x36a0278f000b9,
0x38b0203a201067b7000ba,
0x38b0303a20106,
0x38b0403a20106,
0x36c037e3000bb,
0x36d0380b000be,
0x36e03833000bf,
0x38f0385b000c0,
0x3920507300001,
0x3920607300001,
0x10006243b000734290005d4b1000714310005e42100058,
0x10003b346c3ed1547000930990004a44500067245000081750000609602c000bf00075197000aa439000621bd00072,
0x10006e4670009d445000671b85f5000be03d001bf000a93650003f265000100990004a24500008,
0x10006e444802914670009d052022001b85f500153000961bf000aa19402c00095000c6158032000590005741b0006315d00065525000814250005c4048028105f00060433000c515402a0005480221287000463870004b4b30007403c8074230b0004738b0004d3ab000503bb000a54290005d3a70004f3b7000a610a2e00019c2c40713c2c107420806880de03e0007a033001df000ab11c2c00761f000c44bb0009b1990000717b000984d100078409000542f90002f2d900028602280006062810061228400,
0xc3ed13450003b54700093445000670990004a245000081750000609602c00197000aa1bd000760bf00075439000c715402a0005480221287000463870004b3a70004f3b7000a61df000ab19c2c40713c2c10711c2c00761f000c44bb0009b1990000717b000984d1000784090005410a2e0002f90002f2d900028612284006062810060228000,
0x1000624290005d4310005e42100058,
0x1000c6158032004250005c059000574048028141b0006315d0006505f000644290005d4210005b17f000a43d1000510990004a2d10002615402a0005480221287000463870004b3a70004f3b7000a613c2c10719c2c40761f000c9409000550de03e001df000ab11c0380001d000c82f90002f2d90002810a2e0006122840060628100,
0x220005080291153000964470006e525000814250005c4210005b17f000a43d100051098397079aa376079823750795a374074670009d932373071580320090b000c3059000578de3910541b0006305f000642d1000268b23700588a36f0586236e0583a36d0581236c057eb000bd7be36a047963690476e368047463670471e366046f6365046cf000b46a2383026763620264f000af15402a0005480221287000463870004b3a70004f3b7000a610a2e0001b85f500405000539d4378089fc37908a2439a080be03d001bf000aa19402c00095000ca13c2c10719c2c40761f000c940900055a503bb090de03e001df000ab11c0380001d000c82f90002f2d9000286122840060628100,
0x3970709b000519aa376073d3000a49823950617d0005b07f0005a4230005d42b000cb9d4378089fc37908a2439a080be03d001bf000aa19402c00095000ca19c2c40713c2c10761f000c92d1000269563740692e37306907000c28da371058b23700588a36f0586236e0583a36d0581236c057eb000bd7be36a047963690476e368047463670471e366046f6365046cf000b46a2383026763620264f000af40900055a503bb090de03e001df000ab11c0380001d000c82f90002f2d9000286122840060628100,
0x1000a53b90005019c5f4003a90004d19b0009b389000474b9000c43088074261c2c10703e03900409000550de03e0060628100,
0x10005c40500053426c108d0be03d00437000851bf000aa5370009519402c000950004a3a70004f3b7000a619c5f40009a0340019b0009b4b9000c44310005e42100058409000550de03e00,
0x10005f41080484432c108d09ea3c9e4250005c052a22be47b0009c405000534e8c3dba1b85f5004b9000760be03d00437000851bf000aa53700095279000162e90002c19402c004690006f269000120950004a44900068249000090de03e003a70004f3b7000a619c2c40761f000ce4fb0009761228400,
0xc3ed13450003b5470009344500067245000081750000609602c00197000aa1bd000760bf000754bb0009b19803400,
0x1000cf4290005d4210005909ea3c9e47b0009c1b85f5001bf000aa2790001619402c00269000120950004a2490000909b000d015402a0005480221287000463870004b3a70004f3b7000a619c2c40761f000ce13d000cd439000cc409000550de03e001df000ab11c0380001d000c82f90002f271000142d9000282508001410a2e00061228400,
0x10001827ee001f279000161bc03d00271000140bd0006925080514,
0x10000c25ac101705a0320025f0001915ae001b27ee001f1bc03d000bd00067446c34d15470009315402a00055000d226d0001324d0000a269000124570009f249000091b85ac001790000709a0340019b0009b4b9000c44090005415c5d00001e03800011000d109602c001750000619700095534c10cd525000805210007f5050007b03e0390010a2e0005310008261c2c10760628100,
0x10009d1b8035004650006e0b90008644500067,
0x35000b90003a1bb0009d346c3cd1464c3c99,
0x3a0005c8029115ee001b446c34d11b85ac0019b000ac19d000d51bc03d000bd000d45470009315402a000548051426d00013158032002530000d0530000e269000120590000c2490000926500011011000d14250005c421000584050005209602c001750000625b0002b2db0002f2fb000ab11d000d319700095534c10cd525000805210007f5050007b03e0390010a2e0005310008261c2c10760628100,
0x10004b3a6a38e9385000465a70008e284802211505620005602a001570009301d00054544c3cd140b000c419f000ac4bb0009b3450003b19803400099000d611d000d35a100089175000062450000809602c0019700095534c10cd525000805210007f5050007b03e0390010a2e0005310008261c2c10760628100,
0x36f0686638e0588c37006052a22be8b4371064e8a3dba8dd000c30bd0006983a36d059083730705602a0081236c0593037407157000937eb000bd95837507544c34d12e90002d7be36a04980396074690006f444a209126900012796369049ac397084570009f44900068440806902490000976e368049d8378091b85ac001790000709a0340074636704a003790919b0009b71e38603a2837a094290005d4b9000c401e03800a503bb094090005511f000cd0de03e001df000d71750000609602c0019700095534c10cd52500080531000825210007f421000585050007b4050005261c2c10703e0390010a2e0006f2365036cb000b369e363026763620264f000af011000d14fb0009760628100,
0x1000d24570009f1b85ac001790000719b0009b4b9000c44090005461c2c00701e0380011f000ab2f90002f2d9000292590000d2d100027250805142690001209602c001750000660228000,
0xc34d15050007d44500067405000530be03d001bf000a93650004019b0009b4b9000c4501000794090005415c5d00061c2c00701e0380010a2e00026500011011000d113d000d860228000,
0x1000a915c03a001bc03d0005c802910bd00067447000a21b85ac00365000401790000726500011011000d113d000d809602c0017500006,
0x1000d54250005c5050007b4050005203f000744b10007142100058,
0x2c40761f000dc61228400,
0x1000dd19f000ac4bb0009b199000db158032000530000e0590000c25b0002b2db0002f2fb000ab11d000da5470009315402a00055000d91750000609602c0026500011011000d124900009,
0x1000a8375000441bc03d0019b0009b0bd000534b9000744070007d03d0007b50700080526c10cd531000825210007f501000794b10007161c2c40719f000a63b50004f3a50004b27500015385000462550000b2848022110a2e00013d000d861228400,
0x1000a9365000401bc03d0015c03a0019b0009b0bd0005305c802814b9000744070007d03d0007b50700080526c10cd531000825210007f501000794b10007110a2e00026500011011000d113d000d8,
0x10005741b0006305a032004290005d15b0009d409000551b8035000dea3ed9420805880b9000884650006c56700090,
0x32000588069415b000a2453000a01b8035000dea3ed10b9000865470009344500067,
0x10006a05a0320045b0007015b0009d47b0009c1b8035000dea3ed9439000e10b9000884650006c07602b00177000e20be03d003450003c36500040179000071bf000aa19b000ac19c2c40711c2c00761f000e05670009015402a00055000df2450000826500011011000d113d000d853700095195000de6122840060228000,
0xe003b1580320015c03a000590000c05c8028125b0002a4070007d2db0002f507000802fb000ab526c10cd11d00083531000825210007f5010007961c2c40719f000a63b50004f2eca2c3b3a50004b2ad000203850004628d0001b10a2e00013d000d826d000132690001224900009011000d153700095195000de095000e361228400,
0x8029105f000604470006e432c108d466a3ed9437000840dc3bb09a5239a08a26379089fe378089d6397079aa376079823750795a374074250005c932393064208058810a2e000567000903650004019b000ac26500011011000d1405000530be03d001bf000aa19c2c40713d000d8907000c28da371058b23700588a36f0586238e040530000e25b0002a2db0002f2fb000ab11c2c00761f000e015402a0005480221287000e453700095195000de095000e32490000983636d0480e36c047e7000bc7ba36a037923690376a368037423670371a366036f2365036cb000b369e363026763620264f000af6022800061228400,
0xc108d431000604250005c43700084421000590dc8069009f00066442a209105c8029110a2e000011000d1405000530be03d001bf000aa19c2c40713d000d80530000e25b0002a2db0002f2fb000ab11c2c00761f000e015402a0005480221287000e453700095195000de095000e3249000096022800061228400,
0x35000b90007c1bb000a2506c34d1445000e65470009317402b00075000e5158032000590000c25b0002a0be03d00179000072db0002f1bf000aa19b000ac2fb000ab19c2c40711c2c00761f000e015402a0005480221287000e4095000e353700095195000de13d000d86122840060228000,
0x10009b4b9000c41985f40061c2c407409000550de03e0061228400,
0x32000588069415b000a2453000a01780330007900037342c3ed0542a20d11b8035005050007e0b9000864450006740500053440806900de03e0054700093,
0x1000bd7be36a047e836c057963690481036d0576e3680483836e057463670486036f0571e386038883700501ea38918b037105446c3ed18d9000c23450003a904373060ba0350092c374061bb000a0954395061780330007f0005a078806884230005d42b000634508069441900057409000554408069024500008980396079ac397089d837809a0037909a2837a09a503bb090de03e00,
0x36f058883700586236e058b03710583a36d058d9000c281236c05904373067eb000bd92c374067be36a04954395067963690407f0005a76e368044230005d7463670442b0006471e3860305c8028101ea3891406a20916f2365036cb000b369e363026763620264f000af011000d1409000554408069024500008980396079ac397089d837809a0037909a2837a09a503bb090de03e001df000e7,
0x10006b420806884630006d07a033004670009d17b000a21b8035000b90003a346c3ed1445000eb15803200059000ea43b000750bd000e9547000936f2365036cb000b369e363026763620264f000af011000d1440806900de03e0015402a0005480221287000463870004b3a70004f3b7000a619d000e81df000e713d000d810a2e000,
0x10005741b0006305a032004290005d15b0009d420805884650006c43b000761b85f5000be03d001bf000aa1950000607602b00177000ec409000550de03e0015402a0005480221287000463870004b3a70004f3b7000a619d000e81df000e713d000d810a2e000,
0x10006a05a0320045b0007015b0009d47b0009c439000e14650006c1b85f5000be03d001bf000aa1950000607602b000de03e0019d000e8,
0x3a0005c8028115f000a9406a20911bc03d00446c3ed10bd000e954700093175000ee3450003c3650004019b0009b4b9000ed2450000826500011011000d1440806900de03e0015402a0005480221287000463870004b3a70004f3b7000a619d000e81df000e713d000d810a2e000,
0x32000590005715b0009d41b000634650006e4290005d4250005c40900055,
0x32000588069415b000a2453000a017402b00178033000748058807880688,
0x5a20015b0009d1530009619b000a34650006e52500081439000f04250005c421000f1444a2091405000531b85f5000be03d001bf000aa19402c00095000ef15402a0005480221287000463870004b3a70004f3b7000a619d000e8440806900de03e001df000e710a2e000011000d113d000d8,
0x10009519456200534c10cd1530008e525000805a4a38e95050007b01d0005403f0007440b000c45a100089531000825210007f4b10007161c2c40719f000a63b50004f3a50004b385000462848022105602a0010a2e00013d000d84bb0009b19803400099000f261228400,
0x10007403d0007b4b100071506c3cd161c2c40719f000ac11d000da4bb0009b19803400155000f33450003b24500008099000f261228400,
0x1000ac19c2c40711c2c0076122840060228000,
0x100093545000f41750000609602c0019700095535000e061d000f519803400099000f2155000f3,
0x8029105e03a000530004115f000a9377000a81bc03d000bd00067446c3ed13450003b54700093245000081750000609602c0013d000d83650003f099000f226500011011000d1155000f31df000f6,
0x1000961500220052500081050802914250005c05f00060447000f043b000d0155000f31b85f500433000724b30007403c8074230b0004738b0004d3ab000503bb000a511c2c00761f000c4409000550de03e004bb0009b19803400099000f2405000530be03d001bf000aa195000f713d000d819d000e81df000f660228000,
0x100093544a20d117402b00540a3cd00748058809d00059423000f85050007e405000530be03d001bf000aa195000f719d000e85010007a1df000f6155000f334100038099000f213d000d8011000d1,
0x1000009000f9,
0x1000a81bc5ea003750004415f000a719b000f519c2c40713c2c10711c2c00761f00089275000155a30008f2550000b1505620009602c0005602a00109000fa612284006062810060228000,
0x1000825330008361c2c00760228000,
0xa108d4250005c43700084405000520dd0005503f0007440b000c44b1000714310005e4210005861d000f54bb0009b009000f9,
0x35001bb0009f0b9000874550006955700092,
0x10008b013000d209ea3c9e4570009f47b0009c1b803500439000c90b900077409000554cb000990df000841585a200434a108d5a6a10ed1530008f4250005c5b10008c5a1000894310005e421000584050005261c2c10703e0390013f000a81bc03d000bd000fe17402b00075000232c2c2a342d300029279000162590000d26900012249000092db0002f2fb000ab11d000fc1790000727100014250805143750004419b000fd53700095195000fb275000152550000b05602a00109000fa009000f95b70008d60628100,
0x5ea001bf000aa15f000a719c2c40713c2c10761f000895a30008f1510002e2e90002c26900012095000ff2490000909a0340019b000fd2fb000ab11d000fc53700095195000fb6062810061228400109000fa,
0x10005d42b000654210005a43aa3c9e07c3950647b0009c27900017980396071b803500956374060310004c09d0008a9ac397080b90003d92e3730609b0004335700042907000c2377000a88da391041bc5ea0005e03a003ab0005015f000a73bb000a513c2c10711c2c00761f0008927500015271000145a30008f2550000b250805141505620009602c008ae37004887000c105602a0019d000e8409000559d837809a0037909a2837a09a503bb090de03e001df00100109000fa6062810060228000,
0x1000a0450c229417402b001780330044100066074805880788068809d000594230005c42700061153000a74108058441500056405000531b85f50015c5ea000be03d001bf000aa13d000cd11d000fc43700085537000951950010119d000e80de03e001df0010005602a00109000fa,
0x10009015500102,
0x100091109000fa15500102,
0x10000c05a0320009b0003b25b0002b15b000dd346c3cd12db0002f19f000ac2fb000ab11c038005050007b01d0005403f0007440b000c44b10007161d000f54bb0009b5470009317500006265000102450000809602c0015500102,
0x3a0015ee001b05c8029026d000131585a200052022000110008b5a6a10ed1530008f09ea3cd0442c34d05b10008c5a1000895010007954300094341000391b85ac0026900012249000091bc03d000bd000e23450003c2450000809a034001790000719b0010509602c0017500006155001025b70008d009000f9109000fa,
0x10009a158032004c0a3db00590000c4408029025b0002b05e03a00053000412db0002f15f000a9377000a82fb000ab13c2c10711c2c00761f001061bc03d000bd000e2365000403450003c1790000709a0340019b0010526500010245000082c1000251750000609602c00109000fa155001026062810060228000,
0xa3ed90dc806904650006c442c3db00be03d002c10002356700103,
0xa108d437000844250005c0dc8074240500052009000f9,
0x2b00177000e2075001080be03d001bf000aa13c0390003d0010930b0004738b0004d4c30009a3ab000501585a2003bb000a51530008f19cc3cd85a1000895210007f4310005e4210005811d000fc09a03400179000073610003e3450003c36500040265000102450000819b000fd537000951950010715500102109000fa56300104,
0x1000704590006a47b0009c05a032001b8035000dea3ed915b0009a0b9000884650006c439000e14c10010807602b00177000e20be03d001bf000aa19c2c40713c2c10761f0010a365000403450003c265000102450000809a034001790000719b000fd537000951950010756700103109000fa155001026122840060628100,
0x8029005e03a00442c3db015f000a71bf000aa19c2c40713c2c10761f000894c30009a5a30008f158032001510002e0530000e0590000c2e90002c25b0002a2c1000240950010b26900012249000092db0002f1790000709a034002fb000ab19b000fd11d000fc5370009519500107109000fa6122840060628100,
0x3e001df0010c,
0x10007a1df0010c,
0x1000e81df0010c,
0x1000550df0010d,
0x32000588069415b000a1453000a01b803500178033000b88055007900037342c3ed0449000684408069009602c0054300094175000060df0010d109000fa155001021df0010c,
0x1000a915d0006543b000d03650003f265000104290005d4210005909ea3cd034100038543000941bc03d000bd00067446c3ed13450003b0990011124500008547000931750000609602c001550010219d0010f1df0010c409001105010010e109000fa,
0x1000c44bb0009b61c2c1071980340013f00112099001114090011060628100,
0x10009519500113,
0x1000fc53700114,
0x1000cd1df0010c11d00115,
0x1000a519d0010f11d00115,
0x1000aa1950011319d0010f13d00116,
0x1000503bb00117,
0x3d001bf00118,
0x5f5001df0010c1bf00118,
0x10004d3ab00119,
0x1000530bf0011a,
0x10004738b0011c,
0x807420df0010d30b0011e,
0x32000590005715b0009e41b000634610006b4290005d0df0010d109000fa155001021b90011b40900110,
0x8069405a03200453000a015b000a117402b00178033000748058807880688449000680df0010d1b90011b109000fa155001020bf0011a,
0x1000961505a20019b000a35250008115b0009e439001204250005c4610006b4050011d109000fa1df0010c1b90011b1950011315500102,
0x10012242100121440806900df0010d,
0x340009900123,
0x10003809900123,
0x1000d01df0010c1550010213d0011619d0010f09900123,
0x10009b19900124,
0x10007403d0011f4bb00127,
0x1000721bf001184b300128,
0x10009417402b00540a3cd00748058809d00059109000fa15500102341001255010010e0bf0011a,
0x10005d409001104210012a,
0x1001224210012a,
0x100060433001294210012a,
0x10006543b001264290012b,
0x802904430012c05f0012d,
0x1000a719d0010f13d0011611d00115109000fa15d0012e,
0x22000510012f15300130]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolution84 :
    runProof (pairBase 4 true) .empty 1 transcript84 = (0,0) := by
  decide +kernel

set_option maxRecDepth 40000 in
def transcript83 : List Nat := [
0x1a0014e24203,
0x2c0036022800060e28300,
0x2c1036062810060e28300,
0x210003022104,
0x280001422005,
0x51a0014e24203,
0x55a0014e24203,
0x59a0014e24203,
0x5da0014e24203,
0x8040901220004,
0xa18092046000122060008,
0x8000a00620001,
0x8050a03620105,
0xa180b20c30003,
0xc1a0c210600042206000814e24203,
0xa100d2310000f00822002,
0xa180d214300052310000f,
0xa110e2310000f02822102,
0xa190e218300062310000f,
0xa180f21c30007,
0xa190f21c30007,
0xc1a0f21c3000714e24203,
0x800120122000400620001,
0x320146102a4006082a200,
0x8031504f00001,
0xa10152510001800822002,
0xa1116249000172510001802822102,
0x8001801220004,
0x8021804f00001,
0xa23182206000824060010,
0xc23182206000824060010,
0x8001a0122000400620001,
0x8051a03620105,
0xa191a24900017,
0xa211a03022104,
0xa231a24900017,
0xc231a24900017,
0xc1a1c2510001814e24203,
0xa231c2310000f25100018,
0xc231c2310000f25100018,
0xa101d00822002,
0xa191e2590001b,
0xc1a1e2590001b14e24203,
0xa231e2590001b,
0xc231e2590001b,
0xa211f03022104,
0x801210362010500620001,
0xa282320c3000301422005,
0x320246142a5006082a200,
0xa10252850002f2910003100822002,
0x8032604f00001,
0xa11262910003102822102,
0xa11272950003202822102,
0x8012803620105,
0x8022804f00001,
0xa2b282206000828060020,
0xc2b282206000828060020,
0x801290362010500620001,
0x8042901220004,
0xa18292850002f,
0xa282901422005,
0xc2b292850002f,
0xc1a2c2910003114e24203,
0xa182d29500032,
0xc1a2d2950003214e24203,
0xa2b2d29500032,
0xc2b2d29500032,
0xa112e02822102,
0xa282f01422005,
0x320306142a5006102a400,
0xa28312c10004601422005,
0xa21322c10004603022104,
0x320346142a5006102a4006082a200,
0x8033504f00001,
0xa10352d10004900822002,
0xa28352d10004901422005,
0x8033604f00001,
0xa11362d10004902822102,
0xa21362d10004903022104,
0xa23382c100046,
0xc23382c100046,
0xa2b382c100046,
0xc2b382c100046,
0xc1a3c2d10004914e24203,
0xa213e03022104,
0x8014100620001,
0x8044101220004,
0xa30412046000130060040,
0xc30412046000130060040,
0x8004200620001,
0x8054203620105,
0xc31422086000230060040,
0xa314320c30003,
0x320446082a200,
0x8034404f00001,
0xa32442106000430060040,
0x8034504f00001,
0x8044501220004,
0xa104500822002,
0xa304521430005,
0xa324521430005,
0xc324521430005,
0x8054603620105,
0xa114602822102,
0xa314621830006,
0xa324621830006,
0xa314721c30007,
0x8024804f00001,
0xa33482206000830060040,
0xc33482206000830060040,
0x8044901220004,
0x8004a00620001,
0x8054a03620105,
0xc1a4c14e24203,
0xa324c2310000f,
0xa104d00822002,
0xc1a4d14e24203,
0xc1a4e14e24203,
0x320506102a400,
0x8005001220004,
0xa34502406001030060040,
0xc34502406001030060040,
0x800520122000400620001,
0x8055203620105,
0xa215203022104,
0xa315224900017,
0xc315224900017,
0xa345224900017,
0xc345224900017,
0x320546102a4006082a200,
0x8035404f00001,
0xa325425100018,
0xa345425100018,
0xc345425100018,
0x8035504f00001,
0x8055603620105,
0xa115602822102,
0xa215603022104,
0xa31562590001b,
0xc31562590001b,
0xa32562590001b,
0xc32562590001b,
0xa34562590001b,
0xc34562590001b,
0x8005801220004,
0x8025804f00001,
0x8005a0122000400620001,
0x8055a03620105,
0xc1a5c14e24203,
0xc1a5e14e24203,
0x320606142a500,
0x8016003620105,
0xa35602806002030060040,
0xc35602806002030060040,
0x801610362010500620001,
0x8046101220004,
0xa286101422005,
0xa30612850002f,
0xa35612850002f,
0xc35612850002f,
0x320646142a5006082a200,
0x8036404f00001,
0xa326429100031,
0xa356429100031,
0xc356429100031,
0x8046501220004,
0xa106500822002,
0xa286501422005,
0xa306529500032,
0xc306529500032,
0xa326529500032,
0xc326529500032,
0xa356529500032,
0xc356529500032,
0x8036604f00001,
0x8016803620105,
0x8026804f00001,
0x801690362010500620001,
0x8046901220004,
0xa286901422005,
0xc1a6c14e24203,
0xa286d01422005,
0xc1a6d14e24203,
0x320706142a5006102a400,
0xa34702c100046,
0xa35702c100046,
0xc35702c100046,
0xa287101422005,
0xa217203022104,
0x320746142a5006102a4006082a200,
0xa32742d100049,
0xa35742d100049,
0xc35742d100049,
0xa107500822002,
0xa287501422005,
0xa117602822102,
0xa217603022104,
0x8027804f00001,
0x8018100620001,
0x8048101220004,
0xa38812046000140060080,
0xc38812046000140060080,
0x8008200620001,
0x8058203620105,
0xa39822086000240060080,
0xc39822086000240060080,
0xa388320c30003,
0xc388320c30003,
0xa398320c30003,
0x320846082a200,
0x8038404f00001,
0xa3a842106000440060080,
0xc3a842106000440060080,
0x8038504f00001,
0x8048501220004,
0xa108500822002,
0xa388521430005,
0xa3a8521430005,
0x8038604f00001,
0x8058603620105,
0xa118602822102,
0xa398621830006,
0xa3a8621830006,
0xc3a8621830006,
0xa108700822002,
0xa388721c30007,
0xa118702822102,
0xa398721c30007,
0xa3a8721c30007,
0x8028804f00001,
0xa3b882206000840060080,
0xc3b882206000840060080,
0x8048901220004,
0x8058a03620105,
0xc1a8c14e24203,
0xa3a8c2310000f,
0xc3b8c2310000f,
0xa108d00822002,
0xc1a8d14e24203,
0xa118e02822102,
0xc1a8e14e24203,
0xc1a8f14e24203,
0x320906102a400,
0x8009001220004,
0xa3c902406001040060080,
0xc3c902406001040060080,
0x800920122000400620001,
0x8059203620105,
0xa219203022104,
0xc399224900017,
0xa3c9224900017,
0xc3c9224900017,
0x320946102a4006082a200,
0x8039404f00001,
0xa3c9425100018,
0xc3c9425100018,
0x8039504f00001,
0xa109500822002,
0x8039604f00001,
0x8059603620105,
0xa119602822102,
0xa219603022104,
0xa39962590001b,
0xc39962590001b,
0xa3a962590001b,
0xc3a962590001b,
0xa3c962590001b,
0xc3c962590001b,
0x8009801220004,
0x8029804f00001,
0x8009a0122000400620001,
0x8059a03620105,
0xa219a03022104,
0xc1a9e14e24203,
0x320a06142a500,
0x801a003620105,
0xa3da02806002040060080,
0xc3da02806002040060080,
0x801a10362010500620001,
0x804a101220004,
0xa28a101422005,
0xa38a12850002f,
0xc38a12850002f,
0xa3da12850002f,
0xc3da12850002f,
0x320a46142a5006082a200,
0x803a404f00001,
0xa3aa429100031,
0xa3da429100031,
0x804a501220004,
0xa10a500822002,
0xa28a501422005,
0xa38a529500032,
0xc38a529500032,
0xa3aa529500032,
0xc3aa529500032,
0xa3da529500032,
0xc3da529500032,
0x803a604f00001,
0x802a804f00001,
0x801a90362010500620001,
0x804a901220004,
0xa28a901422005,
0xc1aac14e24203,
0xc1aad14e24203,
0x320b06142a5006102a400,
0xc3cb02c100046,
0x320b46142a5006102a4006082a200,
0xa28b501422005,
0xa11b602822102,
0xa21b603022104,
0xa3ec03006004040060080,
0xc3ec03006004040060080,
0x801c100620001,
0x804c101220004,
0x800c200620001,
0x805c203620105,
0x320c46082a200,
0x803c404f00001,
0x803c504f00001,
0x804c501220004,
0xa10c500822002,
0x805c603620105,
0xa11c602822102,
0x802c804f00001,
0x804c901220004,
0x805ca03620105,
0x804cd01220004,
0xc1acd14e24203,
0xc1ace14e24203,
0x320d06102a400,
0x800d001220004,
0x800d20122000400620001,
0x805d203620105,
0xa21d203022104,
0x320d46102a4006082a200,
0x803d404f00001,
0x805d603620105,
0xa11d602822102,
0xa21d603022104,
0x802d804f00001,
0x800da0122000400620001,
0x805da03620105,
0xc1ade14e24203,
0x320e06142a500,
0x801e10362010500620001,
0x804e101220004,
0x320e46142a5006082a200,
0x803e404f00001,
0x804e501220004,
0xa10e500822002,
0xa28e501422005,
0x802e804f00001,
0x804e901220004,
0x320f46142a5006102a4006082a200,
0x802f804f00001,
0xe00f8128261021082600210426001,
0xe00f610d00002,
0xe00f512d00003,
0xe00ed13100004,
0xe00e91310000412826102,
0xe00e81310000412826102110260041082600210426001,
0xe00e51310000412d00003,
0xe00de11500005,
0xe00da1150000510826002,
0xe00d81342610512826102115000051082600210426001,
0xe00d61150000510d00002,
0xe00ce1150000511026004,
0xe00cd1342610513100004,
0xe00c9134261051310000412826102,
0xe00c813426105131000041282610211500005110260041082600210426001,
0xe00c6115000051102600410d00002,
0xe00c5134261051310000412d00003,
0xe00b8128261021082600210426001,
0xe00b610d00002,
0xe00b512d00003,
0xe00ad13100004,
0xe00a91310000412826102,
0xe00a81310000412826102110260041082600210426001,
0xe00a51310000412d00003,
0xe009e11500005,
0xe009a1150000510826002,
0xe00991342610512826102,
0xe00981342610512826102115000051082600210426001,
0xe00961150000510d00002,
0xe008e1150000511026004,
0xe008d1342610513100004,
0xe008a115000051102600410826002,
0xe0089134261051310000412826102,
0xe008813426105131000041282610211500005110260041082600210426001,
0xe0086115000051102600410d00002,
0xe0085134261051310000412d00003,
0xe0078128261021082600210426001,
0xe007610d00002,
0xe007512d00003,
0xe006d13100004,
0xe00691310000412826102,
0xe00681310000412826102110260041082600210426001,
0xe00651310000412d00003,
0xe005e11500005,
0xe005a1150000510826002,
0xe00581342610512826102115000051082600210426001,
0xe00561150000510d00002,
0xe004e1150000511026004,
0xe004d1342610513100004,
0xe004a115000051102600410826002,
0xe0049134261051310000412826102,
0xe004813426105131000041282610211500005110260041082600210426001,
0xe0046115000051102600410d00002,
0xe0045134261051310000412d00003,
0xe0038128261021082600210426001,
0xe003610d00002,
0xe003512d00003,
0xe002d13100004,
0xe0025295000321310000412d00003,
0xe001e11500005,
0xe00162590001b1150000510d00002,
0xe000d1342610513100004,
0x3400000620001,
0x36101623001a3,
0x3620164b001a4,
0x3820164b001a4,
0x3830101220004673001a5,
0x3830201220004,
0x3640269f001a7,
0x365026c7001a9,
0x385026c7001a9,
0x366026ef001aa,
0x386026ef001aa,
0x36702717001ac,
0x3680273f001ae,
0x3880273f001ae,
0x36902767001af,
0x38a020362010578f001b1,
0x38a0303620105,
0x38a0403620105,
0x36b037bb001b2,
0x38b037bb001b2,
0x36c037e3001b5,
0x38c037e3001b5,
0x38d0304f0000180b001b7,
0x38d0404f00001,
0x38d0504f00001,
0x38d0604f00001,
0x36e04837001b9,
0x36f0485f001bd,
0x39004887001be,
0x10017d1182c0061b80350061b000820b90006747900112352a3ad431aa3ac64590010960228000,
0x1001901bc03d0011c2c0070bc8058461f000fd412a32c4452a32d4378a325e0590016405f001c051b00174512c22d419456200171000060520220005602a0017500007602280005e300165,
0x378099da39708a0039909a2c3ba0a9ae376080ba035000bea3da8986375081bb0017d4a30017b95e374081182c00693637308198c34d609aa34d661b000821590008e4790011290e37208519001c0352a3ad435aa3ad6459001098e63710805d001618be39007553001532a1000375a30016a60228000,
0x39808a00399099d6377080baa35689ae376083a2a2c7809f000ff986375080950010441080584a2c3ba0a95e374080be03d00936373083e3001891bf0019090e3720813c2c10711c2c0078e63910761f000fd15cc3ad605ea3ad4452a32d445aa32d63590008d378a325e35100084553001532a1000376062810060228000,
0x1000826182c106352a3ad413b001c205d0016105b001c35a30016a151001c18ba3700789238f0605602a00553001531570016d55b00158569001565490014d5410014c5090013c500800c04690010f42080088449000f72790002b26900020341000783490007b32080048361000913690009386636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a66062810057b0016c,
0x10016a150022005a100161051001645e300165,
0xa3ba8481001144a30017b07c3950803e03900151000069883760913f00189173001749b0397093e0a2c7819402c00518a3ac61990008609b000859dc3780a095000883190006731080544a043b90a0ba035001bb0017d1382c1061182c00661b000821590008e353000892a10003715c03a006062810060228000,
0x3790aa0639809a2c37a0a9da39708a543bb0a09ea3cd209aa34d20dea3ed654aa3ad6359001c69ae376089863750855b0016f45900109,
0x3980909e03c009da3970819f0019419402c003390007609b000851bc03d00095000883190006731080544a043b90a0bd0013d0ba035001bb0017d1182c00661b000823530008960228000,
0x100150552c39d661c2c10713f001893e0a2c78094396086182c0069b03770911b0017d9d8378091b803500a00379090b90013da2839a090be03d001bf00190a543bb0a379000960dea3ed6359001c850b001c79ae376089863750815c03a0055b0016f459001096062810060228000,
0x3970909b000859dc3780a31080544a043b90a0ba035001bb001811782c3061182c00661b0008260e2830060228000,
0x3d000bc39a091bf00190a543bb0a379000960dea3ed635900089351001caa2a37909a02378099da377099b23760998a3950807ea3b9e47b001c94590010955b0016f,
0x2c10713f0018961f000f33e0a2c78443000f9095000f8409000cc60628100,
0x8048809ea3cb5422a3da82d50004c4a30017b2550001915100006072023001730017c4d700178,
0x1000fa4408069013f0018e0de03e0019cc3cb51df001a02d50004c1b803500150022002550001a0b88054405080444244806113130008609a0340019b001cd4d7001781782c3061382c1061182c00661b000821590008e3530008935b0009637b00190495001291bc03d000bd001cc2790002b269000203490007b361000913690009311c038002a1000373a1000b115c03a00415000da05d001c5405000c901d001c460e283006062810060228000,
0x3bb0aa5639a090dea3edaa2a37909468a3c9aa023780909c398099da37709a043790a9b237609429000eaa2c3ba0a98a375090be03d00962374091bf0019156b0016d93a393081550000707602b00177001cb449001ce15c03a0005d001c595e374089363730890e372088e6371083a1000b18be390072790002b269000203490007b32900070361000913690009311c0380001d001c489238f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6,
0x394089363930707aa3368076a2b68,
0x397079d43980809aa34d209ea3cd2,
0x2c10761e320c013f001896182c006502c30c13e0a2b7811b00181506a35e13c1000ba1b8035000b90013d50b001d1586a32e55970016b1700230007039207178033000743930790c37308078394079343740895d001cb3a1001d096037509988376099b0377099d837809a0037909a2839a0938080760a543bb0a0dea3ed654aa32d655b0016f2a1000379aa376079823750795a374079323730790a372073590008d0be03d004850011d1bf00190378a325e15c03a00459001096062810060228000,
0x8076203e0390038b000bd13f001893cb000c43e0c2b783d1000c03c1000ba0b839908a2839a09a543bb0a,
0x10017019402c005390014a09500110528a3eca518a3ec646aa3eda0dd001d39fe378089d6377089ae376089863750895e374083db0018a56b0016d429000ea9363930717c5eb001550000707602b000be03d00,
0x3740895c37508936373089843760890e392079ac37708072023009d4398081730017451900143a003990919402c000baa356809f000fb095000f83a3001cc44b001d2175001d415c03a002a10003790a3720735100084409000cca2c3ba0a419000dc0be03d001bf00190378a325e,
0x1001506182c006552c39d661c2c10711b0018213f00189438a3b8e3e0a2c7819402c0007c39508198034000943960898837609098397089b0377091b8035009d8378090b839908a00379099fe378089d6377089ae37608986375086022800060628100,
0x1001741710000619402c001530016a095001045a0a3ee8518a3ec645aa3ed60dc3bb0aa5639a09a2b001d6419000dc55b0016f,
0x100154550a3cd409c3980851900143510805c4a0039909a2c3ba0a,
0x23001730018f07100019395000aa256c305511b0017e357000c319c03c00468a3c9a3d70018b09c39808428a398a13c03900a003790903c80726a2839a0929b0004fa543bb0a2daa35760dea3ed63db0018a4590010a1545ea0017d0000915f001d73d1000c0391000a43a0a35681b8035000b9001d855b0016f239000122290000c2a1000371580320031100060351000843590008d421000e64a10012c9d6377089ae376089863750895e374089363730890e372088e63910705f001d54950012a415000d9410805840be03d001bf00190378a325e3190006a3090005a059001cf8e237107405000c911c0380001d001c4369000933610009132900070320800483490007b341000782790002b269000208ba3700789238f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6,
0x37909a0237809a2839a099da37709a543bb0a9b2376090dea3eda98a37509468a239a962374090703920856b0016d93a3930891039309429000ea1550000707602b00177001d993c3740a9643750a98c3760a9b43770a9dc3780aa043790aa2c3ba0a90e372088e63910705f001d54950012a415000d9410805840be03d001bf00190378a325e3190006a3090005a059001cf8e237107405000c911c0380001d001c4369000933610009132900070320800483490007b341000782790002b269000208ba3700789238f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6,
0xa33ce518a3ec6438a3b8e078394080dc3bb0a07c3950896037509a5639a0998837609a2a379099b03770953b00170a02398089d83980919402c0009f000fb095000f844b001da9d6377089ae376089863750895e374089363730890e372088e63910705f001d54950012a415000d9a043790a419000dc41080584a2c3ba0a409000cc0be03d001bf001903190006a378a325e059001cf8e2371078ba3700789238f06239000122290000c2790002b269000203090005a341000783490007b3208004832900070361000913690009386636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a611c03800405000c901d001c4,
0x100173520804c815100006072023001730017419402c0009aa34d209ea3cd2518a3ac60950014e5090013d,
0x3920690839307072a2378076a2b78,
0x1001811782c3061182c00660e2830060228000,
0x100150552c39d661c2c10760628100,
0x340019ae00870990013b1945ec0009e03c00506a35e119f0018f586a32e5395000aa5970016b11b0017e1700230017803300468a3b9a17c03b00070392060783940707c80768908393073a3001dd9343740815803200391000a3380807600be03d001b80350093239306076a2b7890637206,
0x23001730018f0710004a19c03c002d6c3075395000aa09c3980811b0017e3d70018b9d637708468a3b9a17c03b009ae3760807c395089863750895f001e0076a2b783e30018913d001df619001de3d1000c03c1000ba1b8035000b9001dc988376099b0377099d837809a0037909391000a3a2839a0938080760a543bb0a0dea3ed24590010926900020361000918de371068b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a64950012a415000da4850011d405000c941d000e540d000cf409000cc0be03d001bf0019115c03a0015402a00055001db11c038003690009301d001c41580320035100084341000783190006a3090005a54aa3ad63590008d3490007b55b0016f,
0xa3bc85230017307c80390151000060720230017300174518a3ac6500805c05090013d,
0x340019ae008709880690170023000dea3ec60703920651aa33ce1780330090839307078394079343740853b001709323930690637206,
0x23000710004a1730018f2d6c3075395000aa11b0018219803400098397089ae376089863750895f001e3438a3b8e07c80728076a2b682a2a35683d1000c0391000a4381000991b8035000b9001e23d70018b17c2c30713c2c10761f000f39d83980919402c003a3001cc19d000fc443000f909f000fb095000f844b001e13190006a3510008431100060239000122290000c3090005a3410007832080048361000918de371068b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6419000dfa043790aa2c3ba0a41d000e540d000cf409000cc0be03d001bf0019115c03a0015402a00055001db11c038003690009301d001c460e2830060628100,
0x34000983970819ae00879ae376081780330098637508170023000783940895e37408070392079363930790c39308076a2b68381000991b80350090a372079383740996037509988376099b037709,
0x10017315100006520a3bc81730017c07c395071782c3061382c106198034009843760861b0005e098397079ac37708313000689d43980831b001e2500805c0a00399090bb001e59d83980919402c003a3001cc443000f909f000fb095000f815c03a00409000cca043790aa2c3ba0a9aa376079823750795a374079323730790a3720760e2830060628100,
0x2c00197001e5094396083a3001d6986375089b03770995e374089d83780993639307a0037909076a2b78a2839a093e300189a543bb0a13d001df0dea3ed63590008935100082619001de3c1000ba1b80350055b0016f90a37207,
0x23001730017c070392071980340090c37308098397081782c3061382c106934374089ae3760861b0008295c3950898639507353000899883760907ea3bda35aa3ad69b037709549001d19d837809a00399095090013d0bb001e745900109449001e69aa376079823750795a374079323730790a372078e2371078ba3900605b001e455b0016f239000122290000c3090005a341000783490007b320800483610009188e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a656b0016d4950012a415000da405000c9a2c3ba0a419000df41d000e540d000cf409000cc0be03d001bf0019115c03a0015402a00055001db11c038003690009301d001c460e2830060628100,
0xc32c615b0019b51b0014a1dc2c6071382c1061182c006529001475090013d61b0009713c2c10753b001700baa3568382c2b6861f000f319402c003a3001cc443000f9095000f8409000cc07602b002a1000396062810060228000,
0x10018913c039003e0a347803c38c0509839707815001bc9d4378083a0c2b6884036e079fd001d33808076086836f070dea3eda89037007468a239a8b837107070392068e037207909001d43190006a35100084429000ea3db0018a17c5eb009aa376079823750795a374079323930607602b00906372068de371068b63700688e36f0686636e0683f001bb81236c05449001e90be03d00,
0x1001771782c3061182c00661b000be3d3000c44d8c39b63c8a35722d90004f2c900048299000344d1001342888072261c2c10703e0390013f001893e0c2b783c1000ba60e283006022800060628100,
0xa3cd809c39808520805c8a00399090bb001eb9d6377089ae376089863750895e374089363930790a372078e2371078ba3900605b001ea3db0018a17c5eb002e10005307602b00177001e8419000dfa2c3ba0a409000cc0be03d001bf0019115c03a002610001c3090005a341000783490007b3208004832900070361000913690009388e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a611c0380001d001c456b0016d5630016e15402a00055001db,
0x10018419803400119000aa098397083970018f9ae376081700230098637508150022000703920795e37408051000d790c3930893639307429000ea417000e3076a2b68391000a441f001e5381000991b80350090a3720719d000fc19402c00095000f813c2c10717c2c30761f000f3443000f99383740996037509988376099b0377099d83980909f000fb409000cca043790aa2c3ba0a158032003110006060e2830060628100,
0x10010e05202200462a34d815300173520a3bc807c3950798437608098397079ac377089d439808500805c0a00399095630016e9aa3760798237507a2c3ba0a09f000fb409000cc19402c00095000f8,
0x1001731500220052100145051001555630016e,
0x340019ae008709880690170023000dea3ec60703920751aa33ce1780330090c3730807839407934374089323730790a3720753b00170,
0x2300071000191730018f256c3055395000aa11b0018219803400098397089ae376089863750895f001f0438a398e41d000e2431000eb03c80726419000e0411000d529aa356615f001cc357000c339b000c53a1001ed3190006a351000843d1000bf391000a3059001ef3c1000ba381000991b8035000b9001ee3db0018a3d70018b17c2c30713c2c10761f000f39d83980919402c0019d000fc443000f909f000fb095000f8239000122290000c3090005a34100078320800483610009111c0380015402a00055001db421000e695a374079323730790a372078e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a640d000cf409000cc01d001c4a043790aa2c3ba0a60e2830060628100,
0x23001730018f0710004a19c03c002d6c307509c398083d70018ba00379099d63770813d001dfa2839a099ae37608395000aa6182c006a543bb0a9863750811b0017e0dea3eda95e37408468a3b9a17c03b009363930707c80728076a2b682a2a356826900020320800483690009356b0016d15402a00055001db90a372078e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6158032003590008d3490007b1b80350038100099391000a4311000603d1000c0351000843410007860228000,
0x10010545b001de451000fd61b001df61c2c10755b0016f60628100,
0x3740993a393089603750990e3920798839609076a2b78072a2378096a2c783e30018913d001f33a1001f23c1000ba1b803500341000783610009111c0380001d001c48e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a655b0016f9b43770a9dc3780aa043790aa2c3ba0a449001f13590008d3490007b,
0x377089d4398089ae3760809f000ff98639507411000d34530010507ea3bda45aa32d6549001d1a00399095090013d0bb001f43490007b3690009356b0016d15402a00055001db9aa376079823750795a374079323730790a372078e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a655b0016fa2c3ba0a449001f1,
0x375089843960895e374089b037709936373089d83980990e3720809602c0009ea3cd88e639107197001ef521001458ba390065630016e,
0xe0087198034001945ec000988061119f0018f246c3051395000aa1700230011b00181070392071780330090c373080783940793437408341000789323730790a37207,
0x23001730018f0710001919c03c00256c3055395000aa09c3980811b0017e9d637708468a3b9a9ae3760807c395089863750895f001f7347000bc357000c33c7000c23d70018b13d001f33d1000c03c1000ba1b803500988376090b90013d9b03770950b001d19d837809a0037909391000a3a2839a0938080760a543bb0a0dea3ed641d000e254ac3ad64590010a419000e017d000091bf0019015f001f53590008d378a325e3510008415803200059001f6449001f1a043790aa2c3ba0a409000cc2790002b26900020341000783490007b361000913690009311c0380001d001c415402a00055001db9aa376079823750795a374079323730790a372078e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a655b0016f,
0x3e001df001a00dc3bb0a1182c0061b803500a5637a0a61b000820b83b90aa2e3790a35300089a07001f635b0009605aa325e37b0019060228000,
0xa33ce518a3ec6078394080dc3bb0a96037509a5639a0998837609a2a379099b03770953b00170a02398089d83980919402c0009f000fb095000f8409000cca043790aa2c3ba0a9d6377089ae376089863750895e37408,
0xa3ed254aa3bda0dc3bb0a07c39508a5639a0998837609a2a379099b037709a02398089d839809a043790aa2c3ba0a9d6377089ae3760898637508,
0x23000710004a1730018f2d6c3075395000aa11b0017e468a3c9a19c03c0009d001fb449001fa3d70018b13c0390003c80726439000f129b0004f419000e0391000a42daa35763d1000c015f001eb1b80350056b0016d409000cc429000ea3db0018a17c5eb00158032003110006035100084341000783190006a3090005a3590008d059001f6a043790aa2c3ba0a95e374089363930707602b00177001f80be03d001bf001f915402a00055001db11c0380001d001c436900093361000913490007b2790002b2690002090a372078e23910605f001ec8b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f6385036ca364036a3001a8677001a6,
0xa3cd809c39808520805c8a00399090bb001fc9d6377089ae376089863750895e374089363930707602b00177001f8a2c3ba0a0be03d001bf001f990a372078e23910605f001ec5630016e15402a00055001db11c0380001d001c48b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e366046f63850336900093361000913490007b2790002b269000206ca364036a3001a8677001a6,
0x100182198c3475438a3b8e2d50004c07c8039025500019072023001730018f3d70018b17c2c30713c2c10761f000f319402c0019d000fc443000f9095000f8239000122290000c11803000019001fd409000cc60e2830060628100,
0x1000512e3000541730016b2f3000552fae003e594a3ae52b9000441dc03e005850015a2a88072a0dc8074203e0390013f001893e1001dd8de371068b63700688e36f0686636e0683f001bb81236c057ea38b0403b0007e30b0007d7bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a611803000019001fd15c03a002b10003f2a080728,
0x10016b170c2378594c3de53e3001891bf0019013d001f3378c335e,
0x1001ff34b00089360c335835b002003a0a356851500140934394082a080728960395093210006e07a033003c1000b8351000823410007707ea3b9e17b00181619001de45900109449001fe2610001c2790002b2690002098c3760a9b43770a9dc3780aa043790aa2c3ba0a15c03a00419000df409000cc47b0017d1b80350011803000019001fd,
0x10017315002200520a3ec8051001410dc8069009a034005170017515402a0019b001821700230005500037438a3b8e421000e7071000192a2a2c3807c807382570004c2e30019b2d70019d1dc2c60717c2c30713c2c10719402c0061f000fd443000f9095000f809f0010b4530010644b0010945b001de1382c1061780330061b000a1079000613210006c159000ac393000a7317000ad05b000ab397002013850009f1b8035002610001c239000122290000c1180300030500058019001fd15c03a00419000df409000cc60e2830060628100,
0x1000ae1bb00182396a3475438a3b8e2d50004c1980340007c8039025500019099001463d70018b072023005270014917c2c30713c2c1071730017453700171514a30c561f000f319402c00415000d9443000f909f000fb095000f801d000f7239000122290000c11803000019001fd411000d4419000df409000cc60e2830060628100,
0xa3cb54950012a4d7001781bf00196328a334a1782c3061382c106415000d619c03c000788035061b0007707ea3bc809c804c83430007d5230017334b001dc2290000c15c03a003190006a3090005b151000063208044809aa34d62d50004c25500019072023001730017419402c000950014e54aa32d64590010944900203510a32c4411000d4500805c03150006530500058019001fd55b0016f518a32c6419000df409000cc5090013d0bb0020260e2830060628100,
0xa3b8e43aa33ce07c395070783940795a374079323730790a392068de371068b63700688e38f0505602a00157002040720230095c375081730017453b001709843760819402c009ac397080950014e09aa34d654aa32d64590010944900203510a32c4518a32c631500065239000122290000c86236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a630500058019001fd55b0016f411000d4419000df409000cc5090013d500805c09d837809a00399090bb00202a2c3ba0a,
0xa3bc85230017307c80738150022002e30019b050804c409a03400158c32c5512a30c519b0019f5170017517002300071000192570004c2d70019d1dc2c6071782c3061382c10661b0005e3130006831b001e21180300015c03a003090005b3210006c05b0020509f000fb19d000fc415000d9411000d4504a38c101d000f7500805c00bb0020230500058019001fd19402c00095000f813c2c10717c2c30761f000f3443000f9409000cc60e2830060628100,
0x10018e150022003a1000b1051000c605602a00157002063e30018913c2c10761f000f319d000fc443000f9409000cc15c03a0005b0020560628100,
0xa34d20990014154aa33da517001750788062817100006052022002a2c3568153001733a2a2c7819402c001bb0017d094805d009ea3cd8478a3b9e542a3bd8520a3bc8468a3b9a2790002b2690002011803000019001fd5090013d500805c056b0016d5630016e,
0x1001de61b000821b8c356835300089349000803a2a347835aa3ed6098397070dc807782e0807389d43980855b0016f2a080728,
0x80550096a2c78343000bb3a0c35681bb001de61b000b83c2a2b78074805c8522a3cd809d002099aa37607982395062a08072807f002083090005ba0039909a2c3ba0a5630016e,
0x10008a3190006835b001df351000823110005f6182c30607a0330017b001774d8c39b62d90004f299000344d1001342888072261c2c10703e0390060e2830060628100,
0x3940607aa33da958375075490014e9803960709602c0019700173520a3bc8468a3b9a500805c056b0016d,
0xc35683a30018e1bb0018119c03c001780330009d00209078394069aa3760795839507982395062a08072807f0020c984376089ac397081500220009aa3458051000923630020a2610001c269000209d837809a0039909a2c3ba0a3210006c9563740692e37306906372068de371068b63900588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a63e30018913d0020b3090005b55b0016f11803000019001fd,
0x10014951500142525001465050013b072023005370017109e03c0009aa34d61730017419402c0019f0018e1500220051900143510805c4095001523a1000b1051000c605602a001570020d3e30018913d0020b459001094490020705b002053090005b0bb0020211803000019001fd55b0016f15c03a00,
0xc38b52d50004c4d700178255000191782c3061382c1060720230061b001501730016b55300154594a32e5518a32c64d100134495001264910011e61c2c00760e283006062810060228000,
0xa3bc807c39507522a34d898437608098397079ac377089aa3760798237507,
0x395079843760807f0020c9ac397081500220009aa345805100092362a3ed80dc3bb0aa5639a09a2a399089fe378089d7002105630016e2610001c26900020500805c09d837809a0039909a2c3ba0a3210006c,
0x39208072023008e637108173001748be3900719402c0089238f06519001430950015205602a001570021195a374079323730790a372078e2371078ba3900605b0020f92e37306906372068de37106910373098b6370069383740988e36f069603750986636e069883760983f001bb584c35e19b03770981236c05504c38c19d8378097ea36b05500805c0a00399095090013d7c3001b40ba03500796369041bb0017d76e368044850011b479001127463670445900109481001134690010f4610010d71e38603449000f761c2c00701e0380011f0020e419000df6f2365036ca364036a3001a8677001a61180300030500058019001fd409000cca2c3ba0a55b0016f60228000,
0x34000990014619b00184072023005270017215002200428a3b8a1730018f15402a000508048407d000d317c2c30713c2c107055000dc413000dd61f000f319402c0041b001fe19d000fc443000f909f000fb095000f82290000c11803000019001fd409000cc60e2830060628100,
0x10010b09c3980945b001de9da3970861b000b809aa34783c2a2b782e100052075001109ae39607096a2c78a043790aa2c3ba0a,
0xa22960510010e45b00181462a3ed8178c33680dc807681b803500381000992a080728419000dd411000d3409000cc,
0x10016b594a3ee5170c239849500123463001110dc807424910011e441000f348500117428c398a30b0020b61c2c10703e039002290000c11803000019001fd55b0016f421000e605f0021260628100,
0x1002143a1002152610001c11803000019001fd1b803500982395069563740692e37306906372068de3910505f002128b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6419000dd411000d307ea3b9a26900020409000cc,
0xc33583410007717b00181619001de2610001c11803000019001fd,
0x10018f1700230017c2c307071000fe61f000fd19d0010c4530010560e28300,
0x10008707202300357000c31730018f3d70018b19cc3cd817d00009520c33c815f00189500803c03e10021707a033003d1000be3610021817b00181619001de4590021913d00216419000dd411000d307ea3b9a46b0017e5630016e2690002011803000409000cc421000e605f0021244900213395000ab3850009f30500058019001fd158032001b803500,
0x10008707aa336807202300356a2c753a2a2c781730018f0950010419d0010c3d70018b45aa3b9e17c03b002790002b269000203810009947b0017d1b80350011803000019001fd2a100037419000dc,
0x1002143a0c336846b0011217b001814590021907f0021b3e3001892610001c3810009947b0017d1180300044900213395000ab3850009f30500058019001fd158032001b8035002a100037419000dc9823750795a374079323730790a372078e2391068b63700688e38f0505602a001570021a86236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a605f00212,
0x10010545b00112451000fd4690021661c2c10760628100,
0x80448322c345809a034000720230019b001821730018f19402c00438a3b8e17c03b000950010407d0021919d0010c45b002182610001c239000122290000c419000dc13d0021d47b0017d11803000019001fd,
0xa239a4288068a07100087357000c303aa315a07a033003d1000be0de03e0036aa325e17b00181619001de1df001a037b001903d70018b46ac3a9e4590010a1bc5ea0017d0000915f0021c3610021e13d0021d05602a001570021a44900213395000ab158032002790002b269000203850009f3050005847b0017d1b80350011803000019001fd,
0x80598462a34d8076a2ba809839708480804a09d839809a043790aa2c3ba0a,
0x10018e15d0010a3a0a2b68074393079343740813c2c10795c3750861f000fd98439608453001059b03970945b0021809aa34d8362a3cd8460a3c9819c03c0009d002204a2a35e89ae396075a30016a98237507449000f81500220095a3740709602c000510015593237307197001ef5630016e90a3720715402a008e23910652100145055001c58b6390053210006c05b0021f2610001c88a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a69dc3780aa043790aa2c3ba0a421000e605f002121b8035003810009960628100,
0x10010545b00112451000fd4690010f449000f761c2c00701e0380011f0022147b0017d1b80350011803000019001fd60228000,
0x10019b15cc3ac62e10005251b00174074805c8170023005230017307100019150022002570004c0510010e2d70019d463001801dc2c6071782c3061380310061b000a10390009b393000a8387000ab397002132610001c05f002125090013d13d0020b55b0016f11803000158032003150006530500058019001fd3190006a3090005b0bb0022219402c00095000f817c2c30761f000f3443000f9409000cc60e28300,
0xa3bc9324a3349527001720790008707c803902250000a1510000607202300356a2c751730018f395000ae1bb002233150006519d000fc504a38c101d000f7500805c03050005819402c00095000f83d70018b17c2c30761f000f3443000f9409000cc13d0020b3090005b0bb0022255b0016f11803000019001fd60e28300,
0x39207072023008e239106173001748b6370065190014388e38f0505602a001570022490c373089343740895c37508984376089ac377089d43980819402c0009f000fb095000f886236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6409000cc05f00212a00399090bb00222a2c3ba0a,
0x3970709aa34d69d439808458a229609ea3c980510010e421000e6,
0x38c057ea38b0403ea398a03a0310042b0011113b0018046100226815001bc84036e0786836f07890370078b8391078e43720890c37308518a32c6934374089aa37607419000dd95c3950898239506411000d307ea3b9a46b0017e2290000c2610001c2690002011803000019001fd421000e69563740692e37306906372068de391058b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6988376099b0377099d83780915803200,
0xa33c85230017307900087151000060720230017300174356a2c7519402c000950014e54aa32d63d70018b518c3ac64590010a17d00009421000e6500805c013d0020b118030003190006a3090005b395000ae1bb00227a0039909a2c3ba0a5090013d0bb0022205f0021255b0016f409000cc3150006530500058019001fd,
0x8063807aa33c82e30019b523001731dc03e001382c106150022000dc8075061b0007705100141342c3cd009e03c0019f0018f5170017560628100,
0x10020c3208044815100006072023001730022917c03b0026900020421000e692e37306906372068de3910505f002128b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6500805c013d0020b3090005b55b0016f11803000019001fd5430014f19402c000950014e9ac3970809aa34d25090013d9d837809a00399090bb00222a2c3ba0a,
0x1000061530017317300174520a33c8518a32c607839406419000dd95839507411000d307f0022a984376089ac3970819402c0009aa34d20950014e421000e692e37306906372068de391058b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6500805c09d83780915803200395000ae1bb00227a0039909a2c3ba0a5090013d0bb0022205f0021255b0016f409000cc3150006530500058019001fd15d0022844900225,
0x8062203a0310028b0004813b0019b2cb0004e1dc5f5002dac35761bf001932e0a2c383590008f09439607098397079ac377082610001c11803000019001fd158032003190006a3090005b3db0018a9aa37607,
0x1000c13d3000c33510008335500087072023001730018f19c03c0009c398089d70022c9823750795a394062a080628395000ae3150006530500058019001fd3d70018b,
0x1000dd41b00219411000d307ea3b9a46aa33da0790022d17c2c30761f000fd4530010545aa32d65490022b15d00228395000ae1bb0022756b0016d26900020409000cc92e37306906372068de3910505f002128b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a65090013da0039909a2c3ba0a13d0020b3090005b0bb0022255b0016f118030003150006530500058019001fd4490022560e28300,
0xa3b8e43aa33ce07c395080783940895e374089363730890e392070720230053b001708e2391061730017419402c008b6370065190014309500152419000dc88e38f05239000122290000c86236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a655b0016f05f0021296037509988376099b0377099d837809a00399090bb00222a2c3ba0a,
0xc35e15870020f4850011b419000dd1bb0022748100113411000d2449000f7504c38c161c2c00701e0380011f0022e30500058019001fd409000cc55b0016f05f002125090013da0039909a2c3ba0a500805c00bb0022215402a000550022f60228000,
0x373089343740890e3920795c37508072a23d898439608540805d08e23910609602c00521001458b639005197001ef05b002305630016e15402a000550022f9b0377099d837809a00399090bb0022205f0021288a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6a2c3ba0a,
0x34000990014619b00182526a32cd439000f1435000ef53700171419000dd425000e919402c00415000d6411000d3072a239a09ea3c9a0950011007ea3b9a4490021346b0017e395000ad1b8035002690002011803000409000cc15500007429000ea07602b0017700231158032003150006530500058019001fd,
0x1000ae3970018f1bb0017e19c03c0017c2c30713c2c1074690011109c8048461f000d24610010e413000dd05ea3ac641aa32c651b0014a171000060520220053b001701530017319402c003190006a52900147520805c8095001575090013d3090005b0bb0023231500065158032001180300030500058019001fd409000cc429000ea07602b0056b0016d155000071770023160e2830060628100,
0x10009205202200363001cc1530018e15c03a0013c2c10705d001ef61f000f319402c0019d000fc443000f9095000f8409000cc60628100,
0x3950895e3740898837609936393079b03770990a392069d839809072a239e07ea3b9e09ea3c9e45900109438a3a8e239000122290000c2790002b26900020a043790aa2c3ba0a429000ea07602b00177002318de371068b63900505b0023388a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6,
0x39608986375089b03970995e3740809aa34d8936393074608059890a3720709602c008e239106197001ef521001459dc3780aa043790aa2c3ba0a5630016e,
0x380011f0023401d000f744b0023547b0017d3a0a35681b80350011803000019001fd2a1000393210006c05d002368b63900588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a605b002331550000707602b0017700231,
0x1001911bd0012a11c038004970017c01d0010d1782c3061382c106368a345a462a34d81980340061b0005e415000d7098804c43130006809ea3cd85130014431aa3ac63610009251b0014a171000060520220053b001701530017319402c0052900147520805c809500157329000715090013d3090005b0bb0023715c03a0005d002368b63900505b002335630016e56b0016d1550000707602b00177002312690002088a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a660e2830060628100,
0x10018b3d4a347517c03b000988069007c80758443000f909f000fb,
0x10008f0988069035b00193442a3b9817c03b002610001c1bc03d000bd00238,
0x8046809602c003a30018e1970019809aa345819c03c003208074809c8075a07f0023a46300180319000691380310003f000cd0388068240b00239363001922610001c3110006036aa325e37b001900de03e0015c03a00151000062d50004c25500019072023001730016b594a3ae5584a38e1580c3ee01df001a011c038002790002b269000201bc03d00481001150bd002383810009901d0010f46b0017e1b80350011803000158032003850009f395000ad3150006530500058019001fd,
0x1000f3443000fa61c2c10713f0023b60628100,
0x80688422c2398462c3ed807a03300440803903610021817b0018107ea3b9a459001094490023c072023001730016b594a3ae55630016e395000ad315000650de03e00584a38e1580c3ee01df001a011c038002790002b269000201bc03d00481001150bd002383810009901d0010f46b0017e1b80350011803000158032003850009f30500058019001fd,
0x10023a463001803190006913803100311000600de03e001df001a011c0380001d0010f46b0017e1580320011803000019001fd2790002b269000201bc03d000bd00238,
0x100019072023002570004c1730018f2d6a347519d000fc098806924088068203b0023e3d70018b17c03b00395000ad31500065305000580de03e001df001a011c0380001d0010f46b0017e1580320011803000019001fd1b8035002790002b269000201bc03d000bd00238,
0x8046809602c003a2a3de809aa34d0197001735a30016a44080390542c23d815100006072023001730016b594a32e5520c3ec84950012932080748415000d65630016e0de03e0050100139584a38e1580c3ee01df001a011c038002790002b269000201bc03d00481001150bd002383810009901d0010f46b0017e1b80350011803000158032003850009f30500058019001fd,
0x1000fd61c2c1074530010860628100,
0x10023f44aa3b9a13d0024145aa3b9e07d00240421000e605f0023d2790002b2690002047b0017d46b0017e1b80350011803000019001fd15803200,
0xc347519b001863d70018b421000e717c03b00,
0x3c0019f0019809c807583208074807f00243138031000388068240b00239363001920de03e001df001a011c0380001d0010f46b0017e11803000019001fd2790002b269000201bc03d000bd00238,
0x1000f3443000fa61c2c10760628100,
0x1002442d50004a1945630015100006072023001730016b594a3ae515c03a0007602b0013d00245,
0x310013b0018003880682460c3c9840b000fc2610001c0de03e001df001a011c0380001d0010f46b0017e11803000019001fd2790002b269000201bc03d000bd00238,
0xa34750990006f2d50004a3270007507202300336c2b6d1730018f3b70018c19d002473d70018b17c03b0007d00240421000e605f0024613d00245395000ad31500065584a38e1580c3ee01df001a011c038002790002b269000201bc03d00481001150bd002383810009901d0010f46b0017e1b80350011803000158032003850009f30500058019001fd07602b0017700242,
0xc314f13b0017833ee004f334a304d23d000154d4a3cb519c03c002350001002d0004d09c804882d50004a2250000a2daa3db619456300072023004db001771730016b1780330045900109594a32e50788068805d000e633100073495001294230024032080748415000d607ea3b9a4490024807602b0017700242584a38e1580c3ee00de03e001df001a011c0380001d0010f46b0017e3850009f381000991b8035002790002b269000201180300030500058019001fd1bc03d00481001150bd0023815803200,
0x10008f0988069235b0019303b0023e17c03b003190006a3090005b0bb002490de03e001df001a011803000019001fd11c0380001d000f72790002b269000201bc03d000bd00238,
0x80550342a335809602c00078806b8197001944e300176338a314e138031000388069219c03c0009aa345809c807582610001c239000122290000c11803000019001fd1bc03d000bd0023811c0380001d000f732080748,
0x10008f35b001930988069217d0000903aa315a15f001923610024b331000733208074807f0024a0de03e001df001a011803000019001fd158032003190006a3090005b0bb0024913d0024536aa325e37b0019011c0380001d000f71bc03d000bd002382790002b26900020,
0xa33d807880638541002292e2a3db8500804c015d00128460c3c9809e03c004970017c19f001992610001c5630016e09b0008f199000901782c3064e3001761382c10661b000823530008a35b001931bc03d000bd0023811803000019001fd6062810060e28300,
0x10019d1dcc3ec82d50004c52300173320804482550001915100006072023001730024d1782c3061382c10619402c0061b000820950007c3530008a09b0008f34b0008d35b00193421000e717c03b001bc03d00158032003190006a3090005b0bb0024913d0024511c038004850011a01d000f7481001150bd00238395000ae1bb0024c3150006530500058019001fd60e2830060628100,
0x1000733330024b3208074815803200,
0x3c0019f0019709c804c83250006f52300173,
0x1000442a88062a2bb0005503a031002f10005413b001cd2b10003f2e1000522a08062807480548178c335807aa3358322a345834100079198034002610001c11803000019001fd0bd00238,
0x2c0009439608197002509b03970909b002519863950795a374079323730790a392068de371068b63700688e36f0686636e0683f001bb81238c0403f000cd40b000f94408039015100006072023001730016b2fae003e594a3ee51dc03e000dd0024f363001927e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a611803000019001fd1bc03d00158032009dc3780aa043b90a0bb0024913d0024511c0380001d000f749500129415000d60bd00238,
0x3930790a392060770003893437408072023002a3001cd95c395081730024d1782c3061382c1069883760919402c0061b000829b0397090950007c199000903530008a09b0008f34b0008d35b001938de39105421000e617d0000905e03a0015f0025249500129415000d607f0024e395000ae1bb0024c4850011a11c0380013d0024501d000f78b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6118030001bc03d00481001150bd00238158032003150006530500058019001fd3190006a3090005b9dc3780aa043b90a0bb0024960e2830060628100,
0x1000c84070011909e03c004870024d19f0018f481001150bd00238,
0x10019d1dcc3ec82d50004c5230017332080448255000191510000607202300173002541782c3061382c10619402c0061b000820950007c395000ae3530008a09b0008f34b0008d1bb0017e35b00193468a3b9a421000e717c03b0026900020118030001bc03d000bd00238158032003150006530500058019001fd3190006a3090005b0bb002494490025360e2830060628100,
0xa3458362a315a0990009c0390009b387000ab09602c00396a3de5197001755970016b2610001c269000200bd00238,
0x10008a3510008235ac3ed6619001de45900105451000fe072023001730025632080748514c3ec50de03e001df001a0118030003150006530500058019001fd55b0016f36aa325e37b001901bc03d000bd002382790002b26900020415000d6,
0x2c10613b0017c61b00082199000903530008a35aa335e1780330007900140516a3de55970016b2790002b2690002049500129415000d60bd0023860628100,
0xa3ed20dc8074834900080322a345809900250363001922610001c1bc03d000bd00238,
0x10019519c03c00334a324d09c804c83250006f09b0008f35b0019317d0000915f002595230017315100006235000102250000a54aa32d645900105451000fe0720230017300258395000ae1bb002573150006530500058019001fd37b001901bc03d000bd002383190006a3090005b0bb0024907f002554490025355b0016f,
0xa39d65510015103c8074a0dea3ed207aa335a32ac235a3590008d3490007c09602c001970025a54aa32d645900105451000fe0720230017300258395000ae1bb0025707f0025536aa325e37b001902790002b269000201bc03d000bd002383150006530500058019001fd3190006a3090005b0bb0024955b0016f44900253,
0x10017c198034001782c3061382c1060990013b61b0015c506a32c509e03c00592a30e5516a3de519f0018f5970016b019001fd0bd0023860e2830060628100,
0x1001781782c3061382c10661b001635d2a30f560e28300606281005d700167,
0x5ac001970019519b0017c334a324d235000101382c10617803300324807492248070961b0015c0790014007e03b000dea3ee5592a30e5516a3de517f0025c5970016b19c03c001700230009c8071107100019246c38912570004c447001022d6c38b5457001354d70025d395000ae1bb0017e49500123415000d84d1001344910011e451000fd411000d24690010f441000f44850011b405000ca61c2c00701e0380011f0025b118030001bc03d00481001150bd00238158032003150006530500058019001fd6062810060228000,
0xc3cb519f001942d50004a338a334e0720230007880628076a2bb81730017c2a3001cd4e3001761782c3061382c10619402c0061b000820950007c199000903530008a34b0008d35b00193460a3b9817c03b002610001c239000122290000c11803000019001fd1bc03d000bd00238158032003190006a3090005b60e2830060628100,
0x10025817002300395000ae071001011bb0025707f0025f37b001901bc03d000bd002383150006530500058019001fd3190006a3090005b,
0x395079843760807e03b0095a374079ac3970817ee0047932393069d8378091945ac0009a03400076a2bb8a003990919b0017c4e300176a2c37a0a1782c30631d0006b13803100a543bb0a61b0015c0390015a0dea3ee5592a30e5586a32e55970016b17002300395000ae19c03c00071000191bb0017e09c807112570004c4690010f4610010d246c38912d6c38b501e0380011f00260906372068de371068b63700688e36f064470010286636e064570013583f001bb495001234d70025d4d1001344c1001324910011e451000fd441000f381238c044850011761c2c10703e0390013f0025e449002537e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6118030001bc03d000bd00238158032003150006530500058019001fd0bb0024960e2830060628100,
0xa23580710014834100077052022006182c106362c3cd81530017313b00176520a3bc84e0a3bb85630016e53700171500804c009e03c0060628100,
0x3e001df001a00dc807501b9000ae3430007d3970025834aa235a170023000710014652700149514a32c5415000d607f002625050013b4c10013309e03c0019f001945370017119402c000950009409aa345e36aa325e37b001902790002b26900020118030001bc03d00481001150bd00238158032003150006530500058019001fd3190006a3090005b2e1000532610001c32080548338a324e3290007107602b00177002610bb00249239000122290000c,
0xa30e55970016b5910015c170023006182c1060710004a13b001762d6c38b5495001264e0c2bb84d70025d4d1001344c1001324910011e4610010d61c2c00701e0380011f0026307602b001770026111803000019001fd158032006062810060228000,
0x10017b150022001390007f051000d7340807501985f40009e03c0019f0018f13d00241416c3ec50de03e0045aa3b9e516a3de51df001a047b0017d395000ad1b8035002790002b2690002011803000158032003150006530500058019001fd4a0a3ba82a10003705602a004810011534b0008d35b0019317c03b001bc03d000bd0023817500007157002645970016b,
0xa3bb84e3001764c1001331382c10619f0019961b000772e0a2c3819402c003430007d09500088319000673090005b0bb002652610001c11803000019001fd48100115158032002a10003705602a0034b0008d35b0019317c03b001bc03d000bd00238175000071570026460628100,
0x10018b3d4a347513d002410988044845aa3b9e322c3ec81df001a047b0017d522a35e8395000ad1b8035002790002b2690002011803000019001fd1bc03d000bd0023817c03b00421000e72d50004c25500019,
0x2c10613b0017b61b00077199000813430007d3090005b0bb002675a30016a15100006072023001730026634b0008d35b001934a0a3ba817c03b00118030001bc03d00481001150bd00238158032003150006530500058019001fd175000072a10003705602a001570026460628100,
0xc3ee51df001a0395000ad1b8035002790002b2690002011803000019001fd1bc03d000bd00238,
0x10024f0de03e00362a315a44b002571df001a00390009b1b9000ae387000ab39700258319000670bb002695970016b118030003150006530500058019001fd05602a00175000071570026436aa325e37b001901bc03d002790002b2690002049500129415000d607f002680bd00238,
0x10024113f0018c45b0018119c03c001780330009c8048807880688422a3da83b4a356d4a2c3ee8334a304d3a0a356833100073320807480de03e001df001a01b8035002790002b2690002011803000019001fd1bc03d000bd002381750000707f002685a30016a15100006235000102b5000412a50003d2250000a072023001730026a2a10003705602a0015700264,
0x8068203aa315a40b000f93610024f0de03e0044b002571df001a011803000019001fd1750000736aa325e37b001901bc03d000bd002382790002b2690002044080390072023001730026a07f00268319000670bb0026b05602a0015700264,
0x397099b23760909b000b998a395083c2a33780783940895e374083e3001899363730815c03a0090e3920705c391078e2371078e43920891037309938374099603950998c3760a9b43770a,
0xc345819b001cd3210006d1780330007900151552a31d6362a315a138031004590010703838b0403c38c047e836c052610001c7e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a611803000019001fd158032002a10003705602a0055b0016f175000071570026436aa325e37b001901bc03d002790002b2690002049500129415000d60bd00238451000fe072023001730026a07f00268,
0x1001354d70025d4d10013461c2c10713f0026d8ba3700789238f0686636e0683f001bb8130026e3810009a1bb0026c9dc3780aa043b90a0bb0026b455001012e100051072023001730026a07f00268019001fd2a10003705602a001570026460628100,
0x10015c6182c106592c38e513b001765970016b4e0a23b81700230007100019395000ae2570004c1bb0017d2d6c38b5479001124a0a3da8459001054d70025d4d1001344c100132451000fd4690010f42080088449000f761c2c00701e0380011f0026f2a10003705602a001570026431500065158032001180300030500058019001fd0bd002386062810060228000,
0xa3b98441000f34630018061c2c6071382c10661b0005e31300063317002694950012501d0010f46b0017e2610001c3050005849100121410806840de03e001df001a01b80350011803000019001fd2790002b269000201bc03d0005b002700bd0023860628100,
0x1000c8407000d809e03c004170012919f0018f49700269395000ac315000663850009f30500058410806840de03e001df001a01b80350011803000019001fd2790002b269000201bc03d000bd0023805b002705970016b,
0x1000c6052022003e3001891530016a15c03a005a0a3be805d001c53a1000b1,
0x100271159002725970016b17c03b0015402a000550027313d0024145aa3b9e47b0017d580c3ee01df001a01b80350011803000019001fd2790002b269000201bc03d00481001150bd002383810009905b00270,
0x804282a2a356809602c003a2a3be8197001735a30016a15100006072023001730027415402a000550027313d00241520c3ec8580c3ee045aa3b9e1df001a047b0017d381000991b8035002790002b2690002011803000019001fd1bc03d00481001150bd002383210006c05b00270421000e7,
0xa3b98441000f34630018061c2c6071382c10661b000a1393000a9396c3ee54950012501d0010f46b0017e2610001c11803000019001fd60628100,
0x3c0019f0019a09c8075019402c003430007d0950007c34b0008e35b001933090005b,
0x100123485001174970017c03f00107198c34d0451000fd441000f361c2c6071382c1065010013960628100,
0x10018f395000a919cc3cd0391000a134100077619002785010013913d00241,
0x10017319402c00150022000948055805100092362a3bd85410027907602b0017700277315000661790000815b00276490806a413d00241520c3ec80de03e0045aa3b9e1df001a047b0017d2790002b269000201180300030500058019001fd1bc03d000bd002383210006c05b0027017c03b00421000e70bb002755970016b5630016e,
0x3c0009c8075019f0019f342a2358198c345a3630019236b0019115c03a0005c80744269000201bc03d000bd002383210006c05b00270,
0x220015300173051000621945ac0009a03400,
0x10017319402c001500220009480550051000d7342c3cd009e03c004170012919f0019f4970017c1990027c542a23d8520a3ec8501001380dd0027b1382c106328a334a1780330061b000a13130006307900061393000a9317000ae2290000c30500058019001fd0bd002383210006c05b0027017c03b00421000e73090005b0bb002755630016e1bb0027a60628100,
0x10014505e03a00522c3cd815f001921bc03d000bd0023805b002705630016e,
0x100173520a3ec819402c000dc807500948055015002200342a2358051000923630027e09e03c0019f0018f3950027d3210006c05b0027017c03b00421000e70bb00275,
0x10019d1382c1061780330061b000a107900061393000a9317000ae019001fd60628100,
0x3960709602c009ac3970819700173150022009d839809520804c80510014109e03c0009aa3475516a3de519f0018f395002809823750795a37407932373072d50004c90a39206255000190730027f0bd002388de371068b63900505b0027088a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6a043b90a0bb002755970016b1bb0027a3d70018b17c03b00,
0x10019619c03c0019402c001500220009c807500948055005100092342c3ed036300192441000f315c03a0061c2c60705c80744328a334a61b000a13130006307900061393000a9317000ae2290000c30500058019001fd1bc03d000bd0023805b002703090005b0de03e00,
0x1000c8407000d809e03c004170012919f0018f496c3ee55970016b,
0x1000f3442a3b9861c2c607462a33d861b000a10790006154100282393000a9317000ae39700283410806840de03e001df002812610001c019001fd0bd0023805b0027017c03b000bb002755630016e1bb0027a,
0xa315a36b00191038806b615c03a000dea3ec805d001ef360c3458522c34d81945ac0009a034004db0017719b0017c1782c3061382c10661b0015c592a30e5460a3b98495001234910011e441000f34850011761c2c10703e0390013f002841bb0027a5630016e2610001c2690002011803000019001fd1bc03d000bd002383210006c05b00270421000e70bb002755970016b60e2830060628100,
0x10013b09e03c00506a3ac519f001995170017519402c000950008809b0008f3150006435b001933190006705d001c5310805441750000705602a0015700285019001fd1bc03d000bd0023805b0027017c03b000bb00275,
0x398089d63770809ea3cd09ae3960734080550a003990909602c00a2c37a0a542c23d819700173a543bb0a520c3ec8501001390de03e00151000065630016e,
0x39307076a2b69934374083a7000b795c375083b70018c9843760819c03c009ac3970809c398089d8378099d6397079aa376079823750795a3740793237307,
0x2c0009480468197001733a2a3de8520a3ec80dc3bb0aa5637a0aa2e39909a030028809aa3475395002803d70018b0bd0023890a392068de371068b63900588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a65a30016a324a30492250000a3210006c05b002702d50004c25500019385000a030500058019001fd,
0x36f0786a36e0789039007843001bc8bc3710881638c058e4392087ea36b05910373097c3001b493837409796369049603750976e3680498837609746367049b03770971e386039d83980901ea389509ea3cb545700135495001234d70025d4d1001344910011e451000fd4850011761c2c10703e039006f2365036ca364036a3001a8677001a6019001fd05b002702d50004c2550001960628100,
0x1002891bb001a01dd002872790002b2690002011803000019001fd1bc03d000bd002383210006c17c03b00421000e7151000069823750795a374079323730790a392068de371068b63900505b0027088a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a613d0028a0720230017300286a043b90a0bb00275,
0x3c0009c804c819f0018e09b0008f15c03a00522a3de835b001933190006705d001c53a1000b11750000705602a001570028b13d0028a5a30016a151000060720230017300286a043b90a0bb0027517c03b001bc03d000bd0023805b00270,
0x390003c8074a13f0019232ac345a360c345836b0019119b0017c15c03a001382c10605c8074461b0005e178033000de03e0031300063079000611df001a0317002691b8035002610001c2790002b269000201180300030500058019001fd1bc03d003210006c05b0027049500129415000d607f0028c0bd002385970016b60628100,
0x1000e6422a239805e03a0007100101462c3ed815f0019245700135360c34584d100134441000f319b0017c4d70017861c2c6071782c3061382c10661b000a1393000a9396c3ee52610001c019001fd1bc03d003210006c05b0027049500129415000d607f0028c0bd002385970016b5630016e60e2830060628100,
0x3a0015f0019205d001ef360c34581945ac002610001c1bc03d000bd002383210006c05b00270,
0x10017c1382c1061780330061b000a107900061393000a9317000ae019001fd60628100,
0x2c10613b0017c61b0005e17803300313000680790014031b00258516a3de5395002901990028f1bb001a01dd0028e2790002b2690002011803000019001fd37b001901bc03d0049500129415000d607f0028c0bd002385970016b3090005b0bb0028d60628100,
0xa315a36b001910388063215c03a002cb0004e05d001f6360c345809a034002daa3db688e36f0619b0017c4db0017786636e061782c3061382c10683f001bb61b0015c81238c044590024161c2c10703e0390013f00291a043b90a0bb0028d2610001c269000207e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a6118030001bc03d003210006c05b00270592a30e55970016b019001fd49500129415000d607f0028c0bd0023860e2830060628100,
0x1000ae397002583150006431900067310805440ba03500019001fd37b001901bc03d000bd0023807f0028c05602a0015700292,
0x39608096a2c789b0397093e300189360c345809a0340013d0024119b0017c9dc3780a45b001de1782c3061382c106a043790a61b000a1a2c37a0a393000a9a543bb0a396c3ee50de03e001df001a01b9002939863950795a374079323730790a372078e23710715c03a008ba3900605d001c53a1000b188e38f051750000705602a00157002925970016b2610001c2790002b2690002086236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f2365036ca364036a3001a8677001a611803000019001fd1bc03d003210006c05b0027049500129415000d607f0028c0bd0023860e2830060628100,
0x1001354d1001344d70017861c2c6071782c3061382c10660e2830060628100,
0x10014505e03a00522c23d815f00192540c3ed0360c235834100077619002951bc03d000bd002383210006c05b002704550010144080390072023001730029407f0028c5630016e,
0x1001931745630017d000091970019519d0027e15f001923590008a33500075360c2358319000683150006435100082341000773110005e324a30492250000a07202300173002943210006c05b002703090005b0ba035001bb001a01dd0029611803000019001fd2790002b269000201bc03d000bd00238,
0x10013461c2c3074d30013517f0019d4d7001781782c3061382c10661b002971dd002964550010107f0028c2d50004c25500019072023001730029460e2830060628100,
0x1001354d70025d4d100134,
0x804c809aa347809e03c003e30018919f0018d15c03a003a5000b4522a3de82e10005105d001c53a1000b12a10003705602a001570029813c2c10761f00299324a30495a30016a455001012250000a15100006072023001730029407f0028c019001fd0bd002383210006c05b0027060628100,
0x1000663170006b15b0017631ee00474e0a2bb817402b000743930717c03b009343740807c3950795c37508305000581bc03d004610010d4c10013219c03c0009c80711246c38914470010245700299441000f41945ac00038806322cb0004e2daa3db64db001770ba035001bb0017d479001124690010f45900105449000f7451000fd1180300009a0340019b0017c1782c3061382c10661b0015c592a30e55970016b17002300071000192570004c2d6c38b54d70025d4d100134019001fd495001234850011b481001150bd002384910011e61c2c00795a374079323730790a372078e2371078ba3900688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e3860301e0380011f0029a6f2365036ca364036a3001a8677001a605b00270602280006062810060e28300,
0x2a00054805441570016e313000a5560a3ed8392a3ee40dc3bb0aa5637a0aa2e39909a02378099da397089ae376089870029b360c345809a0340019b0017c1782c3061382c10661b0015c592a30e55970016b17002300071000190ba035002570004c1bb0017d2d6c38b54790011245900105495001234d70025d4d1001344910011e451000fd4690010f4610010d449000f74850011b61c2c00701e0380011f0029a3210006c05b00270481001150bd0023811803000019001fd2610001c60e283006062810060228000,
0x10000b00d0029c,
0x10001100d0029c,
0x1000d705202200417000ef1530018543700183,
0x391068e03720705f000e59083930741ee0087076a2b78175001eb3e300189341000783490007b,
0x2b0007439307176e008790a3720741d000e28e239106419000e005e03a0015f002a040d000cf409000cc,
0x3910605f000e58e03720741f000f29083730742c8068b9303940707a0330017b002a19343740895c37508984376089ac377089d439808a0037909a2839a09a543bb0a0dea3ed8360a2358460a2398421000e73db0018a17c03b003410007840d000cf409000cc43ee008f8b63700688e36f0686636e0683f001bb81236c057ea38b047bf001b37923690376a368037423670371a366036f3001ab,
0x2b000750004d176e008702ea198f41d000e5434a3a8d43ee008f2350029e,
0x3690476e38803795001b402ea198b7c038b0542ee008b7ec36c0615002200815001bc05038e0684036e0783f001bb81236c057ea38b047bf001b37923690376a36803,
0x3940807a033009363730817b002a390e3920705c391078e43920891037309938374098e237107,
0x3910705f000e58e43720841ea3b8f90c3730823d000159343940802c8014807b0006d323002a2071002a58ba3700789236f0786b002a40b88062228b000342dac317629ac316603a0310013b0029f5630016e7423670371a366036f3001ab39b000c53db0018a17c03b00424a3b89405000c840d000cf409000cc43ee008f96037509988376099b0377099d839809a043790aa2c3ba0a2350029e2250029d,
0x10003307602b0029ac316602ea198f176e008713b0017c41d000e5434a3a8d4950012705d001ef1790000805a0320015b002a643ee008f1980340040d000cf424a3b89485001190988061101c80731405000c8246c30511945ec00441000f609e03c002c70004b347000bc19f0018f2d6c30753c7000c239b000c5395000a73850009d3d1000be3c1000b8391000a138100097305000596182c0063db0018a3d70018b17c03b0048100116409000cc0be03d00341000782350029e2250029d60228000,
0x10010e05ea3a8e0520220043b001821530018619402c002390001309500110429000ea02d0003a4630018046b0017e077000422a700041159000082b70019e17b0019f19803400099000573070009d387000a73970018f17c03b00421000e738100097391000a12350029e,
0x1001ef05ea3a8d05a032004370018315b0029f2350029e,
0xc3451244806113050005709a0340019b002a9424a3b89405000c81945ec0009e03c0019f002a8347000bc3c7000c23d1000be3c1000b83d70018b17c03b000be03d002250029d,
0xa3b89427002a9405000c81945ec0009e03c0019f0019f1980340009880611247000472c70004b2d70019d1782c30661b002aa17c03b002250029d60e28300,
0x80611246c345109a03400,
0x1002a3073002a205d001ef3210006c1790000805a0320015b002a65630016e441000f6424a3b89405000c809e03c0019f0018f395000a73850009b199002ac347000bc3c7000c23d70018b17c03b00305000562250029d,
0x3940795c3750807aa33c893237307984376085230017390a372079ac39708150022008e23910609aa3475051000d705f001272d50004b416a3ec5496a3ee52c4807310dc80751500800c001f002ad8b63700640d000d1485001190b88062288e36f0603c807329d839809405000c828b0003486636e061945ec0009e03c00347000bc2cac317229ac316683f001bb516c3de519f0018f2dac31763c7000c23cb000c439b000c581236c05395000a7315000633d1000be3c1000b8391000a13110005e7ea38b043850009b305000566182c10603a0310013b002ab119002a75970016b421000e73db0018a3d70018b17c03b0048100116a043790aa2c3ba0a0be03d007bf001b37923690376a368037423670371a366036f3001ab60628100,
0x806292a70004107a033002b70019e17b0019f198034000990005730700063317000ae3970018f0ba03500,
0x100057307002ac09a03400,
0xa2ba9074805c84a70017a523001731500220005080484412a32c415803200059001ef5130014205ea3ae5516c3de5584c35e1395000aa504c30c1500805c00ba035000be03d0048500119405000c848100116,
0x5ab001770016f17b0017c558a3ad649500127,
0xa2ba8074805c84a30017b523001730be03d0048100116,
0x10017c494a2aa505438f06178c3358415000d786638e052610001d05202200153002b389037007158032008b839107059001ef05f002b2119002b1199002b08e43720890c373089343740895c37508984376089ac37708424a3b89485001195490014f362a3bd89d439808405000c8540c3cd01945ec0009e03c0019f002af347000bc3c7000c2359000893d1000be391000a1351000823110005e5970016b421000e75630016e3d70018b17c03b00481001163490007b83b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f3001ab3c1000bb341000785090013d500805c0a00399090ba03500a2c3ba0a0be03d002250029d,
0x320015b002b3059001ef1500220005f000da051000d7405000c84170012a1945ec0009e03c004970017c19f0019f19803400098806312c70004b2d70019d1782c3061182c00661b002b417c03b00421000e70ba0350060e2830060228000,
0x10004f2dac3176299000343d1000be288806226182c10603a0310013b002b50ba035001bb002ae3db0018a17c03b0060628100,
0xa239846300180070804c81580320052300173059001ef1500220005ea3ac5051001415050013b09a0340019b002a9424a3b89405000c8516c3de51945ec00441000f609e03c00395000a93150006419f002a8391000a13110005e5970016b421000e70be03d00118030002250029d,
0x100173520a33c8150022000790005f05100062313000a4317000ad,
0x100141052022005170014915300173524a3bc9520a3bc8324a1849500804c05050013b5370017100d0029c,
0xc3ac651b0017415f0019b17402b002e0806383190006a158032000748054807b0006d0590006c323002b95090013d3090005b0bb002b8421000e7500804c0,
0x100162072a23583210006c5a700169362a3bd805b000ab15002200540c34d03850009c0510015e4408059009602c00197002ba500804c05970016b5630016e09a034003410007a,
0xc2b68177001de3a30018e4590010915c03a001500220005d001ef3210006c0510006205b000a3317000ad38100099,
0x10017315002200520a3bc80510001d32080448262a3b98072a2398421000e7,
0x10006c322a3bc805a03200522c34d815b00180461002bd500805c00bb002bc5630016e09a03400,
0x10010a15f0018e45b001de3a0a2b6817402b00075001103210006c46b0017e05b000ab159000ac15002200380804603850009c051000a609602c00197002be449000fb441000f509d002bb393000a93970018f17c03b00409000cc118030003050005809a03400,
0x320015b001800590006c461002bd323002b9500804c01945ec00441000f609e03c0019f002bf09a034000be03d00118030003050005861b002b7019002b6,
0xa3b89427002a9405000c81945ec0009e03c0019f0019f199002c01782c30661b002b717c03b00019002b62250029d60e28300,
0x10017e468a199a1580320002c801480590006c461002bd323002b9500804c01180300030500058,
0x1002a317803300072a23780788068a3a1000b042b000f002ea198e3e300189419000df431000ec15c03a00,
0x3700688e36f068b43910686636e068e03920783f001bb072a237881236c053e3001897ea38b0415d000e07bf001b341b00187792369031780330017402b003a1000b076b001b00788068a075000ea02ea198b42b0018442ee008b409000cc,
0x1000b03a3001dd02f00022360a34583e3001892610001d15c5e20005202200153002c48de3910505f002c390c373089343740895c37508984376089ac377089d439808a0037909a2839a09a543bb0a409000cc09e03c008b23700588a36f0586236e0583b001ba80e36c047e7001b643b0018219803400,
0x2200051000d715300173416a3ec5520a3ec80dd002c509e03c00,
0x22000510001d1530018426300022428a198a02c80148323002c626aa3b9a46b0017e421000e7449000fc409000cc424a3b89405000c809e03c00198034002250029d,
0xa3ee40dd002c34910012005d001ef05a0320015b002c7592a38e501c807312c70004b43b001822d6a347519803400099002c240d000d1424a3b8903c80732405000c8449000fc1945ec00441000f609e03c002cac3172516c3de519f0018f2dac31763cb000c431500064395000a73d1000be3c1000b8391000a13110005e3850009b6182c10603a0310013b002c15970016b421000e73db0018a3d70018b17c03b0048100116409000cc0be03d0011803000019002b62250029d60628100,
0x10004f2dac3176299000343d1000be288806226182c10603a0310060628100,
0x220005080484153002b3412a32c415803200059001ef05ea3ae5512c3de4395000a911803000500805c00be03d005930015f,
0x1001274970017c05d001ef1782c30605b000a361b000a1393002ca5970016b48500119405000c84810011660e28300,
0x10019b15d001282e080638496a32e51580320007b0006d0590006c323002b909a0340019b002cb5970016b421000e711803000305000583810009a139002c93db0018a17c03b00584a30e148500119405000c8019002b6580c35e0500805c00ba035000be03d00481001161bb002c8,
0x1000422b70019e0750015719c5ec001985ac0009602c000be03d000ba035002350029e,
0x10027c19b0019f520a3bc81782c3063210006c61b000a105b000ab393000a9317000ae3970018f19c03c0009d002cc195002cd139002c9500805c0385000a00ba035001bb002c830500058019002b63db0018a17c03b0056b0016d0be03d0060e28300,
0x2c00660228000,
0x2c00760228000,
0x2c10660628100,
0x2c10760628100,
0x2c30660e28300,
0x2c30760e28300,
0x10000e00d0029c,
0x10001400d0029c,
0x1000152350029e,
0xa181d00d0029c,
0x10003c00d0029c,
0x10003e2250029d,
0x10004000d0029c,
0x1000422350029e,
0x1000432350029e,
0xa184900d0029c,
0xa30492250029d,
0xa33492250029d,
0xa184d00d0029c,
0xa304d2350029e,
0xa324d2350029e,
0xc324d2350029e,
0xa334d2350029e,
0xc334d2350029e,
0xa186900d0029c,
0xa188900d0029c,
0xa38892250029d,
0xc38892250029d,
0xa3b892250029d,
0xa188d00d0029c,
0xa388d2350029e,
0xa3a8d2350029e,
0xa3b8d2350029e,
0xc3b8d2350029e,
0xa188f00d0029c,
0xa189900d0029c,
0xa18a900d0029c,
0xa18ad00d0029c,
0xa33ed5b700168,
0xa3bed5b700168,
0xc30f55d700167,
0xa31f65db00166,
0xc31f65db00166,
0xa39f65db00166,
0xa3df65db00166,
0x1001a22350029e,
0x1002c715803200099002c21180300005880684019002ad40d000d1405000c8413000d901c8075103c80762449000fc1945ec00441000f609e03c004170012a347000bc38b000bd516c3de519f0018f496c3ee52dac31763c7000c23cb000c4395000a7315000633d1000be3c1000b8391000a13110005e3850009b305000560b9002c9619002d103a031003d70018b3db0018a17c03b005970016b409000cc0be03d000de03e001b85f5001df002ce,
0x1000ab0590006c3970018f323002b919c5f40009a0340019b002a917c03b00425002eb405000c8,
0x10016a5a0a2be815002200520a3bc807500110051000923210006c46b0017e362a3bd805b000ab159000ac540c3ed03970018f4408059019c5ec0009602c00197002fe3408075017c03b005630016e501001391b85f500580c3ee04810011611803000305000583850009e380807600de03e000be03d00,
0xc2be85a30016a177001de150022004590010b0510001d419000dd520a3bc8262a3b98410806843210006c4630018061b000a105b000ab159000ac393000a93970018f441000f519c03c0009d002ff3850009e1180300017c03b00409000cc501001391b85f500580c3ee0380807600de03e000be03d0048100116,
0x1002fe3850009d3050005709a0340019b002a9,
0x3910505ea3aad8dc392064a4a2ba92b5002dc072a2398075001104630018046b0017e44080590,
0xa2aa54970017c41480685055002731790000805a0320015b003024b700179421000e7580c3ee0119002a748500119481001168b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371a366036f3001ab9083730793037407958375079803960709602c0019700301425002eb4048068101b00300139002fd380807601b85f5009ac377089d439808a0037909a2839a09a543bb0a0de03e001df002ce0be03d00,
0x100102457002954508069461b000a105b000ab393000a73850009c4448069109a0340019b003033970018f19c5ec0009602c001970030117c03b001b85f500380807600be03d00425002eb4048068101b00300139002fd0de03e001df002ce,
0x22000510010e1530018546300180158032000588068505f002ee417002ef43700183425002eb40480681,
0x1000ac15b001803850009d461002bd3050005709a0340019b00305,
0x22001530017b0510001d4a0a2ba8262a3b98075001104630018046b0017e421000e7,
0xa2aa54970017c41480685055002731790000805a0320015b00307580c3ee048500119404806814810011609602c00197003063970018f19c03c0017c03b00441000f509d00304119002a701b00300139002fd380807600be03d001b85f500501001390de03e001df002ce,
0x100102457002954508069461b000a105b000ab393000a73850009c4448069109a0340019b0030809602c00197003063970018f441000f519c03c0009d00304119002a701b00300139002fd380807601b85f500501001390de03e001df002ce0be03d0017c03b00,
0x391068e0392078b63700690c3930888e36f069383940986636e0607aa33c805ea3ae583f001bb500801c05850015a81238c047e7001b6,
0x3200059001ef15b0018405f000df428a398a409000cd03d0030a41aa3b8e43b0018219803400098804c8523001731500220019402c000510001d09500021263000220730002c26b0002b421000e7239000122290000d9643750a98c3760a9b43770a9dc3b80a,
0x10002109602c0026aa3b9a196e008b46b0017e158032001500220042ca3b8b058806840508048440d000cf413000dd449000fc01c807514088068241b0010c1985f4000de03e0045aa3b9e1df001a02790030b47b0017d09e03c0022d002d52290000d,
0x2200152e008b0508048442ca3b8b413000dd40c8068340880682,
0x3700789236f078b83910786a36e078e437208843001bc90c3930881638c059383940903ea398b07aa33c842ee008b5230017315002200051000d705ea3ac4416a3ec5501001380dd0030d512a3de4516a3de50bd002a6421000e73150006330500056441000f622d002d52290000d425002eb405000c89643750a98c3760a9b43770a9dc3b80a592a38e57ea38b047bf001b37923690376a368037423670371a366036f3001ab41b000e241ea3b8f43ee008f199002b001a0300023d002d701c80711246c305111b0030c02d0003329aa3566319000683110005e3090005c39b000c507602b00177001933590008c351000821b8035000b9002c93db0018a1bd003095970016b34100077347000bc3c7000c23d1000be3d70018b3c1000b809e03c0019f0018f395000a7391000a1619002d13850009b03a0310017c03b00,
0x10015a03f000de586a3ae5411000d405d001ef05a0320015b0030e41b000e241ea3b8f43ee008f23d002d7199002b001a0300001c80711246c305111b0030c02d0003329aa3566319000683110005e3090005c39b000c507602b00177001933590008c351000821b8035000b9002c93db0018a1bd003095970016b34100077347000bc3c7000c23d1000be3d70018b3c1000b809e03c0019f0018f395000a7391000a1619002d13850009b03a0310017c03b00,
0x37a0aa543bb0aa2e3790a0dea3ee1a0639809586a3ae59da3770905c391069b2396088e037207986375089083930795e394079343940807aa335a9603750926900021485001189883960909602c001970030f93239306906372068de371068b63700688e36f0686636e0683f001bb81236c057ea38b047bf001b37923690376a368037423670371a366036f3001ab01a0300011b0030c9b43770a9dc3b80a02d0003309e03c0007602b00347000bc19f0018f36b000961770019329aa35663c7000c239b000c5395000a73590008c319000681b8035003490007d3d1000be3c1000b8391000a135100082341000773110005e3850009b0b9002c93090005c619002d103a031003d70018b3db0018a17c03b005970016b37b001901bd00309,
0x1002eb427002a9405000c8,
0x2b00177001870750000d419000de22aa398a03d000c742b000f0407000d8431000eb411000d261c2c607179002d361b000a1393000a91df002fc3970018f19c03c0009d00311417002ef43b001824370018317c03b00421000e711803000,
0x1000a207602b00393000a91770019a3970018f19cc3c984630018026080618315000651580320007b0006d0590006c17c03b00421000e7118030003050005809a0340019b00312,
0x1001981500220015c03a000510006205d001ef3170007505b002e33370019519c03c0009d002b9325002de3210031309a0340019b003121bd003091390031030500058,
0x10017a150022004a50012e0510001d072a2398262c3c98441000f6,
0x10009407602b0036b00096177001933590008d3490007c0bb000ad3970018f19d0031546300180315000651580320017c03b00421000e737b001901bd0030913900310118030003050005809602c0019700314,
0x10031546300180,
0x10002107602b0026b0002b177001a127b001a01dc03e000dc80684413000d8416a2aa5055001c505f001274970017c405000c848500118,
0x10018f395000a73850009e19d00317391000a13810009715900008619002d317b0031805b0031617c03b00421000e71bd00309139003101180300009602c0019700314,
0xc3c9819f0018f46300180395000ab1580320017c03b00421000e7,
0x3e001df001a00dc806902790002b442a239826900021462c34d8076a2b68520a3bc83210006c05b0031a2610001e3a2a3be8071001625a30016a5a700169150022000510015e500804c03850009c580804e03808046009a0340019b00319421000e75970016b5630016e1bd00309139003101180300009602c0019700314,
0x10002126b0002b07602b0027aa3b9e177001de,
0x1000cb01f0012540b000dd4910011e411000d261c2c6071df0019f4970017c179002d3,
0x10006903880692310807440de03e0031b0009044b0010a05e03a001df001a135b0019315f0018e17402b003a08046807480518072a2398262a3c984630018015002200159000ac051000a63850009c09a0340019b0031d41b0010b45b0031c179002d361b000a1393000a93970018f441000f519c03c0009d0031b09602c001970031447b0017d1180300017c03b00421000e71bd0030913900310,
0x1003181790000805a03200,
0x2200051001221530017a496a3bad4a4c2ba92b5002dd425002eb405000c84b70017948500118,
0x1002d361b0008217b003183530008905b0008d35b00193175003201590031f17c03b00,
0xa34d852100145460a3b980988061105a0320005ea3aad26080518246c3051441000f615b003204a4c2ba92b5002dd07602b00347000bc19f0018f177001933c7000c2395000aa359000893d1000be3c1000b8391000a135100082619002cf11b003214850011809602c00197003114b7001793d70018b17c03b005630016e1bd0030913900310341000783490007b01b0031e425002eb405000c8,
0x806980de03e00463001801df0019d158032001790006e07b0006d0590006c,
0x1000f361c2c607442a23981df0019d07100162179002d35a70016961b000a115002200393000a70510015e3850009c462c34d809602c00520a3bc8197002b9421000e75630016e30500057500804c009a03400396c34753d70018b17c03b00,
0x1000be3d2c3075619002cf11b00323323003242d50004c2550001a2448061109a0340019b003223d70018b17c03b005970016b1390031001b0031e,
0x3e001df002fc0dd00305,
0x8051807602b00262a3c9817700193463001803590008d1580320017c03b00421000e7,
0x2c60761b0008261f0011335300089482a2ba81df0019e35b001934a30017b2b5002dc17402b0015002200074805180510001d262a3c984630018017c03b00421000e719c03c00,
0x80518262a3c9807602b00462a34d8520c3ec8177001930990009c1df0019f3590008e387000ac1790000815b003283210006c05b0032709602c0019700326421000e75630016e1bd00309139003103490007b01b0031e3970018f19c03c0009d0032517c03b00,
0x1000a1393000aa619002cf,
0x1001981500220015c03a000510006205d001ef3170007505b002e333700195325002de30500057,
0x100113482c3ee061c2c607582a3be81df0019d3a080468179002d3072a23985a30016a61b000a14630018015002200393000a7159000ac051000a63850009c3808046009602c001970032b321003232d50004c2550001a2448061109a0340019b003291190032a3970018f441000f519c03c0009d0032501b0031e17c03b00421000e71bd0030913900310,
0xa3da90bc805c84a70017a52300173150022000510001d262a3458099002b9362a195a3208054802d000332a5002da07602b0029ac356636b000961770019339b000c5359000893490007d3d1000be35100082341000773db0018a17c03b0037b001903090005b0ba03500425002eb405000c8,
0xa3da90bc805c84a70017a52300173150022000510001d2630002226aa345a02d00033329000712a5002da07602b0036b00096177001933590008f37b00190,
0xc3ac65090013d51b0017415f0019b0bea3db817402b002e0806380748054807b0006d461002bd323002b9500804c009b0032e29b0004f2db0019c17c03b000ba03500425002eb405000c84e300176179002d361b0032d1bb0032c139003101bd00309,
0x100123485001194910011e480806a061c2c6070de03e001df0032f4970017c179002d361b0032d1bd00309139003100ba035001bb0032c405000c8,
0x100173520a33c815002200500805c0051000920bf00129363001924970017c415000da15c03a00179002d305d001ef0790005f61b0005e05b0006a313000683090005b,
0x10019f1dc2c607179002d319d000f661f000f361b0032d4430033017c03b0031900331405000c80ba035001bb0032c139003101bd00309421000e7,
0x100173520a3bc815002200500805c0051000920bf0012936300192415000da15c03a004970017c05d001ef3210006c1790000805a032001bd00309139003100ba035001bb0032c,
0x10004f2dac35762990032e3590008f09900057307003321590033331900331421000e73db0018a17c03b001bd00309139003100ba035001bb0032c425002eb405000c8,
0x10012e072a23584a70017a363001921500220015d00128051001224970017c179002d361b000823210006c3530008905b0008d35b001931750032017c03b001bd0030913900310485001183490007c340805500ba035001bb0032c,
0x10009407602b0036b00096177001933590008e15b003353490007c17c03b0037b001901bd003090ba035001bb0032c,
0x10032d30500059619002cf11b00334159003333190033119402c0009500336421000e71bd00309139003100ba035001bb0032c405000c8,
0x10019317402b003590008d074805480590006c323002b930500057349000811945ac0009a0340019b0033717c03b001bd003093090005b0ba035001bb0032c,
0x10007107602b0032b000761770019933b00194,
0x220005100092153001983630019215c03a0005d001ef3210006c05b0006a31b003393090005b,
0x10009407602b0036b000961770019337b00190,
0x10016a150022005a0a2be80748055805100092580c35e0362a3cd8480806a0520c3ec8501001390de03e000ba035003210006c,
0x10019f1985ac001dd0033c179002d361b000823530008905b0008d35b0033b3490007c09602c001970033a19c03c0009d003380ba035001bb0032c139003101bd003095630016e17c03b00421000e7,
0x8068a42b000f007a0330043b002f117ae008741d000e403c8076238b000bd0dea3ec63cb000c4319000683d1000be3c1000b83110005e3090005c619002d103a0310043ee008f13b0017951b00174,
0x10027305aa32c5580a35e05050013b500804c009a0340019b0033e4b4a3bad4950012a1b803500415000d8431000eb0b900143419000dc41080584481001160be03d00421000e73db0018a17c03b002b5002db2b10003f2a10003705602a00405000c85170017551b00174175000071570033d,
0x1000823530008c619002d1,
0x10017a4a50012f15803200150022004a10012c059001c5051000d705f002ee417002ef43700183425002eb405000c8,
0xc33c817b001a1522a35e81dc5f400118030004a10012c19f0019a0190007b05ea3ac43150006534b0008d31100060421000e73050005709a034000b90006731b0009035b001931750000717c03b0005602a001570033d,
0x10010c45b001de419000dc61b0005e19f0018e0bea3de0312a3ac415c03a005830027305d001c53a1000b105b003425a30016a3810009915002200513001420b900067051001415050013b500804c031b0009009a0340019b0034105602a00517001751390034035b001931bd0033f175000071570033d17c03b00,
0x2200051001411530017a09b0008f199000904a4a3da9319000670bd001431585aa000ba035001bb003431390034035b001931bd0033f51b001745170017517c03b00175000072a5002d92a10003705602a001570033d425002eb405000c8,
0x100181178c33681190032a381000991b8035003a30018e3970018f459001040b90015219c5ec0015c5ea000be03d002a10003705602a0055b0016f1750000709602c0015056200,
0x1001c505a0320005ea3aad15b0017a4b7001792b5002db2b10003f2a100037,
0x1001a11dc5f4001180300019f0018f0190007b395000ab34b0008d05900273178c33c8580804e03850009c500804c009a0340019b00346522a35e81b8035000b9000881390034035b001931bd003454a0a3ba84a4a3ba95a30016a480804a0485001181505620009602c001970034417c03b00421000e7175000072a5002d92a10003705602a001570033d,
0xc3ec41df0019e19803400512a31c6138031000990005703900056307000633110005e619001de317000ad1b8035004590010b0b900143419000dc410805842b5002db2b10003f2a10003719c03c00,
0x10007b01b0006434b0008d31100060,
0x2200051000c61530018e3e30018915c03a0005d001c53a1000b1,
0x3d000bd003481bf0019951b00174319000690390009b387000ab3970018f311000600590034a19c03c00,
0x10008f35b001930990009c1bd0034509602c001970034b319000690390009b387000ab311000600590034a3970018f19c03c0009d003471750000705602a001570033d17c03b00,
0x3670371a36603741002a46f3001ab86836f0701a030008903700711b001818b8391074590010a05e03a00449000fc15f0018919f0018c178033003e0c23783b4a326d2b5000410788060a3a1000b03a5000b22a50003a22b002d502ea198b22ea398b42ee008b1580320015100006,
0x100033076a2b7802ea198f3e30018941d000e5435002ee15c03a00360a345805d001ef3210006c05b0034d40d000d103c8073229b0004f2cb0004e2daa35763c1000b8359003400b9002c9619002d103a0310043ee008f13b002a92610001f405000c8425000e9409000cc8e439208910373099383740996037509988376099b0377099d839809a043790aa2c3ba0a19803400098804c8523001731510000607202300,
0x320015b0017a0590006c4a4a2ba9322a3bc8074805c8500805c0139002c9,
0x1001ef05a0320005f002ee15ae008b436a398f42ca398b03c8073223d002d722d002d52cb0004e02d0004d2290000d2daa357607602b00359003401770034e43ee008f13b002a91b8035000b90034f19803400098804c8523001733db0018a17c03b0015100006425000e9072023001730034c0be03d004850011d405000c8,
0x1000e441ea198f03c8073202d000b02cb0004e3a2c23782daa35763c1000b8359003400b9002c9619002d103a0310043ee008f13b0034615100006415000d841080584405000c8,
0x100142510805c4517001490baa35e852500146520804c85050013b072023005a30016a15100006,
0x35000b9002c91bb0035113b003461980340009900352435000ee4a4a3ba9431000eb4a0c3da82a5002d93e300189410805842a10003715c5ea0005602a00157003504850011d0be03d00421000e73db0018a17c03b0015100006405000c8425000e9072023001730034c53700171,
0x36803742367037683690371a36603791001b36f3001ab7bc38b0401a030007e838c0511b001a0815001bc1dc03e0084036e070dc8068286836f0740b000cf8903700740ea3b8b03ea398b8b83710742ee008b8e0392071580320001c8071190c393080590006c24700047938394092790002a322c314a22d002d52c70004b07aa334a02d0004d2290000d2d6a347532ac235a07602b00395000a736b000962daa357617700193391000a13850009b3490007f359003400b9002c93090005c619002d103a0310013b002a93db0018a17c03b0027100028425000e99643750a98c3760a9b43770a9dc3b80a37b001901980340034100079098804c8523001731510000607202300,
0x10019215c03a00360a345805d001ef3210006c,
0x10004f2dac35762990032e3590008d3190006a15803200059003553490007d139002c93090005b0ba035001bb003543410007919803400098804c8523001733d70018b3db0018a17c03b00151000062610001f425000e9072023001730034c1bd00353,
0x3a0015f0018905d0012c3e0c23783c1000ba4a2a35e83a0a35680b90006732080448520804c831b000903410007a09a03400072023005a30016a151000062a100037,
0x100149514c30c511b0019b1dc03e0052500146415000da15c03a000dc806a009b0008f05d0012c482a3ba8510805c4319000670bea3da94a30012f1585aa000ba035004a7003461bb0034119900357139003402e1000512a5002d935b001932a1000371750000705602a00157003561bd003535370017117c03b0015100006405000c8425000e9072023001730034c,
0x1001b37bc38b04792369037e836c0576a36803811001bb7423670383c36e0671a3660386436f066f3001ab88c3700601a030008b43710611b0017e158032008dc39206468a199a0590006c9083730702d000b2323002de930394073a7000b73270007507b002e5395000a731500063391000a13110005e3850009b30500056619002d103a03100,
0x10006c322c3ec805a032001df0019e15b0017a13900359336a356d1b8035000b90034f522a34d85630016e3db0018a17c03b00425000e9485001184a50012e2b5000412a50003b1980340009900162072023005a70016915100006449000f83b70018c19c5ec00460c239844080590421000e71730034c95c37508984396089b0377099d839809a043790aa2c3ba0a0be03d0009602c0019700358,
0x3700688e38f058b43710686236e058dc3920683b001ba9083730780e36c04930394077e7001b607aa337803a031003c1000ba3e30018913b003460b90015215c5ea0005602a001570035a95c37508984396089b0377099d839809a043790aa2c3ba0a0be03d004a50012e55b0016f174563002e1000512a08042819803400341000790990016209602c0019700358072023005a700169151000061730034c,
0xa35e8521001450b90007c05ea3aad34b0008e05a032004b70017915b0017a1390034035b001931bd0035b198034002b5000414a0a3ba84a50012e099001622a0804282a50003b480804a01745630009602c001970035817c03b00072023005a7001695a30016a151000061730034c,
0x800c0502a33c801f000cf0788060b40ea198b22ea398b,
0x2b001770016f07439308558a3ad690e3920705c391078e2371078ba3700789236f0786a36e07843001bc81636c067ee38b057c3001b48e439208796369049103730976e36804938394097463670407aa33c871e386035490014d500800c001f002e94270035d6f3001ab01a0300011b0018442ee008b072023009643750a98c3760a9b43770a9dc3780aa043790aa2c3ba0a5230017315100006428a198a409000cc,
0x300011b001810188068545900109174c2b680dea3ec805d001ef3210006c1790000805a0320015b0035e417002ef436a398f23d002d703c8072202d000b23a3002e728b000483a7000b72cb0004e43ee008f395000a72daa35761b803500391000a13850009b38100098359003400b9002c9619002d103a03100421000e75230017315100006,
0x36e0686436f0683f001bb88c3700681236c058b4391067ea36b0505ea3ad67c3001b48e03920755b0016f7963690490c39308077002dc175002dd76e36804938394092b70019e7463670407aa33c81dc03e003590008d71e386035490014d500800c00dc806816f3001ab3490007b01f002e9407002e801a030004270018511b001861580320052300173,
0xa198e43b0018202d0003a118030002a700041018806852b70019e419000df431000ec0dea3ec81dcc3ec805d001ef3210006c05b00360417002ef43700183421000e7072023009643750a98c3760a9b43770a9dc3780aa043790aa2c3ba0a52300173151000061390035f449000fb409000cc3b70018c19c03c0009d0035c1730034c3db0018a17c03b00,
0x1002dc2b70019e074805c81dc5f5000ba035001bb003611390035f3db0018a17c03b003b70018c19c03c00449000fb409000cc0be03d0009d0035c52300173151000061730034c,
0x32000583900515b0017e118030008b43710688a36f05468a199a019002b08dc3920686236e0502d0003a347000bc9090028883b001ba2a7000413c7000c2395000a780e36c042b6a356d3d1000be391000a17e7001b633500359619002d103a031003250006f1b8035003c1000ba3410007a3850009f3050005795c37508984376089ac397089d83780909a03400,
0x10018145900109174c2b6d05d001ef395000ac335002e405a0320015b001801180300001880611247000472c70004b2d70019d13900363a0037909a2839a093850009f1b803500a543bb0a0b8805c00dea3ec81dcc3ec8502a3bc83250006f32080448305000571785a30009a0340019b00362523001733d70018b17c03b000720230015100006460a3c98421000e72610001f1730034c3b70018c19c03c00449000fb409000cc0be03d0009d0035c,
0x1001bb81236c0583c36e067ea38b0486436f067bf001b388c37006792369038b43910676a3680305ea3ac4742367035010013871a366030dc3bb0a6f3001aba5639a0901a03000a2a37909512a3cd411b0017ea0237809552a39d6158032008e0392079da37709468a199a03c807220590006c90c373089b23960802d000b228b000483230007293439408986375083a7000b72cb0004e333002e107b002e595f00359395000a7315000632daa3576336a356d1b803500391000a1351000823110005e3850009b30500056359003400b9002c9619002d103a03100449000fb409000cc2b5000412a50003b96037509988396099b43770a9dc3780aa043790aa2c3ba0a,
0x8068901a030004270012f11b001804a70017a158032000590006c322a345807aa33680988046838080760362c3ed83a2c3ee81b85f5000de03e001df0019e5a30016a0be03d005630016e2a0804282b5000412a50003b,
0x10014505e03a0005aa326d15f0018d3a5000b3522c34d809a0340019b00366139003654a0c3da82b50004155b0016f2a0804282a50003b1745630009602c00197003645630016e3db0018a17c03b000720230015100006460a3c98421000e72610001f1730034c3b70018c19c03c0009d0035c0be03d00,
0x1000e141f000f243ee008f40c8068342c8068b1980340001a030000988044811b0018107aa3368178c33680dea3ed6322a35681b80350038100098359003400b9002c903a0310055b0016f,
0x1002b019b0019e347000bc1dcc3ed63c7000c23590008d3d1000be3c1000b83490007b619002cf01a0300011b0017615803200,
0x394079323730795c3750890a39206984396088de371069b0377098b6370069d83780988e38f05a003790986236e05a2839a0983b001baa543bb0a80e36c0407aa336809602c000dea3ed67e7001b638100098197003683590034003a0310013b003694e0c3db82b5002db4590010b2e1000512b10003f3a30018e55b0016f0590034a419000dc2a10003715c5ea001750000705602a00157003670be03d003d70018b3db0018a17c03b00072023001510000619c03c00460a3c9809d0035c421000e72610001f1730034c,
0x100184118030004288068a0188068b0de03e0042ee008b158032001dee000f198034000590006c23d002d70990006f3230007202d0004d32700075333002e107b002e507602b0031500063177001932daa35761b8035003110005e30500056359003400b9002c9619002d103a031003db0018a,
0x8068901a030004270018511b00186158032000590006c07aa33c8322c3ec8501001390de03e001df002fc52300173,
0x2b00075000711770019332b000763590008f0990006f3190006a327002e33090005b,
0x10032b09b003553210006c,
0x10036c198034001b8035000990006f0b90036d327002e30590036e1390036b3370019533b0019417c03b00421000e707202300151000062610001f1730034c19c03c0009d0035c1bd0036a,
0x30000190007b11b0018034b0008d1580320013900340,
0x100180159002e4336a356d119002cf3250006f0b88055061b0007709aa3458342c23583210006c05b003702610001f2b5000412a50003b0720230013900340,
0x10008d3490007c0590033c0ba035001bb00371362c3ed8460a3c982610001f5630016e,
0x10032a397000b711b001a13a5000b31b85ac001785a30009a0340019b0019e1dd00372139003402b50004135b001932a50003b1745630009602c001970036f17c03b00421000e7072023001730034c3b70018c19c03c0009d0035c1bd0036a,
0x1001811b803500179002e60b90036d3370019533b0019431500349118030000190007b34b0008d35b00193,
0xc336817b00181381000991b8035000b90008809602c00197003744590010b419000dc0bea3db84e3001763a2a3069118030003a6a326d0190007b2b5002db1390034034b0008d158032002e1000512a5002d92b10003f35b001930590034a2a1000371750000705602a00157003731bd0036a3b70018c460a3c9819c03c0009d0035c2610001f072023001730034c17c03b00421000e7,
0xc38e5395000a75910015c391000a13850009b619002d103a0310061d002d0,
0x1001784d4c38b51790006e2d50004b323002b92c48073101e038004d10013461d002d030500057,
0x805c0503002bd0bb000ad463001803150006515803200305000571190032a,
0x1000a73850009d391000a138100097,
0xa35693a70018d0b8805c015002200503002bd0510001d4630011126300023429000ea2290000d2a5002da07602b00177001de61b0037915c03a00325002de05d001ef3210006c05b0037826b0002b46b0011227aa3b9e47b0017d1190032a3970018f19c03c0009d003773050005709a0340019b0018317c03b00441000f445900105449000f701e03800451000fd435002ef415000d8405000ca411000d261d002d0139003765970016b11f00375,
0x1000ae3150027c396a3ae5520a3bc819b0017c05d001ef3210006c179002d305aa32e561b0015c584c38e13850009e592a30e5580c35e0019002b5500805c01dc5f5003810009a0ba035001bb0037a139003765970016b48100113495001264910011e61d002d011f003750be03d00,
0x35001bae008b0b88054842ca198b198034001580320007602b0002c80148098804480590006c1770016f322a3bc8558c31d6500320c055100150619002d103a0310052300173,
0xa356d335002e42b5002dd15b00180177001de119002cf61a320c00b8805c03b70018c502a3bc819c03c003250006f3208044809d0037709a0340019b0018345900105449000f701e03800451000fd435002ef415000d8405000ca411000d261d002d011f00375,
0x340019b00179098804484b4a2bad322a3bc8074805c8500805c00ba035001bb0037d1390037c52300173460c239815100006072023001730037b425002ea421000e7441000f440d000d0409000cb45900105449000f701e03800451000fd495001264910011e435002ef415000d8405000ca411000d261d002d011f003750be03d00,
0x1000bc345002b019b001793c7000c201b000a94b4a2bad3d1000be3c1000b8391000a1075001106190031c46b0011247b0017d1190032a,
0x1002cd1dc5f5001bb0037f139003763970018f5970016b3d70018b17c03b0045900105449000f701e03800451000fd495001264910011e435002ef415000d8405000ca411000d261d002d011f003750be03d0056b0016d09602c0019c5ec001970037e,
0x100150552c31d6619002d145900105449000f701e03800451000fd61d002d0,
0x1000b73950037f3a5000b31b85ac0009a0340019b00366139003814a0c3da855b0016f2a08042817456300460c23982610001f1510000607202300173003803b70018c19c5ec0009602c001970037e421000e73d70018b17c03b00441000f445900105449000f701e03800451000fd495001264910011e435002ef415000d8405000ca411000d261d002d011f003750be03d00,
0x1001811785a300118030001730016b0190013c594c38e550b00144395003795110013e5910015c619001de1b8035000b9001433050005751ac34d609a0340019b001794b4a3bad2b5002db139003812b10003f55b0016f2a1000371750000705602a00157003820be03d0045900105449000f701e03800451000fd495001264910011e61d002d011f00375,
0xc38e5395003795910015c61d002d0,
0x1001ef05e03a0015f0019705b002e333700195,
0x1000071570038519c03c001500220009c807110510001d3250006f2470004726300023073000242c70004b26b0002b2290000d2d6c38b527aa3b9e07602b004d70017847b0017d177001de179002d3119002cf61b003843050005709a0340019b001834d10013445900105449000f701e03800451000fd435002ef415000d8405000ca411000d261d002d01bd003831390037611f00375,
0x1002d92a0806282a70004107a033002b6a3bad17b0017c4b700179,
0x10019715c03a0005d001455230027c1500220005100062325002de3210006c3050005709a03400,
0x2a001570038805480544313000a505b000ab317000ae393000a93970018f19c03c0009c8071101880631247000472c70004b2d6c38b54d700178179002d3385000a061b003843050005709a0340019b003870ba035001bb0038617c03b0001e038004d100134495001264910011e61d002d01bd00383139003765970016b11f00375,
0x10005603aa31d655b0016f3070038455100150175002dd619002d32b6a3bad17b0017c4b70017945900105449000f701e03800451000fd495001264910011e61d002d0139003765970016b,
0x10017d4790031c119002cf,
0x5ac001bb0038b61b003843050005709a0340019b0038a09602c00197003895970016b45900105449000f701e03800451000fd61d002d011f00375,
0x10016f17500007559003811570037c425002ea421000e740d000d0409000cb45900105449000f701e03800451000fd61d002d0,
0x100007157003851770018119c03c001180300009c8071101880611247000472c70004b2d6c38b54d7001783250006f1785a30009a0340019b001834d10013445900105449000f701e03800451000fd435002ef415000d8405000ca411000d261d002d01bd003831390038d15100006072023001730038c11f00375,
0x3c0019f0038509c80711325002df247000470190014d2c70004b54aa33da2d70019d56b0016d1dd002871780330015402a00982375070788062805500037468a199a95a374072a3002d902d0003a93239306320805482a700041076a2bad2b6a3bad17c03b00449000f7495001264910011e435002ef415000d8405000ca411000d261d002d01bd00383460c2398421000e7441000f4906392058da371058b23700588a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371b001ad01e038001390038d15100006072023001730038c11f003750ba035001bb0038e,
0x805443130006305602a0031700075157003853370019519c03c0009c80711247000472c70004b2d6c38b54d7001783250006f305000571785a30009a0340019b001794b50038f0ba035001bb0038e1390038d01e038004d10013461d002d011f003751bd0038307202300151000061730038c,
0x100159582a3be86190038b3a0804681b85ac0009a0340019b001794b4a3bad139003812b50004155b0016f2a50003b1745630009602c00197003905a30016a15100006072023001730038c49500126459001054910011e451000fd449000f761d002d001e0380011f00375,
0x2b00074393061770033e930374074b500131958395074a5002f398437608906372064a0c3da8431000eb9ac377083db0018a8de39105421000e69d43980817d0000905e03a00a003790915f00189a2839a093e080778a543bb0a0dea3ec54950012a415000d848500119405000c8315000633110005e8b23700588a36f0586236e0583b001ba80e36c047e7001b648100116516c3de539500379619002d13050005603a031005970016b2a080728419000dd409000cc0be03d00411000d307f00391,
0xc31d655b0016f551001501745eb0061d002d417f0018f4590010b19c03c0009d00392419000dd409000cc0be03d00411000d307f0039139500379619002d13050005603a03100,
0x80758363001920dea3ec515d000095170017517f0019335900340315000633110005e619002d13050005603a03100415000d8405000c8411000d307f00391,
0x807580dea3ee5362c315a49500124269000234910011f2290000d07602b0017700394415000d826080718405000c8411000d307f003915970016b39500379619002d13050005603a0310036b0009637b0019035900340,
0x3e001dee000f0dc8074823d002d7322a194a02d000b232b000763a7000b733b001943b70018c07f00391395003793050005603a03100319000683110005e619002d13090005c,
0xa39c603c8075a5110013e0dea3ec561d002d451b001745170017517f0019317500007415000d815700395405000c809e03c0019f0039636b0009637b001901bd00393411000d307f0039135900340315000633050005603a03100319000683110005e619002d13090005c,
0x10015a03f002fa5870015f5d1001635910015c61d002d417f0018a3d9002c90ba035001bb00397619002d103a031005970016b,
0xc33783c1000b83e300189619002d315c03a0017b0017c05d000e64950012a423002e8415000d82e080738427002a9405000c8411000d307f00391139003980be03d00,
0x1002e2337000b60190007b3b1000b534b0008933100072391000a1351000823110005e35ac3ed6619001de55b0016f,
0x1001821190032a439000f0431000eb3970018f429000ea4208058817c5eb0007602b001770039a3a080768320807480de03e001df0019e3b70018c4590010b19c03c00419000dd409000cc411000d32b5002db2b10003f2a0807280be03d0007f00391,
0x1000b83c2c3378619002d33e30018917b0018815c5ea0017500007415000d8157003992e080738405000c809f0039b0be03d00411000d307f0039113900398,
0x100077342c3358619002d3,
0x8058807602b000bf00129177001884970017c,
0x1000372a30005005602a002e2c3378157001923c1000b83610039d619002d317b0039e3e30018915c03a0005d000e6071000e9423000eb427000ef433002ec415000d826080718405000c8411000d307f0039143700183139003981bd0039c,
0x10019917d000ed31900068433002ed3090005a01c8074901b002e23270007433100072411000d332080748,
0x1000f701f000d944b001054170018845b001de179002d361b0005e313003a0411000d343700183,
0x100056307002de03aa314e32700074,
0x2200153001980510001d263003550990032b,
0x100007157003a315c03a0005c8074c05b00073333003a2239000122290000d07602b00177003a1320807480de03e001df002fc3370019533b00194451000ff19c03c0009d0039f1bd0039c411000d307f0039113900398,
0x10014451b001745110013f1745ab0007a0330017b0017c4950012a415000d8405000c809e03c0019f0019e2b5002db2b10003f5090013d2a0807281dc5f5000be03d00411000d307f003910ba03500,
0x10017c178c33d8495001245410014b4910011e460c3b9861d002d417f001933590008a31900068351000823110005e,
0x3a0015f0019b05d001ef1dc2c60705aa32c6158c32c6419000dd61f0011e2e0807385090013d409000cc493001240bf001294970017c179002d3119002cf61b003a651b001743090005b0ba035001bd003a51bb003a41390039826080718415000d8405000c8411000d307f003915630016e,
0x1001244970017c4910011f1785ab0007602b00,
0x10008a35b001933510008217cc3ba9619002d34a70013117b0017c4850011c495001292a5002d9319000670bd001432a1000374b700179,
0x10033a17d002d419d000f661f000f3443003a715402a00055003a951b00174175003a8415000d8405000c8411000d307f003910ba035001bd003a51bb003a413900398,
0x1002f0436a2bad49500123415000d80750007148500117405000c732b0007603ea39c6319000685110013e3110005e3090005b4910011e61d002d4,
0x1003a33210006c,
0x807490dea3ec6419000dd409000cb01f001254970017c179002d361b003ab411000d34b7001794910011e61d002d4,
0x2b001770017407500071519003ad32b00076327002e33190006a059003ac15d0000917f0033a07f003913090005b0ba0350033b001943370019519c03c0009d003aa1bd003a51bb003a413900398,
0x1003ad327002e351b00174319000670590034a17f0034b1750000705602a00157003ae3370019533b0019419c03c0009d003aa1bd003a50ba035001bb003a41390039807f00391,
0x1001893e08077815cc3ac40dea3ec551300142415000d85050013b500804c0405000c8411000d307f003913150006330500057,
0xc31d655b0016f551001501745eb0061d002d417f0018f4590010b19c03c0009d003b0419000dd409000cc516c3de50be03d00411000d307f003915970016b3110005e39500379619002d130500057,
0x10013e61d002d45130014217f0019351700175175000075050013b15700395619002d1359003401bd003b109a0340019b003af,
0x10001a257002d8244806112770002e01a0300027ee001f11b0017e1b803500155000070b9002c917700174468a199a3db002fa518a39c6449000f703d0015a1dc03e001580320001ea38e55870015f460a2398271000270dc807480590006c23d002d75d1001635910015c5110013f0710006f322a194a02d000b2421000e861d002d407b002e53270007532b000763a7000b717f0018f3370019533b001943b70018c441000f519c03c0009d003b21bd003b13150006331900068395003793110005e3090005c619002d103a0310007f003915970016b3050005709a0340019b003af,
0x3a0015f0019b05d001ef1dc2c60715402a0061f000fd0550034a4530010619d0010c119002cf,
0x1001ef05e03a0015402a0015f0019b054805c41dc5f5000ba035001bb001de459003b4119002cf61b0005e05aa32c5158c32c551300142313003b051700175139003b3419000dd409000cc5050013b09a0340019b003af2e0807380be03d00415000d8405000c8411000d307f00391,
0x100160515003b05910015d3110005f07f00391,
0x100141052022005170014915300173524a33c9520a33c8079003b6425002e8420805881550000707602b00177003b55050013b500804c0405000c85970016b5370017109a0340019b003af0be03d00,
0x10013c01ea38e501a0300050b00144590c3de411b001815110013f178c336d07aa336d39500379391000a1619001de2b5002db2b10003f2a0807280be03d00,
0x2200050804441530018e312a3ac415c03a00,
0x1001ef15402a0005f003b93a0a33680790013f05aa32c65130014405500143500805c05090013d3810009a0ba035001bb003b851b001745970016b3050005709a0340019b003af2a0807284590010b419000dd409000cc0be03d00411000d307f003913b70018c19c03c0009d003b7,
0x1000a73850009f391002bc0b8805c852300173150022000510001d262a3c984630011146b0011247b0017d19c03c00449000fb4590010b419000dd409000cc411000d307f00391429000ea420805881190032a61b0037930500057,
0x10027c520805c8317000ae0ba035001bb003bb3970018f17c5eb001550000707602b00177003ba19c03c0009d003b70be03d0009a0340019b003af,
0x3a0005d001ef15f00192,
0xa2378071001623c1000ba096a2c780b8805443e300189312a3ac415c03a0005d001c53a1000b105602a00157003bd360a33585a7001690790013f1500220005aa32c5513001420510014126080718500804c05050013b415000d8405000c8411000d307f00391,
0x3a0005d000e615f00192423002e8360a3358426a33c90790015d1550000707602b00527001495930016017700175515003be5050013b26080718405000c807f003915970016b5370017109a034003410007a19b003af1bd003bc,
0x35000b90005b1bb0018030aa39c21180300003d000c70190013c01f000d9407000d8460c3b9850b00144416a3ec517f0019a260806185110013f500803c031500065158032000dc8074807b0006d0590006c3230032b411000d307f003913050005709a0340019b003af139003b31bd003bc19c03c00441000f509d003bf5170017551b00174,
0x30000190013c01f000d911b0017650b00144416a3ec54e0a23b85110013f0dc807484a0c3ba807b002e0323002de0710006f4c1001324810011331500065327002e31580320061d002d40590034a17f0034b2a10003705602a00157003c051b0017451700175411000d307f003913050005709a0340019b003af139003b33370019519c03c0009d003bf1bd003bc,
0x10001a257002d8244806112770002e01a0300027ee001f11b001a01b803500271000271dc03e002790002c23d002d60b880548070804480dc80748239000123230032b2290000d1550000707602b00177003c119c03c0009d003bf1bd003bc09a0340019b003af07f00391,
0x807683a3002e70dea3ee53a7000b7395003793850009b30500056619002d103a03100,
0xc3da8420806884a3002f307a033000de03e004a70013117b0017c1df0019e4b7001792b5002db2b10003f2a080728139003c33b70018c0be03d005970016b07f00391,
0xc34d6519003b8458a22960510015e305000571b85ac0009a0340019b003c44950012a415000d848500118405000c85970016b449000f809602c003b70018c19c5ec00419000dd409000cc0be03d00411000d307f0039155b0016f,
0xc3ed61df0019e3590008b138031000390005635100082307003b8619001de3b70018c2b5002db2b10003f2a0807280be03d0007f0039155b0016f,
0xa336d39500379305000560790013f619002d103a031005130014413b002cd5090013d1dc5f5000ba035001bb003c63b70018c19c5ec002b5002db2b10003f2a0807280be03d0007f00391,
0x10039a3a080768320807481b85f5000de03e000be03d00,
0x1003b109aa34d613b0019e519003c75970016b2b5002db2b10003f2a08072855b0016f1dd003c84590010b09d003c5419000dd409000cc0be03d00411000d33b70018c19c5ec00197003c207f00391,
0x1003b83050005751ac34d61b85ac0009a0340055b0016f,
0x1002d417f0034561f001501570016d552c31d6619002d1569003c913b0019e199003ca1dd003c84590010b09d003c555b0016f5970016b3b70018c19c5ec00197003c2419000dd409000cc411000d32b5002db2b10003f2a0807280be03d0007f00391,
0x10015505f00109052a229605a0320045b0011215b0017e47b0017d1b8035001190032a0b9001573970018f5630016e56b0016d4690011017c5eb001550000707602b00177003cb419000dd449000f8409000cc19c5ec000be03d00411000d307f0039109602c00197003c2,
0xa3ee50dc8075849500123363001924910011e15d0000961d002d43950037917f001933050005635900340619002d103a0310007f00391,
0xa30e50190005a590a3de430b003a6391000a15110013f619002d307a0330017b0017c495001295970016b441000f626080718415000d8405000c809e03c00411000d3,
0x3a0005d000e615f00192423003173610039d1590000817b00181118030000190005a30b003a6619001de441000f626080718415000d8405000c845900105449000f80bf003ce139003cd4850011809e03c005970016b5630016e1bd003cc09602c00197003c245100100411000d307f00391,
0xa2aa5055001524970017c179002d361b003a63090005b0ba035001bb003cf0bf003ce139003cd5630016e5970016b1bd003cc55b0016f441000f6260807184850011809602c00197003c2415000d8405000c809e03c00411000d307f00391,
0x10013c01aa30e501ea38e550b00144495001235910015c5110013e4910011e61d002d43950037951ac3cd617f001933050005635900340619002d103a0310055b0016f,
0x1000b83c2c3378619002d317b0017c3e3001894950012715c03a0005d0012c4a3002f34a7003462e0c2c382a1000371505620005602a00157003d02608071807f00391139003d14850011809e03c0009602c00197003c21bd003cc5970016b,
0x1000db02f0002a41b0010c27b001a045b001de119002cf271000262608071809e03c00,
0x8061a07a0330026b0002b17b001a127b001a0118030000190007b03b0008b34b0008935b0019317d002d461f0015c35100082619003d35930015f5850015b1dc5f4001b85ac0009a0340019b003d209e03c0007f003915970016b09602c00197003c21bd003cc,
0x10007b01b000a934b000893970018f35b001931bd003cc19d003d435100082391000a1,
0x10005a01aa30e54950012330b003a65910015c4910011e441000f361d002d417f003d526080718415000d8405000c8411000d307f003915630016e139003cd4850011809602c00197003c21bd003cc5970016b,
0x35001bb001de0b90015245900104056a2aa50bf001294970017c179002d361b003d6139003cd5970016b1bd003cc55b0016f4850011809602c00197003c2415000d8405000c8411000d307f00391,
0x10015a03f0010703a031005870015f45ac31d613b0017a5910015c55100150451000fd4a4c3ba961d002d417f003d55970016b55b0016f,
0x10012705d0012c4970017c4a30017b179002d3139002d1119002cf61b003d8158032002a5002d90590034a2a1000371505620005602a00157003d719d003d44850011809602c00197003c2,
0x1002d461f0015c17f003d5,
0x3a0005d000e615f00192422a23984408069036080758463001800de03e00159000ac1df001a13970018f07f0039119d003d41b85ac003850009c071001625a700169150022000510015e119002cf179002d361b003da5930015f5850015b09a0340019b003d9139003cd4850011809602c00197003c21bd003cc5970016b,
0xc32e515b0018049500123460a23984910011e441000f3421000e861d002d417f003db139003cd1bd003cc485001181b85ac00071001625a700169150022000510015e119002cf61b003da5930015f5850015b09a0340019b003d909602c00197003c25970016b,
0x100129496a32e50bd001040590034a05602a00157003dc45b001de61b003da5930015f5850015b1b85ac0009a0340019b003d9415000d8405000c8411000d307f003915970016b09602c00197003c219d003d4,
0xa39c203d0015a3090005c03a03100,
0xa2ba8074805184a3001302630039d4b3002f417b0017c4b700179,
0x80518076a2b6d2630039d335002e6,
0x1001811b803500179003e00b90005b395000a9315000641180300030aa39c2459001070190014d03d0011701f0012548700123497003df139003de50b0014454b0015351b0015436300192500320c0551001505110013e4910011e481001135870015f421000e815d0000961d002d4591003da17f003d5391000a13110005e5970016b09602c00197003c21bd003cc55b0016f3b70018c19d003d4451000ff09d003dd411000d307f00391,
0x100121493001250bd000f801d000f7,
0x10018d150022003a4a2b6905100092074805583850009e36300192324807490188068515c03a0001f001254170012405d000e6490806a44230033c0de03e0005b0008d1df0019f35b001931bd003cc19d003d45630016e3810009a3490007c0ba035001bb001de45900105449003e24970017c179002d3139002d1451000ff09d003dd411000d307f0039161b003e109602c00197003c2,
0x10008d0590033c35ac3ed61df0019e2b5002dc0748055836300192421000e815d0000917f003e33490007c0ba035001bb001de45900105449003e24970017c179002d3139002d161b003e109602c00197003c21bd003cc55b0016f19d003d4451000ff09d003dd411000d307f003915630016e,
0x300011b001810190014d45900105179003e054b00153449000f7363001925510015001ea38e515d0000961d002d43150006339500379591003da17f003d53110005e5970016b09602c001bd003cc55b0016f3b70018c19d003d4451000ff09d003dd411000d307f003911b85ac00197003c23050005709a0340019b003e4,
0xa235807080468363001923a3003b915c03a00512a30c505c80744516a2ae531300069584a38e1038806960550034a3210006c580c3ee0501001390de03e0005b000ab31b000901df001a13970018f35b001935970016b1bd003cc19d003d43410007a380804603850009c119002cf4810011403f00107415000d901d000f701880611247000472c70004b2d6a3cb5495003e244b0010545b001de1b85ac00451000ff09602c00197003c2411000d307f0039109d003dd4d700178179002d3139002d161b003e509a0340019b003e4,
0xa235832080748071000b30dea3ee53a7000b7,
0x80518076a2b693a70018d262c3458325002de150022003210006c051000a605b000ab397003e73630019215d0000917f003e6495003e244b0010545b001de61b003e53850009c305000571b85ac003410007a09a0340019b003e45970016b09602c00197003c21bd003cc3b70018c19d003d4451000ff09d003dd411000d307f00391,
0x300011b0017b0190014d138c31d654b0015301f0011a4a0c3ba845900107551001504810011303d0011761d002d4487003d817f003d555b0016f451000ff09d003dd411000d307f0039115056200197003c22a5002d92a100037158032000590034a05602a00157003e819d003d4,
0xc35681bb001de3a30018e4590010515c03a0032080748449003e205d0012c0de03e004970017c4a30017b1df0019e179002d3139002d1119002cf61b003e909602c00451000ff09d003dd411000d307f0039115056200197003c2158032000590034a19d003d42b5002db2b10003f2a10003705602a00157003e8,
0x300011b001760190014d139003de01ea38e55870015f,
0x10010445b001de0bea3de461b003da593003eb50b001444e0c3bb854b0015351b001544c100132550a3cd461d002d45110013f500803c017f0018f2e10005007aa3369395000ab391000a3071000b33850009c38080460351000861b85ac0009a0340019b003ea3a6a326d2b5002db31100060158032002a5002d92b10003f0590034a2a10003705602a00157003e809d003dd3b70018c19d003d455b0016f07f003915970016b09602c00197003c2,
0x807580dea3ee5362c315a3950037936b00096305000563590034003a03100,
0x10007b01aa30e534b000895910015d35ac335e07a0330017b0017c139003ed49500123485001185970016b4910011f2790002b2690002135100082,
0x36904795001b476e368047c038b05746367047ec36c0671e38603815001bc6f3001ab84036e0701a0300086836f0711b0017d89037007478a199e8b837107459001058e03720702d000b2449000f7470c3b9c908393071b8035003a7000b701ea38e517f0018f5910015d934394080b9000943950037907aa335e36b00096305000563590034003a031005970016b9603950998c3b60a37b001901bd003cc27100026260805182790002b2690002107602b00177003ec09602c00197003c2451000ff411000d307f003913b70018c19c03c00,
0x10005709aa345e30700063339003a2317002e1337000b63b1000b5331000723a0c2b68320807480de03e001df0019e139003ef3b70018c19c03c0009d003ee07f0039137b001901bd003cc2b5002dd239000122290000d2790002b2690002107602b00177003ec09602c00197003c23110005e38100097391000a1,
0xc3c98462a33d8421000e60790015d05ea3ae55930015f540c3cd05850015b500804c009e03c0026080518,
0x10001a257002d8244806112770002e01a0300027ee001f11b00176158032001dc03e00139003ef0590006c0dc8074909d0015b3230007201ea38e55870015f4e0a23b84c100132071000b332700075333002e15910015d4a0c3ba861d002d43a7000b7336c2b6d07aa336d17f0018f3b70018c19d003f13950037931500063305000571b85ac0009a0340019b003f0341000773110005e5970016b1bd003cc2a1000392b5002dd480803a007f003915630016e15500007271000262608051809602c00197003c223d002d6239000122290000d07602b00177003ec,
0x1001a01dc5f4001b85ac0019b0017c495001234850011809e03c0009602c00,
0x22001530018e051000a63a0a356809aa34580b8805583630019215c03a0005d000e639700283422a3c9817cc3b9c0bd00110462a199a472a199e46b00112155000072a1000392710002626080518320807480de03e0045900105449003e2411000d3451000fd09d00118487001234970017c02d0012b49b001374d10013461c2c6071df0019e2b5002dd19d003f3139002d12790002b2690002109602c004910011f1bd003cc197003c24db00177119002cf179002d361b003f207602b00177003ec07f00391,
0x3a0005d0014515f00192522a3cd805aa326d360805583a4c35690ba035001bb0017d479003f409d00118324807494870012301f001250de03e004970017c1df0019e2a5002da2b5002dd5630016e155000073b70018c19d003f3179002d3139002d1119002cf61b003f22790002b2690002109602c004910011f07602b00177003ec07f003911bd003cc197003c2,
0x392068de39105072a23988b3001bf421000e605aa326d05e03a003a4c2b69462c3ed815f0019290839307325002de360c345893437408440806903208074895c395080de03e00988396091df001a03850009c9b43b70a305000571b85ac0009a0340019b003f53b70018c19d003f3179002d3139002d1119002cf61b003f22790002b5630016e26900021260805184910011f2b5002dd1550000707602b00177003ec1bd003cc09602c00197003c207f00391,
0xe001f1bc03d001dc03e0027d0002e0bc805880dc8068823d002d7422c3c9802d0012b07602b00462c2bb81b9003a849b001371770016f4e300176198034004db002f8558a31d61190005909900057039000565d100163551001503070038415900008619002d307a0330017b001784d4c38b52d50004c2550001a275000292710002624480711264807192608071809e03c00139003765970016b4c1001324d100134415000d8405000ca411000d345900105449000f701e03800451000fd61d002d0,
0x3e000dc806891df0019e426c2ba92b5002dd1770016f558a31d601b00058039000565510015030700384619002d307a033004a70013117b0017c4b700179139003765970016b48500119405000ca4810011345900105449000f701e03800451000fd495001264910011e61d002d019d003f711f003f607f00391,
0x2a0005480544157003883130006305b002e3317002e53370019519d003f70ba03500325002e00790013f512a30c5517001751945ac001bb001de45900105449000f701e03800451000fd01880611247000472c70004b2d6c38b54d700178179002d361b00384139003765970016b4d10013461d002d0415000d8405000ca11f003f6411000d307f003913050005709a0340019b003f8,
0x2200051000621530018d316a3ac515c03a0005d001ef504c38c13a4a336905aa32c615402a00500805c02a4807295090013d055001430be03d001bf003f90790013f512a30c551700175385000a01945ac000ba0350051ac34d61bb001de55b0016f415000d8405000ca419000dd409000cb411000d345900105449000f701e03800451000fd19d003f707f0039101880611247000472c70004b2d6c38b54d700178179002d361b0038430500057139003765970016b4d10013461d002d011f003f609a0340019b003f8,
0x3a0005d0014515f0018d522a3cd815002200360a33583a4a336905b000a3051000a6260805183850009c380804603410007a09c8071101e038002a5002da5630016e15500007393000a9396a336d2b5002dd0790015d07602b00177003fa592a30e5495001264910011e3b70018c19d003f707f0039101880611247000472c70004b2d6c38b54d700178179002d361b0038430500057139003765970016b4d10013461d002d011f003f609a0340019b003f8,
0x10013d0bb000a450aa32c631100060,
0x35000b8805c81bb0017d522a3cd8478a239e360a2358070392068de371068b63900505b003fc908393079343740895c39508988376099b03970951aa33ce9dc3780a439000f1a043790a429000eaa2c3ba0a3210006d,
0x10006205202200317002e515300385337001951bc03d000bd003fd53b0017019402c00095003fb393000a9325002e0396a336d5630016e0790015d2b5002dd1550000707602b00177003fa592a30e509c8071101880611247000472c70004b2d6c38b54d700178179002d3119002cf61b00384305000573410007a09a0340019b003f83b70018c19d003f788a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a36803495001267423670345900105419000dd4d1001344910011e451000fd71b001ad449000f7409000cb1390037661d002d001e0380011f003f65970016b411000d307f00391,
0x5ea0015f001891570034e3e0c23781b8035003c1000b83a1003680b9002c9619002d113b001794b5001314a5002f34590010c4a0c3da8419000dd2a080728409000cc4950012a4850011d1945ec000be03d0042080488072023003db0018a17c5e300173003fe415000d8405000c809e03c00411000d307f00391,
0xa2aa50550034649700131485001184a50012e07202300151000064b700179,
0x1000893490007d3510008234100077,
0x10006a0590035531b0008f098804c85230017307202300151000062610001f173003fe,
0x100149515003b05250014609b0008f0bea3da92a5002d931080544319000674a7003462a10003705602a00157004023090005b0ba035001bb001835370017119402c00095004001390034035b001931bd003ff1510000617c5e300435000ef425000e907202300173003fe415000d8405000c809e03c00411000d307f00391,
0x1003520be03d004a0c3da81bf003be2a1000375170014905602a00537001711570017319402c0052500146520804c8095001623410007a09a034005a700169151000064208048807202300173003fe,
0x371068dc392068b6370069083930788e36f069343940886636e0607aa33c983f001bb5050013a81238c0403ea398f43ee008f1b8035007e7001b60b9002c903a0310013b001794b5002f423d002d64b0c2bac4950012423900012527001724910011f2290000d194563001550000707602b0017700403199004049603950998c3760a431000eb435000ef9b43770a415000d83db0018a42080488425000e99dc3b80a405000c817c5e30009e03c00411000d307f003910720230015100006173003fe,
0xa336d079001513950037930500056552c31d6619002d103a0310013b0019e1dd003c82b5002db459001062b10003f419000dd2a080728409000cc0be03d00411000d3451000fe07202300173003fe07f003913b70018c55b0016f,
0x36f0688c3700686636e068b43710683f001bb8dc3920681238c049083730703ea39d6930394075510015107aa336d395003797e7001b63050005635900340619002d103a031002b50004195c3950813b004002a50003b9883960907202300173003fe415000d8405000c8411000d307f003919b43770a9dc3b80a,
0xe002f2bca2b2f1dc03e0029d000350dc8074823d002d728d00030322a194a02d000b2288806220750007132ac235a3a7000b70ba0350036b000963490007d3950037934100077305000561bb00396359003403090005c619002d103a0310007f00391173003fe3b70018c19d0040537b00190,
0x10015455100150519003ab61d002d417f001933590040155b0016f3090005b,
0xa2ba8481001130750007161d002d432b000764a30017b17f0036d3190006a1580320007202300151000063090005b,
0x2a000550034a1570036e,
0x10040b05b0040a119002cf61b004090ba035001bb001834b700179139004083370019533b0019419402c0009500407435000ef415000d842080488425000e9405000c8411000d307f00391072023002610001f173003fe3b70018c55b0016f1bd0040619d00405,
0x1001933590034917d002f0317002e1415000d93310007301c80749320807480de03e001df002fc43700183411000d307f0039113900408327002e30590040b2610001f173003fe337001951bd0040619d00405,
0x10040a421000e8119002cf17f0036d61b004090ba035001bb0040d4b7001790590040b139004083370019533b00194411000d307f00391072023002610001f173003fe1bd0040619d00405,
0x367037403680371a36603768369036f3001ab791001b301a030007bc38b0411b001a07e838c051b803500815001bc0b88062a84036e072ab0004486836f072bb00045890370072bee002f8b8371071dc03e008e0392070dc8074a90c373082790002a23d002d703ea39d69343940802d000b25510015007aa336d3a7000b761d002d432b000763950037933ac235e17f00193319000683110005e30500056359003403090005c619002d103a03100271000283b70018c55b0016f37b001901bd0040619d004059603950998c3b60a07f003912b5000412a50003b2b10003f2a08042809602c001970040e07202300173003fe,
0xa195e3590040102d001033090005a45b0039a01b002e23a0a3568336a356d07202300331000723110005e37100095360c235834100077173003fe320807480de03e0007f0039135100082,
0xc235e35900401339004093090005b411000d307f00391173003fe37b001901bd0040619d004054b7001791390040f,
0x1004101b8035000b9004113b70018c37b001901bd004062a0804281df0019e1390040f2b5000412a50003b09602c001970040e07202300173003fe19d00405,
0x2a001570019205500088360a34580baa3568098804683a30018e15c03a0005d000e635b00193423002e817d002f0427000ef436a3dad415000d9405000c70bd000f801d000f703f0010744b00105411000d3151000062610001f451000fe1bd004062a0804284b700179320807480de03e001df0019e1390040f2b5000412a50003b09602c001970040e07202300173003fe19d0040507f00391,
0x1000e64230037205e03a0015402a0015f0018e055000883a0c35680ba035001bb0018135ac3ed645900413179002d3119002cf61b00412320807480de03e001df0019e1390040f2b5000412a0804282a50003b09602c001970040e09d0040c07f003910720230015100006173003fe3b70018c19d0040555b0016f,
0x10040135aa3ed63090005b459001060baa3568419000dd0dc807682a080728409000cc0be03d001bf0019519402c00095000b33a3002e7335000743a7000b73850009d3310007239500379381000973110005e411000d3451000fe07f003913b70018c305000573250006f3208044807202300173003fe,
0x1001ef05e03a0015402a0005aa326d15f0018e055001433a4c35693a0c35681945ac000ba035001bb0018151ac34d62b5002db459001062a5002d92b10003f419000dd2a080728409000cc411000d315100006451000fe07f003913b70018c1785a3003250006f3208044807202300173003fe119002cf61b0041509a0340019b0041455b0016f19d00405,
0x3a0005c8074415f001923130006815402a0031b000900550034a35b0009605aa325e368a315a30880742038806920de03e001df001a02790002a2690002202d0010303f0010744b0010545b001de2610001f27100028451000fe07f00391360c23583410007a3208044807202300173003fe119002cf61b0041509a0340019b0041455b0016f19d0040537b001901bc03d000bd00416,
0x1002e30590040b337001951945ac001bb004171bc03d000bd004163250006f09a0340019b00414072023002610001f173003fe19d00405,
0x10035e03a031001580320003c8072213b0019e0590006c28b000341dc03e00323002de02d000af29aa35660dc80769326c2b6939b000c5319000683590040107aa336d3a7000b73850009f3d1000be3110005e3090005a3950032a30500059619002cf01a0300001ea388f11b0018243ee008f1b803500439000f1419000dd3db0018a0b8805c8429000ea42080588409000cc17c5eb000be03d00411000d307f003913b70018c19d004052b5002dd52300173155000071945630015100006173003fe23d002d6239000122290000d07602b0017700418,
0x1003a233100072320807480de03e00311000601df0019e33b001940590040b13900408337001951bd0041907f003912610001f19d004052b5002dd19456300173003fe239000122290000d07602b0017700418,
0x1000b7395003bb3a4a35691b8035000b8805c80be03d001bf003853250006f09d0040409a0340019b0041a52300173194563002a5002da1550000707602b00177004183b70018c19d004050720230015100006173003fe,
0x1002d361b0015017b00178553001531390038161d002d0,
0xa33d8078394085630016e936393071550000707602b001770016f5590041c90a392068de371068b63700688e36f0686636e0683f001bb81236c057ea36b057c3001b47963690476e368047463670471e386035490014d5410014c6f3001ab01b002994d4c38b596039509455001022d50004c98c3760a444c38912550001a460c3c989b43770a24480711420804889dc3b80a09e03c002610001f451000fe4408039007202300173003fe07f0039101e038004d10013461d002d011f0041b,
0x2c000950003b197001952a6c3369335002e63a7000b717b00181395000a931500064118030003850009b0190014d03aa31d654b0015355100150391000a13110005e619001de61d002d045900105449000f701e0380011f0041b451000fe07202300173003fe07f003913b70018c19d0041d55b0016f,
0x36b057e836c057c3001b4811001bb7963690483c36e0676e3680486436f067463670488c3900671e386038b8371076f3001ab8e03920701b002df90c393083210006c077002dc05b0008d2b70019e35aa3ed61dc03e00349000800dc807490990006f45900105449000f701e03800451000fe07202300173003fe1390038155b0016f11f0041b3090005b938374099603950998c3760a9b43770a9dc3780aa043b90a0ba035001bb0041e1bd0040619d0041d07f00391,
0x100072310805443210006c05602a0005b002e333300074157003853370019515100006173003fe19d0041d,
0x392078e23910690c373088b63900505e03a009343740805aa326d15f0018d95c395083a4c35692b500041988396092a50003b09602c00197004203250041f9b43770a9dc3780aa043b90a0ba035001bb0041e1bd0040607f003910720230015100006173003fe88a36f0586236e0583b001ba80e36c047e636b047bf001b37923690376a368037423670371b001ad01e0380011f0041b3b70018c19d0041d,
0xe008f43d002f11b803500439000f10b8805c8429000ea41d000e140d000d0419000dd409000cb01e0380011f0041b411000d307f0039107602b005230017315500007194563001770042115100006173003fe,
0x1002c93db002fb0ba03500559003811bae000f13b0019e1dc03e000dc80749327003851bc03d000bd0042223d002d6239000122290000d194563002b5002dd1550000707602b001770042107f0039115100006173003fe01e0380011f0041b19d0041d,
0x3a0005d001ef15f0018d15402a0005aa32c63a4c3569055001435090013d2a4807290be03d001bf004201945ac000ba035001bb001de61b0041551ac34d655b0016f15100006419000dd409000cb411000d345900105449000f701e0380011f0041b451000fe07f0039119d0041d3250006f09a0340019b0042307202300173003fe,
0x3a0015f0018d05c8074d3a4a3569336a356d0dea3ec80b8805c8420805880be03d001bf0038552300173194563002b5002dd2a5002da1550000707602b0017700424320804483250006f09a0340019b004233b70018c19d0041d01e0380011f0041b1510000607202300173003fe07f00391,
0x390013f00425,
0x1002d213f00425,
0x1000ce13f00425,
0x10024113f00425,
0x10024513f00425,
0x1000c703f00426,
0x10011403f00426,
0x10011703f00426,
0x1001b803f00426,
0x1000d261d00427,
0x1000f361d00427,
0x1000fd61d00427,
0x10011e61d00427,
0x10013261d00427,
0x10013461d00427,
0x1000dd4110042f40900428,
0x1000d84110042f4050042b,
0x100123491004324850042d,
0x1001ba80f0042e,
0x36e0583b00438,
0x36f0586300439,
0x3700588b0043a,
0x371058b30043b,
0x230017300175071000e9514a30c5427000ef0190005a4370018330b004015110013e13900340619001de35b001f34150043661d00427459004294490042a13f00425,
0x10040135b001df619002cf11b0020b13f00425,
0x10043e3090005b0ba035001bb0043d1945ec000be03d0055b0016f09e03c00,
0x10016b594a30e5171004000190005a09602c0030b004015910015c139003401970043d619001de35b001f3495004374150043661d00427459004294490042a13f00425,
0x10040135b001df13f00425,
0x3a0005d001ef15f0019105aa324e368a345a33aa345e098804c85230017337b00190,
0x2c001970044211c0380015402a0001c807110550003732900071247000472a2a3da8076a2ba926900022239000132c70004b2790002a42080488425000e902d0012d4a3001302d6c3cb509500400271000282610001f15100006072023004a7001314b3002f44d7001781730017c4b700179179002d3139002d161b004410bd0043e3090005b0ba035001bb004401bd0043f09e03c0055b0016f4850042d03f00426491004324950043741500436,
0x1000442b10003f2a88072a2a08072803f00426,
0x36e07843001bc86836f0781638c05890370077ea38b048b8371077bf001b38e0392077923690390c3730876a3680393439408742367039603950971b001ad98c3b60a01e0380009602c0011f001a0196e000f1bc03d000bd0044407ea3b8e2790002d2bb000450720230007a0330043ac239e23d002d7239000132bee002f1730016b17b0018147b0017d02d0012d1dc03e00594a30e5118030004a7001310dc807420190005a03b0008b4b70017930b004015910015c3510008213900340619001de35b001f319d0044303f0042641900435459004294950043761d004274490042a13f00425,
0x2a00055000881570019135b001931bc03d000bd0043e3090005b55b0016f,
0x377099d8378099b239608a003990998639507a2c37a0a95a37407a543bb0a932373070dea3ed490a39206351000848de37106058390068b63700688e36f0686636e0683f001bb81238c047e636b047bf001b37923690376a368037423670371b001ad01e0380011f004468b8371078e03920790c3730815c03a0093437408368a335a05d000e695c3950807900151422a3da817cc3ba907ea3ba92a0804282a50003b340805503490007c988396090bd0043e9b43770a9dc3780aa043b90a072023004a3001304b3002f4269000222610001f1730017c02d0012d4a7001314b700179139002d1552a31d60388062228b000482cac39b24cb001364db00177179002d3119002cf61b004413090005b0ba035001bb0044555b0016f4510043103f004264850042d4590042913f004254c1004334d1004344950043749100432,
0x3a0005d001ef15f0019615402a000550006705b0007331aa334e328a334a3210006d079001512288070a3090005b33b0019403f00426,
0x3a0005d001ef15f0019615402a003290007105500037076a2ba805b0036d2a2a3ba8421000e717c03b0007d00448332a314e33b001944810042c,
0x3680476c3690474636704795001b471e386037c036b056f3001ab7e838c0501aa304b815001bc32ee004b84036e0715c03a0086836f0705d001ef8903900703f00426,
0x10014c01b00064542a32d43110006045100431,
0x2a0005438f061570044a8903900705b0044b8bc371088e43920891037309317002e5328a334a9383740922c8070b07900151960395092288070a86636e0683f001bb81238c047e636b047bf001b37923690376a368037423670371b001ad03f00426,
0x10044a8bc3710805b0044b8e43920822d002d5317002e515402a0032900071910393092290000d0788062805500037076a2ba82a2a3ba8421000e707d0044c01e0380011f00449336a314f33ee004f19402c0009500447552a31d60388062228b0004823d002d72390001393c3740a2cac39b202d0012d4a3001309643750a4cb0013615100006072023004a7001314b3002f498c3760a4db001771730017c4b7001799b43770a179002d3139002d1119002cf1bc03d009dc3780a61b004410bd0043ea043b90a3090005b0ba035001bb0044519d0044355b0016f4810042c459004294c10043313f0042503f00426491004324d10043449500437,
0xa30e55970016b5910015c1705a300619001de17b001811b803500118030000b90005b0190005a19b0044d4950043761d0042745900429,
0x100448332a314e239000122288070a552a31d6038806322cac39b24cb001364db00177179002d3119002cf0ba0350009a0340033b001941945ac001bb001de61b0044119b0044d1bc03d000bd0043e3090044e55b0016f072023001510000603f004264590042913f004254c1004334d100434,
0x10019615c03a003290007105d001ef076a2bb815402a004e3001760550006705b0008d1590008e31b0009035b00193460a3b9817c03b0007d0044f2610001f15100006349000811bc03d000bd0043e119002cf139002d10ba035001945ac001bb001de61b004413090044e55b0016f19b0044d4c1004334410043045900429,
0x3a0015f0019605d001ef1500220015402a0005080444055000673130006805aa324e31aa334e328a334a239000120790013f2288070a512a31c6038806322cac39b24cb001364db00177179002d3119002cf0ba0350009a0340051ac34d633b001941945ac001bb001de61b0044119b0044d1bc03d000bd0043e3090044e55b0016f03f00426459004294190043513f004254c1004334d100434,
0x390068b83710788e36f068e03920786636e0690c3730883f001bb9343740881238c0495c375087e636b04984376087bf001b39ac3970879236903073000509d83780976b001b02a100038a003990902ea194a07500071a2c37a0a32b00196a543bb0a15c03a000dea3ec82e2a3bb805d001ef52300173150022004e30017615402a003210006c050804441590008e0550006705b0006a3130006835b0019331b00339421000e717c03b0007d004511710045009a03400349000811bc03d000bd0043e119002cf139002d10ba035001945ac001bb001de61b004413090044e55b0016f19b0044d03f004264c10043345900429,
0x10044a15402a001500220005500067051000628bc3710831aa334e317000758e43720805aa324f33aa304f336a314f90c3730832ca314b23d00016325002e093437408328a334a2390001222c8070b0790013f95c395082288070a30500057512a31c6038806322cac39b24cb001364db00177119002cf51ac34d6988376099b0397099dc3780aa043b90a0ba0350033ee004f1945ac001bb001de1bc03d000bd0043e01e0380001880611246c389111f0045244700102457001354d700178179002d3139002d161b004413090044e55b0016f09a0340019b0044d03f00426451004314d10043444100430459004294190043513f004254c100433,
0x32000583900615b001768b8371074e0a2bb88e0392070743930790c37308119002cf139002d190a392068de371068b6370064c100433,
0x2a001570016e05500067560a3ed831aa3ec60dc3bb0aa5637a0aa2e39909a02378099da397089ae376089863750895e3740893700454360c345832080448460c23982610001f0720230009a0340051ac34d619b0044d0ba035001bb001de61b004413090044e55b0016f88e36f0686636e0683f001bb81238c047e636b047bf001b37923690376a368037423670371b001ad01e0380011f00452421000e707d00453419004354410043003f0042645900429,
0x3740895c37508936373089843760890e392079ac39708073000509d8378092a100036a003990902ea194ba2c37a0a32ee004ba543bb0a15c03a000dea3ec805d001ef5230017315402a002e2a3bb88e237107325002de054805444e300176150022008ba390063210006c31300063159000660510006205b0044b3170006b31ee004717100455421000e717c03b0007d0045388e36f0686636e0683f001bb81238c047e636b047bf001b37923690376a368037423670371b001ad01e0380011f004521bc03d000bd0043e139002d11945ac00552a31d630d0005d038806322cac39b24cb001364db00177179002d3119002cf0ba035001bb001de61b004413090044e55b0016f3050005709a0340019b0044d4c10043303f004264590042913f004254d100434,
0x10019115c03a0015402a0005c39106055000678e03720731b000909083730735aa335e93037407368a335a2790002b958395072688071a0790013f34900081984376089ac397089d839809a043b90a8b63900505aa32c4500804c0512a31c6038806322cac39b24cb001364db00177119002cf0ba035001bb001de09a0340051ac34d619b0044d37b0019011c0380001c80711247000472c70004b2d6c3cb54d700178179002d3139002d161b0044109e03c0019f004561bc03d000bd0043e3090044e55b0016f03f004264950043788b0043a4110042f459004294190043513f004254c1004334d100434,
0x1000b105602a003a2a3be8157002b907d004575a30016a3210006c1500220005aa32c4580c35e0050804c4500804c009e03c0019f00456512a31c6038806322cac39b24cb001361945ac000ba035004db001771bb001de179002d3119002cf61b004413090044e3050005751ac34d609a0340019b0044d55b0016f4110042f4810042c419004354c10043313f004254d10043445900429,
0x2b0017700458,
0x10000717700458,
0x1002da17700458,
0x1002dd17700458,
0x10000d07700459,
0x10016e1550045a,
0x1000122290045d,
0x1002d52290045d,
0x1002d62390045f,
0xa3ee50dc80742395000ab30b0006a4950043703f00426,
0x100177179002d3119002cf,
0x394079323930695c3950807ea3bc83208044890639205522c23d8072023009883760907b002f51730016b9b0397095950015f09a034005850015a19b0017903b002f8139002f95d1001635910015c500320c05410014b619004634b5002f44d8c39b64b0c2bac2d90004f9dc3780a431000eb29900034a043790a4208058828880722a2c3ba0a077004598db0043c5630045e03f0042661d00427495004374d10043413f0042517700458491004324110042f,
0x3d000bd00464,
0x3a0005d000e615f00196422c3ec83288074a320807480de03e005230017315100006194563001550045a1bd0046503f0042617700458,
0x10001a257002d8244806112770002e01a0300009a0340027ee001f11b001a019ae000f1dd0046627100028194563002790002d23d004611bd004652390045f17700458,
0x3a0005d000e615ee004b422c398a32c8074b42b000f10de03e0043b002f11dee000f43ee008f151000061945630001e0380041d000e140d000d011f004671550045a1bd0046513f004252290045d03f004264190043523d004614090042817700458,
0x38c057ea38b04815001bc03aa314f84036e07335002e386836f0705839006890370078b8371078e03920790c39308938374099603950998c3760a3250006f9b43b70a09a0340019b0046888e36f0686636e0683f001bb81238c047e636b047bf001b37923690376a368037423670371b001ad01e0380011f004670720230033ee004f1945630003f0042623d00461077004591bd0046517700458,
0x10038d11f0036b13b0017a336a356d19803400158032003b7002f6098804480590006c594c30e5322a3bc85910015c500320c0619002cf11b0017d478a3b9e4a4a3ba917c03b0007d00469523001732790002d1945630015100006072023001b8035001550045a1bd004652b50045c4950043761d00427459004292a50045b4850042d2390045f17700458,
0x10034013b0017c35aa335e1780330049500437,
0x10005709b0008f35ac335e17b0017c307000633190006913803100316c3ec50390015a1df001a0517001605870015f118c30e55910015d3110005f07b0046b5970016b37b00190495004374150043603f004261bd0046507700459,
0x3a0005d000e615f00196422c3ec83288074a32080748523001730de03e00150022001dee000f0510001d19402c00263000230950002126b0002b27b0046c1550045a1bd0046503f0042623d004612290045d07700459,
0x36f078903700786a36e078b837107843001bc8e03720781638c05908393077ea36b05934394087c3001b4960395097963690498c3b60a76e3680409602c0074636704196e000f71e386031dc03e006f3001ab0dc8068801aa30e5423000eb5910015d432c2bac07a033004b3002f417b0017c4b7001791390037601e0380011f0046d5970016b03f004260770045923d004611bd00465495004374110042f1770045849100432,
0x1001b67e438c0403aa315a811001bb36b0019183c36e0615c03a0086436f0605c39106360c345888c390068b6390053210006c8b83710703f004261550045a1bd0046588b0043a,
0x8074a32ac345a0dea3ee536aa325e395000ab0590046f8e037207908393079343740895c395082790002b9883960926080518269000219b43b70a09a0340037b0019003f0042649500437077004591bd00465,
0xa314b039001b632ee004b7e438c0415002200811001bb05038e0583c36e0622d004601550045a1bd0046503f0042683b00438,
0x1001a0118030001dc03e000190007b0dc8074a34aa335a32ac345a078394082790002c26900024936393070703920790a372078e2371078ba3900688e36f068670047136b0019115c03a00325002de05d001ef3210006c3050005790c39308938374099603950998c3760a9b43b70a09a034001bd0046503f004262390045f2290045d077004591550045a,
0x8074a0dea3ee532aa324e395000ab0590047233b0019419402c000950047003f00426495004372390045f1bd00465,
0x1000a3392a3ee4058390060dc3bb0a8b837107a5637a0a8e037207a2e3790a90839307a063780a934374089de3970995c395089b239608988396099b43b70a9863950795a3740793239306906372068de371068b6370064910043207700459,
0xa314b03838b0432ee004b7e838c0515002200815001bc05038e0684036e0786836f0715c03a008903900705d001ef05b0046231aa334e33aa304f33ee004f19402c000950047488e36f06325002e086636e060790015d83f001bb592a30e581238c04018806117e636b04246c38917bf001b344700102792369034570013576a368034d70017874236703179002d371b001ad61b003841390037601e0380011f004738bc371088e43720890c39308938374099603950998c3760a3850009f9b43b70a3050005709a0340019b0046e1b803500381000995970016b1710046a22d004601550045a1bd0046503f004262390045f23d00461077004594950043744100430451004314d100434,
0x10015f5910015c5850015a619002d103a0310061d0042703f00426,
0x10017d118c30e5478a3b9e5910015c2790002b6190038b26900021495004374590042961d0042707700459,
0x1002b8393000a7396a3ee550100138421000e73850009f3050005709a0340019b00179139004764b4a3bad19402c000950047707d004755970016b1710046a1b8035001550045a495004372b50045c,
0xa335a0783940826900024936393070703920790a372078e2371078ba3900688e36f068670047136b0019115c03a00325002de05d001ef3210006c90c39308938374092290045d077004591550045a1bd00465,
0x8069101a03000447002f211b001804608069807aa334e4670017f31900462158032000590047933b00194139004763050005796037509988376099b0397099dc3780aa043790aa2c37a0aa543bb0a1550045a2390045f1bd00465,
0x10044a05aa324f1500220032ca304b0510001d01880691328a194a263000234470010202d0004d3208044826aa3b9a45700135072a239e46b001122dac39b64d70017847b0017d4db00463179002d3119002cf61b0038401e0380011f0047a8bc371088e43720890c393089383740996037509988376099b0397099dc3780aa043790a34900081a2c37a0a30880742a543bb0a0df0047833ee004f19402c00095004773850009f3050005709a0340019b0017913900476438a3b8e4b4a3bad07d004755970016b1710046a1b80350022d004601550045a1bd0046523d004612290045d45100431077004594490042a4d1004344590042913f0042503f00426419004352390045f2b50045c49500437,
0x10004c2d6c3cb52550001a4d7002f7244807115d10016301ea388f619002d111b0018243ee008f13b0017919803400439000f14b4a3dad098804c8428c398a435000ef5230017342080488425000e91945630015100006072023001b80350009e03c0019f0047b4950043761d0042723d00461419004350bd004642b50045c13f004252290045d415004361550045a17700458,
0x10015c592c30e5619002cf61d0042749500437,
0x5f4001df001a019b0046c2790002b11d003f72688071a1b80350009e03c0019f0047b1190047d5970016b1710047c1bd0046503f00426,
0x804c0503002bd09a0340019402c004630011119b0017909500477428a3b8a4b4a3bad07d0047e46b0011247b0017d1190047d139004765970016b1710047c09e03c0019f0047b1b8035001550045a44100430409004282290045d2b50045c4950043745900429,
0x10005b0bb0047f,
0x3b90a0bb0047f,
0x80548077004590bb0047f,
0x100071077004590bb0047f,
0x3780aa0500481,
0x3770a9dd00484,
0x3760a9b500485,
0x3750a98d00486,
0x3740a96500487,
0x393090770045993d00488,
0x1001ef05e03a0005aa324e15f0019633b0019415100006194563001550045a2390045f329004831bd0046517700458,
0xa304b019001ab32ea324f6f0386030590044a01e0380011f0048a71c367047443680476c36904795001b47c036b057e838c05815001bc84036e0786836f07890370078b83710733ee004f8e0392071945630015100006072023008bc371088e4372083290048322d0046023d004611550045a1bd0046503f0042617700458,
0x1003a81bb0046e139004765970016b1710048b90c39308938374099603950941500436177004580770045998d00486,
0x1004703850009c09a03400,
0xa324e0590047933b0019419402c000950048d5970016b1710048b90c393089383740996039509349000813050005709a0340019b0048c2390045f329004831bd00465309004800770045998d00486,
0x1004743808046009602c00196e004f33ca324f0583900688e36f0686636e0683f001bb81238c047e636b047bf001b37923690332ca304b592a30e576a36803019001ab742367036f03860371b001ad01e0380011f0048e71c367047443680476c36904795001b47c036b057e838c05815001bc84036e0786836f07890370078b8371078e037207908393079343740895c39508988376099b03970909a0340019b0048c5970016b1710048b90c3930893837409960395091bd0046523d0046103f004263290048322d0046049500437077004599dd0048498d00486,
0xa304b32ea324f018800c00590044a502a3bc88bc3710801e038005230017333ee004f8e43920811f0048a19456300151000060720230007d0048f3290048322d0046023d004611550045a1bd00465321004829110048917700458,
0x1004771b85ac0009602c0019b00387139004765970016b07d0048f17100490495004370bb0047f,
0xa324e0590047933b00194349000813050005796037509988376099b03970909a0340019b00387139004765970016b07d0048f17100490195004912390045f329004831bd004659dd00484495004370bb0047f30900480,
0x22001530044a0510006205b002e331700075336a314f038806322cac39b24cb001364db0046361b0038401e0380011f0049233ee004f195004918bc371088e43720890c39308938374099603750998837609325002de9b0397093050005709a0340019b00387139004765970016b1710049007d0048f22d00460329004831550045a1bd0046523d004610bb0047f4c10043313f004254d10043407700459321004829dd0048449500437,
0x3c0019f00493,
0x39809a050048109f00494,
0x377099d900495,
0x376099b100496,
0x10046c1b9003a81990048d1390047611d003f75970016b1705630009602c002790002b2688071a415004361770045819f0049303f0042609f00494,
0x10047613b00179597002f5198034004b4a3dad07839407098804c8435000ef9323930652300173425000e990639205151000060720230095c39508195004980bd004642b50045c09f0049441500436077004591550045a8db0043c98900497,
0x10046c1b9003a82790002b2688071a11d003f7139004765970016b17100499415004361770045819f0049303f0042609f00494,
0xa325e0590046f368c345a19b0049a37b0019011d003f7171004998e03720790839307934374082790002b95c39508260807182688071a329004831bd0046519f00493077004599890049709f0049403f00426,
0xa3bad495004372b50045c07d0049b,
0x340019b00179098804c81390038d5230017311f004421bd00465329004832390045f1550045a07d0049b09f004944b50049c,
0x10049d2790002d269000251945630015100006072023002390045f2290045d17700458,
0x10016b1710049e,
0x1004765970049f,
0x100387495004371710049e07d0049b0bb0047f139004a0,
0x340019b004a1,
0x10005709b004a2,
0x804c009f0049409b004a2,
0x1002b909f004943210048207d0049b09b004a21550045a305004a3,
0xc34d019b004a144100430501004a4,
0x2c00197004a5,
0xa3bd85630045e07d0049b541004a6,
0x80558077004590bb0047f097004a7363004a8]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem resolution83 :
    runProof (pairBase 3 true) .empty 1 transcript83 = (0,0) := by
  decide +kernel

end PairProof

/- All labelled opposite projections follow by kernel-checked resolution. -/
namespace Assignment61

theorem allPairSlots61 (k : Nat) (large : Bool) (hk : k = 3 ∨ k = 4) :
    pairSlots61 k large := by
  by_contra bad
  obtain ⟨_,ok⟩ := SlotProof.pairSound k large hk bad
  rcases hk with rfl|rfl <;> cases large
  · exact PairProof.refute _ ok _ PairProof.resolution73
  · exact PairProof.refute _ ok _ PairProof.resolution83
  · exact PairProof.refute _ ok _ PairProof.resolution74
  exact PairProof.refute _ ok _ PairProof.resolution84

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

/- Transferring a solution on eight labelled vertices to the exterior of a pair. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {J R : SimpleGraph (Fin n)} {N B U : f n} {D : Finset (f n)}

def induced (G : SimpleGraph (Fin n)) (N : f n) (e : Fin 8 → Fin n) : SimpleGraph (Fin 8) where
  Adj i j := e i ∈ N ∧ e j ∈ N ∧ G.Adj (e i) (e j)
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

def inv (e : Fin 8 → Fin n) (S : f n) : Finset (Fin 8) := univ.filter (fun i => e i ∈ S)

@[simp] lemma mem_inv (e : Fin 8 → Fin n) (S : f n) (i : Fin 8) :
    i ∈ inv e S ↔ e i ∈ S := by simp [inv]

lemma pull_size (e : Fin 8 → Fin n) (inj : Function.Injective e)
    (sur : ∀ x ∈ N, ∃ i, e i = x) (T : f n) (sub : T ⊆ N) :
    (inv e T).card = T.card := by
  have eq : (inv e T).image e = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_inv e T i).mp hi
    intro hx
    obtain ⟨i,rfl⟩ := sur x (sub hx)
    exact mem_image.mpr ⟨i,(mem_inv e T i).mpr hx,rfl⟩
  exact (card_image_of_injective _ inj).symm.trans (congrArg _ eq)

lemma lift (h : Data J R N B U D) {k : Nat}
    (e : Fin 8 → Fin n) (inj : Function.Injective e) (sur : ∀ x ∈ N, ∃ i, e i = x)
    (early : ∀ i : Fin 8, e i ∈ B ↔ i.val < k)
    (pattern : ∀ i : Fin 8, i.val < k → (e i ∈ U ↔ i.val ≤ 1))
    (S : Finset (Fin 8)) (safe : Free (induced R N e) S)
    (changeAt : ∃ i : Fin 8, i.val < k ∧ ¬ (i ∈ S ↔ i.val ≤ 1))
    (hit : ∀ T : Finset (Fin 8), 2 ≤ T.card → (induced J N e).IsClique (T : Set (Fin 8)) →
        (∀ a : Fin 8, ∃ b ∈ T, ¬ (induced J N e).Adj a b) →
        (∃ i ∈ T, k ≤ i.val) → (inv e U ∩ T).Nonempty →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, (induced R N e).Adj a b) : False := by
  let P := S.image e ∩ N
  have works : Works R N D P := by
    refine ⟨inter_subset_right,?_,?_⟩
    · intro a ha b hb
      obtain ⟨ma,an⟩ := mem_inter.mp ha
      obtain ⟨mb,bn⟩ := mem_inter.mp hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ma
      obtain ⟨j,hj,rfl⟩ := mem_image.mp mb
      exact fun r => safe i hi j hj ⟨an,bn,r⟩
    intro T hT
    obtain ⟨sub,two,out,cl,ext,ind⟩ := h.masks T hT
    have sz : 2 ≤ (inv e T).card := (pull_size e inj sur T sub).symm ▸ two
    have c : (induced J N e).IsClique (inv e T : Set (Fin 8)) := by
      intro i hi j hj ne
      have a := (mem_inv e T i).mp hi
      have b := (mem_inv e T j).mp hj
      exact ⟨sub a,sub b,cl a b (inj.ne ne)⟩
    obtain ⟨z,hz⟩ := h.good.2.2 T hT
    obtain ⟨zt,zu⟩ := mem_inter.mp hz
    obtain ⟨u,rfl⟩ := sur z (sub zt)
    have m (i : Fin 8) : ∃ j ∈ inv e T, ¬ (induced J N e).Adj i j := by
      by_cases inside : e i ∈ N
      · obtain ⟨b,hb,nb⟩ := ext (e i) inside
        obtain ⟨j,rfl⟩ := sur b (sub hb)
        exact ⟨j,(mem_inv _ _ _).mpr hb,fun r => nb r.2.2⟩
      exact ⟨u,(mem_inv _ _ _).mpr zt,fun r => inside r.1⟩
    obtain ⟨x,xt,xb⟩ := not_subset.mp out
    obtain ⟨p,rfl⟩ := sur x (sub xt)
    have late := le_of_not_gt (fun g => xb ((early p).mpr g))
    rcases hit (inv e T) sz c m ⟨p,(mem_inv _ _ _).mpr xt,late⟩
        ⟨u,mem_inter.mpr ⟨(mem_inv _ _ _).mpr zu,(mem_inv _ _ _).mpr zt⟩⟩ with
      ⟨a,ha⟩|⟨a,ha,b,hb,ab⟩
    · obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have mt := (mem_inv e T a).mp ta
      exact ⟨e a,mem_inter.mpr ⟨mt,mem_inter.mpr ⟨mem_image_of_mem _ sa,sub mt⟩⟩⟩
    exact (ind _ ((mem_inv _ _ _).mp ha) _ ((mem_inv _ _ _).mp hb) ab.2.2).elim
  obtain ⟨i,small,changed⟩ := changeAt
  have ib := (early i).mpr small
  have eq : e i ∈ P ∩ B ↔ e i ∈ U ∩ B := by rw [h.rigid P works]
  apply changed
  rw [← pattern i small]
  simpa [P,ib,h.bn ib,mem_image,inj.eq_iff] using eq

end Lateral151

/- Counting edges and padding by a single isolate. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {J R : SimpleGraph (Fin n)} {N B U : f n} {D : Finset (f n)}

lemma cap (e : Fin 8 → Fin n) (inj : Function.Injective e)
    (sur : ∀ x ∈ N, ∃ i, e i = x) (all : ∀ i, e i ∈ N) (k : ℕ)
    (small : (∑ y ∈ N, (N.filter (J.Adj y)).card) + 2*k ≤ 27) :
    (induced J N e).edgeFinset.card + k ≤ 13 := by
  let H := induced J N e
  have ext : univ.image e = N := by
    ext x
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨i,rfl⟩; exact all i,sur x⟩
  have deg (i : Fin 8) : H.degree i = (N.filter (J.Adj (e i))).card := by
    have eq : H.neighborFinset i = inv e (N.filter (J.Adj (e i))) := by
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp [H,induced,all]
    rw [← H.card_neighborFinset_eq_degree,eq,pull_size e inj sur _ (filter_subset _ _)]
  have count := H.sum_degrees_eq_twice_card_edges
  simp_rw [deg] at count
  have eq : (∑ y ∈ N, (N.filter (J.Adj y)).card) =
      ∑ i, (N.filter (J.Adj (e i))).card := by
    conv_lhs => arg 1; rw [← ext]
    exact sum_image (f := fun y => (N.filter (J.Adj y)).card) inj.injOn
  change H.edgeFinset.card + k ≤ 13
  omega

lemma localRule (h : Data J R N B U D) {k : Nat} {large : Bool}
    (slots : Assignment61.pairSlots61 k large)
    (e : Fin 8 → Fin n) (inj : Function.Injective e) (sur : ∀ x ∈ N, ∃ i, e i = x)
    (late : large = false → e 7 ∉ N)
    (big : large = true → (∀ i, e i ∈ N) ∧ (∑ y ∈ N, (N.filter (J.Adj y)).card) + 2*k ≤ 27)
    (early : ∀ i : Fin 8, e i ∈ B ↔ i.val < k)
    (pattern : ∀ i : Fin 8, i.val < k → (e i ∈ U ↔ i.val ≤ 1))
    (internal : ∀ i j : Fin 8, i.val < j.val → j.val < k →
      ((J.Adj (e i) (e j) ↔ i.val = 0 ∧ (j.val = 1 ∨ (k = 4 ∧ j.val = 2 ∧ R.Adj (e i) (e j)))) ∧
        (R.Adj (e i) (e j) → i.val = 0 ∧ k = 4 ∧ j.val = 2)))
    (link : let a := Fin.ofNat 8 (k-1); let b := Fin.ofNat 8 k
      R.Adj (e a) (e b) ∧ e a ∈ N ∧ e b ∈ U)
    (priv : ∀ i : Fin 8, i.val < 2 →
      let t := Fin.ofNat 8 (k+1+i.val)
      e i ∈ N ∧ e t ∈ N ∧ J.Adj (e i) (e t) ∧ ¬ R.Adj (e i) (e t) ∧
        ¬ J.Adj (e (Fin.ofNat 8 (1-i.val))) (e t) ∧ e t ∉ U) : False := by
  let H := induced J N e
  let F := induced R N e
  have sub : F ≤ H := fun _ _ a => ⟨a.1,a.2.1,h.sub a.2.2⟩
  have tf : F.CliqueFree 3 := by
    intro T tri
    obtain ⟨i,j,k,_,_,_,eq⟩ := card_eq_three.mp (F.isNClique_iff.mp tri).2
    rw [eq] at tri
    obtain ⟨ab,ac,bc⟩ := is3Clique_triple_iff.mp tri
    exact h.tf _ (is3Clique_triple_iff.mpr ⟨ab.2.2,ac.2.2,bc.2.2⟩)
  have free : Free F (inv e U) := fun i hi j hj r =>
    h.good.2.1 _ ((mem_inv _ _ _).mp hi) _ ((mem_inv _ _ _).mp hj) r.2.2
  suffices ∃ S : Finset (Fin 8), Free F S ∧
      (∃ i : Fin 8, i.val < k ∧ ¬ (i ∈ S ↔ i.val ≤ 1)) ∧
      ∀ T : Finset (Fin 8), 2 ≤ T.card → H.IsClique (T : Set (Fin 8)) →
        (∀ a : Fin 8, ∃ b ∈ T, ¬ H.Adj a b) →
        (∃ i ∈ T, k ≤ i.val) → (inv e U ∩ T).Nonempty →
        (S ∩ T).Nonempty ∨ ∃ a ∈ T, ∃ b ∈ T, F.Adj a b by
    obtain ⟨S,safe,diff,hit⟩ := this
    exact lift h e inj sur early pattern S safe diff hit
  refine slots H F (inv e U) sub tf free ?_ ?_ ?_ ?_ ?_ ?_
  · intro i small
    exact (mem_inv e U i).trans (pattern i small)
  · intro i j ij sm
    have hi := h.bn ((early i).mpr (ij.trans sm))
    have hj := h.bn ((early j).mpr sm)
    simpa [H,F,induced,hi,hj] using internal i j ij sm
  · exact ⟨⟨link.2.1,h.good.1 link.2.2,link.1⟩,(mem_inv _ _ _).mpr link.2.2⟩
  · intro i hi
    obtain ⟨a,b,c,d,g,j⟩ := priv i hi
    exact ⟨⟨a,b,c⟩,fun r => d r.2.2,fun r => g r.2.2,fun r => j ((mem_inv _ _ _).mp r)⟩
  · exact fun sm _ r => late sm r.1
  exact fun lg => cap e inj sur (big lg).1 k (big lg).2

end Lateral151

/- Label the occupied and unused positions of a local test. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {J R : SimpleGraph (Fin n)} {N B U : f n} {D : Finset (f n)}

lemma label (N B : f n) (x : Fin n) (xout : x ∉ N) (C : f n) (sub : C ⊆ N)
    (bs : 3 ≤ B.card) (cs : C.card ≤ 7) (size : N.card = 7 ∨ N.card = 8) (eq : C.card = B.card + 3) :
    ∃ g r : Fin n, let W := if B.card = 3 then insert g (insert r C) else insert r C
      W.card = 8 ∧ N ⊆ W ∧ (N.card = 7 → r ∉ N) ∧ (N.card = 8 → W = N) := by
  let Z := if N.card = 7 then insert x N else N
  have NZ : N ⊆ Z := by unfold Z; split; exact subset_insert _ _; exact Subset.rfl
  have sz : Z.card = 8 := by
    unfold Z
    split
    · rw [card_insert_of_notMem xout]; omega
    omega
  obtain ⟨r,rz,rout,free⟩ : ∃ r ∈ Z, r ∉ C ∧ (N.card = 7 → r ∉ N) := by
    by_cases seven : N.card = 7
    · exact ⟨x,by simp [Z,seven],fun z => xout (sub z),fun _ => xout⟩
    obtain ⟨r,hr⟩ := exists_mem_notMem_of_card_lt_card (show C.card < Z.card by omega)
    exact ⟨r,hr.1,hr.2,fun h => (seven h).elim⟩
  have inc : insert r C ⊆ Z := insert_subset rz (sub.trans NZ)
  have sz' : (insert r C).card = C.card + 1 := card_insert_of_notMem rout
  have back (e : N.card = 8) : Z = N := by simp [Z,e]
  by_cases three : B.card = 3
  · obtain ⟨g,hg⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert r C).card < Z.card by omega)
    have h : insert g (insert r C) = Z := eq_of_subset_of_card_le (insert_subset hg.1 inc)
      (by rw [card_insert_of_notMem hg.2]; omega)
    refine ⟨g,r,?_⟩
    simpa only [three,if_true,h] using And.intro sz (And.intro NZ (And.intro free back))
  have h : insert r C = Z := eq_of_subset_of_card_le inc (by omega)
  refine ⟨x,r,?_⟩
  simpa only [three,if_false,h] using And.intro sz (And.intro NZ (And.intro free back))

lemma indexed {W : f n} (e : Fin 8 → Fin n) (image : univ.image e = W)
    (size : W.card = 8) (sub : N ⊆ W) :
    Function.Injective e ∧ (∀ x ∈ N, ∃ i, e i = x) ∧ (∀ i, e i ∈ W) := by
  have h : Set.InjOn e (↑(univ : Finset (Fin 8)) : Set (Fin 8)) :=
    card_image_iff.mp (by rw [image,size]; simp)
  refine ⟨fun _ _ ha => h (mem_univ _) (mem_univ _) ha,?_,?_⟩
  · intro x hx
    have : x ∈ univ.image e := image.symm ▸ sub hx
    simpa using this
  intro i
  rw [← image]
  exact mem_image_of_mem e (mem_univ i)
end Lateral151

/- A pair of forced old spokes is impossible in each tested local shape. -/
namespace Lateral151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {J R : SimpleGraph (Fin n)} {N B U : f n} {D : Finset (f n)}

set_option maxHeartbeats 2000000 in
theorem noRigid (h : Data J R N B U D)
    (slots : ∀ k, k = 3 ∨ k = 4 → ∀ large, Assignment61.pairSlots61 k large)
    (x a b c t : Fin n) (xout : x ∉ N)
    (size : N.card = 7 ∨ N.card = 8)
    (cost : N.card = 8 → (∑ y ∈ N, (N.filter (J.Adj y)).card) + 2*B.card ≤ 27)
    (shape : (B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ c ∉ ({a,b,t} : f n)))
    (ab : J.Adj a b) (ac : J.Adj a c → R.Adj a c)
    (bc : c ≠ a → ¬ J.Adj b c)
    (iso : ∀ z ∈ B, ¬ J.Adj t z)
    (force : U ∩ B = {a,b}) : False := by
  have ca : a ∈ B := by rcases shape with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have cb : b ∈ B := by rcases shape with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have ct : t ∈ B := by rcases shape with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  have ta : t ≠ a := fun e => iso b cb (e.symm ▸ ab)
  have tb : t ≠ b := fun e => iso a ca (e.symm ▸ ab.symm)
  have ua : a ∈ U := (mem_inter.mp (show a ∈ U ∩ B by simp [force])).1
  have ub : b ∈ U := (mem_inter.mp (show b ∈ U ∩ B by simp [force])).1
  have nr := h.good.2.1 a ua b ub
  have ut : t ∉ U := by
    intro ht
    have z := mem_inter.mpr ⟨ht,ct⟩
    simp [force,ta,tb] at z
  have opts (z) (hz : z ∈ B) : z = a ∨ z = b ∨ (z = c ∧ c ≠ a) ∨ z = t := by
    rcases shape with ⟨eq,_⟩ | ⟨eq,ne⟩
    · simp only [eq,mem_insert,mem_singleton] at hz
      tauto
    have na : c ≠ a := fun e => ne (by simp [e])
    simpa [eq,na] using hz
  obtain ⟨m,mn,mb,mu,tm⟩ := obstruction h ct ut iso
  obtain ⟨p,pn,pb,pu,ap,rp,bp⟩ := needed h ca cb ua ub ab (by
    intro z hz e r
    rcases opts z hz with rfl|e'|⟨rfl,_⟩|rfl
    · exact (J.irrefl e).elim
    · exact e'
    · exact (r (ac e)).elim
    exact (iso _ ca e.symm).elim)
  obtain ⟨q,qn,qb,qu,bq,rq,aq⟩ := needed h cb ca ub ua ab.symm (by
    intro z hz e _
    rcases opts z hz with e'|rfl|⟨e',ne⟩|e'
    · exact e'
    · exact (J.irrefl e).elim
    · exact (bc ne (e' ▸ e)).elim
    exact (iso b cb (e' ▸ e.symm)).elim)
  have mp : m ≠ p := fun e => pu (e ▸ mu)
  have mq : m ≠ q := fun e => qu (e ▸ mu)
  have pq : p ≠ q := fun e => aq (e ▸ ap)
  let C := insert m (insert p (insert q B))
  have cs : C ⊆ N := insert_subset mn (insert_subset pn (insert_subset qn h.bn))
  have card : C.card = B.card + 3 := by
    unfold C
    rw [card_insert_of_notMem (by simp [mp,mq,mb]),card_insert_of_notMem (by simp [pq,pb]),
      card_insert_of_notMem qb]
  have low : B.card = 3 ∨ B.card = 4 := by
    rcases shape with ⟨e,_⟩|⟨e,ne⟩
    · exact .inl (card_eq_three.mpr ⟨a,b,t,ab.ne,ta.symm,tb.symm,e⟩)
    simp only [mem_insert,mem_singleton,not_or] at ne
    exact .inr (card_eq_four.mpr ⟨a,b,c,t,ab.ne,(Ne.symm ne.1),ta.symm,
      (Ne.symm ne.2.1),tb.symm,ne.2.2,e⟩)
  obtain ⟨g,r,W⟩ := label N B x xout C cs (by omega) (by omega) size card
  have all8 : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  have na := iso a ca
  have nb := iso b cb
  have at' : ¬ J.Adj a t := fun e => na e.symm
  have bt' : ¬ J.Adj b t := fun e => nb e.symm
  have rtA : ¬ R.Adj a t := fun r => at' (h.sub r)
  have rtB : ¬ R.Adj b t := fun r => bt' (h.sub r)
  rcases shape with ⟨E,_⟩ | ⟨E,ne⟩
  · have sz : B.card = 3 := card_eq_three.mpr ⟨a,b,t,ab.ne,ta.symm,tb.symm,E⟩
    simp only [sz,if_true] at W
    let e : Fin 8 → Fin n := ![a,b,t,m,p,q,g,r]
    have img : univ.image e = insert g (insert r C) := by
      rw [all8]
      ext z
      simp [C,E,e,or_left_comm,or_comm]
    obtain ⟨inj,sur,inW⟩ := indexed e img W.1 W.2.1
    let large := decide (N.card = 8)
    have early (i : Fin 8) : e i ∈ B ↔ i.val < 3 := by
      rw [show B = {e 0,e 1,e 2} from E]
      simp only [mem_insert,mem_singleton,inj.eq_iff]
      omega
    refine localRule h (slots 3 (by decide) large) e inj sur ?_ ?_ early ?_ ?_ ?_ ?_
    · intro lo
      simp [large] at lo
      exact W.2.2.1 (by omega)
    · intro lg
      have hi := of_decide_eq_true lg
      rw [W.2.2.2 hi] at inW
      exact ⟨inW,by simpa only [sz] using cost hi⟩
    · intro i hi
      have eq : e i ∈ U ∩ B ↔ e i ∈ ({e 0,e 1} : f n) := by rw [force]; rfl
      simp only [mem_inter, (early i).mpr hi, and_true,mem_insert,mem_singleton,inj.eq_iff] at eq
      rw [eq]
      omega
    · intro i j ij sm
      have pairs : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [e,ab,nr,rtA,rtB,at',bt']
    · exact ⟨tm,h.bn ct,mu⟩
    · intro i hi
      have alt : i = 0 ∨ i = 1 := by omega
      rcases alt with rfl|rfl
      · exact ⟨h.bn ca,pn,ap,rp,bp,pu⟩
      exact ⟨h.bn cb,qn,bq,rq,aq,qu⟩
  · simp only [mem_insert,mem_singleton,not_or] at ne
    have sz : B.card = 4 := card_eq_four.mpr ⟨a,b,c,t,ab.ne,(Ne.symm ne.1),ta.symm,
      (Ne.symm ne.2.1),tb.symm,ne.2.2,E⟩
    have nt : ¬ J.Adj c t := fun z => iso c (by simp [E]) z.symm
    have rtC : ¬ R.Adj c t := fun r => nt (h.sub r)
    have nbC := bc ne.1
    have rbC : ¬ R.Adj b c := fun r => nbC (h.sub r)
    have eqC : J.Adj a c ↔ R.Adj a c := ⟨ac,fun e => h.sub e⟩
    simp only [sz,show ¬ (4:ℕ) = 3 by decide,if_false] at W
    let e : Fin 8 → Fin n := ![a,b,c,t,m,p,q,r]
    have img : univ.image e = insert r C := by
      rw [all8]
      ext z
      simp [C,E,e,or_left_comm,or_comm]
    obtain ⟨inj,sur,inW⟩ := indexed e img W.1 W.2.1
    let large := decide (N.card = 8)
    have early (i : Fin 8) : e i ∈ B ↔ i.val < 4 := by
      rw [show B = {e 0,e 1,e 2,e 3} from E]
      simp only [mem_insert,mem_singleton,inj.eq_iff]
      omega
    refine localRule h (slots 4 (by decide) large) e inj sur ?_ ?_ early ?_ ?_ ?_ ?_
    · intro lo
      simp [large] at lo
      exact W.2.2.1 (by omega)
    · intro lg
      have hi := of_decide_eq_true lg
      rw [W.2.2.2 hi] at inW
      exact ⟨inW,by simpa only [sz] using cost hi⟩
    · intro i hi
      have eq : e i ∈ U ∩ B ↔ e i ∈ ({e 0,e 1} : f n) := by rw [force]; rfl
      simp only [mem_inter, (early i).mpr hi, and_true,mem_insert,mem_singleton,inj.eq_iff] at eq
      rw [eq]
      omega
    · intro i j ij sm
      have pairs : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [e,ab,nr,rtA,rtB,at',bt',nt,rtC,nbC,rbC,eqC]
    · exact ⟨tm,h.bn ct,mu⟩
    · intro i hi
      have alt : i = 0 ∨ i = 1 := by omega
      rcases alt with rfl|rfl
      · exact ⟨h.bn ca,pn,ap,rp,bp,pu⟩
      exact ⟨h.bn cb,qn,bq,rq,aq,qu⟩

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

/- Joining two compatible local choices by changing the stars at adjacent
centres. The centre edge can be kept exactly when the choices are disjoint. -/
namespace Lateral151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma oldFeasible (J R : SimpleGraph (Fin n)) (D : Finset (f n)) (x v : Fin n)
    (req : ∀ t ∈ D, J.IsBigMaximalClique t) (_sub : R ≤ J) (tf : R.CliqueFree 3)
    (hit : ∀ t ∈ D, x ∉ t → ∃ a ∈ t, ∃ b ∈ t, R.Adj a b)
    : let N := (univ.filter (J.Adj v)).erase x
      Works R N (oldMasks D R x v) (N.filter (R.Adj v)) := by
  intro N
  let U := N.filter (R.Adj v)
  have inc (t : f n) (td : t ∈ D) (vt : v ∈ t) (xt : x ∉ t) : t.erase v ⊆ N := by
    intro a ha
    obtain ⟨av,i⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun ax => xt (ax ▸ i),
      mem_filter.mpr ⟨mem_univ _,(req t td).1.1 vt i av.symm⟩⟩
  refine ⟨filter_subset _ _,?_,?_⟩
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
theorem pairForced (J R : SimpleGraph (Fin n)) (D : Finset (f n)) (x v a b c t : Fin n)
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
    ((B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ c ∉ ({a,b,t} : f n))) →
    J.Adj a b → (J.Adj a c → R.Adj a c) →
    choice {a} → (c = a → choice {b}) → (c ≠ a → choice {b,c}) →
    (c ≠ a → ¬ J.Adj a c → choice {a,t}) →
    ∀ P, Works R N (oldMasks D R x v) P → P ∩ B = {a,b} := by
  intro N N' B choice shape ab red left single both last P wp
  have ia : a ∈ B := by rcases shape with e|e <;> simp [e.1]
  have ib : b ∈ B := by rcases shape with e|e <;> simp [e.1]
  have member (w) (vw : J.Adj v w) (xw : J.Adj x w) : w ∈ B :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨xw.ne.symm,mem_filter.mpr ⟨mem_univ _,vw⟩⟩,xw⟩
  have reject (W) (hw : choice W)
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
  have pa : a ∈ P := by
    by_contra no
    exact reject _ left (.inl (by simpa using no))
  have cnot (ca : c ≠ a) : c ∉ P := by
    intro pc
    have absent : ¬J.Adj a c := fun e => wp.2.1 a pa c pc (red e)
    apply reject _ (last ca absent)
    right
    intro w hw
    rcases shape with e|e
    · exact (ca e.2).elim
    rw [e.1] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [pc]
  have pb : b ∈ P := by
    by_contra no
    by_cases ca : c = a
    · exact reject _ (single ca) (.inl (by simpa using no))
    apply reject _ (both ca)
    left
    intro w hw
    rcases mem_insert.mp hw with e|e
    · exact e.symm ▸ no
    exact (mem_singleton.mp e).symm ▸ cnot ca
  have nt : t ∉ P := by
    intro pt
    rcases shape with ⟨e,ca⟩|⟨e,no⟩
    · apply reject _ (single ca)
      right
      intro w hw
      rw [e] at hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> simp [pa,pb,pt]
    apply reject _ (both (fun ca => no (mem_insert.mpr (.inl ca))))
    right
    intro w hw
    rw [e] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [pa,pb,pt]
  apply Subset.antisymm
  · intro w hw
    obtain ⟨pw,bw⟩ := mem_inter.mp hw
    rcases shape with ⟨e,_⟩|⟨e,no⟩
    · rw [e] at bw
      simp only [mem_insert,mem_singleton] at bw ⊢
      exact bw.imp_right (fun i => i.resolve_right (fun h => nt (h ▸ pw)))
    rw [e] at bw
    simp only [mem_insert,mem_singleton] at bw ⊢
    exact bw.imp_right (fun i => i.resolve_right (fun k =>
      k.elim (fun h => cnot (fun ca => no (mem_insert.mpr (.inl ca))) (h ▸ pw))
        (fun h => nt (h ▸ pw))))
  exact insert_subset (mem_inter.mpr ⟨pa,ia⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨pb,ib⟩))

end Lateral151

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro n J V P q M size two D req x R sub tf hit stop v a b c t xv N S B ind demands choice
    shape ab ac bc iso left single both last
  let U := N.filter (R.Adj v)
  let W := Lateral151.oldMasks D R x v
  let ch := fun Y : Finset V => ∃ L, Lateral151.Works R S (Lateral151.oldMasks D R v x) L ∧ L ∩ B = Y
  have pack (Y) (h : choice Y) : ch Y := by
    obtain ⟨L,ls,fr,good,eq⟩ := h
    refine ⟨L,⟨ls,fr,?_⟩,eq⟩
    intro T hT
    obtain ⟨A,ad,xa,va,frA,ee⟩ := (Lateral151.mem_oldMasks _ _ _ _ _).mp hT
    exact good T (mem_image.mpr ⟨A,mem_filter.mpr ⟨ad,xa,va,frA⟩,ee⟩)
  have force := Lateral151.pairForced J R D x v a b c t req sub tf xv stop shape ab ac
    (pack _ left) (fun e => pack _ (single e)) (fun e => pack _ (both e))
    (fun e no => pack _ (last e no))
  have prev : Lateral151.Works R N W U := Lateral151.oldFeasible J R D x v req sub tf hit
  have eq := force _ prev
  have data : Lateral151.Data J R N B U W :=
    Lateral151.oldData J R D x v req sub tf hit xv (two v) (fun L h => (force L h).trans eq.symm)
  have xp : x ∈ P v := mem_filter.mpr ⟨mem_univ _,xv.symm⟩
  have sn : N.card = q v - 1 := card_erase_of_mem xp
  have range := size v ⟨x,xp⟩
  have small : N.card = 7 ∨ N.card = 8 := by omega
  have cost (hi : N.card = 8) : (∑ y ∈ N, (N.filter (J.Adj y)).card) + 2*B.card ≤ 27 :=
    Lateral151.oldBound J x v xv (show M v ≤ 27 by omega)
  exact Lateral151.noRigid data (fun k hk large => Assignment61.allPairSlots61 k large hk)
    x a b c t (notMem_erase _ _) small cost shape ab ac bc iso eq
