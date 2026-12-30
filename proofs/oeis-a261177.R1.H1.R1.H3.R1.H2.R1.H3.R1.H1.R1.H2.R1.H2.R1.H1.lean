import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

/- Five genuine signed and separable wages of the original Delacorte eight-grid force its near-record landmark positions. Original four-corner frame: @thehalvo and @sbkoth; numerical 137617: Pavlovsky. -/
namespace NumberedEightGrid36HighPhysicalLandmarkLocalization
section

section
namespace RealEightGridDual
open Finset
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def x (s : Cell) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
def y (s : Cell) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def mass (i : Cell) : ℤ := ∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
def moment (i s : Cell) : ℤ := mass i * (x s ^ 2 + y s ^ 2)
def scatter (d : ℕ) (q : Board) : ℤ := (d.totient : ℤ) *
  ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2)
def original (q : Board) : ℤ := (∑ i, moment i (q i)) - ∑ d ∈ Icc 1 32, scatter d q
abbrev Wage := ℕ → Cell → Cell → ℤ
def prize (scale : ℤ) (w : Wage) (i s : Cell) : ℤ :=
  scale * moment i s + ∑ d ∈ Icc 1 32, w d i s
def bank (scale : ℤ) (w : Wage) (q : Board) (d : ℕ) : ℤ :=
  scale * scatter d q + ∑ i, w d i (q i)

theorem exactPayroll (q : Board) (scale : ℤ) (w : Wage) :
    scale * original q = (∑ i, prize scale w i (q i)) - ∑ d ∈ Icc 1 32, bank scale w q d := by
  simp only [original, prize, bank, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
  have swap : (∑ i : Cell, ∑ d ∈ Icc 1 32, w d i (q i)) =
    ∑ d ∈ Icc 1 32, ∑ i : Cell, w d i (q i) := Finset.sum_comm
  rw [swap]
  abel

/-- All 64 row and seat prices enter exactly once. An arbitrary proposed nonoptimal dual
or a nonsharp physical invoice is sound as long as its actual inequalities are checked. -/
theorem wholeOriginalBoardCeiling (q : Board) (scale : ℤ) (w : Wage)
    (allowed : Cell → Cell → Prop) (held : ∀ i, allowed i (q i))
    (rows cols : Cell → ℤ) (lo : ℕ → ℤ)
    (priceCheck : ∀ i s, allowed i s → prize scale w i s ≤ rows i + cols s)
    (billCheck : ∀ d ∈ Icc 1 32, lo d ≤ bank scale w q d) :
    scale * original q ≤ ((∑ i, rows i) + ∑ s, cols s) - ∑ d ∈ Icc 1 32, lo d := by
  rw [exactPayroll]
  have rp := Finset.sum_le_sum (s := (univ : Finset Cell)) (fun i _ => priceCheck i (q i) (held i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp q cols] at rp
  exact sub_le_sub rp (Finset.sum_le_sum billCheck)

/-- The scaled bound is enough even if it is not precisely a multiple of the scale.
This is used on the centered objective, whose integral quarter is the pairwise score. -/
theorem upperFromScaledPhysicalGrid (q : Board) (scale cap score : ℤ)
    (positive : 0 < scale) (four : original q = 4 * score)
    (paid : scale * original q ≤ cap) (bound : cap < scale * 550472) :
    original q ≤ 550468 := by
  have sm : original q < 550472 := by
    by_contra hn
    have v : 0 ≤ original q - 550472 := by omega
    nlinarith only [mul_nonneg (le_of_lt positive) v, paid, bound]
  omega

end RealEightGridDual
end

section
namespace RealPhysicalAxis8
open Finset
abbrev Table := Array (Array ℤ)
def get (a : Table) (j c : ℕ) : ℤ := ((a[j]?.getD #[])[c]?).getD 0
def arcCheck (n : ℕ) (rows pot : Table) : Bool :=
 (List.range n).all fun j => (List.range (7*j+1)).all fun z =>
   (List.range 8).all fun c => decide (get pot (j+1) (z+c) ≤ get pot j z + get rows j c)
def tax (rate shift : ℤ) (z : ℕ) : ℤ := rate*(shift+2*(z:ℤ))^2
def endCheck (n : ℕ) (rate shift floor : ℤ) (pot : Table) : Bool :=
 (List.range (7*n+1)).all fun z => decide (floor ≤ tax rate shift z + get pot n z - get pot 0 0)
def paid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table) : Bool :=
 arcCheck n rows pot && endCheck n rate shift floor pot

/-- Only reachable coordinate totals have to be checked. For any actual eight-grid positions,
all individual powers and all terms in its physical one-coordinate bill are paid. -/
theorem valid (n : ℕ) (rate shift floor : ℤ) (rows pot : Table)
    (cert : paid n rate shift floor rows pot = true) (cs : ℕ → Fin 8) :
    floor ≤ tax rate shift (∑ j ∈ range n, (cs j).val) + ∑ j ∈ range n, get rows j (cs j).val := by
  have pair : arcCheck n rows pot = true ∧ endCheck n rate shift floor pot = true := by simpa [paid] using cert
  obtain ⟨stepOK, endOK⟩ := pair
  let z (j : ℕ) : ℕ := ∑ k ∈ range j, (cs k).val
  have zs (j : ℕ) : z (j+1) = z j + (cs j).val := Finset.sum_range_succ _ _
  have small (j : ℕ) : z j ≤ 7*j := by
    induction j with
    | zero => simp [z]
    | succ j ih =>
      rw [zs]
      have h := (cs j).isLt
      omega
  have inv : ∀ j ≤ n, get pot j (z j) ≤ get pot 0 0 + ∑ k ∈ range j, get rows k (cs k).val := by
    intro j
    induction j with
    | zero => intro _; simp [z]
    | succ j ih =>
      intro h
      have old := ih (by omega)
      have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j
        (List.mem_range.mpr (by omega))) (z j) (List.mem_range.mpr (by have := small j; omega)))
        (cs j).val (List.mem_range.mpr (cs j).isLt)
      have hnext : get pot (j+1) (z j+(cs j).val) ≤ get pot j (z j) + get rows j (cs j).val :=
        of_decide_eq_true entry
      rw [zs, Finset.sum_range_succ]
      linarith only [old, hnext]
  have term := List.all_eq_true.mp endOK (z n) (List.mem_range.mpr (by have := small n; omega))
  have floor' : floor ≤ tax rate shift (z n) + get pot n (z n) - get pot 0 0 := of_decide_eq_true term
  change floor ≤ tax rate shift (z n) + _
  linarith only [floor', inv n le_rfl]
end RealPhysicalAxis8
end

section
namespace RealEightGridDual.SharedBank
open Finset
def signed (a : Bool) (s : Cell) : ℤ := if a then y s else x s
def coordinate (a : Bool) (s : Cell) : Fin 8 :=
 if a then ⟨s.val % 8, Nat.mod_lt _ (by decide)⟩
 else ⟨s.val / 8, by have := s.isLt; omega⟩
theorem signedIsCoordinate (a : Bool) (s : Cell) :
 signed a s=2*((coordinate a s).val:ℤ)-7 := by cases a <;> rfl
def supported (n : ℕ) (which : ℕ → Cell) : Finset Cell := (range n).image which
def separate (n : ℕ) (which : ℕ → Cell) : Prop :=
 ∀i∈range n, ∀j∈range n, which i=which j → i=j
theorem listedSum (d n m : ℕ) (free fixed : ℕ → Cell)
    (cover : labels d = supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (different : separate n free) (differentFixed : separate m fixed)
    (v : Cell → ℤ) :
    (∑i∈labels d,v i)=(∑j∈range n,v (free j))+(∑k∈range m,v (fixed k)) := by
 rw [cover,Finset.sum_union apart]
 unfold supported
 rw [Finset.sum_image different,Finset.sum_image differentFixed]
def rowWage (n : ℕ) (free : ℕ→Cell) (rows : RealPhysicalAxis8.Table)
    (a : Bool) (i s : Cell) : ℤ :=
 ∑j∈range n, if i=free j then RealPhysicalAxis8.get rows j (coordinate a s).val else 0
theorem actualFees (q : Board) (n : ℕ) (free : ℕ→Cell)
    (rows : RealPhysicalAxis8.Table) (a : Bool) :
    (∑i,rowWage n free rows a i (q i)) =
    ∑j∈range n,RealPhysicalAxis8.get rows j (coordinate a (q (free j))).val := by
 unfold rowWage
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem freeAxis (q : Board) (n : ℕ) (free : ℕ→Cell) (a : Bool) :
    (∑j∈range n,signed a (q (free j))) =
    2*((∑j∈range n,(coordinate a (q (free j))).val : ℕ):ℤ)-7*(n:ℤ) := by
 simp_rw [signedIsCoordinate]
 rw [Finset.sum_sub_distrib,←Finset.mul_sum]
 push_cast
 simp
 ring
/-- Same exact proof for every physical dividend, any number of actual pinned
tiles and any incoming coordinate charge. Only the finite data, not the proof
text or reconstruction of individual insertions, vary between charts. -/
theorem oneAxis (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows pot : RealPhysicalAxis8.Table) (rate shift floor : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-7*(n:ℤ)=shift)
    (check : RealPhysicalAxis8.paid n rate shift floor rows pot=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 8 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalAxis8.valid n rate shift floor rows pot check cs
 rw [sum,actualFees]
 exact valid
end RealEightGridDual.SharedBank
end

section
namespace RealPhysicalAxis8.SelfPaid
open Finset
def look (v : Array ℤ) (z : ℕ) : ℤ := v[z]?.getD 0
theorem foldMinStart (l : List ℤ) (v : ℤ) : l.foldl min v ≤ v := by
 induction l generalizing v with
 | nil => rfl
 | cons a t ih => exact (ih (min v a)).trans (min_le_left _ _)
theorem foldMinMember (l : List ℤ) (v x : ℤ) (hx : x∈l) : l.foldl min v ≤ x := by
 induction l generalizing v with
 | nil => simp at hx
 | cons a t ih =>
   rcases List.mem_cons.mp hx with same|after
   · subst x
     exact (foldMinStart t _).trans (min_le_right _ _)
   · exact ih _ after
def proposed (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) (z : ℕ) (c : Fin 8) : ℤ :=
 if c.val≤z ∧ z-c.val≤7*j then look old (z-c.val)+get rows j c.val else large
def next (rows : Table) (large : ℤ) (j : ℕ) (old : Array ℤ) : Array ℤ :=
 Array.ofFn fun z : Fin (7*(j+1)+1) =>
   ((List.finRange 8).map (proposed rows large j old z.val)).foldl min large
def compute (rows : Table) (large : ℤ) : ℕ→ Array ℤ
 | 0 => #[0]
 | j+1 => next rows large j (compute rows large j)
theorem oneLegalStep (rows : Table) (large : ℤ) (j z : ℕ) (hz : z≤7*j) (c : Fin 8) :
 look (compute rows large (j+1)) (z+c.val) ≤ look (compute rows large j) z + get rows j c.val := by
 have hc:=c.isLt
 have hi : z+c.val<7*(j+1)+1 := by omega
 let old:=compute rows large j
 let vals := (List.finRange 8).map (proposed rows large j old (z+c.val))
 have good : proposed rows large j old (z+c.val) c ∈ vals :=
   List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩
 have cmp:=foldMinMember vals large _ good
 have price : proposed rows large j old (z+c.val) c = look old z + get rows j c.val := by
   simp [proposed,hz]
 rw [price] at cmp
 simpa [look,compute,next,hi,vals,old] using cmp
def finalCheck (n : ℕ) (rate shift floor large : ℤ) (rows : Table) : Bool :=
 let v:=compute rows large n
 (List.range (7*n+1)).all fun z=>decide (floor≤tax rate shift z+look v z)
theorem valid (n : ℕ) (rate shift floor large : ℤ) (rows : Table) (cs : ℕ→Fin 8)
    (cert : finalCheck n rate shift floor large rows=true) :
    floor ≤ tax rate shift (∑j∈range n,(cs j).val) + ∑j∈range n,get rows j (cs j).val := by
 let z (j : ℕ):=∑k∈range j,(cs k).val
 have step (j : ℕ): z (j+1)=z j+(cs j).val := Finset.sum_range_succ _ _
 have maxZ (j : ℕ) : z j≤7*j := by
   induction j with
   | zero => simp [z]
   | succ j ih => rw [step]; have := (cs j).isLt; omega
 have paid (j : ℕ) : look (compute rows large j) (z j) ≤ ∑k∈range j,get rows k (cs k).val := by
   induction j with
   | zero => simp [compute,z,look]
   | succ j ih =>
     rw [step,Finset.sum_range_succ]
     have arc := oneLegalStep rows large j (z j) (maxZ j) (cs j)
     linarith only [arc,ih]
 have ht:=List.all_eq_true.mp cert (z n) (List.mem_range.mpr (by have := maxZ n; omega))
 have endPrice : floor≤tax rate shift (z n)+look (compute rows large n) (z n) := of_decide_eq_true ht
 change floor ≤ tax rate shift (z n) + _
 linarith only [endPrice,paid n]
end RealPhysicalAxis8.SelfPaid
end
end
section

section
namespace RealEightGridDual.SharedBank
open Finset
theorem oneAxisWithoutPotentials (q : Board) (d n m : ℕ) (free fixed chairs : ℕ → Cell)
    (a : Bool) (rows : RealPhysicalAxis8.Table) (rate shift floor large : ℤ)
    (cover : labels d=supported n free ∪ supported m fixed)
    (apart : Disjoint (supported n free) (supported m fixed))
    (distinct : separate n free) (distinctFixed : separate m fixed)
    (pinned : ∀k∈range m, q (fixed k)=chairs k)
    (offset : (∑k∈range m,signed a (chairs k))-7*(n:ℤ)=shift)
    (check : RealPhysicalAxis8.SelfPaid.finalCheck n rate shift floor large rows=true) :
    floor ≤ rate*(∑i∈labels d,signed a (q i))^2 + ∑i,rowWage n free rows a i (q i) := by
 let cs : ℕ→Fin 8 := fun j=>coordinate a (q (free j))
 have changeFixed : (∑k∈range m,signed a (q (fixed k)))=∑k∈range m,signed a (chairs k) := by
   apply Finset.sum_congr rfl
   intro k hk
   rw [pinned k hk]
 have sum : (∑i∈labels d,signed a (q i))=shift+2*((∑j∈range n,(cs j).val : ℕ):ℤ) := by
   rw [listedSum d n m free fixed cover apart distinct distinctFixed (fun i=>signed a (q i))]
   rw [freeAxis q n free a,changeFixed]
   dsimp only [cs]
   linarith only [offset]
 have valid := RealPhysicalAxis8.SelfPaid.valid n rate shift floor large rows cs check
 rw [sum,actualFees]
 exact valid
end RealEightGridDual.SharedBank
end

section
namespace RealEightGridDual.SharedBank
open Finset
def singleAxisDue (n : ℕ) (which : Cell→ℕ) (rows : RealPhysicalAxis8.Table)
 (axis : Bool) (i s : Cell) : ℤ :=
 if which i < n then RealPhysicalAxis8.get rows (which i) (coordinate axis s).val else 0
theorem recoverPhysicalCoordinateTax (n : ℕ) (free : ℕ→Cell) (which : Cell→ℕ)
    (rows : RealPhysicalAxis8.Table) (axis : Bool)
    (listIsTrue : ∀ i:Cell,∀ k:Fin n, (i=free k.val ↔ k.val=which i)) (i s:Cell) :
    rowWage n free rows axis i s = singleAxisDue n which rows axis i s := by
   unfold rowWage singleAxisDue
   have e : (∑j∈range n,if i=free j then RealPhysicalAxis8.get rows j (coordinate axis s).val else 0)=
       ∑j∈range n,if j=which i then RealPhysicalAxis8.get rows j (coordinate axis s).val else 0 := by
     apply Finset.sum_congr rfl
     intro j hj
     have pred : i=free j ↔ j=which i := listIsTrue i ⟨j,Finset.mem_range.mp hj⟩
     by_cases hi:i=free j
     · rw [if_pos hi,if_pos (pred.mp hi)]
     · rw [if_neg hi,if_neg (mt pred.mpr hi)]
   rw [e]
   simp
end RealEightGridDual.SharedBank
end

section
namespace RealEightGridDual.StaticAssignments
open Finset
def freeTiles (p : Finset Cell) : Finset Cell := univ \ p
def available (p : Finset Cell) (seat : Cell→Cell) : Finset Cell := univ \ p.image seat
theorem unusedExactly (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (fixed : ∀i∈p,q i=seat i) : (freeTiles p).image q = available p seat := by
 classical
 ext t
 constructor
 · intro h
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro bad
   obtain ⟨j,hj,he⟩:=Finset.mem_image.mp bad
   have e : j=i := q.injective ((fixed j hj).trans he)
   exact (Finset.mem_sdiff.mp hi).2 (e ▸ hj)
 · intro h
   let i:=q.symm t
   have e : q i=t := q.apply_symm_apply t
   apply Finset.mem_image.mpr ⟨i,?_,e⟩
   apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
   intro hi
   have ht : t∈p.image seat := Finset.mem_image.mpr ⟨i,hi,(fixed i hi).symm.trans e⟩
   exact (Finset.mem_sdiff.mp h).2 ht
theorem actualMatchingBound (q : Board) (p : Finset Cell) (seat : Cell→Cell)
 (income : Cell→Cell→ℤ) (rows cols : Cell→ℤ) (permit : Cell→Cell→Bool)
 (fixed : ∀i∈p,q i=seat i) (legal : ∀i∈freeTiles p,permit i (q i)=true)
 (priced : ∀i∈freeTiles p,∀s∈available p seat, permit i s=true → income i s ≤ rows i+cols s) :
 (∑i,income i (q i)) ≤
 (∑i∈p,income i (seat i))+(∑i∈freeTiles p,rows i)+(∑s∈available p seat,cols s) := by
 classical
 have used:=unusedExactly q p seat fixed
 have ar (i:Cell) (h:i∈freeTiles p) : q i∈available p seat := by
   rw [←used]
   exact Finset.mem_image.mpr ⟨_,h,rfl⟩
 have lo := Finset.sum_le_sum (s:=freeTiles p) (fun i hi=>priced i hi (q i) (ar i hi) (legal i hi))
 rw [Finset.sum_add_distrib] at lo
 have same : (∑s∈available p seat,cols s)=∑i∈freeTiles p,cols (q i) := by
   rw [←used,Finset.sum_image]
   exact fun a _ b _ eq=>q.injective eq
 have frozen : (∑i∈p,income i (q i))=∑i∈p,income i (seat i) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [fixed i hi]
 have all : (∑i∈p,income i (q i))+(∑i∈freeTiles p,income i (q i))=∑i,income i (q i) :=
   Finset.sum_add_sum_compl p _
 rw [←all,frozen,same]
 linarith only [lo]
end RealEightGridDual.StaticAssignments
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
structure Frame where
 pinned : Finset Cell
 atSeat : Array Cell
def Frame.pos (f : Frame) (i : Cell) : Cell := f.atSeat[i.val]?.getD 0
def Frame.holds (f : Frame) (q : Board) := ∀i∈f.pinned,q i=f.pos i
def Frame.open (f : Frame) (s : Cell) : Bool := decide (s∈StaticAssignments.available f.pinned f.pos)
theorem Frame.trueFreeSeat (f:Frame) (q:Board) (h:f.holds q)
 (i:Cell) (outside:i∉f.pinned) : f.open (q i)=true := by
 unfold Frame.open
 apply decide_eq_true
 rw [←StaticAssignments.unusedExactly q f.pinned f.pos h]
 exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,rfl⟩
structure Donors where
 unpinned : Array Cell
 pinned : Array Cell
 inv : Array ℕ
def Donors.free (p:Donors) (j:ℕ) : Cell := p.unpinned[j]?.getD 0
def Donors.frozen (p:Donors) (j:ℕ) : Cell := p.pinned[j]?.getD 0
def Donors.slot (p:Donors) (i:Cell) := p.inv[i.val]?.getD p.unpinned.size
def Donors.truth (p:Donors) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported p.unpinned.size p.free ∪ supported p.pinned.size p.frozen ∧
 Disjoint (supported p.unpinned.size p.free) (supported p.pinned.size p.frozen) ∧
 separate p.unpinned.size p.free ∧ separate p.pinned.size p.frozen ∧
 (∀j∈range p.pinned.size,p.frozen j∈f.pinned) ∧
 (∀i:Cell,∀k:Fin p.unpinned.size,i=p.free k.val ↔ k.val=p.slot i)
instance Donors.decision (p:Donors) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold Donors.truth separate
 infer_instance
structure AxisPrices where
 p : Donors
 a : Bool
 rows : RealPhysicalAxis8.Table
 shift : ℤ
 floor : ℤ
 large : ℤ
def AxisPrices.fee (v:AxisPrices) (i s:Cell) :=
 singleAxisDue v.p.unpinned.size v.p.slot v.rows v.a i s
def AxisPrices.numerics (v:AxisPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range v.p.pinned.size,signed v.a (f.pos (v.p.frozen j)))-7*(v.p.unpinned.size:ℤ)=v.shift ∧
 RealPhysicalAxis8.SelfPaid.finalCheck v.p.unpinned.size rate v.shift v.floor v.large v.rows=true
instance AxisPrices.numericDecision (v:AxisPrices) (f:Frame) (rate:ℤ) : Decidable (v.numerics f rate) := by
 unfold AxisPrices.numerics
 infer_instance
theorem AxisPrices.truePayout (v:AxisPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (v.p.truth f d)=true) (checked : decide (v.numerics f rate)=true) :
 v.floor≤rate*(∑i∈labels d,signed v.a (q i))^2+∑i,v.fee i (q i) := by
 have hp:=of_decide_eq_true correct
 obtain ⟨cover,apart,df,dx,pinned,index⟩:=hp
 obtain ⟨shift,paid⟩:=of_decide_eq_true checked
 have z:=oneAxisWithoutPotentials q d v.p.unpinned.size v.p.pinned.size v.p.free v.p.frozen (fun j=>f.pos (v.p.frozen j)) v.a v.rows rate v.shift v.floor v.large cover apart df dx
      (fun j hj=>held _ (pinned j hj)) shift paid
 simp_rw [recoverPhysicalCoordinateTax v.p.unpinned.size v.p.free v.p.slot v.rows v.a index] at z
 exact z
end RealEightGridDual.ReifiedOriginal
end
end
section

section
namespace RealEightGridDual
open Finset
def openSeat (s : Cell) : Bool := s != 0 && s != 7 && s != 56 && s != 63
theorem physicalOpenSeat (q : Board) (p i : Cell) (hor : q 59 = 0) (opp : q 29 = 63)
    (a : q 47 = 7) (b : q p = 56) (i60 : i ≠ 59) (i30 : i ≠ 29)
    (i48 : i ≠ 47) (ip : i ≠ p) : openSeat (q i) = true := by
  have n0 : q i ≠ 0 := fun h => i60 (q.injective (h.trans hor.symm))
  have n7 : q i ≠ 7 := fun h => i48 (q.injective (h.trans a.symm))
  have n56 : q i ≠ 56 := fun h => ip (q.injective (h.trans b.symm))
  have n63 : q i ≠ 63 := fun h => i30 (q.injective (h.trans opp.symm))
  simp [openSeat, n0, n7, n56, n63]
def valueAt (w : Array ℤ) (s : Cell) : ℤ := w[s.val]?.getD 0
def physicalPairBill (rate fixedX fixedY : ℤ) (w v : Array ℤ) (s t : Cell) : ℤ :=
  rate * ((fixedX+x s+x t)^2 + (fixedY+y s+y t)^2) + valueAt w s + valueAt v t
def physicalPairRow (rate fixedX fixedY floor : ℤ) (w v : Array ℤ) (s : Cell) : Bool :=
  if openSeat s then (List.finRange 64).all fun t =>
    if openSeat t && s != t then decide (floor ≤ physicalPairBill rate fixedX fixedY w v s t) else true
  else true
theorem checkedPhysicalPair (rate fixedX fixedY floor : ℤ) (w v : Array ℤ)
    (paid : ∀ s : Cell, physicalPairRow rate fixedX fixedY floor w v s = true)
    (s t : Cell) (hs : openSeat s = true) (ht : openSeat t = true) (hne : s ≠ t) :
    floor ≤ physicalPairBill rate fixedX fixedY w v s t := by
  have row := paid s
  simp only [physicalPairRow, hs, if_true] at row
  have entry := List.all_eq_true.mp row t (List.mem_finRange t)
  simpa [ht, hne] using entry
def twoRowFee (a b : Cell) (w v : Array ℤ) (i s : Cell) : ℤ :=
  (if i = a then valueAt w s else 0) + (if i = b then valueAt v s else 0)
theorem exactTwoRowPayroll (q : Board) (a b : Cell) (w v : Array ℤ) :
    (∑ i, twoRowFee a b w v i (q i)) = valueAt w (q a) + valueAt v (q b) := by
  simp [twoRowFee, Finset.sum_add_distrib]
end RealEightGridDual
end

section
namespace RealEightGridDual.SharedBank
open Finset
def pairLabels (a b : Cell) (k : ℕ) := if k=0 then a else b
def pairSeatRows (acceptA acceptB : Cell → Bool) (rate u v floor : ℤ)
    (w z : Array ℤ) (s : Cell) : Bool :=
    if acceptA s then (List.finRange 64).all fun t =>
      if acceptB t && s != t then decide (floor ≤ physicalPairBill rate u v w z s t) else true
    else true
theorem pairPhysicalSum (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (axis : Cell → ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j) :
    (∑i∈labels d,axis (q i))=(∑j∈range m,axis (chairs j))+axis (q a)+axis (q b) := by
  rw [listedSum _ _ _ _ _ cover apart different differentFixed]
  have h : (∑j∈range m,axis (q (fixed j)))=∑j∈range m,axis (chairs j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pin j hj]
  rw [h]
  simp [Finset.sum_range_succ,pairLabels] <;> ring
/-- The caller supplies only the ordinary per-seat pair inequality; both donors are
real distinct numbered tiles, with true pin offsets and actual possible chairs. -/
theorem onePair (q : Board) (d m : ℕ) (a b : Cell) (fixed chairs : ℕ → Cell)
    (acceptA acceptB : Cell→Bool) (w z : Array ℤ) (rate u v floor : ℤ)
    (cover : labels d = supported 2 (pairLabels a b) ∪ supported m fixed)
    (apart : Disjoint (supported 2 (pairLabels a b)) (supported m fixed))
    (different : separate 2 (pairLabels a b)) (differentFixed : separate m fixed)
    (pin : ∀j∈range m, q (fixed j)=chairs j)
    (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v)
    (ne : a≠b) (okA : acceptA (q a)=true) (okB : acceptB (q b)=true)
    (check : ∀s:Cell, pairSeatRows acceptA acceptB rate u v floor w z s=true) :
    floor ≤ rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,twoRowFee a b w z i (q i) := by
  have sx:=pairPhysicalSum q d m a b fixed chairs x cover apart different differentFixed pin
  have sy:=pairPhysicalSum q d m a b fixed chairs y cover apart different differentFixed pin
  rw [offX] at sx
  rw [offY] at sy
  rw [sx,sy,exactTwoRowPayroll]
  have nr : q a ≠ q b := fun bad => ne (q.injective bad)
  have visible:=check (q a)
  simp only [pairSeatRows,okA,if_true] at visible
  have entry:=List.all_eq_true.mp visible (q b) (List.mem_finRange _)
  simpa [okB,nr,physicalPairBill,add_assoc] using entry
end RealEightGridDual.SharedBank
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
structure PairPrices where
 a : Cell
 b : Cell
 fixed : Array Cell
 wageA : Array ℤ
 wageB : Array ℤ
 offX : ℤ
 offY : ℤ
 floor : ℤ
def PairPrices.frozen (p:PairPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def PairPrices.fee (p:PairPrices) : Cell→Cell→ℤ := twoRowFee p.a p.b p.wageA p.wageB
def PairPrices.truth (p:PairPrices) (f:Frame) (d:ℕ) : Prop :=
 labels d = supported 2 (pairLabels p.a p.b) ∪ supported p.fixed.size p.frozen ∧
 Disjoint (supported 2 (pairLabels p.a p.b)) (supported p.fixed.size p.frozen) ∧
 separate 2 (pairLabels p.a p.b) ∧ separate p.fixed.size p.frozen ∧
 (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧ p.a≠p.b ∧ p.a∉f.pinned ∧ p.b∉f.pinned
instance PairPrices.truthDecision (p:PairPrices) (f:Frame) (d:ℕ) : Decidable (p.truth f d) := by
 unfold PairPrices.truth separate
 infer_instance
def PairPrices.numerics (p:PairPrices) (f:Frame) (rate:ℤ) : Prop :=
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY ∧
 ∀s:Cell, pairSeatRows f.open f.open rate p.offX p.offY p.floor p.wageA p.wageB s=true
instance PairPrices.numericDecision (p:PairPrices) (f:Frame) (rate:ℤ) : Decidable (p.numerics f rate) := by
 unfold PairPrices.numerics
 infer_instance
theorem PairPrices.truePayout (p:PairPrices) (f:Frame) (d:ℕ) (rate:ℤ) (q:Board)
 (held:f.holds q) (correct : decide (p.truth f d)=true) (checked : decide (p.numerics f rate)=true) :
 p.floor≤rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,p.fee i (q i) := by
 obtain ⟨cover,apart,df,dx,pinned,distinct,freeA,freeB⟩:=of_decide_eq_true correct
 obtain ⟨sx,sy,rows⟩:=of_decide_eq_true checked
 exact onePair q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) f.open f.open p.wageA p.wageB rate p.offX p.offY p.floor
   cover apart df dx (fun j hj=>held _ (pinned j hj)) sx sy distinct (f.trueFreeSeat q held p.a freeA) (f.trueFreeSeat q held p.b freeB) rows
end RealEightGridDual.ReifiedOriginal
end

section
namespace RealEightGridDual.SharedBank
open Finset
def singleFee (a : Cell) (rate u v : ℤ) (i s : Cell) : ℤ :=
 if i=a then -(rate*((u+x s)^2+(v+y s)^2)) else 0
theorem physicalFixedTotal (q : Board) (m:ℕ) (fixed chairs : ℕ→Cell)
    (pin : ∀j∈range m,q (fixed j)=chairs j) (coord : Cell→ℤ) :
    (∑j∈range m,coord (q (fixed j)))=∑j∈range m,coord (chairs j) := by
 apply sum_congr rfl
 intro j hj
 rw [pin j hj]
theorem singlePhysicalCoordinate (q : Board) (d m : ℕ) (a : Cell)
 (fixed chairs : ℕ→Cell) (coord : Cell→ℤ)
 (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=(∑j∈range m,coord (chairs j))+coord (q a) := by
 have one : separate 1 (fun _=>a) := by
   intro i hi j hj _
   simp at hi hj
   omega
 rw [listedSum _ _ _ _ _ cover apart one differentFixed,physicalFixedTotal q m fixed chairs pin coord]
 simp [add_comm]
theorem everySingleDonorIsExact (q : Board) (d m : ℕ) (a : Cell) (fixed chairs : ℕ→Cell)
 (rate u v : ℤ) (cover : labels d = supported 1 (fun _=>a) ∪ supported m fixed)
 (apart : Disjoint (supported 1 (fun _=>a)) (supported m fixed))
 (differentFixed : separate m fixed) (pin : ∀j∈range m,q (fixed j)=chairs j)
 (offX : (∑j∈range m,x (chairs j))=u) (offY : (∑j∈range m,y (chairs j))=v) :
 rate*((∑i∈labels d,x (q i))^2+(∑i∈labels d,y (q i))^2)+∑i,singleFee a rate u v i (q i) = 0 := by
 have sx:=singlePhysicalCoordinate q d m a fixed chairs x cover apart differentFixed pin
 have sy:=singlePhysicalCoordinate q d m a fixed chairs y cover apart differentFixed pin
 rw [offX] at sx
 rw [offY] at sy
 rw [sx,sy]
 simp [singleFee]
theorem allFrozenPhysicalCoordinate (q : Board) (d m : ℕ) (fixed chairs : ℕ→Cell)
 (coord : Cell→ℤ) (cover:labels d=supported m fixed) (different : separate m fixed)
 (pin : ∀j∈range m,q (fixed j)=chairs j) :
 (∑i∈labels d,coord (q i))=∑j∈range m,coord (chairs j) := by
 rw [cover]
 unfold supported
 rw [Finset.sum_image different,physicalFixedTotal q m fixed chairs pin coord]
end RealEightGridDual.SharedBank
end
end
section

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
structure FrozenPrices where
 fixed : Array Cell
 offX : ℤ
 offY : ℤ
def FrozenPrices.frozen (p:FrozenPrices) (j:ℕ) : Cell := p.fixed[j]?.getD 0
def FrozenPrices.anchors (p:FrozenPrices) (f:Frame) : Prop :=
 separate p.fixed.size p.frozen ∧ (∀j∈range p.fixed.size,p.frozen j∈f.pinned) ∧
 (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY
instance FrozenPrices.anchorDecision (p:FrozenPrices) (f:Frame) : Decidable (p.anchors f) := by
 unfold FrozenPrices.anchors separate; infer_instance
def FrozenPrices.frozenOK (p:FrozenPrices) (f:Frame) (d:ℕ) : Bool :=
 decide (p.anchors f ∧ labels d=supported p.fixed.size p.frozen)
def FrozenPrices.onlyOne (p:FrozenPrices) (f:Frame) (d:ℕ) (a:Cell) : Bool :=
 decide (p.anchors f ∧ labels d=supported 1 (fun _=>a)∪supported p.fixed.size p.frozen ∧
  Disjoint (supported 1 (fun _=>a)) (supported p.fixed.size p.frozen))
def physicalSquare (d:ℕ) (q:Board) :=
 (∑i∈labels d,x (q i))^2 + (∑i∈labels d,y (q i))^2
theorem FrozenPrices.allFixed (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ)
  (held:f.holds q) (ok:p.frozenOK f d=true) :
  physicalSquare d q=p.offX^2+p.offY^2 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover⟩:=of_decide_eq_true ok
 unfold physicalSquare
 rw [allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) x cover df (fun j hj=>held _ (pinned j hj)),sx,
     allFrozenPhysicalCoordinate q d p.fixed.size p.frozen (fun j=>f.pos (p.frozen j)) y cover df (fun j hj=>held _ (pinned j hj)),sy]
theorem FrozenPrices.oneFree (p:FrozenPrices) (f:Frame) (q:Board) (d:ℕ) (a:Cell) (rate:ℤ)
 (held:f.holds q) (ok:p.onlyOne f d a=true) :
 rate*physicalSquare d q+∑i,singleFee a rate p.offX p.offY i (q i)=0 := by
 obtain ⟨⟨df,pinned,sx,sy⟩,cover,apart⟩:=of_decide_eq_true ok
 exact everySingleDonorIsExact q d p.fixed.size a p.frozen (fun j=>f.pos (p.frozen j))
    rate p.offX p.offY cover apart df (fun j hj=>held _ (pinned j hj)) sx sy
end RealEightGridDual.ReifiedOriginal
end

section
namespace RealEightGridDual
open Finset
theorem oddCentroidSquarePaysParity (v : ℤ) (k : ℕ) :
    (↑(k%2) : ℤ) ≤ (2*v-7*(k:ℤ))^2 := by
  by_cases h : k%2=0
  · rw [h]; simpa using sq_nonneg (2*v-7*(k:ℤ))
  · have one : k%2=1 := by omega
    have ne : 2*v-7*(k:ℤ) ≠ 0 := by omega
    have pos := sq_pos_of_ne_zero ne
    rw [one]; exact_mod_cast (show (1:ℤ) ≤ (2*v-7*(k:ℤ))^2 by omega)
theorem translatedAxisSum (S : Finset Cell) (v : Cell → ℤ) :
    (∑ i ∈ S, (2*v i-7)) = 2*(∑ i ∈ S, v i) - 7*(S.card:ℤ) := by
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum]
  simp [mul_comm]
theorem freeAxisFloor (S : Finset Cell) (v : Cell → ℤ) :
    (↑(S.card%2):ℤ) ≤ (∑ i ∈ S, (2*v i-7))^2 := by
  rw [translatedAxisSum]; exact oddCentroidSquarePaysParity _ _
theorem everyUnpricedDivisorFloor (d : ℕ) (q : Board) (scale : ℤ) (pos : 0 ≤ scale) :
    scale * ((d.totient:ℤ) * (2*(↑((labels d).card%2):ℤ))) ≤ scale*scatter d q := by
  have a : (↑((labels d).card%2):ℤ) ≤ (∑ i ∈ labels d, x (q i))^2 :=
    freeAxisFloor (labels d) (fun i => ((q i).val / 8 : ℕ))
  have b : (↑((labels d).card%2):ℤ) ≤ (∑ i ∈ labels d, y (q i))^2 :=
    freeAxisFloor (labels d) (fun i => ((q i).val % 8 : ℕ))
  have z : 2*(↑((labels d).card%2):ℤ) ≤
      (∑ i ∈ labels d, x (q i))^2 + (∑ i ∈ labels d, y (q i))^2 := by linarith only [a,b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (Int.natCast_nonneg _)) pos
end RealEightGridDual
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
inductive Tariff where
 | parity
 | frozen (p:FrozenPrices)
 | one (p:FrozenPrices) (a:Cell)
 | two (p:PairPrices)
 | axes (ax ay:AxisPrices)
def Tariff.wage (t:Tariff) (rate:ℤ) (i s:Cell) : ℤ :=
 match t with
 | .parity | .frozen _ => 0
 | .one p a => singleFee a rate p.offX p.offY i s
 | .two p => p.fee i s
 | .axes ax ay => ax.fee i s+ay.fee i s
def Tariff.floor (t:Tariff) (d:ℕ) (rate:ℤ) : ℤ := match t with
 | .parity => rate*(2*(((labels d).card % 2:ℕ):ℤ))
 | .frozen p => rate*(p.offX^2+p.offY^2)
 | .one _ _ => 0
 | .two p => p.floor
 | .axes ax ay => ax.floor+ay.floor
def Tariff.accept (t:Tariff) (f:Frame) (d:ℕ) (rate:ℤ) : Bool := match t with
 | .parity => true
 | .frozen p => p.frozenOK f d
 | .one p a => p.onlyOne f d a
 | .two p => decide (p.truth f d ∧ p.numerics f rate)
 | .axes ax ay => decide (ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate)
theorem Tariff.everyFeeIsGenuine (t:Tariff) (f:Frame) (q:Board) (d:ℕ) (rate:ℤ)
 (nonneg:0≤rate) (held:f.holds q) (ok:t.accept f d rate=true) :
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i) := by
 cases t with
 | parity =>
    have a:=freeAxisFloor (labels d) (fun i=>(↑((q i).val / 8):ℤ))
    have b:=freeAxisFloor (labels d) (fun i=>(↑((q i).val % 8):ℤ))
    change _≤(∑i∈labels d,x (q i))^2 at a
    change _≤(∑i∈labels d,y (q i))^2 at b
    have z : 2*(((labels d).card%2:ℕ):ℤ)≤physicalSquare d q := by unfold physicalSquare; linarith only [a,b]
    simpa [Tariff.floor,Tariff.wage] using mul_le_mul_of_nonneg_left z nonneg
 | frozen p =>
    have e:=p.allFixed f q d held ok
    simp [Tariff.floor,Tariff.wage,e]
 | one p a =>
    exact le_of_eq (p.oneFree f q d a rate held ok).symm
 | two p =>
    have checks:p.truth f d ∧ p.numerics f rate:=of_decide_eq_true ok
    exact p.truePayout f d rate q held (decide_eq_true checks.1) (decide_eq_true checks.2)
 | axes ax ay =>
    have checks : ax.a=false ∧ ay.a=true ∧ ax.p.truth f d ∧ ax.numerics f rate ∧ ay.p.truth f d ∧ ay.numerics f rate :=
      of_decide_eq_true ok
    obtain ⟨axisX,axisY,axp,axc,ayp,ayc⟩:=checks
    have px:=ax.truePayout f d rate q held (decide_eq_true axp) (decide_eq_true axc)
    have py:=ay.truePayout f d rate q held (decide_eq_true ayp) (decide_eq_true ayc)
    simp only [signed,axisX,Bool.false_eq_true,if_false] at px
    simp only [signed,axisY,if_true] at py
    simp only [Tariff.floor,Tariff.wage,physicalSquare,Finset.sum_add_distrib]
    linarith only [px,py]
end RealEightGridDual.ReifiedOriginal
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
def Tariff.pays (p:Tariff) (i:Cell) : Bool := match p with
 | .parity | .frozen _ => false
 | .one _ a => i==a
 | .two p => i==p.a || i==p.b
 | .axes ax ay => decide (ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size)
theorem Tariff.nothingFromOtherTiles (p:Tariff) (r:ℤ) (i s:Cell) (h:p.pays i=false) :
 p.wage r i s=0 := by
 cases p with
 | parity => rfl
 | frozen f => rfl
 | one f a =>
    have no:i≠a:=by simpa [Tariff.pays] using h
    simp [Tariff.wage,singleFee,no]
 | two p =>
    have no:i≠p.a ∧ i≠p.b := by simpa [Tariff.pays] using h
    simp [Tariff.wage,PairPrices.fee,twoRowFee,no.1,no.2]
 | axes ax ay =>
    have z:¬(ax.p.slot i<ax.p.unpinned.size ∨ ay.p.slot i<ay.p.unpinned.size) := by simpa [Tariff.pays] using h
    have x:¬ax.p.slot i<ax.p.unpinned.size:=fun bad=>z (Or.inl bad)
    have y:¬ay.p.slot i<ay.p.unpinned.size:=fun bad=>z (Or.inr bad)
    simp [Tariff.wage,AxisPrices.fee,singleAxisDue,x,y]
structure Sheet where
 frame : Frame
 scale : ℤ
 rows : Array ℤ
 cols : Array ℤ
 banks : Array Tariff
 menu : Array (Array ℕ)
 allowedSeats : Array ℕ
def Sheet.row (c:Sheet) (i:Cell) := c.rows[i.val]?.getD 0
def Sheet.col (c:Sheet) (s:Cell) := c.cols[s.val]?.getD 0
def Sheet.purse (c:Sheet) (d:ℕ) := c.banks[d]?.getD .parity
def Sheet.contributors (c:Sheet) (i:Cell) : Finset ℕ := (c.menu[i.val]?.getD #[]).toList.toFinset
def smallTotients : Array ℤ := #[0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16]
def fastPhi (d:ℕ) : ℤ := smallTotients[d]?.getD 0
theorem trueTotients : ∀j:Fin 33,(j.val.totient:ℤ)=fastPhi j.val := by decide +kernel
def Sheet.rate (c:Sheet) (d:ℕ) := c.scale*fastPhi d
def Sheet.pay (c:Sheet) (d:ℕ) (i s:Cell) := (c.purse d).wage (c.rate d) i s
def smallMasses : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
def fastMass (i:Cell) := smallMasses[i.val]?.getD 0
theorem trueMass : ∀i:Cell,mass i=fastMass i := by decide +kernel
def Sheet.exactMenu (c:Sheet) : Prop := ∀i:Cell,c.contributors i=(Icc 1 32).filter (fun d=>(c.purse d).pays i=true)
instance Sheet.menuDecidable (c:Sheet) : Decidable c.exactMenu := by unfold Sheet.exactMenu; infer_instance
def Sheet.salary (c:Sheet) (i s:Cell) :=
 c.scale*fastMass i*(x s^2+y s^2)+∑d∈c.contributors i,c.pay d i s
theorem Sheet.trueSalary (c:Sheet) (i s:Cell) (ok:decide c.exactMenu=true) :
 prize c.scale c.pay i s=c.salary i s := by
 have menu:=of_decide_eq_true ok i
 unfold prize Sheet.salary moment
 rw [trueMass,menu]
 rw [←mul_assoc]
 congr 1
 symm
 apply Finset.sum_subset (Finset.filter_subset _ _)
 intro d hd hn
 by_cases h:(c.purse d).pays i=true
 · exact (hn (Finset.mem_filter.mpr ⟨hd,h⟩)).elim
 · exact (c.purse d).nothingFromOtherTiles (c.rate d) i s (by cases hh:(c.purse d).pays i <;> simp_all)
end RealEightGridDual.ReifiedOriginal
end
end
section

section
open scoped BigOperators
open Finset
namespace OriginalGridArithmetic
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def column (s : Cell) : ℤ := (s.val % 8 : ℕ)
def row (s : Cell) : ℤ := (s.val / 8 : ℕ)
def labels (d : ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def registered (q : Board) : ℤ :=
  let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
  let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
  let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
  (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
    ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
    (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
def dispersion (s : Finset Cell) (f : Cell → ℤ) : ℤ :=
  (s.card : ℤ) * (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i)^2
theorem translateThenDouble (s : Finset Cell) (f : Cell → ℤ) :
    dispersion s (fun i => 2 * f i - 7) = 4 * dispersion s f := by
  have ha : (∑ i ∈ s, (2 * f i - 7)) = 2 * (∑ i ∈ s, f i) - (s.card : ℤ)*7 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp
  have hb : (∑ i ∈ s, (2 * f i - 7)^2) =
      4 * (∑ i ∈ s,(f i)^2) - 28 * (∑ i ∈ s,f i) + (s.card : ℤ)*49 := by
    calc
      _ = ∑ i ∈ s, (4*(f i)^2 - 28*f i + 49) := by apply Finset.sum_congr rfl;intro i hi;ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum];simp
  unfold dispersion
  change (s.card:ℤ)*(∑ i ∈ s,(2*f i-7)^2)-(∑i ∈ s,(2*f i-7))^2 = _
  rw [ha,hb]
  ring
theorem interchange (f : Cell → ℤ) :
    (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) * f i)
      = ∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, f i) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp
def original (q : Board) : ℤ :=
  ∑ d ∈ Icc 1 32, (d.totient : ℤ) * (dispersion (labels d) (fun i => row (q i)) + dispersion (labels d) (fun i => column (q i)))
theorem genuineCenteredValueIsFourTimesAnInteger (q : Board) : registered q = 4 * original q := by
  unfold registered
  change (∑ i : Cell, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((2*row (q i)-7)^2+(2*column (q i)-7)^2)) -
       (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, (2*row (q i)-7))^2+(∑ i ∈ labels d,(2*column (q i)-7))^2)) = _
  rw [interchange,←Finset.sum_sub_distrib]
  unfold original
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a:=translateThenDouble (labels d) (fun i => row (q i))
  have b:=translateThenDouble (labels d) (fun i => column (q i))
  simp only [dispersion] at a b ⊢
  rw [Finset.sum_add_distrib]
  linear_combination (d.totient : ℤ)*a + (d.totient : ℤ)*b
theorem strictHighReallyPaysNextWholeScore (q : Board) (h : 550468 < registered q) :
    550472 ≤ registered q := by rw [genuineCenteredValueIsFourTimesAnInteger] at h ⊢; omega
end OriginalGridArithmetic
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset
def Sheet.extra (c:Sheet) (i s:Cell) : Bool :=
 (c.allowedSeats[i.val]?.getD (2^64-1)).testBit s.val
def Sheet.allows (c:Sheet) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else c.frame.open s && c.extra i s
theorem Sheet.permitted (c:Sheet) (q:Board) (hf:c.frame.holds q)
 (hr:∀i,c.extra i (q i)=true) (i:Cell) : c.allows i (q i)=true := by
 by_cases h:i∈c.frame.pinned
 · simp [Sheet.allows,h,hf i h]
 · simp [Sheet.allows,h,c.frame.trueFreeSeat q hf i h,hr]
def Sheet.rowOK (c:Sheet) (i:Cell) : Bool :=
 decide (∀s:Cell,c.allows i s=true → c.salary i s≤c.row i+c.col s)
def Sheet.low (c:Sheet) (d:ℕ) := (c.purse d).floor d (c.rate d)
def Sheet.total (c:Sheet) := ((∑i,c.row i)+∑s,c.col s)-∑d∈Icc 1 32,c.low d
theorem Sheet.genuineCap (c:Sheet) (q:Board) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 32, (c.purse d).accept c.frame d (c.rate d)=true) :
 c.scale*original q≤c.total := by
 apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>c.allows i s=true) (c.permitted q held perm) c.row c.col c.low
 · intro i s h
   rw [c.trueSalary i s menu]
   exact of_decide_eq_true (rows i) s h
 · intro d hd
   have interval:=Finset.mem_Icc.mp hd
   have phi : (d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
   have rate : c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
   have nonneg : 0≤c.rate d:=by rw [rate]; positivity
   have p:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonneg held (bills d hd)
   change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
   rw [←mul_assoc,←rate]
   exact p
theorem Sheet.originalBound (c:Sheet) (q:Board) (goal:ℤ) (pos:0<c.scale) (held:c.frame.holds q)
 (perm:∀i,c.extra i (q i)=true) (menu:decide c.exactMenu=true)
 (rows:∀i,c.rowOK i=true) (bills:∀d∈Icc 1 32, (c.purse d).accept c.frame d (c.rate d)=true)
 (h:c.total<c.scale*(4*(goal+1))) : original q≤4*goal := by
 have b:=c.genuineCap q pos held perm menu rows bills
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt b h)
 have four : original q=4*OriginalGridArithmetic.original q := OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end RealEightGridDual.ReifiedOriginal
end

section
namespace RealEightGridDual.ReifiedOriginal
open Finset SharedBank
def mb (m:ℕ) (s:Cell) := m.testBit s.val
def Frame.matches (f:Frame) (m:ℕ) : Prop := ∀s:Cell,f.open s=mb m s
instance Frame.matchDecision (f:Frame) (m:ℕ) : Decidable (f.matches m) := by unfold Frame.matches;infer_instance
def Sheet.quickAllow (c:Sheet) (m:ℕ) (i s:Cell) : Bool :=
 if i∈c.frame.pinned then decide (s=c.frame.pos i) else mb m s && c.extra i s
theorem Sheet.allowCorrect (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i s:Cell) :
 c.allows i s=c.quickAllow m i s := by simp [Sheet.allows,Sheet.quickAllow,ok s]
def Sheet.simpleRow (c:Sheet) (m:ℕ) (i:Cell) : Bool :=
 (List.finRange 64).all fun s=> if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
theorem Sheet.trueRow (c:Sheet) (m:ℕ) (ok:c.frame.matches m) (i:Cell) (h:c.simpleRow m i=true) : c.rowOK i=true := by
 apply decide_eq_true;intro s hs
 have allowed:c.quickAllow m i s=true:=(c.allowCorrect m ok i s).symm.trans hs
 have cell:=List.all_eq_true.mp h s (List.mem_finRange s)
 simpa [allowed] using cell
def Tariff.quickAccept (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) : Bool :=
 match p with
 | .two v => decide (v.truth f d ∧
   (∑j∈range v.fixed.size,x (f.pos (v.frozen j)))=v.offX ∧
   (∑j∈range v.fixed.size,y (f.pos (v.frozen j)))=v.offY ∧
   ∀s:Cell,pairSeatRows (mb m) (mb m) rate v.offX v.offY v.floor v.wageA v.wageB s=true)
 | _ => p.accept f d rate
theorem Tariff.quickCorrect (p:Tariff) (f:Frame) (m d:ℕ) (rate:ℤ) (ok:f.matches m) :
 p.accept f d rate=p.quickAccept f m d rate := by
 have ident:f.open=mb m:=funext ok
 cases p <;> try rfl
 simp only [Tariff.accept,Tariff.quickAccept,PairPrices.numerics,ident]
end RealEightGridDual.ReifiedOriginal
end

section
namespace RealEightGridDual.ReifiedOriginal.PublicEightPages
open Finset
def tile (j k:Fin 8):Cell:=⟨8*j.val+k.val,by omega⟩
def divisor (j:Fin 8)(k:Fin 4):Nat:=4*j.val+k.val+1
def paidPage (c:Sheet)(m:Nat)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>c.simpleRow m (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d))
theorem pageCover (c:Sheet)(m:Nat)(g:ℤ)(all:∀j:Fin 8,paidPage c m j=true)
 (seats:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(g+1)))
 (q:Board)(p:c.frame.holds q)(h:∀i,c.extra i (q i)=true):original q≤4*g:=by
 apply c.originalBound q g pos p h men _ _ low
 · intro i
   let j:Fin 8:=⟨i.val/8,by omega⟩
   let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
   obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
   have fine:=List.all_eq_true.mp rows k (List.mem_finRange k)
   have eq:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
   exact c.trueRow _ seats _ (eq ▸ fine)
 · intro d hd
   obtain ⟨lo,hi⟩:=mem_Icc.mp hd
   let j:Fin 8:=⟨(d-1)/4,by omega⟩
   let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
   obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
   have fine:=List.all_eq_true.mp bills k (List.mem_finRange k)
   have eq:divisor j k=d:=by dsimp [divisor,j,k];omega
   dsimp only at fine
   rw [eq] at fine
   rw [Tariff.quickCorrect _ c.frame m _ _ seats];exact fine
end RealEightGridDual.ReifiedOriginal.PublicEightPages
end
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
open Finset
def frame : Frame := ⟨{29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,11,17,23,41,53],#[29,35,47,59],#[6,6,6,6,6,0,6,6,6,6,6,1,6,6,6,6,6,2,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,0,(-1024),0,0,(-1024),0,0],#[0,0,(-1024),0,0,(-1024),0,0],#[0,0,(-1024),0,0,(-1024),0,0],#[0,(-1024),0,0,(-1024),0,0,(-1024)],#[0,0,1024,1024,1024,1024,0,0],#[(-1024),0,41253,0,0,0,(-1024),0]],(-42),(-4096),2^60⟩ ⟨donors6,true,#[#[3072,0,(-1024),0,3072,(-1024),0,(-3072)],#[3072,0,1024,1024,0,(-1024),(-3072),(-7168)],#[3072,0,1024,1024,0,(-1024),(-3072),(-7168)],#[6144,3072,0,1024,1024,0,(-1024),(-2048)],#[0,0,1024,0,(-1024),(-1024),(-7168),(-7168)],#[3072,0,1024,1024,0,(-1024),(-3803),(-7168)]],(-42),(-14336),2^60⟩
def bank7 : Tariff := .parity
def bank8 : Tariff := .parity
def donors9 : Donors := ⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,10094,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,41253,0,0],#[0,0,0,0,0,0,0,0]],(-35),768,2^60⟩ ⟨donors9,true,#[#[3950,0,0,3950,2048,0,0,3950],#[0,0,(-3950),0,0,(-1902),(-1902),(-1902)],#[0,(-5998),(-2048),0,0,0,0,0],#[(-5998),(-3950),0,0,0,0,0,2048],#[(-1463),(-5998),0,0,0,0,0,0],#[(-5998),(-5998),0,46080,0,0,0,0]],(-49),(-13130),2^60⟩
def donors10 : Donors := ⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,10240,0,0,0,0]],(-28),0,2^60⟩ ⟨donors10,true,#[#[0,0,0,0,0,0,0,0],#[0,878,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,11264,0,0,15945,8338]],(-28),0,2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,1280,1280],#[0,0,0,0,0,0,0,0],#[1280,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,3511,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[0,1280,0,0,0,0,1280,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,4096,0,0,0,585,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .two ⟨11,23,#[35,47,59],#[0,(-12288),0,12727,33207,49591,61879,0,(-16384),0,12288,25015,45495,61879,74167,82359,(-8192),8192,20480,33207,53687,70071,82359,90551,(-4096),12288,24576,37303,57783,74167,86455,94647,(-4096),12288,24576,37303,57783,74167,86455,94647,(-8192),8192,20480,33207,53687,70071,82359,90551,(-16384),0,12288,25015,45495,61879,74167,85138,0,(-12288),0,12727,33207,49591,64658,0],#[0,(-173056),(-87186),(-1170),0,(-1170),(-25600),0,(-236105),(-88210),0,0,0,0,0,(-13458),(-208018),0,0,0,0,0,0,0,(-178322),0,0,0,0,0,0,0,(-205970),0,0,0,0,0,0,0,(-294034),(-277650),0,0,0,0,0,(-76800),0,(-228498),(-16530),0,0,0,(-83383),(-157842),0,0,(-283063),(-262583),(-172178),(-198510),(-221184),0],(-7),(-7),(-183296)⟩
def donors13 : Donors := ⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1024]],(-28),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-585),(-1170),(-4242),(-4242),1170,585,0],#[0,1755,4827,4827,4242,3657,585,0],#[0,(-585),4827,4827,4242,3657,585,0],#[0,1755,4827,4827,4242,3657,585,0]],(-28),0,2^60⟩ ⟨donors14,true,#[#[4242,0,3072,0,0,3072,1170,4242],#[(-7314),(-4242),(-1170),(-3072),0,0,(-3072),0],#[(-7314),(-4242),(-1170),1902,0,0,(-3072),0],#[(-7314),(-4242),68316,1902,0,0,(-3072),0]],(-28),(-10386),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,0,(-4096),(-4096),0,585,0,0,(-4096),0,0,0,585,(-3511),585,0,0,1755,1755,1755,4681,585,0,(-4096),0,1755,1755,1755,1755,0,(-4096),(-4096),0,1755,1755,1755,1755,0,(-4096),0,4096,1755,1755,1755,1755,1755,0,(-3950),0,1755,0,0,(-2341),(-2341),1755,0,4096,0,(-4096),(-4096),0,1755,0],#[0,(-1755),0,4096,4096,0,(-4096),0,(-1755),2341,180078,0,0,(-1755),0,3950,0,(-1755),(-1755),(-1755),(-1755),(-1755),(-4096),0,4096,0,(-1755),(-1755),(-1755),(-1755),0,38766,4096,0,(-1755),(-1755),(-1755),(-1755),0,4096,0,184028,(-4681),(-1755),(-1755),(-1755),0,0,(-585),3511,(-585),0,0,0,4096,0,0,(-585),0,4096,40814,0,0,0],0,0,0⟩
def donors16 : Donors := ⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,7899,(-6875),(-2779),3072,4096,11995,17554],#[0,7899,15653,17554,47982,24430,28526,34085],#[0,7899,15653,39205,47397,24430,28526,34085]],(-28),50176,2^60⟩ ⟨donors16,true,#[#[0,(-4827),(-9655),(-14482),(-18578),(-11118),(-15945),(-20773)],#[0,(-4827),(-9655),(-13751),(-18578),(-23406),(-28233),(-33061)],#[0,(-4827),(-9655),(-13751),(-18578),(-23406),(-28233),(-33061)]],(-14),(-33792),2^60⟩
def donors17 : Donors := ⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,10240,0,0,0,2048]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,10240,0,0,0,2048]],(-21),2048,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-9070),(-17554),4096,(-11410),(-17554),(-4096),0,(-15799),5120,(-5266),878,878,(-2048),(-8192),10094,(-22528),124928,878,7022,10240,306030,4096,(-2048),(-8046),189586,403456,10240,16384,16384,10240,4096,2048,0,(-2048),10240,16384,16384,204654,14190,(-22528),124928,0,4096,10240,10240,4096,(-2048),(-14629),9216,0,0,0,0,11849,0,0,(-4974),(-13751),0,5120,(-15214),0,0],#[0,(-24064),(-11776),82725,83749,(-11776),(-17920),0,(-36352),90478,(-5632),512,512,512,(-2414),(-8558),(-13385),0,(-5632),512,6656,9874,9874,3730,0,0,0,512,9874,16018,16018,9874,81115,0,0,0,9874,16018,16018,9874,(-13385),0,0,0,3730,9874,243785,3730,(-35328),94427,0,0,0,0,95305,(-8558),0,(-22162),32256,81701,82725,32841,(-18944),0],7,(-7),0⟩
def donors19 : Donors := ⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,2304],#[0,0,0,0,0,0,0,2304],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,(-164571),(-162816),(-131072),(-131072),(-162816),(-163693),0,(-167350),(-131949),0,81920,(-146285),0,(-154477),(-153600),(-162816),(-877),190464,(-138093),(-129901),190464,0,(-154477),(-131072),(-160475),(-144091),(-129901),(-121709),(-121709),(-129901),(-146285),(-131072),81043,305152,(-127707),(-121709),(-121709),81920,(-146285),(-162816),(-877),(-135899),(-127707),(-127707),(-129901),(-138093),(-154477),(-166180),(-127853),0,(-135899),(-135899),0,(-154477),(-153600),0,(-160475),(-160475),(-152283),(-152283),(-160475),(-160475),0],#[0,(-44910),21504,0,0,21504,(-44910),0,(-48567),86016,0,0,0,282624,86601,(-34816),21504,0,0,0,(-10240),(-10240),282624,(-18432),0,0,0,(-10240),(-2048),(-2048),(-2048),(-10240),0,0,(-17115),(-8923),(-2048),(-2048),(-2048),86016,21504,(-32622),(-16238),(-8046),(-8046),(-8046),(-10240),(-18432),(-47397),(-32622),(-16238),(-8046),(-8046),282624,(-26624),(-34816),0,(-40814),25307,86016,86016,(-24430),(-40814),0],(-7),(-7),(-160475)⟩
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,15945,25454,28526,28526,25454,17115,0],#[(-7168),0,13166,25454,25454,13166,0,(-3072)],#[(-13166),0,12288,19456,19456,12288,0,(-9070)]],(-21),13824,2^60⟩ ⟨donors21,true,#[#[0,9070,21358,28526,28526,25454,13166,0],#[0,7168,101961,177006,36279,25454,13166,7753],#[(-36279),(-19456),(-7168),0,0,(-12288),(-25454),(-28526)]],(-21),1536,2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,2779,0,0,1317,0,0,0,0,0,5120,0,5120,585,0,5120,0,0,0,0,0,5120,5120,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,5120,0,(-5120),0,0,0,5120,5120,0,4096,0,0,5120,0,0,0,0,0,5120,0,0,5120,0,0],#[0,0,(-5120),0,0,(-5120),0,0,0,0,0,(-5120),0,0,(-4096),0,(-5120),(-5120),0,0,0,5120,0,(-5120),0,0,0,0,0,0,(-5120),0,0,0,0,0,0,0,0,0,(-5120),(-5120),0,0,0,0,0,(-5120),0,(-585),(-5120),0,(-5120),0,0,0,0,0,(-1317),0,0,(-2779),0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-11264),(-11264),(-11264),(-11264),0,0,0,0,(-11264),0,0,(-11264),0,0,0,0,(-11264),0,0,(-11264),0,0,0,0,(-7168),(-11264),(-11264),(-11264),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11264,11264,11264,7168,0,0,0,0,11264,0,0,11264,0,0,0,0,11264,0,0,11264,0,0,0,0,11264,11264,11264,11264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24 : Tariff := .one ⟨#[47],(-7),7⟩ 23
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,10240,0,6144,6437,0,0,0,9070,0,6144,(-4096),0,(-9216),0,10240,0,0,0,0,0,0,10240,3218,8192,0,0,0,0,6144,16384,13458,8192,0,0,0,0,8192,6144,10240,0,10240,0,0,10240,0,10240,0,10240,0,6144,8192,0,(-5120),0,0,0,10240,16384,6144,10240,0,0],#[0,0,(-10240),(-6144),(-16384),(-10240),0,0,0,5120,0,(-8192),(-6144),0,(-10240),0,(-10240),0,(-10240),0,0,(-10240),0,(-10240),(-6144),(-8192),0,0,0,0,(-8192),(-13458),(-16384),(-6144),0,0,0,0,(-8192),(-3218),(-10240),0,0,0,0,0,87479,(-10240),0,9216,0,4096,(-6144),0,(-9070),0,0,0,(-6437),(-6144),0,(-10240),0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,6144,0,0,2341,0,0,0,0,0,6144,6144,0,585,0,6144,0,0,0,0,0,0,6144,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,6144,0,(-1609),0,0,0,0,(-1024),0,0,0,6144,0,0,6144,0,0],#[0,0,(-6144),0,0,(-6144),0,0,0,1024,0,0,0,82944,1609,0,(-6144),0,0,0,0,0,6144,0,1024,0,0,0,0,0,0,0,1024,(-6144),0,0,0,0,0,0,(-6144),0,0,0,0,0,82944,(-6144),0,(-585),0,(-6144),(-6144),0,0,0,0,0,(-2341),0,0,(-6144),0,0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,0,(-3950),(-15214),(-15214),(-5998),0,0,0,(-9216),0,0,(-5998),(-9216),(-14629),0,(-5998),(-9216),0,0,0,0,0,2341,(-15214),(-5998),0,0,0,0,(-5998),(-15214),(-15214),(-5998),0,0,0,0,(-5998),(-15214),(-5998),(-9216),0,0,0,0,(-9216),2341,1024,(-5120),0,0,0,(-9216),(-13458),(-4242),0,4096,(-5120),(-15214),(-15214),(-5998),0,0],#[0,4242,5998,15214,15214,5998,(-4096),0,4242,13458,9216,5998,5998,0,104741,(-1024),5998,9216,0,0,0,0,9216,5998,15214,5998,0,0,0,0,5998,15214,15214,5998,0,0,0,0,5998,15214,5998,5413,0,0,0,0,9216,5998,5413,14629,9216,5998,5998,0,9216,0,0,5413,5998,15214,15214,5998,0,0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-2926),(-6144),(-6144),(-12288),(-6144),(-4096),0,(-5266),878,0,0,(-6144),0,(-6144),0,(-6144),0,0,0,0,0,0,(-6144),(-6144),0,0,0,0,0,0,(-6144),(-12288),(-6144),0,0,0,0,0,(-6144),(-6144),0,0,0,0,0,0,(-3803),(-2926),(-4974),0,0,0,0,6144,2341,0,1170,0,(-6144),43886,(-6144),0,0],#[0,0,6144,0,6144,0,(-1170),0,(-2341),(-6144),0,0,0,0,4974,2926,3803,0,0,0,0,0,0,6144,6144,0,0,0,0,0,6144,12288,6144,0,0,0,0,0,0,6144,6144,0,0,0,0,0,0,6144,0,6144,0,6144,0,0,(-878),5266,0,4096,6144,12288,6144,6144,2926,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,0,(-8192),(-8192),0,0,0,0,0,(-6144),0,0,(-6144),0,0,0,(-8192),0,0,0,2048,(-8192),0,0,(-8192),2048,0,0,0,(-8192),0,0,0,(-6144),2048,0,(-14336),0,0,0,0,0,(-8192),(-8192),0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,8192,8192,0,0,0,0,0,14336,0,(-2048),6144,0,0,0,8192,0,0,0,(-2048),8192,0,0,8192,(-2048),0,0,0,8192,0,0,0,6144,0,0,6144,0,0,0,0,0,8192,8192,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,0,(-15360),(-15360),0,0,0,0,(-3072),(-9216),0,0,(-9216),(-3072),0,0,(-15360),0,0,0,0,(-15360),0,0,(-15360),0,0,0,0,(-15360),0,0,0,(-9216),0,0,(-9216),0,0,0,0,0,(-15360),(-15360),(-3072),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,3072,15360,15360,0,0,0,0,0,9216,0,0,9216,0,0,0,15360,0,0,0,0,15360,0,0,15360,0,0,0,0,15360,0,0,3072,9216,0,0,9216,3072,0,0,0,0,15360,15360,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,6583,12288,8192,16384,24576,29989,0,(-9801),0,8192,0,8192,16384,27648,35840,(-13019),(-8192),0,0,0,0,20187,28379,(-8192),0,0,0,0,0,11995,20187,(-13605),0,0,0,0,0,3218,11410,(-21797),(-8192),0,0,0,0,11410,19602,(-29257),(-16384),0,0,0,(-8192),8192,16384,0,(-23406),(-17993),(-5705),2487,(-5705),0,0],#[0,0,5705,(-2487),9801,17993,23406,0,(-16384),0,8192,0,1609,9801,21065,29257,(-19602),(-8192),0,0,0,0,13605,21797,(-11410),0,0,0,0,0,5413,13605,(-19602),0,0,0,0,0,0,13458,(-28379),0,0,0,0,0,8192,13019,(-35840),(-16384),(-8192),(-8192),0,(-8192),29257,9801,0,(-29989),(-24576),(-16384),(-8192),(-12288),(-6583),0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[792576,833536,846336,901120,854016,1014272,867840,1024000,971776,1075200,858624,1435429,854016,1113600,1186304,1231872,854016,1400320,867840,1302529,1282926,1062400,837632,1413486,989184,1075200,1162387,1515886,866304,3487232,872448,1467978,1006592,954368,1062400,3386880,792576,980480,997888,1724416,792576,1916636,792576,1267201,1500014,941056,792576,3637760,867840,1336320,997888,1281024,792576,1723539,1036800,1821916,1024000,989184,792576,4440576,792576,1009664,1560210,1461395],#[0,655506,197632,0,0,197632,655506,0,651849,0,(-327680),(-475136),(-475136),(-327680),585,665600,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),205970,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),205970,653019,4096,(-327680),(-475136),(-475136),(-327680),1755,665600,0,659602,201435,0,0,199972,659602,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[11],#[6,12],#[13],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[6,12,24],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,9006917779764281214,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9151314442816847742
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137524+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem sameFrame(q:Board)(h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):chart.frame.holds q:=by
 intro i hi
 have allPins:∀i:Cell,i∈chart.frame.pinned→i=29 ∨ i=35 ∨ i=47 ∨ i=59:=by decide +kernel
 rcases allPins i hi with rfl | rfl | rfl | rfl
 · exact h30
 · exact h36
 · exact h48
 · exact h60
theorem compactExclusionTable : ∀s:Cell, (s∈([0,7,48,56,57,63]:List Cell)) ∨ chart.extra 23 s=true:=by decide +kernel
theorem constrainedChair:∀s:Cell,s≠0→s≠7→s≠48→s≠56→s≠57→s≠63→chart.extra 23 s=true:=by
 intro s h0 h7 h48 h56 h57 h63
 have entry:=compactExclusionTable s
 simpa [h0,h7,h48,h56,h57,h63] using entry
theorem otherMasks:∀i:Cell,i≠23→(chart.allowedSeats[i.val]?.getD (2^64-1))=2^64-1:=by decide +kernel
theorem allowed(q:Board)(h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0)(not48:q 23≠48) (not57:q 23≠57):∀i,chart.extra i (q i)=true:=by
 intro l
 by_cases e:l=23
 · subst l
   apply constrainedChair
   · intro bad
     exact (by decide : (23:Cell)≠59) (q.injective (bad.trans h60.symm))
   · intro bad
     exact (by decide : (23:Cell)≠47) (q.injective (bad.trans h48.symm))
   · exact not48
   · intro bad
     exact (by decide : (23:Cell)≠35) (q.injective (bad.trans h36.symm))
   · exact not57
   · intro bad
     exact (by decide : (23:Cell)≠29) (q.injective (bad.trans h30.symm))
 · unfold Sheet.extra
   rw [otherMasks l e]
   exact (by decide +kernel : ∀s:Cell,(2^64-1:Nat).testBit s.val=true) (q l)
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
open Finset
def frame : Frame := ⟨{23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,11,17,41,53],#[23,29,35,47,59],#[5,5,5,5,5,0,5,5,5,5,5,1,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[16,0,0,0,16,(-16),0,0],#[0,16,0,0,0,0,(-16),0],#[0,0,(-16),0,0,(-16),(-16),(-16)],#[0,0,16,0,0,0,0,(-16)],#[0,16,16,0,0,0,0,0]],(-30),(-32),2^60⟩ ⟨donors6,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,48,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,12,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),12,2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[12,0,12,12,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-49),12,2^60⟩
def donors10 : Donors := ⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors10,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,288,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,112,96,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,(-20),0,0,(-20),0,0],#[0,80,20,0,0,240,0,0],#[0,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,16,0,0,0,0,0]],(-35),0,2^60⟩
def bank12 : Tariff := .one ⟨#[23,35,47,59],(-2),(-14)⟩ 11
def donors13 : Donors := ⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,256,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,160,0,0,0,0,160,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[48,0,32,0,0,112,80,48],#[(-80),(-48),0,0,(-32),0,(-32),(-64)],#[(-80),(-112),0,0,(-32),0,(-32),(-64)],#[(-80),(-48),0,0,(-32),0,(-32),(-64)]],(-28),(-176),2^60⟩ ⟨donors14,true,#[#[0,0,0,(-48),(-48),0,0,0],#[0,0,48,48,48,48,0,0],#[0,0,48,48,48,48,0,0],#[0,0,48,48,48,48,0,0]],(-28),0,2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,(-32),(-32),(-96),(-96),(-32),(-32),0,(-32),(-96),0,0,0,0,(-96),0,(-32),0,0,0,0,0,0,(-32),(-96),0,0,0,0,0,0,(-96),(-96),0,0,0,0,0,0,(-96),(-32),0,0,0,0,0,0,(-32),0,(-64),0,0,0,0,0,32,0,0,(-32),(-96),(-96),(-32),0,0],#[0,(-32),0,64,64,0,(-32),0,(-64),(-32),(-32),0,0,(-32),32,0,0,(-32),(-32),(-32),(-32),(-32),(-32),0,64,0,(-32),(-32),(-32),(-32),0,64,64,0,(-32),(-32),(-32),(-32),0,64,0,0,(-32),(-32),(-32),(-32),0,0,0,64,0,0,0,0,64,0,0,0,0,64,64,0,0,0],0,0,(-32)⟩
def donors16 : Donors := ⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[(-96),96,0,32,32,0,192,256],#[0,192,256,448,512,480,672,736],#[0,192,256,448,512,480,672,736]],(-28),992,2^60⟩ ⟨donors16,true,#[#[0,(-64),(-256),(-224),(-288),(-480),(-64),0],#[0,(-64),(-256),(-224),(-288),(-480),(-512),(-736)],#[480,416,224,256,192,0,0,(-256)]],(-14),(-256),2^60⟩
def donors17 : Donors := ⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,0,0,0,0,144]],(-21),32,2^60⟩ ⟨donors17,true,#[#[2048,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,0,0,0,0,144]],(-21),32,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-208),(-16),80,80,(-16),272,0,0,(-16),176,272,272,176,0,304,(-208),80,272,368,368,288,192,0,(-208),80,272,368,384,384,288,96,0,(-16),176,288,384,384,288,96,0,(-208),0,192,288,288,192,0,0,0,(-192),0,96,96,0,(-192),0,0,0,0,(-192),(-192),0,0],#[0,(-408),0,0,0,0,(-408),0,(-468),0,0,0,0,0,0,(-392),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-392),0,(-472),0,0,0,0,(-472),0],7,(-7),0⟩
def donors19 : Donors := ⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,48,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,36],#[0,0,0,0,0,0,0,36],#[0,0,48,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,0,0,0,0,0,0,0,0,0,0,256,384,384,256,0,0,0,256,512,640,640,512,256,0,160,416,640,768,768,640,384,0,288,544,672,768,768,640,384,0,288,544,672,672,640,512,256,0,160,416,544,544,416,256,0,0,0,256,384,384,256,0,0],#[0,(-832),0,0,0,0,(-832),0,(-864),0,0,0,0,0,0,(-800),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-704),0,(-800),0,0,0,0,(-800),0],(-7),(-7),0⟩
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[(-496),(-192),(-112),0,0,(-176),(-288),(-480)],#[(-512),(-320),(-128),0,0,(-192),(-304),(-480)],#[(-320),(-192),0,192,192,0,(-112),(-288)]],(-21),(-776),2^60⟩ ⟨donors21,true,#[#[0,192,384,480,480,384,192,0],#[(-192),0,256,352,352,192,0,(-128)],#[(-160),0,192,384,384,192,0,(-96)]],(-21),216,2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,80,0,0,80,0,0,0,(-80),0,0,0,0,0,0,80,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,80,0,(-48),0,0,0,0,80,0,0,0,364,0,0,80,0,0],#[0,0,(-80),0,0,(-80),0,0,0,(-80),0,0,0,0,48,(-32),(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,0,80,976,0,0,(-80),0,0,(-80),0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,(-176),0,0,0,0,0,0,0,0,64,0,0,(-16),(-112),0,0,(-16),(-112),(-176),(-176),(-112),64,0,0,48,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,(-176),0,(-16),(-112),(-176),(-176),(-112),(-16),0,0,0,(-16),0,0,(-16),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,16,0,0,16,0,0,0,16,112,176,176,112,16,0,176,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,(-64),112,176,176,112,16,0,0,112,16,0,0,(-64),0,0,0,0,0,0,0,0,4224,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,160,208,208,160,0,0,0,(-160),0,176,176,0,160,0,160,0,0,0,0,0,0,160,208,176,0,0,0,0,176,208,208,176,0,0,0,0,176,208,160,0,0,0,0,0,0,160,0,160,0,176,176,0,160,0,0,0,160,208,208,160,0,0],#[0,0,(-160),(-208),(-208),(-160),0,0,416,(-160),0,(-160),(-160),0,(-160),0,(-160),0,0,0,0,0,0,(-160),(-208),(-160),0,0,0,0,(-160),(-208),(-208),(-160),0,0,0,0,(-160),(-208),(-160),0,0,0,0,0,0,(-160),0,(-160),0,(-160),(-160),0,160,0,0,192,(-160),(-208),(-208),(-160),480,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,2240,96,0,0,96,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,96,0,96,0,0,0,0,96,0,0,0,96,0,0,96,0,0],#[0,0,(-96),0,0,(-96),0,0,0,(-96),0,0,0,0,(-96),800,(-96),0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,(-96),0,0,(-96),640,0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,(-96),(-240),(-240),(-240),(-240),0,0,(-96),(-240),0,0,0,0,(-240),0,(-144),0,0,0,0,0,0,(-144),(-240),0,0,0,0,0,0,(-240),(-240),0,0,0,0,0,0,(-240),(-144),0,0,0,0,0,0,(-144),0,(-144),0,0,0,0,(-144),0,0,0,(-144),(-240),(-240),(-144),0,0],#[0,0,144,240,240,144,0,0,0,144,0,96,96,0,144,0,144,0,0,0,0,0,0,144,240,96,0,0,0,0,96,240,240,96,0,0,0,0,96,240,144,96,0,0,0,0,96,144,0,240,96,96,96,96,240,96,0,96,240,240,240,240,96,0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-16),0,0,0,0,(-16),0,(-80),0,0,0,0,0,0,(-16),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-64),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,16,0,0,0,0,16,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,(-448),(-224),(-224),0,(-224),0,0,0,(-224),0,(-224),(-224),0,(-224),0,0,0,(-192),(-64),(-64),(-192),0,(-224),(-224),(-224),(-64),0,0,(-64),(-224),0,(-256),(-224),(-64),0,0,(-64),(-224),(-224),(-224),(-48),(-192),(-64),(-64),(-192),0,0,0,(-224),112,(-224),(-224),0,(-224),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,224,0,224,224,0,224,0,0,0,192,64,64,192,48,224,224,224,64,0,0,64,224,256,0,224,64,0,0,64,224,224,224,0,192,64,64,192,0,0,0,224,0,224,224,0,224,0,0,0,224,0,224,224,3296,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,(-176),0,160,240,0,0,0,0,64,240,0,0,240,64,0,0,240,0,0,0,0,240,0,160,0,0,0,0,0,0,160,160,0,0,0,0,0,0,160,0,240,0,0,0,0,240,0,0,240,240,0,0,240,240,0,0,0,0,160,160,0,0,0],#[0,0,0,(-160),(-160),0,0,0,0,(-240),(-240),0,0,(-240),(-240),0,0,(-240),0,0,0,0,(-240),0,(-160),0,0,0,0,0,0,(-160),(-160),0,0,0,0,0,0,(-160),0,(-240),0,0,0,0,(-240),0,0,(-64),(-240),0,0,(-240),(-64),0,0,0,0,(-240),(-160),0,2688,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,224,352,224,448,576,640,0,(-32),96,224,96,320,448,512,768,(-160),0,0,0,0,64,448,576,0,0,0,0,0,0,320,448,0,0,0,0,0,0,96,224,(-384),0,0,0,0,0,224,352,0,0,0,0,0,0,96,384,0,(-448),(-384),0,0,(-160),0,0],#[0,32,160,32,256,384,448,0,(-224),0,32,0,128,256,320,576,(-352),0,0,0,0,0,256,384,0,0,0,0,0,0,128,256,(-64),0,0,0,0,0,0,32,(-576),0,0,0,0,0,32,160,0,(-64),0,0,0,0,0,32,0,(-640),(-576),(-64),0,(-352),(-224),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12288,12928,13128,13984,13248,15816,13464,16000,15136,16800,13300,20168,13248,17400,18504,19232,13248,22232,13464,23200,19600,16600,12992,38184,15408,16800,18160,23640,13344,54488,13776,23040,15680,14864,16600,52920,12288,15272,15544,26752,12288,29360,12288,19848,23408,14608,12288,56840,13464,20928,15544,20064,12288,26880,16200,28392,16000,15456,12288,69384,12288,15440,24600,23328],#[0,10304,3040,0,0,3040,10304,0,10272,0,(-5072),(-7328),(-7328),(-5072),0,10336,3040,(-5072),(-9216),(-11008),(-11008),(-9216),(-5072),3040,0,(-7328),(-11008),(-12032),(-12032),(-11008),(-7328),0,0,(-7328),(-11008),(-12032),(-12032),(-11008),(-7328),0,3040,(-5072),(-9216),(-11008),(-11008),(-9216),(-5072),3040,0,96,(-5072),(-7328),(-7328),(-5072),96,10432,0,10336,3040,0,0,3040,10336,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[6,12],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,9150891678440095614,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9151032967840137086
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137572+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem sameFrame(q:Board)(h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):chart.frame.holds q:=by
 intro i hi
 have allPins:∀i:Cell,i∈chart.frame.pinned→i=23 ∨ i=29 ∨ i=35 ∨ i=47 ∨ i=59:=by decide +kernel
 rcases allPins i hi with rfl | rfl | rfl | rfl | rfl
 · exact h24
 · exact h30
 · exact h36
 · exact h48
 · exact h60
theorem compactExclusionTable : ∀s:Cell, (s∈([0,7,23,31,39,47,48,56,63]:List Cell)) ∨ chart.extra 11 s=true:=by decide +kernel
theorem constrainedChair:∀s:Cell,s≠0→s≠7→s≠23→s≠31→s≠39→s≠47→s≠48→s≠56→s≠63→chart.extra 11 s=true:=by
 intro s h0 h7 h23 h31 h39 h47 h48 h56 h63
 have entry:=compactExclusionTable s
 simpa [h0,h7,h23,h31,h39,h47,h48,h56,h63] using entry
theorem otherMasks:∀i:Cell,i≠11→(chart.allowedSeats[i.val]?.getD (2^64-1))=2^64-1:=by decide +kernel
theorem allowed(q:Board)(h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0)(not23:q 11≠23) (not31:q 11≠31) (not39:q 11≠39) (not47:q 11≠47):∀i,chart.extra i (q i)=true:=by
 intro l
 by_cases e:l=11
 · subst l
   apply constrainedChair
   · intro bad
     exact (by decide : (11:Cell)≠59) (q.injective (bad.trans h60.symm))
   · intro bad
     exact (by decide : (11:Cell)≠47) (q.injective (bad.trans h48.symm))
   · exact not23
   · exact not31
   · exact not39
   · exact not47
   · intro bad
     exact (by decide : (11:Cell)≠23) (q.injective (bad.trans h24.symm))
   · intro bad
     exact (by decide : (11:Cell)≠35) (q.injective (bad.trans h36.symm))
   · intro bad
     exact (by decide : (11:Cell)≠29) (q.injective (bad.trans h30.symm))
 · unfold Sheet.extra
   rw [otherMasks l e]
   exact (by decide +kernel : ∀s:Cell,(2^64-1:Nat).testBit s.val=true) (q l)
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
open Finset
def frame : Frame := ⟨{23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,11,17,41,53],#[23,29,35,47,59],#[5,5,5,5,5,0,5,5,5,5,5,1,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[(-16),0,(-16),0,0,(-16),0,32],#[0,(-16),0,0,0,0,(-16),0],#[0,16,0,16,16,0,16,0],#[0,16,0,16,16,0,16,0],#[(-16),12,0,0,0,(-16),0,0]],(-28),(-32),2^60⟩ ⟨donors6,true,#[#[32,0,(-16),0,0,(-16),0,(-16)],#[0,(-16),0,(-16),(-32),(-32),(-80),(-64)],#[0,16,0,0,16,0,(-16),(-48)],#[0,16,0,0,16,0,(-16),(-48)],#[16,(-16),0,0,16,0,(-16),(-32)]],(-40),(-144),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-40),0,2^60⟩
def donors9 : Donors := ⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,12,0,0,0,0,0]],(-35),12,2^60⟩ ⟨donors9,true,#[#[12,0,0,0,12,0,0,(-12)],#[12,0,0,0,12,0,0,(-12)],#[0,0,0,0,0,0,(-12),(-12)],#[0,0,0,12,0,0,(-12),(-12)],#[0,0,0,0,0,0,(-12),(-12)],#[0,0,0,0,0,0,(-12),(-12)]],(-49),(-24),2^60⟩
def donors10 : Donors := ⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,1,33,0,0,(-1),1,0],#[97,33,0,32,33,0,0,(-1)],#[0,(-33),(-1),0,0,(-1),(-33),(-32)],#[0,2,1,33,32,1,352,0]],(-28),(-33),2^60⟩ ⟨donors10,true,#[#[0,(-1),1,0,0,1,1,0],#[0,0,(-1),0,0,(-1),1,0],#[0,1,1,0,1,0,0,(-1)],#[(-1),1,0,0,1,0,0,(-1)]],(-28),(-2),2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,64,0,0,32,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,80,0,0,80,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[1920,0,0,0,0,0,0,0],#[0,0,0,0,0,208,0,0],#[20,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩
def bank12 : Tariff := .one ⟨#[23,35,47,59],0,(-12)⟩ 11
def donors13 : Donors := ⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,128,0,0,0,0,128,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[2080,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-12),0,(-48),(-48),0,(-12),0],#[(-36),(-48),0,0,0,0,(-48),(-36)],#[(-60),(-48),(-24),0,0,0,(-48),(-60)],#[0,(-12),36,48,48,36,(-12),0]],(-28),(-120),2^60⟩ ⟨donors14,true,#[#[0,0,0,(-12),(-12),36,36,36],#[(-48),(-48),0,0,0,0,(-12),(-12)],#[(-96),(-48),0,0,(-12),(-12),(-60),(-60)],#[(-84),(-84),0,48,0,0,(-48),(-48)]],(-28),(-156),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,(-36),(-64),(-100),(-100),(-64),0,0,0,(-100),0,0,0,0,(-64),0,(-76),0,0,0,0,0,0,(-64),(-100),0,0,0,0,0,0,(-100),(-100),0,0,0,0,0,0,(-100),(-76),0,0,0,0,0,0,(-64),(-96),(-32),0,0,0,0,(-64),0,0,0,(-64),(-100),(-100),(-64),0,0],#[0,0,64,100,100,64,0,0,0,64,0,36,36,0,32,96,64,0,0,0,0,0,12,76,100,36,0,0,0,0,36,100,100,36,0,0,0,0,36,100,64,0,0,0,0,0,36,76,0,64,0,36,36,36,100,36,0,0,64,100,100,64,36,0],0,0,0⟩
def donors16 : Donors := ⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-132),(-256),(-196),(-196),(-256),(-64),0],#[0,308,256,448,512,452,644,708],#[0,192,256,448,512,452,644,708]],(-28),708,2^60⟩ ⟨donors16,true,#[#[256,192,0,0,(-64),(-256),(-320),(-512)],#[256,192,0,0,(-64),(-256),(-320),(-512)],#[256,212,0,0,(-64),(-256),(-320),(-512)]],(-14),0,2^60⟩
def donors17 : Donors := ⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,96,0],#[0,0,0,0,0,0,0,0],#[32,0,0,144,0,0,0,32]],(-21),32,2^60⟩ ⟨donors17,true,#[#[2080,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,144,0,0,0,0]],(-21),32,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,0,12,108,108,12,0,0,0,(-24),168,264,264,168,72,(-24),0,72,264,360,360,360,264,72,0,72,264,360,456,456,360,168,0,(-24),168,360,456,456,360,168,0,0,72,264,360,360,264,72,0,0,0,72,168,168,72,428,0,0,12,0,0,0,0,0],#[0,(-480),0,0,0,0,(-480),0,(-672),0,0,0,0,0,0,(-384),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-728),0,0,0,0,0,0,(-420),0,0,0,0,0,0,(-612),0],7,(-7),0⟩
def donors19 : Donors := ⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,16,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,0,0,0,(-160),(-160),0,0,127,0,(-160),96,224,224,96,(-160),96,0,98,352,480,480,352,96,0,98,354,482,608,608,480,224,0,226,482,610,610,608,480,224,0,226,482,610,610,482,352,96,160,98,354,482,482,354,98,(-32),0,0,98,226,226,98,0,0],#[0,(-773),0,0,0,0,(-804),0,(-759),0,0,0,0,0,0,(-642),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-896),0,0,0,0,0,0,(-642),0,0,0,0,0,0,(-640),0],(-7),(-7),0⟩
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,256,544,668,668,544,352,0],#[(-256),0,352,544,544,352,0,(-124)],#[(-352),0,256,448,448,256,0,(-220)]],(-21),216,2^60⟩ ⟨donors21,true,#[#[0,384,544,668,668,544,352,0],#[(-604),(-364),0,192,192,0,(-352),(-476)],#[(-604),(-232),0,192,192,0,(-252),(-476)]],(-21),(-388),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,80,0,0,80,0,0,0,0,0,0,0,0,36,0,80,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,80,0,68,0,0,0,0,36,0,0,0,80,0,0,80,0,0],#[0,0,(-80),0,0,(-80),804,0,0,(-36),0,0,0,0,(-68),0,(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,(-80),0,(-36),0,0,0,0,0,0,0,0,(-80),0,0,(-80),0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,(-112),(-16),0,48,(-16),(-112),0,0,64,(-112),(-176),(-176),(-112),64,0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,(-176),0,64,(-112),(-176),(-176),(-112),(-16),0,0,(-112),(-16),0,0,(-16),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,16,0,0,16,112,0,0,16,112,176,176,112,(-64),0,176,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,(-64),112,176,176,112,(-64),0,0,112,16,0,0,16,112,0,0,0,0,0,0,0,4284,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],0,2⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,(-160),0,80,80,0,0,0,(-160),0,(-160),0,0,(-160),0,(-160),0,(-160),0,0,0,0,(-160),0,80,0,0,0,0,0,0,80,80,0,0,0,0,0,0,80,0,(-160),0,0,0,0,(-160),0,0,0,(-160),0,0,(-160),0,(-160),0,0,0,80,80,0,0,0],#[0,0,0,(-80),(-80),0,564,0,160,0,160,0,0,160,0,0,0,160,0,0,0,0,160,0,(-80),0,0,0,0,0,0,(-80),(-80),0,0,0,0,0,0,(-80),0,160,0,0,0,0,160,0,160,0,160,0,0,160,0,160,0,0,0,(-80),(-80),0,160,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,96,0,0,324,0,0,0,0,0,0,0,0,36,0,96,0,0,0,0,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,96,0,68,0,0,0,0,36,0,0,0,324,0,0,96,0,0],#[0,0,(-96),0,0,(-96),724,0,0,(-36),0,0,0,0,(-68),0,(-96),0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),0,(-36),0,0,0,0,0,0,0,0,(-96),0,0,(-96),0,0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,(-220),(-364),(-192),(-192),(-144),0,0,(-48),(-192),0,0,0,0,(-144),0,(-192),0,0,0,0,0,0,(-324),(-192),0,0,0,0,0,0,(-180),(-192),0,0,0,0,0,0,(-180),(-144),0,0,0,0,0,0,(-256),0,(-124),0,0,0,0,(-144),(-112),0,0,(-124),(-192),(-192),(-144),0,0],#[0,0,144,192,192,124,(-20),0,112,144,0,48,48,0,124,0,256,112,0,0,0,0,0,144,180,36,0,0,0,0,48,192,180,36,0,0,0,0,48,192,324,180,0,0,0,0,48,192,180,144,0,48,76,220,192,48,0,0,144,192,220,364,220,0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-64),(-4),0,0,(-4),(-132),0,(-72),0,0,0,0,0,(-36),8,8,0,0,0,0,0,0,(-28),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,(-28),(-72),0,0,0,0,0,0,8,0,0,(-4),0,0,(-4),0,0],#[0,0,4,0,0,4,(-92),0,(-8),0,0,0,0,0,0,72,28,0,0,0,0,0,0,(-8),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,(-8),(-8),36,0,0,0,0,0,72,0,0,36,0,0,4,64,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,(-224),0,(-16),(-16),0,0,0,0,0,224,48,48,224,0,0,0,224,80,0,0,80,224,0,(-16),48,0,0,0,0,48,(-16),(-16),48,0,0,0,0,48,0,0,224,80,0,0,80,224,0,0,0,224,48,48,224,0,0,0,0,0,(-16),(-16),0,0,0],#[0,2984,0,16,16,0,0,0,0,16,(-224),(-48),(-48),(-224),0,0,0,(-224),(-80),0,0,(-80),(-224),0,0,(-48),0,0,0,0,(-48),16,16,(-48),0,0,0,0,(-48),16,0,(-224),(-80),0,0,(-80),(-224),0,0,0,(-224),(-48),(-48),(-224),0,0,0,0,0,16,16,0,3084,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,240,128,240,240,0,0,0,240,240,0,0,240,60,0,0,272,0,0,0,0,240,0,128,0,0,0,0,0,0,240,128,0,0,0,0,0,0,128,0,240,0,0,0,0,240,0,0,240,272,0,0,240,128,0,0,0,0,128,240,240,0,0],#[0,0,(-240),(-240),(-128),0,0,0,0,(-128),(-240),0,0,(-240),(-240),0,0,(-240),0,0,0,0,(-240),0,(-128),0,0,0,0,0,0,(-128),(-240),0,0,0,0,0,0,(-128),0,(-240),0,0,0,0,(-240),0,0,(-60),(-240),0,0,(-240),(-240),0,0,0,(-240),(-240),(-128),(-240),2748,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,128,256,128,384,512,628,0,(-244),0,128,0,256,384,512,640,(-256),0,0,0,0,0,384,512,0,0,0,0,0,0,256,384,0,0,0,0,0,0,60,188,(-452),0,0,0,0,0,188,316,(-580),0,0,0,0,0,128,256,0,0,(-452),0,0,(-196),0,0],#[0,68,196,68,324,452,568,0,(-256),0,68,0,196,324,452,580,(-316),0,0,0,0,0,324,452,0,0,0,0,0,0,196,324,0,0,0,0,0,0,0,128,(-512),0,0,0,0,0,128,256,(-640),(-20),0,0,0,0,116,244,0,0,(-512),0,0,(-256),(-12),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12320,12960,13160,14016,13280,15832,13496,16000,15168,16800,13352,20276,13280,17388,18500,19260,13280,22288,13496,23068,20268,16600,13024,38184,15280,16800,18208,23628,13648,54488,13808,23228,15712,14896,16600,52920,12320,15304,15576,26852,12320,29280,12320,19876,23500,14640,12320,56840,13496,21116,15576,20092,12320,26816,16200,28428,16000,15216,12320,69384,12320,15472,24376,23168],#[0,10264,3012,0,0,3012,10232,0,10244,0,(-5104),(-7360),(-7360),(-5104),36,10360,3012,(-5104),(-9248),(-11040),(-11040),(-9248),(-5104),3012,0,(-7360),(-11040),(-12064),(-12064),(-11040),(-7360),0,0,(-7360),(-11040),(-12064),(-12064),(-11040),(-7360),0,3012,(-5104),(-9248),(-11040),(-11040),(-9248),(-5104),3012,10244,68,(-5104),(-7360),(-7360),(-5104),36,10360,0,0,3012,0,0,3012,10364,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[6,12],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,9007057965340950398,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9007199254740991870
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137584+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem sameFrame(q:Board)(h24:q 23=57) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):chart.frame.holds q:=by
 intro i hi
 have allPins:∀i:Cell,i∈chart.frame.pinned→i=23 ∨ i=29 ∨ i=35 ∨ i=47 ∨ i=59:=by decide +kernel
 rcases allPins i hi with rfl | rfl | rfl | rfl | rfl
 · exact h24
 · exact h30
 · exact h36
 · exact h48
 · exact h60
theorem compactExclusionTable : ∀s:Cell, (s∈([0,7,23,31,39,47,56,57,63]:List Cell)) ∨ chart.extra 11 s=true:=by decide +kernel
theorem constrainedChair:∀s:Cell,s≠0→s≠7→s≠23→s≠31→s≠39→s≠47→s≠56→s≠57→s≠63→chart.extra 11 s=true:=by
 intro s h0 h7 h23 h31 h39 h47 h56 h57 h63
 have entry:=compactExclusionTable s
 simpa [h0,h7,h23,h31,h39,h47,h56,h57,h63] using entry
theorem otherMasks:∀i:Cell,i≠11→(chart.allowedSeats[i.val]?.getD (2^64-1))=2^64-1:=by decide +kernel
theorem allowed(q:Board)(h24:q 23=57) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0)(not23:q 11≠23) (not31:q 11≠31) (not39:q 11≠39) (not47:q 11≠47):∀i,chart.extra i (q i)=true:=by
 intro l
 by_cases e:l=11
 · subst l
   apply constrainedChair
   · intro bad
     exact (by decide : (11:Cell)≠59) (q.injective (bad.trans h60.symm))
   · intro bad
     exact (by decide : (11:Cell)≠47) (q.injective (bad.trans h48.symm))
   · exact not23
   · exact not31
   · exact not39
   · exact not47
   · intro bad
     exact (by decide : (11:Cell)≠35) (q.injective (bad.trans h36.symm))
   · intro bad
     exact (by decide : (11:Cell)≠23) (q.injective (bad.trans h24.symm))
   · intro bad
     exact (by decide : (11:Cell)≠29) (q.injective (bad.trans h30.symm))
 · unfold Sheet.extra
   rw [otherMasks l e]
   exact (by decide +kernel : ∀s:Cell,(2^64-1:Nat).testBit s.val=true) (q l)
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
open Finset
def frame : Frame := ⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41,53],#[11,23,29,35,47,59],#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[1024,0,(-1024),0,0,(-1024),0,1024],#[0,0,(-1024),0,0,(-1024),0,1024],#[0,0,1024,0,0,1024,0,0],#[(-1024),0,0,(-1024),0,0,(-1024),0]],(-24),(-2048),2^60⟩ ⟨donors6,true,#[#[1024,0,(-1024),0,0,(-1024),0,(-3072)],#[1024,0,(-1024),0,0,(-1024),(-2048),(-3072)],#[1024,0,0,1024,0,(-1024),(-2048),(-3072)],#[9677,0,0,1024,0,(-1024),(-2048),(-3072)]],(-28),(-4096),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[(-410),0,0,0,409,0,0,409],#[(-410),0,0,409,409,0,768,1177],#[(-410),(-410),0,0,0,0,0,0],#[(-410),(-410),0,0,0,0,0,0],#[(-410),(-410),0,0,0,0,0,0],#[(-410),(-410),0,0,0,0,0,0]],(-35),(-463),2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[768,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-49),768,2^60⟩
def donors10 : Donors := ⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,0,0,0,0,(-2048)],#[0,0,(-2048),0,0,(-2048),0,(-2048)],#[0,(-2048),0,0,0,0,(-2048),(-2048)],#[0,2048,0,2048,2048,0,23347,0]],(-28),(-4096),2^60⟩ ⟨donors10,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,(-2048),0,0,0,0,(-2048),(-2048)],#[0,0,0,2048,2048,0,0,0]],(-28),(-2048),2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[1280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[1280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,6144,0,0,6144,0,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-3),(-7)⟩
def donors13 : Donors := ⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,6144,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-614),1434,1229,(-2662),410,205,0],#[0,(-205),2867,2662,2458,4506,614,410],#[0,(-205),2867,2662,2458,2253,614,410],#[0,(-205),2867,2662,2458,819,614,410]],(-28),409,2^60⟩ ⟨donors14,true,#[#[(-1843),0,2048,(-614),(-2867),(-819),0,2048],#[(-2048),0,2048,2867,4915,2662,0,2048],#[(-4096),(-2048),0,819,2867,614,(-1638),0],#[(-2048),0,2048,2867,4915,2662,0,2048]],(-28),(-2048),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,(-4096),(-4096),(-4096),(-4096),0,0,0,(-4096),0,0,0,0,(-4096),(-8192),(-4096),0,0,0,0,0,0,(-4096),(-4096),0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-4096),(-4096),0,0,0,0,0,0,(-4096),0,(-2253),0,0,0,0,(-3277),0,0,0,(-4096),(-4096),(-4096),(-4096),0,0],#[0,0,4096,4096,4096,4096,0,0,0,3277,0,0,0,0,2253,0,4096,0,0,0,0,0,0,4096,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,4096,0,0,0,0,0,0,4096,0,4096,0,0,0,0,4096,0,0,0,4096,4096,4096,4096,0,0],0,0,0⟩
def donors16 : Donors := ⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-5939),(-16179),(-10035),(-10035),(-16179),(-4096),0],#[(-28262),(-16179),(-12083),0,4096,0,12084,16180],#[(-28262),(-16179),(-12083),0,4096,0,12698,16180]],(-28),(-12083),2^60⟩ ⟨donors16,true,#[#[0,(-4096),(-16179),(-12083),(-10035),(-22118),(-26214),(-44442)],#[0,(-4096),(-16179),(-12083),0,(-28262),(-32358),(-44442)],#[0,(-4096),(-16179),(-12083),(-13517),(-28262),(-32358),(-44442)]],(-14),(-44442),2^60⟩
def donors17 : Donors := ⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,8192,0,0,0,0]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,6144,6144],#[0,0,0,0,0,0,0,0],#[2048,0,0,8192,0,0,0,10240]],(-21),2048,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-31130),(-18842),(-12698),(-12698),(-18842),(-1843),0,(-37274),(-18842),(-6554),(-410),(-410),(-6554),(-12698),(-1843),(-31130),(-12698),(-410),5734,5734,0,(-6144),(-16179),(-31130),(-12698),(-410),5734,6144,6144,0,0,(-37274),(-18842),(-6554),0,6144,6144,0,(-10035),(-49562),(-31130),(-18432),(-6144),0,0,(-6144),(-16179),0,(-49152),(-30720),(-18432),(-12288),(-12288),(-18432),(-28467),0,(-36864),(-36864),(-36864),(-30720),(-30720),(-36864),0],#[0,(-21095),(-8807),(-2663),(-2663),(-8807),(-18842),0,(-33383),(-14951),25702,3481,3481,(-2663),(-12288),(-18432),(-33383),(-14951),(-2663),3481,3481,0,0,(-6144),(-39527),(-21095),(-8807),(-2663),25702,6144,6144,0,(-51815),(-33383),(-21095),(-12288),0,6144,6144,0,(-66151),(-47719),(-35431),(-18432),(-6144),0,0,9420,0,(-66151),25702,(-30720),(-18432),(-12288),(-12288),(-18432),0,(-84583),(-66151),(-49152),(-36864),(-30720),(-30720),0],7,(-7),(-11162)⟩
def donors19 : Donors := ⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,2304],#[0,0,0,0,0,0,0,2304],#[0,0,2048,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,2048,0,0,2048,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,0,(-40960),(-24576),(-16384),(-16384),(-24576),0,0,(-40960),(-16384),0,8192,8192,0,(-16384),0,(-16384),0,16384,24576,24576,16384,0,0,0,16384,24576,32768,32768,24576,0,0,8192,24576,32768,32768,32768,24576,8192,0,8192,24576,32768,32768,24576,16384,0,0,0,16384,24576,24576,16384,0,(-2048),0,4915,0,8192,8192,0,0,0],#[0,(-36454),0,0,0,0,(-37274),0,(-37274),0,0,0,0,0,0,(-34816),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-34816),0,(-34816),0,0,0,0,(-34816),0],(-7),(-7),0⟩
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,11878,24166,36045,36045,24576,12288,0],#[0,11878,24166,36045,36045,23757,11469,0],#[0,11878,36045,36864,36864,24576,12288,0]],(-21),37580,2^60⟩ ⟨donors21,true,#[#[0,24166,24576,36045,36045,25805,12288,0],#[(-36454),(-24985),(-12288),0,0,(-11878),(-24166),(-36044)],#[(-36454),(-23756),0,12288,12288,0,(-24576),(-36044)]],(-21),(-34918),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,5120,5120,0,0,5120,5120,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,5120,0,1843,0,0,0,0,819,0,0,0,5120,0,0,5120,0,0],#[0,0,(-5120),0,0,(-5120),0,0,0,(-819),0,0,0,0,(-1843),0,(-5120),0,0,0,0,0,0,(-5120),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5120),0,0,0,0,0,0,(-5120),0,0,0,0,0,0,0,0,0,(-5120),(-5120),0,0,(-5120),(-5120),0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,(-11264),0,(-11264),(-11264),0,0,0,0,0,4096,0,0,4096,(-7168),0,(-11264),0,(-7168),(-11264),(-11264),(-7168),(-1024),0,0,0,(-11264),0,0,(-11264),3072,0,141312,0,(-11264),0,0,(-11264),0,0,0,(-1024),(-7168),(-11264),(-11264),(-7168),4096,0,0,0,4096,0,0,(-1024),(-7168),0,0,11264,0,0,0,0,0,0],#[0,0,0,0,0,0,(-11264),0,0,7168,1024,0,0,(-4096),0,0,0,(-4096),7168,11264,11264,7168,1024,0,0,0,11264,0,0,11264,0,0,39936,0,11264,0,0,11264,0,0,0,1024,7168,11264,11264,7168,0,11264,0,7168,(-4096),0,0,(-4096),0,0,0,0,0,11264,11264,0,263168,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,10240,0,4096,0,0,10240,0,0,4096,(-10240),0,0,(-10240),4096,0,38912,(-10240),0,0,0,0,(-10240),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38912,(-10240),0,0,0,0,(-10240),38912,0,5939,(-10240),0,0,(-10240),0,0,0,10240,38912,4096,4096,0,0,0],#[0,0,0,(-4096),(-4096),0,(-10240),0,0,0,10240,0,0,10240,0,0,0,10240,0,0,0,0,10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10240,0,0,0,0,10240,0,0,0,10240,0,0,10240,0,0,0,(-10240),0,0,(-4096),0,(-10240),0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,6144,6144,0,0,6144,6144,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,6144,0,1843,0,0,0,0,819,0,0,0,6144,0,0,6144,0,0],#[0,0,(-6144),0,0,(-6144),0,0,0,(-819),0,0,0,0,(-1843),0,(-6144),0,0,0,0,0,0,(-6144),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,0,(-6144),0,0,0,0,0,0,0,0,0,(-6144),(-6144),0,0,(-6144),(-6144),0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,35225,26009,(-1639),(-47719),(-26624),(-17408),0,44646,35430,16793,(-10855),(-56935),(-35840),(-26624),(-35840),35430,26214,(-1434),(-38503),(-84583),(-63488),(-54272),(-45056),7782,(-1434),(-29082),(-75162),(-120832),(-74752),(-47104),0,9216,0,(-27648),(-73728),(-74752),(-28672),(-1024),8192,36864,27648,0,(-27648),(-28672),(-1024),26624,35840,0,36864,27648,0,(-1024),26624,35840,45056,0,46080,36864,9216,8192,35840,45056,0],#[0,0,44647,107111,108135,45671,(-1024),0,0,119399,273306,410215,411239,302695,45056,(-1024),46080,313549,556237,694477,695501,554599,300647,26624,134144,436429,708813,896205,868864,694887,411239,0,145408,447693,720077,904807,893543,693863,410215,107111,90112,346317,589005,716391,705127,554599,300647,28058,0,173056,273920,445031,433767,312935,120218,410,0,62464,100557,152167,140903,55911,9831,0],0,0,45056⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,819,0,0,0,0,0,0,2253,0,0,0,0,0,0,(-1434),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,(-1434),0,819,0,0,0,0,0,0],#[0,0,0,0,0,0,(-819),0,1434,0,0,0,0,0,0,(-12288),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2253),0,0,0,0,0,0,(-819),0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,(-14336),(-17408),(-14336),0,0,0,87040,7168,(-14336),(-14336),0,14336,0,(-14336),7168,(-12288),(-4096),(-4096),(-12288),0,(-14336),0,(-14336),(-4096),0,0,(-4096),(-14336),0,87040,(-14336),(-4096),0,0,(-4096),(-14336),(-14336),0,0,(-12288),(-4096),(-4096),(-12288),0,0,0,14336,0,(-14336),(-14336),(-3072),(-14336),0,0,0,0,(-14336),(-3072),11264,0,0],#[0,0,(-11264),3072,14336,0,0,0,0,14336,3072,14336,14336,0,(-14336),0,0,0,12288,4096,4096,12288,0,0,14336,14336,4096,0,0,4096,14336,0,17408,14336,4096,0,0,4096,14336,0,14336,0,12288,4096,4096,12288,0,14336,0,(-14336),0,14336,14336,0,(-14336),0,0,0,14336,17408,14336,0,203776,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,0,(-6144),0,(-15360),0,0,15360,0,(-15360),(-15360),0,0,0,15360,0,(-9216),0,0,(-9216),0,15360,0,(-15360),0,0,0,0,(-15360),0,(-15360),(-15360),0,0,0,0,(-15360),0,0,0,(-9216),0,0,(-9216),0,15360,0,0,0,(-15360),(-15360),0,15360,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,(-15360),0,15360,15360,0,0,0,(-15360),0,9216,0,0,9216,0,0,0,15360,0,0,0,0,15360,0,0,15360,0,0,0,0,15360,0,(-15360),0,9216,0,0,9216,0,(-15360),0,0,0,15360,15360,0,(-15360),0,0,15360,0,6144,0,0,180224,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,15974,24166,15974,28058,36250,44032,0,(-410),7782,15974,7782,19866,28058,35840,28058,(-8192),0,0,0,0,3482,28058,36250,0,0,0,0,0,0,19866,0,(-8192),(-3891),0,0,0,0,7782,15974,(-20275),(-8192),0,0,0,0,15974,24166,0,(-16384),0,0,0,0,8192,16384,0,(-28058),(-20275),0,0,(-8192),0,0],#[0,0,8192,0,12083,20275,28058,0,(-16384),0,0,0,3891,12083,19866,12083,(-24166),0,0,0,0,0,12083,20275,0,0,0,0,0,0,3891,0,(-1434),0,0,0,0,0,0,0,(-36250),0,0,0,0,0,0,8192,0,(-4096),0,0,0,0,0,410,0,(-44032),(-36250),(-1434),0,(-24166),(-15974),0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[787456,828416,841216,896000,848896,1012224,862720,1024000,969728,1075200,853504,1344000,848896,1112986,1186304,1218765,848896,1407693,862720,1470464,1290445,1062400,832512,2443776,976896,1075200,1212621,1525658,855040,3487232,867328,1452238,1004544,952320,1062400,3386880,787456,978432,995840,1732609,787456,1895630,787456,1274368,1506304,935936,787456,3637760,862720,1353728,995840,1288192,787456,1729639,1036800,1827943,1024000,990208,787456,4440576,787456,1004544,1576449,1436264],#[0,653721,190464,0,0,190464,652902,0,652902,0,(-325632),(-470016),(-470016),(-325632),0,653311,190464,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),190464,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),0,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),0,190464,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),190464,0,1843,(-325632),(-470016),(-470016),(-325632),819,654131,0,654131,190464,0,0,190464,653312,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9151032965692653438
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137604+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem sameFrame(q:Board)(h12:q 11=31) (h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):chart.frame.holds q:=by
 intro i hi
 have allPins:∀i:Cell,i∈chart.frame.pinned→i=11 ∨ i=23 ∨ i=29 ∨ i=35 ∨ i=47 ∨ i=59:=by decide +kernel
 rcases allPins i hi with rfl | rfl | rfl | rfl | rfl | rfl
 · exact h12
 · exact h24
 · exact h30
 · exact h36
 · exact h48
 · exact h60
theorem otherMasks:∀i:Cell,(chart.allowedSeats[i.val]?.getD (2^64-1))=2^64-1:=by decide +kernel
theorem allowed(q:Board)(h12:q 11=31) (h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):∀i,chart.extra i (q i)=true:=by
 intro l
 unfold Sheet.extra
 rw [otherMasks l]
 exact (by decide +kernel : ∀s:Cell,(2^64-1:Nat).testBit s.val=true) (q l)
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
open Finset
def frame : Frame := ⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41,53],#[11,23,29,35,47,59],#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,0,16,32,32,16,0,16],#[(-16),0,0,16,16,0,(-16),0],#[0,(-16),0,0,16,16,0,(-16)],#[(-16),0,0,16,16,0,(-16),0]],(-22),(-16),2^60⟩ ⟨donors6,true,#[#[0,(-16),(-32),0,(-16),0,(-16),(-32)],#[0,(-16),0,0,16,0,(-16),(-32)],#[0,(-16),0,0,16,0,(-16),(-32)],#[0,(-16),0,0,16,0,(-16),(-32)]],(-28),(-64),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,16,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,96,96,0,0,0]],(-35),12,2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[16,0,0,0,16,0,0,0],#[0,0,0,0,0,0,0,0],#[160,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-49),12,2^60⟩
def donors10 : Donors := ⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,192,0,0,0]],(-28),0,2^60⟩ ⟨donors10,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,32,0,32,0,0,0,0]],(-28),0,2^60⟩
def donors11 : Donors := ⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,20,20,0,20,20],#[0,0,0,0,0,20,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,96,0,0,0,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[20,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-1),(-7)⟩
def donors13 : Donors := ⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,96,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-8),0,(-16),(-8),0,(-8),0],#[(-8),0,8,0,8,16,0,8],#[(-8),0,8,0,8,16,0,8],#[(-8),0,8,0,8,16,0,8]],(-28),(-8),2^60⟩ ⟨donors14,true,#[#[0,8,16,(-32),0,0,8,16],#[(-8),0,8,32,40,48,0,8],#[(-8),0,24,40,48,48,0,8],#[(-56),(-48),0,48,0,0,(-48),(-40)]],(-28),(-40),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,(-64),(-64),(-64),(-64),0,0,0,(-64),0,0,0,0,(-64),(-128),(-64),0,0,0,0,0,0,(-64),(-64),0,0,0,0,0,0,(-64),(-64),0,0,0,0,0,0,0,(-64),0,0,0,0,0,0,(-64),0,(-64),0,0,0,0,(-64),0,0,0,(-64),(-64),(-64),(-64),0,0],#[0,0,64,64,64,64,0,0,0,64,0,0,0,0,64,0,64,0,0,0,0,0,0,64,0,0,0,0,0,0,0,64,64,0,0,0,0,0,0,0,64,0,0,0,0,0,0,64,0,64,0,0,0,0,64,0,0,0,64,64,64,64,0,0],0,0,0⟩
def donors16 : Donors := ⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-80),(-240),(-144),(-144),(-240),(-64),0],#[0,176,240,416,480,496,688,752],#[0,192,256,432,496,512,688,752]],(-28),752,2^60⟩ ⟨donors16,true,#[#[240,176,0,96,0,(-176),(-240),(-416)],#[240,176,0,64,0,(-176),(-240),(-416)],#[240,176,0,64,0,(-176),(-240),(-416)]],(-14),64,2^60⟩
def donors17 : Donors := ⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,0,0,0,0,0]],(-21),32,2^60⟩ ⟨donors17,true,#[#[0,0,(-32),(-32),(-32),(-32),0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,128,128,0,0,0]],(-21),0,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-480),(-288),(-192),(-192),(-288),(-16),0,(-576),(-288),(-96),0,0,(-96),(-192),(-16),(-480),(-192),0,96,96,0,(-96),(-272),(-480),(-192),0,96,96,96,0,(-176),(-576),(-288),(-96),0,96,96,0,0,(-768),(-480),(-288),(-96),0,0,(-96),(-272),0,(-768),(-480),(-288),(-192),(-192),(-288),(-464),0,(-576),(-576),(-576),(-480),(-480),(-576),0],#[0,(-304),(-112),(-16),(-16),(-112),(-288),0,(-496),(-208),(-16),80,80,(-16),(-192),(-288),(-496),(-208),(-16),80,80,0,0,(-96),(-592),(-304),(-112),(-16),0,96,96,0,(-784),(-496),(-304),(-192),0,96,96,0,(-1040),(-752),(-560),(-288),(-96),0,0,(-96),0,(-1040),(-752),(-480),(-288),(-192),(-192),(-288),0,(-1328),(-1040),(-768),(-576),(-480),(-480),0],7,(-7),(-168)⟩
def donors19 : Donors := ⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,1680],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,0,(-384),(-128),0,0,(-128),0,0,(-384),0,256,384,384,256,0,0,0,256,512,640,640,512,256,0,256,512,640,768,768,640,384,0,384,640,768,768,768,640,0,0,384,640,768,768,640,512,256,0,256,512,640,640,512,256,0,0,0,256,384,384,256,0,0],#[0,(-800),0,0,0,0,(-800),0,(-800),0,0,0,0,0,0,(-800),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-800),0,(-800),0,0,0,0,(-800),0],(-7),(-7),0⟩
def donors21 : Donors := ⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,192,384,576,576,384,192,0],#[0,192,384,576,576,384,192,0],#[0,192,384,576,576,384,192,0]],(-21),600,2^60⟩ ⟨donors21,true,#[#[0,384,416,576,576,384,192,0],#[0,192,416,576,576,384,192,0],#[0,192,384,576,576,384,192,0]],(-21),600,2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,80,80,0,0,80,0,0,0,0,224,0,0,0,(-80),0,80,224,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,80,0,(-80),0,0,0,0,0,0,0,0,80,0,0,80,0,0],#[0,0,(-80),0,112,(-80),0,0,0,0,0,0,0,0,80,0,(-80),0,0,0,0,0,0,(-80),112,0,0,0,0,0,0,112,112,0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,(-80),0,128,0,0,0,0,112,816,0,816,(-80),112,112,(-80),(-80),0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,(-176),0,(-176),(-176),0,0,0,0,(-176),0,0,0,64,(-112),0,(-176),0,(-112),(-176),(-176),(-112),(-16),0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,0,0,(-16),(-112),(-176),(-176),(-112),64,0,0,(-112),64,0,0,(-16),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,16,0,0,(-64),112,0,0,(-64),112,176,176,112,16,0,0,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,16,112,176,176,112,0,1360,0,112,(-64),0,0,0,176,0,0,0,0,176,176,0,4112,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,320,160,0,0,160,0,0,320,160,0,0,0,0,0,0,160,0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,0,0,160,0,0,160,0,0],#[0,0,(-160),0,0,(-160),0,0,0,0,0,0,0,0,0,0,(-160),0,0,0,0,0,0,(-160),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-160),0,0,0,0,0,0,(-160),0,0,0,0,0,0,0,(-320),0,0,(-160),0,0,(-160),(-320),0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,96,96,0,0,96,0,0,0,0,288,0,0,0,(-96),0,96,0,0,0,0,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,96,0,(-96),0,0,0,0,0,0,0,0,96,0,0,96,0,0],#[0,0,(-96),0,128,(-96),0,0,0,0,0,0,0,0,96,0,(-96),0,0,0,0,0,0,(-96),128,0,0,0,0,0,0,128,128,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),0,144,0,0,0,0,128,736,0,0,(-96),128,128,(-96),(-96),0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,144,32,(-432),(-864),(-720),(-864),0,144,0,(-144),(-576),(-1008),(-864),(-1008),(-1152),0,(-144),(-576),(-1008),(-1440),(-1296),(-1440),(-1296),(-16),(-576),(-1008),(-1440),(-2160),(-1728),(-1296),(-1152),(-416),(-560),(-992),(-1712),(-1440),(-1008),(-576),0,16,(-128),(-560),(-992),(-848),(-576),(-144),0,0,16,(-128),(-560),(-416),(-144),0,144,0,160,16,(-416),(-272),0,144,0],#[0,0,272,416,560,416,(-16),0,0,432,4704,6416,6400,4704,1856,(-16),896,4912,8688,10864,10848,8672,1136,416,2064,1584,2016,13984,13952,1712,1280,1664,2256,1728,11232,14160,13952,10832,6400,0,1440,1584,2016,2160,2016,1584,864,688,0,1440,5456,1728,1584,1152,1872,0,0,1008,864,1008,864,432,0,0],0,0,144⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,16,136,0,0,0,16,0,16,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-192),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-16),0,(-16),0,0,0,0,(-16),0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,224,0,(-224),0,0,0,0,(-176),0,(-176),(-176),160,(-176),0,(-176),48,(-144),(-16),(-16),(-144),0,0,0,(-176),(-16),0,0,(-16),(-176),0,0,(-176),(-16),0,0,(-16),(-176),0,0,160,(-144),(-16),(-16),(-144),0,224,0,(-176),48,(-176),(-176),0,0,0,0,0,0,0,48,224,0,0],#[0,0,(-224),(-48),0,0,0,0,0,0,0,176,176,(-48),176,0,(-224),0,144,16,16,144,(-48),0,0,176,16,0,0,16,176,0,0,176,16,0,0,16,176,0,0,0,144,16,16,144,(-48),176,0,176,(-48),176,176,0,176,0,0,0,0,224,0,(-224),3136,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,240,0,0,0,0,0,0,(-96),0,(-240),(-240),0,(-112),0,(-240),0,(-144),0,0,(-144),0,0,0,(-240),0,0,0,0,(-240),(-96),0,(-240),0,0,0,0,(-240),0,(-240),0,(-144),0,0,(-144),0,240,0,(-96),0,(-240),(-240),0,(-96),0,0,0,0,(-96),0,240,0,0],#[0,0,(-240),0,96,0,0,0,0,96,0,240,240,0,96,0,(-240),0,144,0,0,144,0,240,96,240,0,0,0,0,240,0,96,240,0,0,0,0,240,0,0,0,144,0,0,144,0,240,0,112,0,240,240,0,96,0,0,0,0,0,0,(-240),2816,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,336,464,336,512,640,768,0,112,208,336,208,384,512,640,512,(-16),0,0,0,0,128,512,640,(-128),0,0,0,0,0,384,512,(-144),0,0,0,0,0,128,0,(-272),(-128),0,0,0,0,256,384,0,0,(-128),0,0,0,128,256,0,(-416),(-288),(-128),0,(-112),0,0],#[0,0,112,0,160,288,416,0,(-256),0,0,0,32,160,288,160,(-384),0,0,0,0,0,144,272,48,0,0,0,0,0,16,144,(-16),0,0,0,0,0,0,0,(-640),0,0,0,0,0,0,16,0,(-128),0,0,0,0,0,(-112),0,(-768),(-640),(-96),(-32),(-464),(-336),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12304,12944,13144,14000,13264,15832,13480,16000,15152,16800,13336,21000,13264,17400,18536,19296,13232,22008,13480,23264,20176,16600,13008,38184,15424,16800,18400,23840,13408,54488,13552,23472,15696,14880,16600,52920,12304,15288,15560,26880,12304,30216,12304,19912,23536,14624,12304,56840,13480,20992,15560,20128,12304,27048,16200,28512,16000,15424,12304,69384,12304,15696,25208,23120],#[0,10208,2976,0,0,2976,10208,0,10208,0,(-5088),(-7344),(-7344),(-5088),0,10208,2976,(-5088),(-9232),(-11024),(-11024),(-9232),(-5088),2976,0,(-7344),(-11024),(-12048),(-12048),(-11024),(-7344),0,0,(-7344),(-11024),(-12048),(-12048),(-11024),(-7344),0,2976,(-5088),(-9232),(-11024),(-11024),(-9232),(-5088),2976,0,16,(-5088),(-7344),(-7344),(-5088),0,10208,0,10208,2976,0,0,2976,10208,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9151032418084323198
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137613+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem sameFrame(q:Board)(h12:q 11=39) (h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):chart.frame.holds q:=by
 intro i hi
 have allPins:∀i:Cell,i∈chart.frame.pinned→i=11 ∨ i=23 ∨ i=29 ∨ i=35 ∨ i=47 ∨ i=59:=by decide +kernel
 rcases allPins i hi with rfl | rfl | rfl | rfl | rfl | rfl
 · exact h12
 · exact h24
 · exact h30
 · exact h36
 · exact h48
 · exact h60
theorem otherMasks:∀i:Cell,(chart.allowedSeats[i.val]?.getD (2^64-1))=2^64-1:=by decide +kernel
theorem allowed(q:Board)(h12:q 11=39) (h24:q 23=48) (h30:q 29=63) (h36:q 35=56) (h48:q 47=7) (h60:q 59=0):∀i,chart.extra i (q i)=true:=by
 intro l
 unfold Sheet.extra
 rw [otherMasks l]
 exact (by decide +kernel : ∀s:Cell,(2^64-1:Nat).testBit s.val=true) (q l)
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12
theorem sixPhysicalPairs(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h36:q 35=56)(high:4*137614≤original q)(B0:∀p:Board,C0.chart.frame.holds p→(∀i,C0.chart.extra i (p i)=true)→ original p≤4*137524)(B1:∀p:Board,C1.chart.frame.holds p→(∀i,C1.chart.extra i (p i)=true)→ original p≤4*137572)(B2:∀p:Board,C2.chart.frame.holds p→(∀i,C2.chart.extra i (p i)=true)→ original p≤4*137584)(B3:∀p:Board,C3.chart.frame.holds p→(∀i,C3.chart.extra i (p i)=true)→ original p≤4*137604)(B4:∀p:Board,C4.chart.frame.holds p→(∀i,C4.chart.extra i (p i)=true)→ original p≤4*137613):(q 23=48 ∧ (q 11=23 ∨ q 11=47)) ∨ (q 23=57 ∧ (q 11=23 ∨ q 11=31 ∨ q 11=39 ∨ q 11=47)):=by
 by_cases ha:q 23=48
 · left
   refine ⟨ha,?_⟩
   by_contra miss
   push_neg at miss
   obtain ⟨hn23,hn47⟩:=miss
   by_cases hb31:q 11=31
   ·
     have bound:=B3 q (C3.sameFrame q hb31 ha h30 h36 h48 h60) (C3.allowed q hb31 ha h30 h36 h48 h60 )
     omega
   by_cases hb39:q 11=39
   ·
     have bound:=B4 q (C4.sameFrame q hb39 ha h30 h36 h48 h60) (C4.allowed q hb39 ha h30 h36 h48 h60 )
     omega
   have hn31:=hb31
   have hn39:=hb39
   have bound:=B1 q (C1.sameFrame q ha h30 h36 h48 h60) (C1.allowed q ha h30 h36 h48 h60 hn23 hn31 hn39 hn47)
   omega
 · have hn48:=ha
   by_cases ha:q 23=57
   · right
     refine ⟨ha,?_⟩
     by_contra miss
     push_neg at miss
     obtain ⟨hn23,hn31,hn39,hn47⟩:=miss
     have bound:=B2 q (C2.sameFrame q ha h30 h36 h48 h60) (C2.allowed q ha h30 h36 h48 h60 hn23 hn31 hn39 hn47)
     omega
   · have hn57:=ha
     have bound:=B0 q (C0.sameFrame q h30 h36 h48 h60) (C0.allowed q h30 h36 h48 h60 hn48 hn57)
     omega
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid0:PublicEightPages.paidPage chart freeChairs 0=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid1:PublicEightPages.paidPage chart freeChairs 1=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid2:PublicEightPages.paidPage chart freeChairs 2=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid3:PublicEightPages.paidPage chart freeChairs 3=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid4:PublicEightPages.paidPage chart freeChairs 4=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid5:PublicEightPages.paidPage chart freeChairs 5=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid6:PublicEightPages.paidPage chart freeChairs 6=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem paid7:PublicEightPages.paidPage chart freeChairs 7=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
theorem originalBoardBound(q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true):original q≤4*137524:=by
 apply PublicEightPages.pageCover chart freeChairs 137524 _ trueChairs exactPayingDivisors (by decide) appropriateLimit q f h
 intro j;fin_cases j
 · exact paid0
 · exact paid1
 · exact paid2
 · exact paid3
 · exact paid4
 · exact paid5
 · exact paid6
 · exact paid7
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C0
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid0:PublicEightPages.paidPage chart freeChairs 0=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid1:PublicEightPages.paidPage chart freeChairs 1=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid2:PublicEightPages.paidPage chart freeChairs 2=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid3:PublicEightPages.paidPage chart freeChairs 3=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid4:PublicEightPages.paidPage chart freeChairs 4=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid5:PublicEightPages.paidPage chart freeChairs 5=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid6:PublicEightPages.paidPage chart freeChairs 6=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem paid7:PublicEightPages.paidPage chart freeChairs 7=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
theorem originalBoardBound(q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true):original q≤4*137572:=by
 apply PublicEightPages.pageCover chart freeChairs 137572 _ trueChairs exactPayingDivisors (by decide) appropriateLimit q f h
 intro j;fin_cases j
 · exact paid0
 · exact paid1
 · exact paid2
 · exact paid3
 · exact paid4
 · exact paid5
 · exact paid6
 · exact paid7
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C1
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid0:PublicEightPages.paidPage chart freeChairs 0=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid1:PublicEightPages.paidPage chart freeChairs 1=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid2:PublicEightPages.paidPage chart freeChairs 2=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid3:PublicEightPages.paidPage chart freeChairs 3=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid4:PublicEightPages.paidPage chart freeChairs 4=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid5:PublicEightPages.paidPage chart freeChairs 5=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid6:PublicEightPages.paidPage chart freeChairs 6=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem paid7:PublicEightPages.paidPage chart freeChairs 7=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
theorem originalBoardBound(q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true):original q≤4*137584:=by
 apply PublicEightPages.pageCover chart freeChairs 137584 _ trueChairs exactPayingDivisors (by decide) appropriateLimit q f h
 intro j;fin_cases j
 · exact paid0
 · exact paid1
 · exact paid2
 · exact paid3
 · exact paid4
 · exact paid5
 · exact paid6
 · exact paid7
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C2
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid0:PublicEightPages.paidPage chart freeChairs 0=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid1:PublicEightPages.paidPage chart freeChairs 1=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid2:PublicEightPages.paidPage chart freeChairs 2=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid3:PublicEightPages.paidPage chart freeChairs 3=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid4:PublicEightPages.paidPage chart freeChairs 4=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid5:PublicEightPages.paidPage chart freeChairs 5=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid6:PublicEightPages.paidPage chart freeChairs 6=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem paid7:PublicEightPages.paidPage chart freeChairs 7=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
theorem originalBoardBound(q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true):original q≤4*137604:=by
 apply PublicEightPages.pageCover chart freeChairs 137604 _ trueChairs exactPayingDivisors (by decide) appropriateLimit q f h
 intro j;fin_cases j
 · exact paid0
 · exact paid1
 · exact paid2
 · exact paid3
 · exact paid4
 · exact paid5
 · exact paid6
 · exact paid7
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C3
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid0:PublicEightPages.paidPage chart freeChairs 0=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid1:PublicEightPages.paidPage chart freeChairs 1=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid2:PublicEightPages.paidPage chart freeChairs 2=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid3:PublicEightPages.paidPage chart freeChairs 3=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid4:PublicEightPages.paidPage chart freeChairs 4=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid5:PublicEightPages.paidPage chart freeChairs 5=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid6:PublicEightPages.paidPage chart freeChairs 6=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem paid7:PublicEightPages.paidPage chart freeChairs 7=true:=by decide +kernel
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
theorem originalBoardBound(q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true):original q≤4*137613:=by
 apply PublicEightPages.pageCover chart freeChairs 137613 _ trueChairs exactPayingDivisors (by decide) appropriateLimit q f h
 intro j;fin_cases j
 · exact paid0
 · exact paid1
 · exact paid2
 · exact paid3
 · exact paid4
 · exact paid5
 · exact paid6
 · exact paid7
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.C4
end
section
namespace RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12
theorem originalScoresAbove137613ForceOnlySixNumberedPairs(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h36:q 35=56)(high:4*137614≤original q):(q 23=48 ∧ (q 11=23 ∨ q 11=47)) ∨ (q 23=57 ∧ (q 11=23 ∨ q 11=31 ∨ q 11=39 ∨ q 11=47)):=sixPhysicalPairs q h60 h30 h48 h36 high C0.originalBoardBound C1.originalBoardBound C2.originalBoardBound C3.originalBoardBound C4.originalBoardBound
end RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12
end
end NumberedEightGrid36HighPhysicalLandmarkLocalization

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := NumberedEightGrid36HighPhysicalLandmarkLocalization.RealEightGridDual.ReifiedOriginal.SixPlacementsOf24And12.originalScoresAbove137613ForceOnlySixNumberedPairs
