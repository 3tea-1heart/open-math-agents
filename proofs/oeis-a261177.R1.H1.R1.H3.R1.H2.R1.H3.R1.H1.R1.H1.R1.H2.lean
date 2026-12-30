import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Tile 12 at seat 47. Complete exact upper bound for all numbered boards in the indicated physical seat arena. -/
namespace ExactPhysicalTileTwelveAt47
section
namespace Grid
abbrev Cell := Fin 64
abbrev Board := Cell ≃ Cell
abbrev Row := Cell × List Cell
def row (s : Cell) : Nat := s.val / 8
def col (s : Cell) : Nat := s.val % 8
def moment (a n : Nat) : Int := 2*(a:Int)-7*(n:Int)
def step (m u v g a b : Nat) : Nat := (g+u*a+v*b)%m
def payRows (q : Board) (w : Cell → Cell → Int) (rs : List Row) : Int :=
  (rs.map fun r => w r.1 (q r.1)).sum
def RowSum (q : Board) (rs : List Row) : Nat := (rs.map fun r => row (q r.1)).sum
def ColSum (q : Board) (rs : List Row) : Nat := (rs.map fun r => col (q r.1)).sum
def fits (q : Board) (rs : List Row) : Prop := ∀r∈rs,q r.1∈r.2
/-- The ceiling is merely the initial infimum. Any finite value is sound since the fold is below every real choice. -/
def low (ss : List Cell) (v : Cell → Int) : Int :=
  ss.foldr (fun s z => min (v s) z) 1000000000000000
theorem low_le (ss : List Cell) (v : Cell → Int) (s : Cell) (inrow : s∈ss) : low ss v≤v s := by
  induction ss with
  | nil => simp at inrow
  | cons h t ih =>
    rcases List.mem_cons.mp inrow with eq|hh
    · subst s; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hh)
def lookup (t : Array Int) (g : Nat) : Int := t[g]?.getD 0
def init (m : Nat) (f : Nat → Int) : Array Int := ((List.range m).map f).toArray
/-- Compute one array of lower wages for every possible accumulated physical row/column index. -/
def table (m u v : Nat) (w : Cell → Cell → Int) (T : Array Int) : List Row → Array Int
 | [] => T
 | r::rs =>
   let tail := table m u v w T rs
   init m (fun g => low r.2 (fun s => w r.1 s + lookup tail (step m u v g (row s) (col s))))
end Grid
end
section
namespace Grid
def axis (b : Bool) (s : Cell) : Nat := if b then col s else row s
def lower (b : Bool) (ss : List Cell) : Nat := ss.foldr (fun s z=>min (axis b s) z) 8
def upper (b : Bool) (ss : List Cell) : Nat := ss.foldr (fun s z=>max (axis b s) z) 0
theorem interval (b : Bool) (ss : List Cell) (s : Cell) (hs : s∈ss) :
  lower b ss ≤ axis b s ∧ axis b s ≤ upper b ss := by
  induction ss with
  | nil => simp at hs
  | cons h t ih =>
    rcases List.mem_cons.mp hs with eq|hh
    · subst s; exact ⟨min_le_left _ _,le_max_left _ _⟩
    · obtain ⟨ha,hb⟩:=ih hh
      exact ⟨le_trans (min_le_right _ _) ha,le_trans hb (le_max_right _ _)⟩
def lb (b : Bool) (rs : List Row) : Nat := (rs.map fun r=>lower b r.2).sum
def ub (b : Bool) (rs : List Row) : Nat := (rs.map fun r=>upper b r.2).sum
theorem framed (b : Bool) (q : Board) (rs : List Row) (fit : fits q rs) :
  lb b rs ≤ (rs.map fun r=>axis b (q r.1)).sum ∧
  (rs.map fun r=>axis b (q r.1)).sum ≤ ub b rs := by
  induction rs with
  | nil => simp [lb,ub]
  | cons r rs ih =>
    have h := interval b r.2 (q r.1) (fit r (List.mem_cons_self ..))
    have z := ih (fun x hx=>fit x (List.mem_cons_of_mem _ hx))
    exact ⟨Nat.add_le_add h.1 z.1,Nat.add_le_add h.2 z.2⟩
def carry (w : Cell→Cell→Int) (p t : Int) (i s : Cell) : Int :=
  w i s+p*moment (row s) 1+t*moment (col s) 1
theorem tilt (q : Board) (rs : List Row) (w : Cell→Cell→Int) (p t : Int) :
  payRows q (carry w p t) rs = payRows q w rs + p*moment (RowSum q rs) rs.length +
    t*moment (ColSum q rs) rs.length := by
  induction rs with
  | nil => simp [payRows,RowSum,ColSum,moment]
  | cons a rs ih =>
    change carry w p t a.1 (q a.1) + payRows q (carry w p t) rs = _
    rw [ih]
    simp only [carry,payRows,RowSum,ColSum,List.map_cons,List.sum_cons,List.length_cons,moment,Nat.cast_add,Nat.cast_succ]
    ring
end Grid
end
section
namespace Grid
def salaries (w : Cell→Cell→Int) (rs : List Row) : Int :=
  (rs.map fun r => low r.2 (w r.1)).sum
theorem salary_under (q : Board) (w : Cell→Cell→Int) (rs : List Row) (fit : fits q rs) :
    salaries w rs ≤ payRows q w rs := by
  induction rs with
  | nil => simp [salaries,payRows]
  | cons r rs ih =>
    exact add_le_add (low_le _ _ _ (fit r (List.mem_cons_self ..))) (ih (fun a ha=>fit a (List.mem_cons_of_mem _ ha)))
def floorAt (f : Nat→Int) (xs : List Nat) : Int := xs.foldr (fun s z=>min (f s) z) 1000000000000000
theorem floor_at_le (f : Nat→Int) (xs : List Nat) (s : Nat) (h:s∈xs) : floorAt f xs ≤ f s := by
  induction xs with
  | nil => simp at h
  | cons t xs ih =>
    rcases List.mem_cons.mp h with e|hh
    · subst s; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hh)
def axisFare (k h : Int) (n i : Nat) : Int := k*(moment i n)^2-h*moment i n
def axisCost (b : Bool) (rs : List Row) (k h : Int) : Int :=
  let l:=lb b rs
  floorAt (fun j=>axisFare k h rs.length (l+j)) (List.range (ub b rs+1-l))
theorem axis_under (b : Bool) (rs : List Row) (q : Board) (fit : fits q rs) (k h : Int) :
    axisCost b rs k h ≤ axisFare k h rs.length ((rs.map fun r=>axis b (q r.1)).sum) := by
  have hh:=framed b q rs fit
  let z:=(rs.map fun r=>axis b (q r.1)).sum
  have he:lb b rs+(z-lb b rs)=z := by dsimp [z]; omega
  have hh':z-lb b rs < ub b rs+1-lb b rs := by dsimp [z]; omega
  have res := floor_at_le (fun j=>axisFare k h rs.length (lb b rs+j)) _ (z-lb b rs) (List.mem_range.mpr hh')
  change axisCost b rs k h ≤ axisFare k h rs.length (lb b rs+(z-lb b rs)) at res
  rw [he] at res
  exact res
def paidBox (rs : List Row) (w : Cell→Cell→Int) (k h g : Int) : Int :=
  salaries (carry w h g) rs + axisCost false rs k h + axisCost true rs k g
def realBill (q : Board) (w : Cell→Cell→Int) (rs : List Row) (k : Int) : Int :=
  k*(moment (RowSum q rs) rs.length^2+moment (ColSum q rs) rs.length^2)+payRows q w rs
theorem original_box_paid (rs : List Row) (q : Board) (fit : fits q rs) (w : Cell→Cell→Int) (k h g : Int) :
    paidBox rs w k h g ≤ realBill q w rs k := by
  have a:=axis_under false rs q fit k h
  have b:=axis_under true rs q fit k g
  change _ ≤ axisFare k h rs.length (RowSum q rs) at a
  change _ ≤ axisFare k g rs.length (ColSum q rs) at b
  have s:=salary_under q (carry w h g) rs fit
  rw [tilt] at s
  unfold axisFare at a b
  unfold paidBox realBill
  linarith
end Grid
end
section
namespace Grid
def cutRows (rs : List Row) (i : Cell) (χ : Cell→Bool) : List Row :=
  rs.map fun r=>(r.1, if r.1=i then r.2.filter χ else r.2)
theorem cut_fits (rs : List Row) (q : Board) (fit : fits q rs) (i : Cell) (χ : Cell→Bool) (yes : χ (q i)=true) :
    fits q (cutRows rs i χ) := by
  intro r hr
  obtain ⟨a,ha,eq⟩:=List.mem_map.mp hr
  subst r
  by_cases e:a.1=i
  · simpa [e,yes] using fit a ha
  · simpa [e] using fit a ha
theorem cut_bill (rs : List Row) (q : Board) (w : Cell→Cell→Int) (k : Int) (i : Cell) (χ : Cell→Bool) :
    realBill q w (cutRows rs i χ) k = realBill q w rs k := by
  simp [cutRows,realBill,RowSum,ColSum,payRows,List.map_map,Function.comp_def]
inductive RectCover where
| leaf (h g : Int) : RectCover
| part (i : Cell) (C : List Cell) (Y N : RectCover) : RectCover
| apart (i h s : Cell) (no yes : RectCover) : RectCover
end Grid
end
section
namespace Grid
inductive SquareBook where
  | paid (m u v:Nat) (p t:Int) (endLedger:Array Int)
  | empty
  | apart (i h s:Cell) (no yes:SquareBook)
end Grid
end
section
namespace Grid.Sheet.AffinePanel
open Grid
inductive Gate where
 | plane (h g:Int)
 | empty
 | owns (i:Cell)(mask:Nat)(yes no:Gate)
def valid (w:Cell → Cell → Int)(k price:Int):Gate → List Row → Bool
 | .plane x y,rs=>decide (price ≤ paidBox rs w k x y)
 | .empty,rs=>rs.any fun r=>r.2.isEmpty
 | .owns i m a b,rs=>
    valid w k price a (cutRows rs i (fun s=>m.testBit s.val)) &&
    valid w k price b (cutRows rs i (fun s=> !(m.testBit s.val)))
theorem paid (q:Board)(w:Cell → Cell → Int)(k price:Int)(t:Gate)(rs:List Row)
 (h:fits q rs)(ok:valid w k price t rs=true):price ≤ realBill q w rs k:=by
 induction t generalizing rs with
 | plane x y=>exact le_trans (of_decide_eq_true ok) (original_box_paid rs q h w k x y)
 | empty=>
   obtain ⟨r,hr,he⟩:=List.any_eq_true.mp ok
   have e:r.2=[]:=List.isEmpty_iff.mp he
   have bad:=h r hr
   simp [e] at bad
 | owns i m a b ha hb=>
   obtain ⟨yes,no⟩:=Bool.and_eq_true_iff.mp ok
   cases p:m.testBit (q i).val with
   | true=>
     have f:=cut_fits rs q h i (fun s=>m.testBit s.val) p
     simpa only [cut_bill] using ha _ f yes
   | false=>
     have v:(!(m.testBit (q i).val))=true:=by rw [p];rfl
     have f:=cut_fits rs q h i (fun s=> !(m.testBit s.val)) v
     simpa only [cut_bill] using hb _ f no
end Grid.Sheet.AffinePanel
end
section
namespace Grid.Sheet.FourCorner.PackedOwnership
open Grid
abbrev M:=Cell → Nat
def fits (q:Board)(A:M):Prop:=∀i,(A i).testBit (q i).val=true
def strip (a b:Nat):Nat:=a ^^^ (a &&& b)
theorem stripRetains (a b n:Nat)(ha:a.testBit n=true)(hb:b.testBit n=false):(strip a b).testBit n=true:=by
 simp [strip,Nat.testBit_xor,Nat.testBit_and,ha,hb]
def restrict (A:M)(i:Cell)(mask:Nat)(side:Bool):M:=fun j=>
 if j=i then (if side then A j &&& mask else strip (A j) mask) else A j
theorem window (q:Board)(A:M)(fit:fits q A)(i:Cell)(mask:Nat)(side:Bool)
 (owned:mask.testBit (q i).val=side):fits q (restrict A i mask side):=by
 intro j
 by_cases hj:j=i
 · subst j;cases side with
   | false=>simpa [restrict] using stripRetains _ _ _ (fit i) owned
   | true=>simp [restrict,Nat.testBit_and,fit i,owned]
 · simpa [restrict,hj] using fit j
def pin (A:M)(i s:Cell):M:=fun j=>if j=i then A j &&& 2^s.val else strip (A j) (2^s.val)
def sole (A:M)(i s:Cell):Bool:= decide (A i=2^s.val) || (List.finRange 64).all fun j=>decide (j=i) || !(A j).testBit s.val
theorem forced (q:Board)(A:M)(fit:fits q A)(i s:Cell)(ok:sole A i s=true):q i=s:=by
 obtain h|h:=Bool.or_eq_true_iff.mp ok
 · have e:=of_decide_eq_true h
   have hit:=fit i
   rw [e,Nat.testBit_two_pow] at hit
   exact Fin.ext (by simpa [eq_comm] using hit)
 · obtain ⟨j,hj⟩:=q.surjective s
   have x:=(List.all_eq_true.mp h j (List.mem_finRange j))
   have bit:(A j).testBit s.val=true:=hj ▸ fit j
   have e:j=i:=by simpa [bit] using x
   exact e ▸ hj
inductive Goal where
 | next (n:Nat)
 | empty (i:Cell)
 | emptyChair (s:Cell)
def terminal (menu:Nat→M):Goal→M→Bool
 | .empty i,A=>decide (A i=0)
 | .emptyChair s,A=>(List.finRange 64).all fun i=> !(A i).testBit s.val
 | .next n,A=>(List.finRange 64).all fun i=>decide ((A i &&& menu n i) = A i)
def check (menu:Nat→M) (g:Goal):List (Cell × Cell)→M→Bool
 | [],A=>terminal menu g A
 | (i,s)::ops,A=>sole A i s && check menu g ops (pin A i s)
end Grid.Sheet.FourCorner.PackedOwnership
end
section
namespace Grid.Sheet.FourCorner.Incidence
open Grid
theorem lowSixtyFourBits (m n:Nat):(m%18446744073709551616).testBit n=(decide (n<64) && m.testBit n):=by
 change (m % 2^64).testBit n = _
 rw [Nat.testBit_mod_two_pow]
def address (i s:Cell):Nat:=64*i.val+s.val
def rowAt (M:Nat)(i:Cell):Nat:=(M >>> (64*i.val))%2^64
theorem trueBit (M:Nat)(i s:Cell): (rowAt M i).testBit s.val=M.testBit (address i s):=by
 unfold rowAt address
 rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
 simp [s.isLt,Nat.add_comm]
def tiles (i:Cell)(m:Nat):Nat:=(m%2^64) <<< (64*i.val)
theorem tileIsReal (i j s:Cell)(m:Nat):(tiles i m).testBit (address j s)=(decide (j=i) && m.testBit s.val):=by
 have hs:=s.isLt
 by_cases eq:j=i
 · subst j
   have h:64*i.val ≤ 64*i.val+s.val:=Nat.le_add_right _ _
   simp [tiles,address,Nat.testBit_shiftLeft,lowSixtyFourBits,h,hs]
 · have neq:j.val≠i.val:=fun e=>eq (Fin.ext e)
   rcases lt_or_gt_of_ne neq with h|h
   · have less:64*j.val+s.val < 64*i.val:=by omega
     simp [tiles,address,Nat.testBit_shiftLeft,eq,Nat.not_le_of_lt less]
   · have reach:64*i.val ≤ 64*j.val+s.val:=by omega
     have far:¬(64*j.val+s.val-64*i.val<64):=by omega
     simp [tiles,address,Nat.testBit_shiftLeft,lowSixtyFourBits,eq,reach,far]
def replicate (k m:Nat):Nat:=match k with
 | 0=>0
 | j+1=>m%2^64 ||| (replicate j m <<< 64)
theorem copyAt (k i s m:Nat)(hi:i<k)(hs:s<64):(replicate k m).testBit (64*i+s)=m.testBit s:=by
 induction k generalizing i with
 | zero=>omega
 | succ k ih=>
   cases i with
   | zero=>simp [replicate,Nat.testBit_or,Nat.testBit_shiftLeft,lowSixtyFourBits,hs,Nat.not_le_of_lt hs]
   | succ i=>
     have hv:64 ≤ 64*(i+1)+s:=by omega
     have notFirst:¬64*(i+1)+s<64:=by omega
     have shift:64*(i+1)+s-64=64*i+s:=by omega
     simpa only [replicate,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
       decide_eq_true hv,decide_eq_false notFirst,Bool.false_and,Bool.true_and,Bool.false_or,shift,
       if_pos hv,if_neg notFirst] using ih i (by omega)
def seat (t:Cell):Nat:=replicate 64 (2^t.val)
theorem physicalChair (i s t:Cell):(seat t).testBit (address i s)=decide (t=s):=by
 rw [seat,address,copyAt 64 i.val s.val (2^t.val) i.isLt s.isLt,Nat.testBit_two_pow]
 simp [Fin.ext_iff]
end Grid.Sheet.FourCorner.Incidence
end
section
namespace Grid.Sheet.FourCorner.Incidence
open Grid
def supports (q:Board)(M:Nat):Prop:=∀i,M.testBit (address i (q i))=true
def allSeats:Nat:=2^64-1
theorem allSixtyFour :∀s:Cell,allSeats.testBit s.val=true:=by decide +kernel
def bounded (M:Nat)(i:Cell)(mask:Nat)(side:Bool):Nat:=
 PackedOwnership.strip M (tiles i (if side then allSeats ^^^ mask else mask))
theorem permitted (q:Board)(M:Nat)(ok:supports q M)(i:Cell)(mask:Nat)(side:Bool)(clause:mask.testBit (q i).val=side):
 supports q (bounded M i mask side):=by
 intro j
 apply PackedOwnership.stripRetains _ _ _ (ok j)
 rw [tileIsReal]
 by_cases e:j=i
 · subst j
   cases side with
   | false=>simp [clause]
   | true=>simp [Nat.testBit_xor,allSixtyFour,clause]
 · simp [e]
def singleton (i s:Cell):Nat:=tiles i (2^s.val)
theorem exactTileSeat (i s j t:Cell):(singleton i s).testBit (address j t)=(decide (j=i) && decide (s=t)):=by
 rw [singleton,tileIsReal,Nat.testBit_two_pow]
 simp [Fin.ext_iff]
def place (M:Nat)(i s:Cell):Nat:=(M &&& singleton i s) ||| PackedOwnership.strip M (tiles i allSeats ||| seat s)
theorem placeGenuine (q:Board)(M:Nat)(ok:supports q M)(i s:Cell)(owned:q i=s):supports q (place M i s):=by
 intro j
 unfold place
 rw [Nat.testBit_or]
 by_cases e:j=i
 · subst j
   have present:=ok i
   rw [owned] at present
   simp [Nat.testBit_and,exactTileSeat,owned,present]
 · have d:s≠q j:=by
     intro z;apply e;apply q.injective;rw [owned,z]
   have absent:(tiles i allSeats ||| seat s).testBit (address j (q j))=false:=by simp [Nat.testBit_or,tileIsReal,physicalChair,e,d]
   exact Bool.or_eq_true_iff.mpr (Or.inr (PackedOwnership.stripRetains _ _ _ (ok j) absent))
def sole (M:Nat)(i s:Cell):Bool:=decide (rowAt M i=2^s.val) || decide ((M &&& seat s)=(M &&& singleton i s))
theorem trulyForced (q:Board)(M:Nat)(ok:supports q M)(i s:Cell)(proof:sole M i s=true):q i=s:=by
 obtain h|h:=Bool.or_eq_true_iff.mp proof
 · have e:rowAt M i=2^s.val:=of_decide_eq_true h
   have p:(rowAt M i).testBit (q i).val=true:=by rw [trueBit];exact ok i
   rw [e,Nat.testBit_two_pow] at p
   exact Fin.ext (by simpa [eq_comm] using p)
 · obtain ⟨j,hj⟩:=q.surjective s
   have e:(M &&& seat s)=(M &&& singleton i s):=of_decide_eq_true h
   have yes:=congrArg (fun z:Nat=>z.testBit (address j (q j))) e
   have present:=ok j
   rw [hj] at present
   have jI:j=i:=by simpa [Nat.testBit_and,physicalChair,exactTileSeat,hj,present] using yes.symm
   exact jI ▸ hj
end Grid.Sheet.FourCorner.Incidence
end
section
namespace Grid.Sheet.FourCorner.Incidence
open Grid
abbrev Goal:=PackedOwnership.Goal
def endState (menu:Nat→Nat)(q:Board):Goal→Prop
 | .empty _|.emptyChair _=>False
 | .next n=>supports q (menu n)
def checkEnd (menu:Nat→Nat):Goal→Nat→Bool
 | .empty i,A=>decide (rowAt A i=0)
 | .emptyChair s,A=>decide (A &&& seat s = 0)
 | .next n,A=>decide (A &&& menu n=A)
theorem actuallyEnds (menu:Nat→Nat)(q:Board)(A:Nat)(g:Goal)(fit:supports q A)(v:checkEnd menu g A=true):endState menu q g:=by
 cases g with
 | empty i=>
   have seen:(rowAt A i).testBit (q i).val=true:=(trueBit A i (q i)).trans (fit i)
   have no:rowAt A i=0:=of_decide_eq_true v
   rw [no] at seen
   simp at seen
 | emptyChair s=>
   obtain ⟨i,hi⟩:=q.surjective s
   have e:A &&& seat s=0:=of_decide_eq_true v
   have no:=congrArg (fun z:Nat=>z.testBit (address i (q i))) e
   have seen:=fit i
   rw [hi] at seen no
   simpa [Nat.testBit_and,physicalChair,seen] using no
 | next n=>
   intro i
   have e:A &&& menu n=A:=of_decide_eq_true v
   have obs:=congrArg (fun z:Nat=>z.testBit (address i (q i))) e
   change (A &&& menu n).testBit (address i (q i))=A.testBit (address i (q i)) at obs
   simpa only [Nat.testBit_and,fit i,Bool.true_and] using obs
def exactExit (menu:Nat→Nat)(g:Goal):List (Cell×Cell)→Nat→Bool
 | [],A=>checkEnd menu g A
 | (i,s)::ops,A=>sole A i s && exactExit menu g ops (place A i s)
theorem actualPhysicalExit (menu:Nat→Nat)(q:Board)(g:Goal)(ops:List (Cell×Cell)):∀A:Nat,supports q A→exactExit menu g ops A=true→endState menu q g:=by
 induction ops with
 | nil=>intro A fit ok;exact actuallyEnds menu q A g fit ok
 | cons z zs ih=>
   obtain ⟨i,s⟩:=z
   intro A fit ok
   obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (placeGenuine q A fit i s (trulyForced q A fit i s a)) b
end Grid.Sheet.FourCorner.Incidence
end
section
namespace Grid.Sheet.FourCorner.BitProgram
open Grid
open PackedOwnership
inductive Selection where
 | pin (s:Cell)
 | window (mask:Nat)(side:Bool)
def meets:Selection → Cell → Bool
 | .pin p,s=>decide (s=p)
 | .window m b,s=>decide (m.testBit s.val=b)
def cropped (A:M)(i:Cell):Selection → M
 | .pin s=>PackedOwnership.pin A i s
 | .window m b=>PackedOwnership.restrict A i m b
structure Exit where
 pick:Selection
 forced:List (Cell × Cell)
 toGoal:PackedOwnership.Goal
def goodEnd (known:Nat):PackedOwnership.Goal → Bool
 | .empty _|.emptyChair _=>true
 | .next n=>known.testBit n
def excluded (menu:Nat→M) (q:Board)(done:Nat):Prop:=∀n,done.testBit n=true → ¬ PackedOwnership.fits q (menu n)
structure Fork where
 room:Nat
 tile:Cell
 exits:List Exit
def complete (menu:Nat→M) (f:Fork):Bool:=(List.finRange 64).all fun s=>
 !(menu f.room f.tile).testBit s.val || f.exits.any fun e=>meets e.pick s
def feeSteps (menu:Nat→M) (f:Fork):Bool:=f.exits.all fun e=>
 PackedOwnership.check menu e.toGoal e.forced (cropped (menu f.room) f.tile e.pick)
def allowedEnds (done:Nat)(f:Fork):Bool:=f.exits.all fun e=>goodEnd done e.toGoal
inductive Step where
 | fork (f:Fork)
 | sweep (old fresh:Nat)
def parent:Step→Nat
 | .fork f=>f.room
 | .sweep n _=>n
def gate (menu:Nat→M) (known:Nat)(sweeps:List (Nat × Nat)):Step→Bool
 | .fork f=>complete menu f && feeSteps menu f && allowedEnds known f
 | .sweep n m=>sweeps.contains (n,m) && known.testBit m
def usable (menu:Nat→M) (q:Board)(sweeps:List (Nat × Nat)):Prop:=
 ∀n m,(n,m)∈sweeps → PackedOwnership.fits q (menu n) → PackedOwnership.fits q (menu m)
def verify (menu:Nat→M) (sw:List (Nat × Nat))(wanted:Nat):List Step→Nat→Bool
 | [],known=>known.testBit wanted
 | s::ss,known=>gate menu known sw s && verify menu sw wanted ss (known ||| 2^(parent s))
def roll:List Step → Nat → Nat
 | [],known=>known
 | x::xs,known=>roll xs (known ||| 2^(parent x))
def honest (menu:Nat→M) (sw:List (Nat × Nat)):List Step → Nat → Bool
 | [],_=>true
 | x::xs,known=>gate menu known sw x && honest menu sw xs (known ||| 2^(parent x))
end Grid.Sheet.FourCorner.BitProgram
end
section
namespace Grid.Sheet.FourCorner.Incidence
open Grid
def selectedMask:BitProgram.Selection→Nat
 | .pin s=>2^s.val
 | .window m true=>m
 | .window m false=>allSeats ^^^ m
theorem pickOriginal (s:Cell)(z:BitProgram.Selection):(selectedMask z).testBit s.val=BitProgram.meets z s:=by
 cases z with
 | pin p=>simp [selectedMask,BitProgram.meets,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
 | window m b=>
   cases b <;> cases hs:m.testBit s.val <;> simp [selectedMask,BitProgram.meets,Nat.testBit_xor,allSixtyFour,hs]
def combined:List BitProgram.Exit→Nat
 | []=>0
 | e::es=>selectedMask e.pick ||| combined es
theorem anyExit (xs:List BitProgram.Exit)(s:Cell):(combined xs).testBit s.val=xs.any (fun e=>BitProgram.meets e.pick s):=by
 induction xs with
 | nil=>simp [combined]
 | cons x xs ih=>simp [combined,Nat.testBit_or,pickOriginal,ih]
def choose (A:Nat)(i:Cell):BitProgram.Selection→Nat
 | .pin s=>place A i s
 | .window m side=>bounded A i m side
theorem physicalPick (q:Board)(A:Nat)(fit:supports q A)(i:Cell)(z:BitProgram.Selection)
 (yes:BitProgram.meets z (q i)=true):supports q (choose A i z):=by
 cases z with
 | pin s=>exact placeGenuine q A fit i s (of_decide_eq_true yes)
 | window m b=>exact permitted q A fit i m b (of_decide_eq_true yes)
def covers (A:Nat)(f:BitProgram.Fork):Bool:=decide (rowAt A f.tile &&& combined f.exits=rowAt A f.tile)
def reached (menu:Nat→Nat)(f:BitProgram.Fork):Bool:=f.exits.all fun e=>exactExit menu e.toGoal e.forced (choose (menu f.room) f.tile e.pick)
def out (menu:Nat→Nat)(q:Board)(paid:Nat):Prop:=∀n,paid.testBit n=true→¬supports q (menu n)
theorem noPlace (menu:Nat→Nat)(q:Board)(paid:Nat)(bad:out menu q paid)(g:Goal)(ended:BitProgram.goodEnd paid g=true):¬endState menu q g:=by
 cases g with
 | next n=>exact bad n ended
 | empty _|emptyChair _=>exact id
theorem fullPhysicalFork (menu:Nat→Nat)(q:Board)(paid:Nat)(bad:out menu q paid)(f:BitProgram.Fork)
 (all: covers (menu f.room) f=true)(after:reached menu f=true)(ends:BitProgram.allowedEnds paid f=true):¬supports q (menu f.room):=by
 intro fit
 let s:=q f.tile
 have there:(rowAt (menu f.room) f.tile).testBit s.val=true:=(trueBit (menu f.room) f.tile s).trans (fit f.tile)
 have eq:rowAt (menu f.room) f.tile &&& combined f.exits=rowAt (menu f.room) f.tile:=of_decide_eq_true all
 have t:=congrArg (fun m:Nat=>m.testBit s.val) eq
 change (rowAt (menu f.room) f.tile &&& combined f.exits).testBit s.val=(rowAt (menu f.room) f.tile).testBit s.val at t
 have chooseOne:f.exits.any (fun e=>BitProgram.meets e.pick s)=true:=by simpa only [Nat.testBit_and,there,Bool.true_and,anyExit] using t
 obtain ⟨e,member,selected⟩:=List.any_eq_true.mp chooseOne
 have next:=actualPhysicalExit menu q e.toGoal e.forced _ (physicalPick q _ fit f.tile e.pick selected) (List.all_eq_true.mp after e member)
 exact noPlace menu q paid bad e.toGoal (List.all_eq_true.mp ends e member) next
end Grid.Sheet.FourCorner.Incidence
end
section
namespace Grid.Sheet.FourCorner.Incidence.ActualSeats38
def slab0 : Array Nat := #[0x0,0x800000000000000080000,0x2400002400000000000000000000]
def slab1 : Array Nat := #[0x240000240000,0x0,0x200000,0x180040400018000000240000240000,0x100040400000000000240000240000,0x40400000000000240000240000,0x180040400010000000240000240000,0x240000,0x200000000000,0x2400002c0000,0x8000000240000240000,0x20000000000000000200000,0x2000000000000240000240000,0x80000000000000000000000000000,0x246600006624000018004242001800]
def slab2 : Array Nat := #[0x0,0x1014022100000004042001800,0x180000004042001800,0x44280800008000000000000000000,0x4002000000,0x4042001800,0x1004002100000004042001800,0x2000000,0x1004000000000004042001800,0x1000000000000004042001800,0x1004000000000004002000000,0x180000000000000000,0x1004002000000004042001800,0x100000004042001800,0x2000000000000000000,0x10100040000000c4042001800,0x2000000004002000000,0x10140040000000c4042001800,0x4000000004002000000,0x4000000000004002000000,0x10000180000004042001800,0x10140001000001c4442001800,0x10140201800003c4446001800,0x10142201800003c4446041800,0x10142201800003c64460c1800,0x10142221000003c4446041800,0x10142221800003c64660c1800,0x44280800028000000000000000000,0x4002040000,0x80000000000000000,0x80000004002000000,0x100000000000000000,0x4000000000000000000,0x4000000004042001800,0x20000000000000000000,0x200000000004002000000,0x14226180000004002000000,0x1004002000000004002000000,0x1004002080000004042001800,0x1004006000000004042001800,0x1004202100000004042001800,0x1004226180000004042001800,0x1010226180000004002000000,0x10140041000000c4042001800,0x1014022100000004042081800,0x1014026100000004042001800,0x1014206180000004042001800,0x10142221800003c64460c1800,0x10142241800003c6446041800,0x10142241800003c64460c1800,0x4280800008000000000000000000,0x44200800008000000000000000000,0x44280800008000000200000000000,0x44280810008000000000000000000,0x4428181422e180000000000000000,0x187e42c2c20058000018000200000000]
def slab3 : Array Nat := #[0x18004080804002080000182424180000,0x1010004000000000000000000,0x18004080800002080000182424180000,0x0,0x18004080804002000000000000000000,0x4080800002000000000000000000,0x18004000000002000000182424180000,0x4080800002080000000000000000,0x18000001010002000000000000000000,0x18004080804002000000182424180000,0x18004080804022080000182424180000,0x8004000000000000000182424180000,0x18004000004022000000182424180000,0x18004080804002180000182424180000,0x4080800002180000000000000000,0x18004080800002180000182424180000,0x1010024000000000000000000,0x18004080004022000000182424380000,0x1010006000000000000000000,0x8000001010004000000000000000000,0x18004080804002180000182424380000,0x18004080804020180000000000000000,0x1000004000000000000000000,0x1010004000000200000000000,0x1010004000008000000000000,0x1010004080000000000000000,0x1010004100000000000000000,0x81010004000000000000000000,0x4080804022180000000000000000,0x660201010244000000000000000000,0x8004080804022180000000000000000,0x10000001010004000000000000000000,0x10004080804022180000000000000000,0x18000080804022180000000000000000,0x18004000004022100000182424180000,0x18004000804022180000000000000000,0x18004001010002000000000000000000,0x18004080004022000000182424180000,0x18004080004022180000000000000000,0x18004080800002000000182424180000,0x18004080800022180000000000000000,0x18004080804002000000000000040000,0x18004080804002000000000002000000,0x18004080804002080000000000000000,0x18004080804002080000182424180800,0x18004080804002080000182624180000,0x18004080804022000000182424180000,0x18004080804022100000000000000000,0x18004080804022100000182424180000,0x18004080804026180000000000000000,0x18004081814026180000000000000000]
def slab4 : Array Nat := #[0x0,0x1810002080000000002020000,0x80000000002000000,0x20000000000000020000000000c00,0x2000000002000002c000000002c00,0x20000000000000020000000000000,0x18020080800000000020000002020c00,0x18020080800000000000000002020400,0x80000000000000000,0x2000000000002020000,0x2000000,0x1810002080000000202020000,0x2000000000002000000,0x2000000000000002c000000002c00,0x8000000000000080000000002000000,0x18020080800000000000000202020400,0x2000000000000000000,0x18000080800000000000020202020400,0x180000000000000000,0x180000000002000000,0x800000080000000002000000,0x1810002180000000002020000,0x80810000180000000202000000,0x20000000000000000000000000000,0x10000000000000080000000002000000,0x202000000,0x18000080800000000000000202020400,0x18020080800000000000020202020400,0x20000000000000,0x10000080000000002000000,0x80000000000000000000000000,0x80000000080000000002000000,0x80800002000000000002020000,0x81810002180000000202020000,0x20000000002000020000000000c00,0x8000001810002080000000002020000,0x10000081810002180000000202020000,0x18000081810002080000000002000000,0x18020080800000000020020002020c00,0x20000,0x20000000000,0x2000000020202000000,0x2080000000002000000,0x2100000000002020000,0x2000002c000000002c00,0x10002000000000002020000,0x800000000000000000000000,0x1000000000000000000000000,0x1010002180020000002020c00,0x1810002180000000202020000,0x80800000000000000202000000,0x20000000000000000020200000000,0x20000000000000000020202020c00,0x20000000000000000020202022000,0x20000000000000004020202020000,0x20000000000000008020202020000,0x20000000000000020000002020c00,0x20000000000000020020202020000,0x20000000000080020000000000c00,0x20000000000100020000000000c00,0x2000001000000002c000000002c00,0x2008000002000002c000000002c00,0x66420000426400183c404141403e18,0x8000000000000000000000000000000,0x8000000000002000000000002000000,0x8000000000002000000000002020000,0x8020000000000000020000000000c00,0x802000000002000002c000000002c00,0x10000000000000000000000000000000,0x10000081810002080000000202020000,0x1002000000002000002c000000002c00,0x10020080810000100000000202000000,0x18000080800000000000000202020000,0x18000080800000100000020202020400,0x18000080810002000000020202020400,0x18000080810002100000020202020400,0x18000080810002180000000002020000,0x18000081010002180000000002020000,0x18000081800002100000000002020000,0x18000081810002100000000000000000,0x1800008181002218002c000000000c00,0x18020080800000000000000202020000,0x18020080800000000020000002020800,0x18020080800002000020000002020c00,0x18020081810002180000000000000000,0x18020081810002180000000202000000]
def slab5 : Array Nat := #[0x0,0x2000000,0x18004242001800,0x18186666181800,0x18186666381800,0x40000,0x2000800,0x2080000,0x202000000,0x200000000000,0x8000000000000]
def slab6 : Array Nat := #[0x18004242001800,0x0,0x18004242201800,0x40000,0x2000000,0x200000000000,0x8000000000000,0x18004242081800,0x10400080818002380000000000000000]
def slab7 : Array Nat := #[0x10000000000300000800001000c,0x10000000000100000800001020c,0x100000000003000008000000004,0x10000000000000000000001020c,0xc00000000000000300000000000003c,0x100000000000000000000000000,0xc000000000000000c02010181800030,0xc000000000000000000000080800030,0xc000000000000002000000080800030,0x80800000,0x80000000,0x20000000000000000000000000000,0x400000000000000300000000000001c,0x10000000000200000000001020c,0x1c000001010000000c02010181800030,0x300000000000003c,0x800000000000000300000000000003c,0x80800030,0x100000000000000000000000200,0x100000000000000000000010000,0x10000000000300000000000001c,0x10000000000300000000001003c,0x10000000000300000000001020c,0x100000000003000008000000204,0x10000000000300000800001022c,0x8000000000000000000000080800030,0x0,0x80000004,0x300000000000001c,0x300000000001003c,0x100000000000000000000000004,0x100000000000000000080000000,0x100000000003000008000010004,0x20000000000000000000000000004,0x400000000000000300000000001001c,0x8000000000000000000000080000010,0xc000000000000002000000080800230,0xc00010000000000300000000000003c,0x1c000001010000000c02010181800034,0x2000000080000000,0x2000000080010000,0x300000000001000c,0x300000800001023c,0x300000808081020c,0x100000000000000000080800000,0x100000000000000008000000000,0x10000000000000000800001020c,0x100000000002000000000000000,0x10000000000300000000001000c,0x10000000000300000000001001c,0x100000000003000008000000000,0x10000000000300000800000000c,0x100000000003000008000010208,0x10000000000300000800001021c,0x20000000000000000000000010000,0x2000000000000000000000001000c,0x2000000000000300000000001000c,0x4000000000000000402010181800030,0x402000000000000300000000000001c,0x800000000000000300000000000001c,0x8020100000000000000000080800030,0xc000000000000000c02018181800030,0xc000000000000001c02010181800030,0xc000000000000002000000080000010,0xc000000000000002000000080800020,0xc000000000000002000000080800038,0xc000000000000002000008080810200,0xc00000000000000300000000000001c,0xc00000000000000300000000000023c,0xc00000000000000300000000001003c,0xc00000000000000300000800101020c,0xc00000000000000300001810001020c,0xc000000000000003c0200800001020c,0xc000100000000002000000080800030,0xc020000000000000c00010181800030,0x10020101010000000c02010181800030,0x3c400001010102000c42010181804030]
def slab8 : Array Nat := #[0x18004042001800,0x0,0x8000000000000000000000,0x18004242001800,0x8000200000000000000000,0x8000200018004242001800,0x8000200018004042001800,0x8000200018004242201800,0x18004242201800,0x40000,0x2000000,0x18004242081800,0x183c64663c1800,0x240000000000000000,0x8000000000200000000000,0x8000000008000000000000,0x8000040000000000000000,0x3c0001818181021e0000000000000000]
def slab9 : Array Nat := #[0x0,0x24000000000000000000000000000000,0x80400000000,0x182624180800,0x20000000000000000000000000000000,0x24000000000000000000182424180000,0x24000000000000000000080400000000,0x81c6624180800,0x8182424180000,0x8182624180000,0x8182624180800,0x40000,0x2000000,0x400000000,0x80600000000,0x180404000000,0x182424180000,0x81c2624180800,0x182c46663c1800,0x183462663c1800,0x183c64463c1800,0x183c66622c1800,0x183c6666341800,0x183c66663c1000,0x20000000000000000000200000000000,0x20000000000000000008000000000000,0x20000100008000200000000000000000,0x240000000000000000081c2624180000,0x240000000000000000081c6624180800]
def slab10 : Array Nat := #[0x0,0x8020000000002000000000000800018,0x2000000000000800018,0x20000000002000000000000000018,0x20000000002000000000000800018,0x20000000002080000008080800010,0x20000000000000000000000000000,0x20000000000000000008080800000,0x800000,0x8020000000002080000008080800010,0x8020001000002000000000000800018,0x18020001000002180000008080800010,0x24,0x800018,0x20000000000180000008080800008,0x8020000000002100000000000800018,0x8020000010002000000000000800018,0x20000000000000000000000000018,0x8020080800002000000000080800018,0x20,0x20000000000000000000000800000,0x20000000002000000000000000000,0x20000000002000000008080800000,0x20000000002100000008080800008,0x20000010002000000000000800018,0x20000010002080000008080800010,0x20000800002080000008080800010,0x20080000002080000008080800010,0x8000000000000000000000000000000,0x8020000010002000000000000800010,0x8020000800002080000008080800010,0x8020001000002100000000000800018,0x8020001010002100000000000800018,0x8020080810002080000008080800010,0x10020000000002080000008080800010,0x10020081810002180000008080800010,0x18020000000002080000008080800010,0x18020001010002180000008080800010,0x18020080810002180000000000800018,0x8080000018,0x808080003c,0x80000008080800010,0x100000008080800008,0x2000000000000000000,0x10000000000000000000000,0x10002000000000000800000,0x80000000000000008000000000,0x20000000000180000008080800010,0x20000000002000000008080000018,0x20000000002080000000000000018,0x20000000002080000000000800018,0x20000000002100000000000800018,0x20000800000000000000080000000,0x20001000002000000000000000018,0x20080000000000000008000000000,0x20080000002000000008000000018,0x20080010002100000008080800010,0x20080010002180000008080800010,0x644200004264000040000000004224,0x8020000000002000000000000000018,0x10000000000000000000000000000000,0x10020000000002000000000000000018,0x10020081810002180000000000800018,0x18020081810000180000000000000018,0x18020081810000180000000000800018,0x18020081810002080000000000800018,0x18020081810002080000008000800018]
def slab11 : Array Nat := #[0x0,0x240000200000,0x18244242241800,0x40000,0x240000240000,0x2240000,0x240000,0x2000000,0x200000000,0x200000000000,0x240000200800,0x240000280000,0x8000000000000,0x181866661c1800]
def slab12 : Array Nat := #[0x0,0x2000000020000002400,0x2000000000000000000,0x4000000002000,0x8000000000002100000020000000400,0x4000000000000,0x8000001010002180000020000400400,0x8000000000002000000020000000400,0x8000001810002100000020000400400,0x2000000000000180400c1c0002018,0x80000000000000000,0x80000020000400400,0x180400c1c0002018,0x180000000000000000,0x2000000000000000400,0x10002000020420000000400,0x8000000000002100000020000400400,0x8000000010002100020020000000400,0x8000001000002100000020000400400,0x2000000000000400000,0x2000000420000000400,0x10002000000420000000400,0x8000000000002000000000000000400,0x8000080800002000000020000000400,0x80020400000000000,0x100000000000000000,0x800000080000020000400400,0x8000000000000080000020000400400,0x8000000000002100020420000000400,0x8000000010002000000420000000400,0x8000001810002180000020000400400,0x8000081010002180000020000400400,0x10000000000000080000020000400400,0x10000080810002180000020000400400,0x18000001010002180000020000400400,0x18000080810002180000020000400400,0x18000081000002180000020000400400,0x18000081800002180000020000400400,0x18000081810000080000020000400400,0x2000,0x400000000000,0x20000000000000,0x20420000402400,0x204200c0400418,0x20424100400400,0x24420000400400,0x80004000000002000,0x100004000000002000,0x2000000020000000000,0x2000004000000002000,0x2000020020000402400,0x2000020420000400000,0x2000024400000400000,0x2080000000000000000,0x2080000000000000400,0x10000000004000000002000,0x10002000000000000000000,0x10002000000020000000400,0x10002000000420000400400,0x10002100020420000000400,0x800000000000000000000000,0x1000002000000000000000000,0x80000000000000000000000000,0x80000000000020428000400400,0x80000002000000000000000000,0x80010002100000000000000400,0x80010002180000000000000400,0x8000000000000000004000000002000,0x8000000000000000820420000400400,0x8000000000002000000000000000000,0x8000000000002000000420000000400,0x8000000000002100000420000400400,0x8000000000002100020020000000400,0x8000000010002000000020000000400,0x8000000010002000020420000000400,0x8000000810002100020420000000400,0x8000001000002000000020000000400,0x10000000000000001020420000400400,0x10000000000002000000000000000000,0x10000081810002180000000000000400,0x18000001810002180020420000000400,0x18000081800002180020020000000400,0x18000081810000180000000000000000,0x18000081810000180004000000002000,0x18000081810002080000020000000400,0x1802008181000218180400c1c0002018,0x2466430000c36424185c00c3c3023a18]
def slab13 : Array Nat := #[0x0,0x24800100000100262402010000814224]
def slab14 : Array Nat := #[0x0,0x240000240000,0x24420000422400,0x200000000000,0x40000,0x2000000,0x240000240800,0x240200240000,0x8000000000000,0x18004242001800,0x3c664242663c00]
def slab15 : Array Nat := #[0x800000000100020024660000662400,0x4000000000000200000000000000000,0x20024660000662400,0x0,0x800000008100060020240000240000,0x800100000100060020240000240000,0x4000000000000260000000000000000,0x100008000060024660000662400,0x800000000100000000000000000000,0x800000008100060024660000662400,0x800100000100060024660000662400,0x20000000000200000,0x800100008100020024660000662400,0x800000008100060000240000240000,0x800100000100060000240000240000,0x800000000100060024660000662400,0x4000000000000260000020000000000,0x8000000000000000000000,0x100000000000000240000240000,0x800000000000060000260000240000,0x4000100008000260000020000000000,0x100000000000000000000000000,0x100008000020000000000000000,0x100008000060000000000000000,0x100008000060000020000000000,0x100008000060000240000240000,0x800000000100060000260000240000,0x800100008100000000000000000000,0x200000000000000000,0x100008000060000260000240000,0x100008100060000260000240000,0x800000000000000000000000000000,0x800000000000020024660000662400,0x800000008100020024660000662400,0x800000008100060000000000000000,0x800100000100000000240000240000,0x800100008100040000000000000000,0x800100008100040024660000662400,0x4000000000000200000000000002000,0x4000000000000240000000000000000,0x2000,0x400000000000,0x4000000000000,0x20000000000000,0x20000000000000000,0x20000000000600000,0x20018264242663c00,0x20024660002662400,0x2003c424242663c00,0x2003c644242663c00,0x2003c664242263c00,0x2003c664242623c00,0x2003c664242643c00,0x2003c664242661800,0x40000000000000000,0x40024660000662400,0x60000000000200000,0x100020000000000200000,0x8000020000000000000000,0x8000040000000000000000,0x100008000000000000000000000,0x100008100060000000000000000,0x100008100060000020000000000,0x800000000100020000000000000000,0x800000000100020024660000662c00,0x800000000100020024660200662400,0x800000008000000000000000000000,0x800000008100000000000000000000,0x800000008100060000020000000000,0x800100000100000000000000000000,0x800100000100060000000000000000,0x800100008000060000000000000000,0x800100008000060000260000240000,0x800100008000060024660000662400,0x800100008100020000000000000000,0x800100008100260000000000000000,0x4000000000000060000020000000000,0x4000000000000060000260000240000,0x4000000000000200000200000000000,0x4000000000000200004000000000000,0x4000000000000200008000000000000,0x4000000000000260000020000000400,0x400000000000026003c644242663c00,0x4000000000000600000000000000000,0x4000000008000060000000000000000,0x4000000008000260000020000000000,0x4000100000000260000000000000000,0x4800100008000260000020000000000,0x4800100008100060000260000240000,0x4800100008100260000020000000000]
def slab16 : Array Nat := #[0x0,0x2008080000210,0x2000000000000,0x2008080000218,0x8080000210,0x2000000000200,0x802008080000218,0x200000000000002028080000210,0x2000000000018,0x2008180000210,0x20000002008080002210,0x802008080000210,0x1002008080000218,0x4004000002008080400618,0x200,0x8080000010,0x8080000218,0x4000002008080000618,0x20000000000000002000,0x4000000002000000400000,0x2008000000000,0x2008081000218,0x800000000000000,0x1802008181000218,0x4000002000000000400,0x4000002008080000610,0x4000000002008080400210,0x200000000000000020000000000,0x200000000000802028080000218,0x200004024001802028181402618,0x40000000000000004000000000000,0x8,0x10,0x1000000,0x8000000000,0x2000000000008,0x2000080000000,0x2000100000000,0x2008081000210,0x58004242005800,0x802000000000000,0x1000000000000000,0x1002000000000000,0x1826428181422418,0x4000000000000000400,0x4000000008080000610,0x8000002008080000210,0x200000002000000020000,0x200000002008080020210,0x4004000002008081400618,0x4004001802008181400618,0x20000000002000000000000,0x200000000000000028080000210,0x200000000000002020000000000,0x200000000000002028080000218,0x200000000000002028081000210,0x200000020000002028080002210,0x200000024000802028081002618,0x202000000000002028080000210,0x4000000000000002400000000000,0x4000000000000002408080000210,0x80000000000000000000000000000,0x200000000000000020000000000000,0x200000000004000022008080000618,0x200200000000000022028080000210]
def slab17 : Array Nat := #[0x0,0x2000000000000,0x2000000000210,0x2000000000018,0x2000000000200,0x802008080000210,0x802000000000018,0x2000100000210,0x2008080000210,0x2000000000010,0x2000080000018,0x802000000000210,0x1002000000000018,0x200,0x2008080000218,0x2000001000018,0x2000001000210,0x2008000000000,0x2008000000018,0x800000000000000,0x8,0x10,0x1000000,0x8000000000,0x8000000200,0x2000000000008,0x2000000000208,0x2000080000000,0x2000100000000,0x2008000000200,0x64420000426400,0x802000000000000,0x1000000000000000,0x1002000000000000]
def slab18 : Array Nat := #[0x0,0x180000020000000000000000000000,0x180240420018000000000000000000,0x2000000080000000000000000,0x180200020000000000000000000000,0x180040420018000000000000000000,0x180000000000000000000000000000,0x18004042001c000000000000000000,0x18004042401c000000000000000000,0x180240420038000000000000000000,0x4000000000000000000,0x200000000000000000000000000,0x4000000000000000000000,0x2000020080000000000000000,0x180200020020000000000000000000,0x180240424018000000000000000000,0x1c0240420018000000000000000000,0x3c024042403c000000000000000000,0x20000000000000000000,0x200000000000000000000,0x4000000000000000000000000000,0x40000000000000000000000000000,0x40002000000080000000000000000,0x80002000000080000000000000000,0x180000020004000000000000000000,0x180000020200000000000000000000,0x180000024000000000000000000000,0x18024042001c000000000000000000,0x18024042401c000000000000000000,0x184200020000000000000000000000,0x1c024042003c000000000000000000,0x1c024042401c000000000000000000,0x200000000000000000000000000000,0x24424042423c000000000000000000,0x38004042001c000000000000000000,0x380240420018000000000000000000,0x3c4200024224000000000000000000,0x3c424040423c000000000000000000,0x3c424242423c080000000000000000,0x18000083810002180000000000000000]
def slab19 : Array Nat := #[0x1802000101000008,0x0,0x2000000000008,0x2000000000000,0x1802020101000008,0x8,0x1802000101000408,0x1802000101400408,0x1802000101002008,0x2000,0x2000000400008,0x2000001000008,0x20000000000,0x2000000000408,0x4000000000000,0x800000000000000,0x1802000101400008,0x1802020101402408,0x400,0x1000000,0x2000000020008,0x2000100000008,0x2020000000008,0x2400000000000,0x20000000000000,0x5800c2c2005a10,0x802000000000008,0x1000000000000000,0x1002000000000008,0x1802000101020008,0x1802020101002008,0x1802020101002408,0x1802400101000008,0x1822000101000408,0x1822020101000008]
def slab20 : Array Nat := #[0x0]
def slab21 : Array Nat := #[0x0,0x4000000000000200000000000000000,0x800000100000000000000000,0x24000000000000200000000000000000,0x20000100008000180000000000000000,0x100808000100000000000000000,0x100000000000000000000000000,0x200000000000000000,0x20000000008000200000000000000000,0x8000200000000000000000,0x380001008080001c0000000000000000,0x100000000000000000,0x24000000000000000000000000000000,0x20000000000000000000000000000000,0x24000000008000200000000000000000,0x100008000180000000000000000,0x18000181818000180000000000000000,0x20000000800000140000000000000000,0x180000000000000000,0x100000000000000000000,0x8000000000000000000000,0x100008000100000000000000000,0x101808000100000000000000000,0x20000100808000200000000000000000,0x24000000800000000000000000000000,0x28000100008000180000000000000000,0x40000000000000000,0x800000140000000000000000,0x38000180808000100000000000000000,0x380001810181001c0000000000000000,0x80000000000000000,0x8000240000000000000000,0x80000000000000000000000000,0x80800000100000000000000000,0x100008000000000000000000000,0x100008000200000000000000000,0x4000000000000240000000000000000,0x8000000000000100000000000000000,0x8000000800000100000000000000000,0x180001818180001c0000000000000000,0x20000100018000180000000000000000,0x20000100808000180000000000000000,0x20000180008000180000000000000000,0x24000000000100000000000000000000,0x24000100008000200000000000000000,0x280001818181001c0000000000000000,0x30000100008000180000000000000000,0x300001818181001c0000000000000000,0x380001808080001c0000000000000000,0x38000180810000140000000000000000,0x38000181818100180000000000000000,0x8000100000000000000000,0x800000000000000000000000,0x808000100000000000000000,0x810000100000000000000000,0x1000000000000000000000000,0x1800000100000000000000000,0x100000000040000000000000000,0x100000100000000000000000000,0x100800000100000000000000000,0x4000000010000200000000000000000,0x4000080000000200000000000000000,0x4420000000042200000000000000000,0x8000000000000000000000000000000,0x8000000000000200000000000000000,0xc000000000000200000000000000000,0x10000000000000000000000000000000,0x14000000000000200000000000000000,0x18000180800000000000000000000000,0x20000000000100000000000000000000,0x20000000008000000000000000000000,0x20000000008100200000000000000000,0x20000000800000000000000000000000,0x20000000808000100000000000000000,0x20000000808000200000000000000000,0x20000000808000240000000000000000,0x20000000810000140000000000000000,0x20000100800000100000000000000000,0x20000100808000000000000000000000,0x20000100808000300000000000000000,0x24000000000000280000000000000000,0x24000000000000300000000000000000,0x24000000008000000000000000000000,0x24000000008100200000000000000000,0x24000000800000040000000000000000,0x24000100000000200000000000000000,0x38000080800100100000000000000000,0x38000080800100180000000000000000,0x38000180800000140000000000000000,0x38000180818000100000000000000000,0x3c000080800000000000000000000000]
def slab22 : Array Nat := #[0x200000000000002080000000010000,0x2400000000000002,0x200000004002000000000010002,0x2080000000010000,0x40200004224002000000000010002,0x240200004224002000000000010002,0x10002,0x10000000000,0x2080000000000000,0x4002000000000010002,0x244200004224002000000000010002,0x0,0x2000000000000400010000000000,0x4000000000000010002,0x244200004224002480000000010002,0x2000000000000400010000800024,0x400010000000000,0x200000000002000000000010002,0x2,0x80000000000002,0x2080000000000002,0x200000000002400000000000002,0x80000000000000,0x2400010000000000,0x2480000000000002,0x200000000002480000000010002,0x244200004224000080000000010002,0x10000000002,0x80000000010000,0x80000000010002,0x2080010000010002,0x2480000000010002,0x4000000000000000010002,0x200000000002480000000000002,0x200000024002000000000010002,0x2000000000000400010000800020,0x244200004224002080000000000002,0x244200004224002080000000010000,0x80010000000000,0x2000000000010002,0x2000010000010002,0x2400010000000002,0x4000080000000010002,0x4002400000000000002,0x20000000010000000000,0x20000400010000000000,0x200000000000000010002,0x204002000000000010002,0x4004000000000000010002,0x20004000000000000010002,0x200000000000000000000010002,0x200000000002000000000000002,0x2000000000002080000000810026,0x2000000020000400010000000000,0x2400002400000400010000800064,0x4000000000000000000000000000,0x4200000004002000000000010002,0x40000000000000000010000000000,0x40000000000000400010000000000,0x4020000422c002000000000010002,0x40202004224002000000000010002,0x80000000000000400010000000000,0x200000000000000000010000000000,0x244200004224000000000000000000,0x244200004224000000000000000002,0x244200004224002000000000000002,0x38424242001c002000000000010002,0x3c4242424238000000000000010002,0x3c624242423c000400010000000000]
def slab23 : Array Nat := #[0x0]
def slab24 : Array Nat := #[0x20000100008000000000182424180000,0x0,0x20000000008000000000182424180000,0x24000000008000000000000000000000,0x4000000000000200000000000000000,0x200000000000000000,0x1c000081810000380000000000000000,0x20000000000000000000182424180000,0x8000200000000000000000,0x20000000008000040000182424180000,0x100000000000000182424180000,0x20000000008100040000182424180000,0x182424180000,0x100008000000000182424180000,0x20000000008100000000182424180000,0x20000100008100000000182424180000,0x24000000000000200000000000000000,0x24000000008000000000182424180000,0x100000000000000000000000000,0x8000000000000000000000,0x20000000000000000000000000000000,0x24000100008000000000182424180000,0x100000000000000000000,0x100008100040000182424180000,0x20000000008100040000182424380000,0x40000000000000000,0x100000000182424180000,0x8000240000000000000000,0x100008000000000000000000000,0x100008000200000000000000000,0x1c0000818100003c0000000000000000,0x20000000000100000000182424180000,0x20000000008000000000000000000000,0x20000100008000040000182424180000,0x20000100008100240000182424380000,0x24000000008100000000182424180000,0x24000100008000000000000000000000,0x24000100008000040000182424180000,0x40000,0x2000000,0x40000182424180000,0x8000000000182424180000,0x100000000040000182424180000,0x100000100000000182424180000,0x4000000000000200000200000000000,0x4000000000000200008000000000000,0x1c400081810002380000000000000000,0x20000000000100000000000000000000,0x20000000008000000000182624180000,0x20000000008000200000000000000000,0x20000000008100200000000000000000,0x20000100000100040000182424180000,0x20000100000100240000000000000000,0x24000000008100000000000000000000,0x24000100000000200000000000000000,0x380001818181001c0000000000000000]
def slab25 : Array Nat := #[0x2000000000000,0x400000000000020001800c2c2001a10,0x2000000000008,0x24000000000000200000000000000000,0x38000180808000180002000000000008,0x8000000800000101802000101000008,0x18000181818000181802000101000008,0x200000000000000000,0x8000200000000000000000,0x20000100008000180002000000000008,0x20000000008000200000000000000000,0x800000100002000000000008,0x100000000000000000000000000,0x8000100808000101802000101000008,0x24000000000000000000000000000000,0x38000100808000180002000000000008,0x0,0x24000000008000200000000000000000,0x100002000000000008,0x100008000180002000000000008,0x8000000800000100002000000000008,0x180002000000000008,0x100008000100002000000000008,0x20000000000000000002000000000008,0x24000080800000000002000000000008,0x28000080800000141802020101000008,0x38000180808000180802000000000008,0x2000000000408,0x100000002000000000000,0x8000000002000000000008,0x4000000000000200000000000000000,0x300001818181001c0802000000000008,0x380001810181001c0002000000000008,0x2000000400000,0x40002000000000000,0x100000002000000000008,0x8000000000000000000000,0x8000240000000000000000,0x80000000000002000000000000,0x80800000100002000000000008,0x100000000000002000000000000,0x100000000000002000000000008,0x100008000000002000000000008,0x100008000200002000000000000,0x400000000000020001800c2c2003a10,0x400000000000024001800c2c2001a10,0x8000000000000100802000000000008,0x8000080800000141802020101000008,0x8000100808000101802000101400008,0x8000101808000101802000101000008,0x18000181818000181802000101002008,0x180001818180001c1802020101000008,0x20000000000000000000000000000000,0x24000000000000200000020000000000,0x24000000000100000000000000000000,0x24000100008000200000000000000000,0x28000180808000201802000101400408,0x280001818181001c1002000000000008,0x38000080800100181802000101000008,0x38000100818000180002000001000008,0x380001018181001c0002000000000008,0x38000180808000181002000000000008,0x380001808080001c1802000101000008,0x380001808081001c0002000000000008,0x380001818100001c1802020101402408,0x38000181818000181802000101000008,0x2000000020000,0x2000000400008,0x2020000000000,0x2400000000000,0x4000000000000,0x20000000000000,0x80002000000000008,0x81826420101422400,0x100002000000020008,0x181826420101422400,0x200000000000002000,0x8000100002000000000008,0x800000000002000000000000,0x800000100002000000002008,0x800000100002400000000008,0x810000100002000001000008,0x1000000000002000100000008,0x1800000100002000100000008,0x80000000040002000000000008,0x100000000000000000000000008,0x100000000040000000000000000,0x100000100000000000000000000,0x400000000000020001000c2c2001a10,0x400000000000020001a00c2c2001a10,0x400000000000020001c00c2c2001a10,0x400000000000020183e42c3c3423e18,0x400000001000020001800c2c3001a10,0x40000800000002000180042c2001a10,0x442000000004220005800c2c2005a10,0x8000000000000000802000000000000,0x8000000000000200800000000000000,0x8000000800000100002000000002008,0x8000000800000100026420000422408,0x8000000800000101802000101000408,0x8000000800000101802000101002008,0x8000000800000101802020101000008,0x8000000800000141802000101000008,0x8000000808000101802000101000008,0x8000100800000101802000101000008,0xc00000000000020081800c2c2001a10,0x10000000000000001002000000000000,0x1400000000000020101800c2c2001a10,0x18000180800000101800000101000008,0x20000000000000000002000000000000,0x20000000000100000002000000000008,0x20000000008000000000000000000000,0x20000000008000200000000000000400,0x20000000008000200000020000000000,0x20000000008100200000000000000000,0x24000000000000200000000000000400,0x24000000000000280000000000000008,0x24000000000000300000000000000000,0x24000000008000000000000000000000,0x24000000008100200000000000000000,0x24000080800000040002000000000008,0x24000100000000200000000000000000,0x28000000808000101802000101000008,0x28000080800000000002000000000008,0x28000080800000141802020101002008,0x28000080800000141822020101000008,0x28000080808000201802000101000408,0x28000080808000241802000101000408,0x28000080810000141802020101000008,0x28000100800000101802000101000008,0x28000180808000001802000101400408,0x28000180808000201802000101000408,0x28000180808000201822000101000408,0x28000180808000301802000101400408,0x380001808100001c1802020101002408,0x38000180818000181802000101400408,0x38000181818000181802000101400408,0x3c000080800000101802020101000008]
def slab26 : Array Nat := #[0x0]
def slab27 : Array Nat := #[0x0,0x2000000000000,0x2000000000210,0x2000000000018,0x2000000000200,0x802008080000210,0x802000000000018,0x2000100000210,0x2008080000210,0x2000000000010,0x2000080000018,0x802000000000210,0x1002000000000018,0x200,0x2008080000218,0x2000001000018,0x2000001000210,0x2008000000000,0x2008000000018,0x800000000000000,0x8,0x10,0x1000000,0x8000000000,0x8000000200,0x2000000000008,0x2000000000208,0x2000080000000,0x2000100000000,0x2008000000200,0x64420000426400,0x802000000000000,0x1000000000000000,0x1002000000000000]
def slab28 : Array Nat := #[0x0,0x244200004224000026420000422610,0x2000000000000,0x22000000000018,0x26020000422600,0x18000001010000000000000000000000,0x20000000000,0x2000000000018,0x200000000000000020000000000,0x244200004224000026428080422618,0x200000000000026420000422610,0x244200004224000026420080422610,0x822000000000018,0x200000000000026020000422610,0x200000000000024420000422400,0x2000000000010,0x22000080000018,0x1022000000000018,0x244200004224000026420100422610,0x2000000000200,0x26020000422610,0x20000000000000002000,0x200000000000026420000422600,0x200,0x2008000000000,0x22000001000018,0x22008000000018,0x4000000002000000400000,0x200000000000024420000422600,0x200000000000026028080422610,0x200000020000026420000422610,0x40000000000000004000000000000,0x244200004224000826428081422618,0x244200004224001026428181422618,0x8,0x10,0x1000000,0x20000000200,0x2000000000008,0x2000080000000,0x26020000422608,0x26020100422600,0x26420000422400,0x26420000422600,0x800000000000000,0x802000000000000,0x826020000422610,0x1002000000000000,0x1802408181022618,0x1826428181400618,0x1826428181422418,0x4000000020000000400,0x4000002000000000400,0x4000026020000422600,0x4001826428181422218,0x200000002000000020000,0x200000026020000422610,0x4000000026020000422600,0x20000000026020000422600,0x200000000000002020000000000,0x200000000000026420001422610,0x200000000000026420100422610,0x200000000000026428080422610,0x200000000000826020000422610,0x200000000000826420000422610,0x200000000001826408181422618,0x200000004000024420000422400,0x4000000000000002400000000000,0x4200000000001826028181422618,0x80000000000000000000000000000,0x180242420018000026420000422610,0x200000000000000020000000000000,0x244200004224000024428080422610,0x244200004224000026420001422610,0x244200004224000826420000422610,0x24420000422c000026420000422610,0x244202004224000026420000422610,0x8000001010000001000000000000000,0x10000001010000000800000000000000,0x18000001010000000000008000000000,0x18000001010000000002000000000000,0x18000081810000180040004040004000,0x183c424343423c000000000000000000]
def slab29 : Array Nat := #[0x0]
def slab30 : Array Nat := #[0x0,0x180000000000000000,0x8000280800024180000000000000000,0x280800000180000000000000000,0x80800000180000000000000000,0x18244281814224180000000000000000,0x80800000100000000000000000,0x8000000000000180000000000000000,0x800000180000000000000000,0x80800004180000000000000000,0x80804004180000000000000000,0x8000281800024180000000000000000,0x10000000000000180000000000000000,0x4000000000000000000,0x20000000000000000000,0x80000000000000000000000000,0x200000000000000000000000000,0x8000000000000000000000000000000,0x80000000000000000,0x4000000000000000000000,0x10000180000000000000000,0x80000000180000000000000000,0x280800020180000000000000000,0x40000000000000000000000000000,0x8000280800000180000000000000000,0x8000280804024180000000000000000,0x10000000000000000000000000000000,0x100000000000000000,0x200000000000000000000,0x10000000000000000000000,0x20000000000000000000000,0x800000000000000000000000,0x80800004100000000000000000,0x80800200180000000000000000,0x80804000180000000000000000,0x81800000180000000000000000,0x280800000100000000000000000,0x280810000180000000000000000,0x281800000180000000000000000,0x4000000000000000000000000000,0x4280800000180000000000000000,0x80000000000000000000000000000,0x200000000000000000000000000000,0x200080800004180000000000000000,0x8000080800000180000000000000000,0x800028080002c180000000000000000,0x8000280810024180000000000000000,0x8000282800024180000000000000000,0x8200280800024180000000000000000,0x103c42c3c3423c180000000000000000,0x18004081810000180000000000000000,0x18004281810000180000000000000000,0x183c424343423c000000000000000000,0x183c42c3c3421c180000000000000000,0x183c42c3c34238180000000000000000,0x183c42c3c3423c080000000000000000,0x183c42c3c3423c100000000000000000]
def slab31 : Array Nat := #[0x800000000100000080000000000004,0x80000000000004,0x4000000000000200000000000000000,0x20800000008100000000000000000006,0x20800100000100000000000000000006,0x0,0x24000000000000200080000000000004,0x20000100008000000080000000000004,0x800000000100000000000000000006,0x20800000008100000080000000000004,0x20800100000100000080000000000004,0x800100008100000080000000000004,0x20800000000100000080000000000004,0x100008000000080000000000004,0x800100008100000000000000000006,0x100000000000000000000000000,0x24000100008000200080000000000004,0x8000000000000000000000,0x800000000000000080000000000004,0x800000008100000080000000000004,0x20000000000000000080000000000004,0x20000100008000000080000000000000,0x20000100008000200080000000000004,0x20000100008100000080000000000004,0x24000000000000000080000000000004,0x24000000000000200000000000000000,0x80000000000002,0x4000000000000240000000000800020,0x20800100008000000000000000000006,0x20800100008000000080000000000004,0x24000000008000200080000000000004,0x200000000000000000,0x100000080000000000004,0x100008000000000000000000000,0x100008000000080000000000002,0x800000000000000000000000000006,0x800100000100000000000000000000,0x800100000100000080000000000004,0x800100008000000000000000000006,0x4000000000000200000000000800024,0x4000000000000240000000000000000,0x4000000000000240080000000800026,0x4000000000000640000000000800060,0x20000100008000000000000000000000,0x20000100008000000080000000000002,0x20800000000100000000000000000006,0x20800000008100000000000000000000,0x20800100008100040000000000000004,0x20800100008100200000000000000000,0x20800100008100200080000000000004,0x24000000000000200000000000000002,0x24000000008000000080000000000004,0x24000100000000200080000000000004,0x24800000000000000080000000000004,0x24800100008000200080000000000004,0x24800100008100000080000000000004,0x24800100008100200080000000000004]
def code0 : Array Nat := #[0x5000002008b0008000006000000013420003004,0x5000002008b00080000060000000134205c3004,0x5000002008b00080000060000000112205c3004,0x5000002008b00080000060000000156205c3004,0x5000002008700080000060000000112205c3004,0x500000200870008000006000000011220143004,0x50000020087000800000600a000011220143004,0xf000001890b0c0800002a000000011620003004,0x5001020008b0018008206000018010a20003004,0x5000000e2870e0800000600a000021220143004,0x5001020008b0018008206000018010a20005004,0x5000000e2870e080000060060000222200c1004,0x5000000e2870e0800000600a0000222200c1004,0x5000000e2870e0800000600a0000254200c1004,0x5000000e2870e0800000600a0000212200c1004,0x5000000e2870e0800000600a000021220d01004,0x5000000e2870e0800000600a000021220141004,0x5000000e2870e0800000600a000021220172004,0x5000000e2870e080000060060000232200c1004,0x5000000e2870e080000380060000232200c1004,0x100102000920018008258000018010a20005004,0x110000010407120800002200a020041420143004,0x1f000000e2870e080000380060000232200c1004,0x5009880008b0018020506004054012420415384]
def code1 : Array Nat := #[0x230010200096001800823e000018010a20005004,0x80010200096001800823e000018010a20005004,0x800102000960018008210000018010a20005004,0x800102000880018008210000018010a20005004,0x110000010407120800002200a0200414201431c4,0x210000010407120800002200a0200414201431c4,0x2000003c2100208000002006000820e200c1004,0x30000004898728080000220060200446200c1004,0x11000004898728080000960060200446200c1004,0xf001025090b0c1800822a000018011621503004,0x800102000880018008210000044010a20005004,0x80010200088001800821000001c010a20005004,0x80010200088001000821000001c010a20005004,0x22000004ad873e0800007600a0200436201431c4,0x260000010426120800008400a0200414201431c4,0xd000001041b120800007400a0200414201431c4,0xd000001041b120800002c00a0200414201431c4,0xd0000010428120800002c00a0200414201431c4,0xd0000010413120800002c00a0200414201431c4,0x17000004ad933e0800009400a0200436201431c4,0xd0000010413120800002e00a0200414201431c4,0xb00000e59148e0800007a00a0200450201431c4,0x70000010413120800002e00a0200414201431c4,0x7000001589d100800002e00a020044e201431c4]
def code2 : Array Nat := #[0x19000000681706080000020060002210200c1004,0x19000000681706080000360060002210200c1004,0x190000006817060800000c0060002210200c1004,0x2000003c2100208000002006000820e200c10c4,0x2000003c2100208000002006000820e200c1d84,0x55cf808c0b90072a01e5405a000011220143004,0x5aa3808e0be00c4003e56052000011220e43004,0xf001025091e0c1800822a000018015820003004,0x57d3b69c08b68180da4060780d0010a20ba6004,0x100102000920010008216000018010a20005108,0x100102000860010008216000018010a20005108,0x1a0010244c8b341800826c000018013c20005004,0x80010200088001000821000001c016420005004,0x80010200088001000821000001c010620005004,0x80010200088001000821000001c010620007004,0x320000006803060800000c0060002210200c1004,0x60000006829060800000c0060002210200c1004,0x3400000f3b1eaa080000ac0060002292200c1004,0x60000006801060800000c0060002210200c1004,0x60000007a01060800000c0060002210200c1004,0x60000006181060800000c0060002210200c1004,0x3300000ec181a4080000a800609c217e200c1004,0x200000022100208000002006000820e200c10c4,0x200000b62100208000002006000820e200c10c4]
def code3 : Array Nat := #[0xf000001850b0c28c0002400000000160000b140,0x24000001850b0c28c0002400000000160000b140,0x2b000001850b0c28c0002400000000160000b140,0x53cc224c08b401808940607c0d8015a207a3004,0x59e1828a0b700ba80bb52050018010a20021004,0x10010200086001000821600001c010a20005108,0x100102000860010008216000044010a20005108,0x80010200088001000821000001c010620207004,0x80010204088001000821000001c010620207004,0x60000006181060800000c0060342210200c1004,0x200000022100208600002006000820e203410c4,0x200000022100208600002006000820e200c10c4,0x20000002210020cc00002006000820e200c10c4,0x15000001850b0c28c0002400000000160000b140,0x15000001850b0c28c0004600000000160000b140,0x15000001850b0c28c0003200000000160000b140,0x100102000860010008216004044010a20005108,0x10010200086001000821600400c010a20005108,0x1c0010238b1c2618008210000018012620005004,0x80010238b03261800828e000018012620005004,0x2d00102daa1d1a18008248000018015e20005004,0x80410204088001000821000001c010620207004,0x60000006181060800000c0620342210200c1004,0x60000006181060800000c0680342210200c1004]
def code4 : Array Nat := #[0x60000006181060800000c0020342210200c1004,0x2000000220c0208600002006000820c201010c4,0x2000000220c0208600002006000820c203410c4,0x2000000220c0208600002006000828e203410c4,0x2000000220c02086000020060008290203410c4,0x2000000220c0208600002006000820e203410c4,0x700000185120c28c0003200000000160000b140,0x10010200086001000821600400c015c20005108,0x10010200086001000821600400c010420005108,0x10010200086001000821600400c010420004108,0x10010200086001000826a00400c010420004108,0x10010200086001000826000400c010420004108,0x10010200086001000825c00400c010420004108,0x10010200086001000820400400c010420004108,0x10010204086001000820400400c010420004108,0x60000006181060800000c0020082210200c1004,0x60000006181060800000c0020082284200c1004,0x60000006181060800000c0020082208200c1004,0x60000006181060800000c002008220820cc1004,0x60000006181060800000c002008220820e01004,0x60000006181060800000c002008220820c01004,0x60000006181060800000c002008220820181004,0x2002800220c0208600002006000820c201010c4,0x2029000220c0208600002006000820c201010c4]
def code5 : Array Nat := #[0x1c00000af59c7428c00046000000006c0000b140,0x2c00000ad5037228c0003200000000420000b140,0x1001020408d001000820400400c010420004108,0x1018820408d001000820400400c010420004108,0x1018020408d001000820400400c010420004108,0x1002020408d001000820400400c010420004108,0x2e0010256e8b461800827800a050043e207031c4,0x600000061810608000020002008220820181004,0x18003001c1811808000098002008218620188004,0x2002800230f0208600002418000820c201010c4,0x200280023340208600002418000820c201010c4,0x2002800230c0208600002418000820c201010c4,0x20028003b8c0208600002418000820c201010c4,0x2002800220c0208600002418000820c201010c4,0x2002800220c0208600002456000820c201010c4,0x2002800220c0208600002458000820c201010c4,0x2002800220c0208600002406000820c201010c4,0x2002800220c0208600003406000820c201010c4,0x545626c02878078099606086070027821093004,0x200010238b142610008272000018012620005108,0x1009880008600100205160a400c012420405408,0x1009880008600100205160040fc012420405408,0x1002020408d001420820400400c010420004108,0x1002020408d001020820400400c010420004108]
def code6 : Array Nat := #[0x4041023a988281000828600001c010620207004,0x4041023a988281000823600001c010620207004,0x40410254e03441000824400001c010620207004,0x304102529080c1000828a00001c010620207004,0x304102529080c1000823600001c010620207004,0x30410254e03441000828c00001c010620207004,0xe041022ea081a1000821000001c011a20207004,0xe041022ea031a1000827e00001c011a20207004,0xe04102dd7948a1000824800001c011a20207004,0x600300061810608000020002008220820181004,0x60030006181060800002000200822082019c004,0x600300061810608000020002008220820188004,0x1e00300221811c080000aa002008240820188004,0x10003006f2015808000088002008244a20188004,0x1e00300221811c08000028002008240820188004,0x9003006f2015808000028002008244a20188004,0x1000300221811c08000028002008240820188004,0x3600300221a71c080000ae002008240820188004,0x1000300221981c08000028002008240820188004,0x1700300221981c080000b2002008240820188004,0x1000300221981c08000030002008240820188004,0x3800300efa94a60800007c002008248a20188004,0x16003001501f1008000030002008242020188004,0x2002800230f0208600002412000821c201010c4]
def code7 : Array Nat := #[0x2002800230f02086000024120008296201010c4,0x2002800230f0208600002412000820c201010c4,0x538a80982ac0e4a4012500540000222200d0884,0x10010244c86341000827000400c016820005108,0x1019080408d001002050400400c012e20404408,0x1d02020408d001020820400400c010420004108,0x1102020408d001020820400400c010420004108,0x8043862a088241001881001a0380106204af2c4,0x8043862a088241001881001a0380106213ce2c4,0x80438696088241001881001a03801062048e2c4,0x8e03862a088241001881001a03801062048e2c4,0x8dc3862a088241001881001a0bc01062048e2c4,0xd0010256e92461800824400a050043e207031c4,0x28002800230f0208600002412030821c201010c4,0x2002800230f0208600002412030821c201010c4,0x2002800230f02086000024120a0821c201010c4,0x13cc224c08640100894160800dc012c20785108,0x1456bebe0867ed00fa81608a0ec010420fe0108,0x1697c2d408684e010aa1609c0f401042111e108,0x1102020408d001020820400400c010420004288,0x16003001501f10280000300020082420201e41c4,0x1b002800230f0208600002412030901c201010c4,0x27002805af23480860004e41204c8d4c201010c4,0x1b002800230f0208600002412030821c201010c4]
def code8 : Array Nat := #[0x29002800230f0208600002412030821c201010c4,0x2f002805af23480860004e41204c824c201010c4,0x149332920863c100ca30406a0c401662022b788,0x1102020408d001020820400400e610420004288,0x1102020408d001020820400400c410420004288,0x1102020408d001020850400400c410420004288,0x600b9a061810608068e0c0a6008224820892384,0x600b9a061810608068e0c002100224820892384,0x1102080408d0010222b0400400c412e20404948,0x121020204089001020854000400c410420004288,0x66d1aaea181a2080aa00c05e0a8228020eda7c4,0x60129a061810608068e200020082288214d5384,0x238a80582350249a0124c00a000820c214106c4,0x238a805822d0249a0124c00a000820e20d506c4,0x25cf80b423a0272c01e9e04e000820e20d81c84,0x14cd82420a0005180935a02600c0104200284c8,0x171b82840ae00a260af6800400c0104209c48c8,0x14cd82420a0005180936402600c0104200044c8,0x141d82880b200b160b56206000c010420a04108,0x135a02360c3006940980401c00c010420004488,0x135b023608d006940980401c00c010420004488,0x189c82860b0005340930402600c010420004a88,0x18d4b8a408d6ea82e250407a0d4010420bc4908,0x27522cb820c78986b210206e0b0828c20f16d44]
def code9 : Array Nat := #[0x10010201306001000826680460d69046a02971c,0x649128e8181a0280a1f0c05c0a4228220e99744,0x202802b230f02186082024aa018829420b010c4,0x718000aa5400c00a0040e0006ac034204646140,0x14102022ea2a1a1020850400400c410420004288,0x23e7aeba20c7a086ba20247e0b8827a20f5bcc4,0x246726d220c82786996024880708272210d30c4,0x26a6c0d620c86d870290249a0f0827c2119f0c4,0x6404006a1950661601ba4002008220820981004,0x6420806a1950661601b20002008220820981004,0x20000003644020860009c6072030e0eb2357d20,0x635980e61ab0691402ca20020082208214b1804,0x121020204609000020814000400c400402289200,0x121020204609000020810000400c400402289200,0x1020204609000020810000400c400402289200,0x10202046090000208100004010400402289200,0x10202046090000208100004010402e02289200,0x1a19502a943f3400a0816e000655a33c04667240,0x1400400681331a002004b00020082038021c6140,0x3700400681111a002004260020082038021c6140,0x1600300141191058c00f3a0020082620001c6140,0x3100300de1198c58c00f3c0020082676001c6140,0x700300141191058c00f3a0020082620001c6140,0x2a6280b16bd020ae03da10078032f0ed4dd80f4]
def code10 : Array Nat := #[0x10208046090000220100004010400002309300,0x4047922c6832a0024831a000058000602082340,0x3047922c6832a0024831c000058000602082340,0x18004001c895180020049a0020082018021c6140,0x35004001c8a1180020043c0020082018021c6140,0x18004001c89518002004260020082018021c6140,0x1d004006d19156002004340020082044021c6140,0x17004001c8a118002004260020082018021c6140,0xc004001c89118002004260020082018021c6140,0xc004006d19156002004900020082044021c6140,0xc004001c89118002004340020082018021c6140,0xc004001ca9118002004340020082018021c6140,0x10208043890000220100004010400002309300,0x4047922c6832a0024831a03205c0006024cf340,0x404386266831e0021831a014014000602082080,0x40438612b83080021831a014014001a02082080,0x404386260031e0021831a014014000602082080,0x404386260031e0021831a014014001a02082080,0x40438612003080021831a014014000202082080,0x3047922c6832a0024831c03205c0006024cf340,0x304386266831e0021831c014014000602082080,0x30438612b83080021831c014014001a02082080,0x304386260031e0021831c014014000602082080,0x304386260031e0021831c014014001a02082080]
def code11 : Array Nat := #[0x30438612003080021831c014014000202082080,0x179d02053b10014a0b35ea04e0d8a04822aa12c,0x1020246d09260020819200400c404002289200,0x1d1020246d09260020810000400c404002289200,0x13102023b48928002081420040c0400402289200,0x1020804389000022010001c010400002309300,0x1020804389000022010001c010400002300300,0x40438612003080021831a030014000202082080,0x40438612003080021831a016014000202082080,0x30438612003080021831c030014000202082080,0x30438612003080021831c016014000202082080,0x7187001410e1000a0040e002608251e043c6140,0x7187001470e1000a0040e002608251e043c6140,0x7187001470e1000a0040e064608251e043c6140,0x7187001470e1000a0040e028608251e043c6140,0xc102082eb891a00220100004010400002309300,0x404186120000800218308016014000202082080,0x420814400005200250308034068000202502080,0x41c60c3e0003200230608036024000202382080,0x430898720005c00260c08040088000202602080,0x4041861e0000800218308016014000202082080,0x4041861e000080021830804c014000202082080,0x450c9e76000500027950804a064000202742500,0x4041861e0000800218308042014000202082080]
def code12 : Array Nat := #[0x4041861e000080021830800c014000202082080,0x454d2478000540029030803e06c0002027c2080,0x40418608000080021830800c014000202082080,0x41c60c34000320023060800c08c000202382080,0x40418608000080021830800c024000202082080,0x4041867f080640021830800c024000202082080,0x420814080003a0025030803c078000202502080,0x41c60c340005e0023060800c024000202382080,0x4308987a0005a00260c08044090000202602080,0x40418608000140021830800c024000202082080,0x40418608000140021830800c084000202082080,0x40418608000140021830800c02c000202082080,0x40418608000140021830800c02c00020294f080,0x40418608000140021830800c02c0002024ca080,0x30418612000080021830a016014000202082080,0x32081440000520025030a034068000202502080,0x31c60c3e000320023060a036024000202382080,0x330898720005c00260c0a040088000202602080,0x3041861e000080021830a016014000202082080,0x3041861e000080021830a04c014000202082080,0x350c9e76000500027950a04a064000202742500,0x3041861e000080021830a042014000202082080,0x3041861e000080021830a00c014000202082080,0x354d2478000540029030a03e06c0002027c2080]
def code13 : Array Nat := #[0x30418608000080021830a00c014000202082080,0x31c60c34000320023060a00c08c000202382080,0x30418608000080021830a00c024000202082080,0x3041867f080640021830a00c024000202082080,0x320814080003a0025030a03c078000202502080,0x31c60c340005e0023060a00c024000202382080,0x3308987a0005a00260c0a044090000202602080,0x30418608000140021830a00c024000202082080,0x30418608000140021830a00c084000202082080,0x30418608000140021830a00c02c000202082080,0x30418608000140021830a00c02c00020294f080,0x30418608000140021830a00c02c0002024ca080,0x25a883638900330219000660104000023099c0,0x11434903893c002d030006c0c8400002ab0980,0x10a0424389160021010001c010400002300180,0xb17165c3894a00258b0009e004400003000180,0x10a0424389160021010002c010400002300180,0x10a0424389160021010002c010400002240180,0x790700e270e102040340e028608251e05446140,0x2a028bcbd7367cccef27a65ac0eb519900f9ddfa,0xc68424382160081010000e010400002240180,0x130c6849b982660081014200e010400002240180,0xc68424102160081010000e010400002240180,0x61f965c1024a00858b0000e0f8400003040180]
def code14 : Array Nat := #[0xc68424102160081010000e004400002240180,0xce9040102420084010002e048400002800180,0xc68416102160081010000e004400002240180,0xce904e1023a0084010002e048400002800180,0xc68416102040081010000e004400002240180,0xc50416102040081010000e004400002240180,0x1411588f639a9000a20304604c0de3040466e214,0x782100e070e1030e02d0e028608251e046c6840,0x85c04943af16eb21300002c010400002a40a00,0xa2204a01380503a13c0008c004400002240180,0xc50416102040081010120e004400002240180,0xc50416102040081010020e004400002240180,0x95e20a21026c00882600292040400002b40a40,0xc50416102040081010020e004400002240040,0xc50416102040081010020e004400003380040,0xdf104e102420084010022e048400003340040,0x99e8ea61027000838900298028400003300040,0xc50416102040081010020e004400002040040,0x620163e1024c00858b0020e0044000028c0040,0xc50428102040081010020e004400002040040,0xc504281020400810100208004400002040040,0xe304281020400810100208004400002040040,0xc084281020400810100208004400002040040,0xc084281020404810100208004400002040040]
def code15 : Array Nat := #[0xc084281020400410100208004400002040040,0xc084c41020400410100208004400002040040,0xc0840a1020400410100208004400002040040,0xc0840a1420400410100208004400002040040,0xc0840a1040400410100208004400002040040,0xc65160a1044c00458b002080044000028c0040,0x80840a1040400410100208004400002040040,0x80840a1040400410100208004430002040040,0xc0ce0030a8a3000a0101e002c10c318043c6254,0xc0ce0030a8a3000a0101e002c10c374043c6254,0x7ca430d85418800ac100e2704b6036e06c8c558,0x58f049e1220441c10a0020803c400002acab80,0x58f04c21220441c10a002a803c40000254d040,0xd8084c61040433611900208004400002040b40,0xd4084c81040441210a0020803c40000254a040,0x80840a1040400410100209a04430002040040,0x80840a1040400410100208204430002040040,0x80840a1040400410100208206a30002040040,0x80840a1040400410100208206830002040040,0x80840a1040400410100208206430002040040,0x80840a1040400410100208204630002040040,0x8084cc4843600410118208204630002040040,0x1308084ce1046a00410114208204630002040040,0xb08084f41049200410114208204630002040040]
def code16 : Array Nat := #[0x9080841a0040a00410114208204630002040040,0x9080841a0040a00410114220204630002040040,0x9080841a0050a00410114220204630002040040,0x92c90e620052c00438914246228630002040040,0x9080841a0050a00410114224204630002040040,0x9080840c0050a00410114224204630002040040,0x9080840c0050a00410114248204630002040040,0x9080840c0050a00410114210204630002040040,0x92c90e0c0052c00438914210298630002040040,0x9080840c0050a00410114210228630002040040,0x9080840c0052000410114210228630002040040,0x9080840c005200041011421027c63000254a040,0x2508084d00047600410112208204630002040040,0xb08085020049a00410112208204630002040040,0xa080841a0040a00410112208204630002040040,0xa080841a0040a00410112220204630002040040,0xa080841a0050a00410112220204630002040040,0xa2c90e620052c00438912246228630002040040,0xa080841a0050a00410112224204630002040040,0xa080840c0050a00410112224204630002040040,0xa080840c0050a00410112248204630002040040,0xa080840c0050a00410112210204630002040040,0xa2c90e0c0052c00438912210298630002040040,0xa080840c0050a00410112210228630002040040]
def code17 : Array Nat := #[0xa080840c0052000410112210228630002040040,0xa080840c005200041011221027c63000254a040,0x80845e48a36204107182088046300042c0040,0xc080845e48a36204107182088046300042c0040,0xb080843248a22204107182088046300042c0040,0xbc0084fa48a231461401828e8046300042c0040,0xb080843248a22204107182908046300042c0040,0xbba4a10048a98204837182a28406300042c0040,0xb080843248a22204107182228046300042c0040,0xb080843248a222041071822283c630004c4a040,0xb08084f848a22f12138182228046300042cd040,0x964084600040a81e11a14238204630002040040,0x908084640052041210a1421022863000204d040,0xa64084600040a81e11a12238204630002040040,0xa08084640052041210a1221022863000204d040,0x41449c7c7a56000a7031220c49523020658a5cc,0x31449c7c7a56000a7031420c49523020658a5cc,0xe1449074fa4ac00a4034a2824e1032c0658a598,0xe1449c74fa4ae00a7034a2844e5032c0658a598,0x71448a8311a380202970e23a474e752491d160c,0xc0cb0230a8a3000a0831e002c10c32804686254,0xc0cb02f078aa800a0831e002c10c32804686254,0xc0cb023128a3000a0831e002c10c32804686254,0xbe604cb83c0420413a82e09005cc00102ed070]
def code18 : Array Nat := #[0xb65840a13b0400412e80c09406e3000c06c068,0x80840a1040400410100209606cb00ee040b25,0xb1448b0c58ab0fbc2b91822244223000714dbcc,0xb1500a80c0a628a229d18296504e8004891468c,0xb1500a80c0a628a229d182a0508e8004891468c,0x91448a6678a4e20429c1421048143000684a64c,0xa1448a6678a4e20429c1221048143000684a64c,0x71508a8311a380202970e23a474e7704955160c,0xccc4bb1328ab4204eb61e272460a3620720c558,0x724588fc70e9430e2110e22aa10a53a046cc3d0,0x724588fe78e9630e2110e22aa10a53a046cc3d0,0x7245890658e2e30e2110e22aa10a52a0444c3d0,0x7ac5890858e2f0c423f0e274a10a52a0444c3d0,0x7285887058e2e39020d0e21ea10a52a0444c450,0x7285850a58e9e39010d0e276acca56a05262ad0,0x7285887058e2e39020d0e21ea10a5600444c450,0x7285890458e9c39020d0e21ea10a5300444c450,0x7144910e58e383b84310e21e4636530072a5c0c,0x71508b10c0eb23be2b20e2944438730492d1c4c]
def codes : Array (Array Nat) := #[code0,code1,code2,code3,code4,code5,code6,code7,code8,code9,code10,code11,code12,code13,code14,code15,code16,code17,code18]
def exactChairBoard (n : Nat) : Nat :=
  if n ≥ 451 then 0x24000000000100440080000000800046083c4281c3421c18000018380000000000000000000000000000082000000000003c00018042341008464200c04262100200000000000000186640018142621800000000000001000000003c200000002c00000081810004101e028183420c18344000818181022400183c266638100000000000000000800000000000000000003c0002400634002000010000800066044001818081023c0000000c200000000100000000000000000000043c0000000000000000008000087e4283000270001804428303023808000000002c10000040000000000000000846428181006618002c424242421800001e000180426c08040001000081004000346442026638000000000000000000003c644242663400200000000000002620000000000140003c24030181806238183c42c0c3422e18000100000000000000183440063000000840428101402418004000800000022c240000000080002000083c64263c08003c0001818101020000183002403c08002440010101010000fc560f810187423c104000000180423800083c6646000800000080000000000000180024063410000846420001406608103c424203423a181866408100002610000004406618080010780283c1407e1800003c64663c1800001800424200180000003c24243c00000000182424180000000000001c180000 else
  let c := (((codes[n/24]?).getD #[])[n%24]?).getD 0
  0x20800100008100000080000000000006183c42c3c3423c18000018380000000000000000000000010000083c00000000003c424242423c0018264281814226180200000000000000180200818100021800000000000001000000003c20000000380001818181001c1826420101422408200001000081000400183c66663c100000000000000000800000001c30000000003c424242423c002080000000010002380001818181001c0000000c380000000100000000000000000000043c00000000000000000080001826420101422408003c424042423c00000000003c10000040000000000000001802008181000218003c424242423c0018264281814226180080010000810006003c664242663c00800000000000000000182442422418000000000000000040004000000000000018000081810002180020420000400400000100000000000000183c66663c180018020081810002180000008080800018040000000000000000183c66663c1800000000000000002000183c66663c18000002010000000000300000800001020c000000000000400000183c66663c1800000080000000000000183c66663c180018000081810002180000020202020000180040808040221800083c66663c1800000000010142261800003c64663c1800001800424200180000003c24243c00000000182424180000000000001c180000 ^^^ ((slab0[(c >>> 0)%4]?).getD 0 ||| (((slab1[(c >>> 2)%16]?).getD 0 ||| (((slab2[(c >>> 6)%64]?).getD 0 ||| (((slab3[(c >>> 12)%64]?).getD 0 ||| (((slab4[(c >>> 18)%128]?).getD 0 ||| (((slab5[(c >>> 25)%16]?).getD 0 ||| (((slab6[(c >>> 29)%16]?).getD 0 ||| (((slab7[(c >>> 33)%128]?).getD 0 ||| (((slab8[(c >>> 40)%32]?).getD 0 ||| (((slab9[(c >>> 45)%32]?).getD 0 ||| (((slab10[(c >>> 50)%128]?).getD 0 ||| (((slab11[(c >>> 57)%16]?).getD 0 ||| (((slab12[(c >>> 61)%128]?).getD 0 ||| (((slab13[(c >>> 68)%2]?).getD 0 ||| (((slab14[(c >>> 69)%16]?).getD 0 ||| (((slab15[(c >>> 73)%128]?).getD 0 ||| (((slab16[(c >>> 80)%128]?).getD 0 ||| (((slab17[(c >>> 87)%64]?).getD 0 ||| (((slab18[(c >>> 93)%64]?).getD 0 ||| (((slab19[(c >>> 99)%64]?).getD 0 ||| ((0 ||| (((slab21[(c >>> 105)%128]?).getD 0 ||| (((slab22[(c >>> 112)%128]?).getD 0 ||| ((0 ||| (((slab24[(c >>> 119)%64]?).getD 0 ||| (((slab25[(c >>> 125)%256]?).getD 0 ||| ((0 ||| (((slab27[(c >>> 133)%64]?).getD 0 ||| (((slab28[(c >>> 139)%128]?).getD 0 ||| ((0 ||| (((slab30[(c >>> 146)%64]?).getD 0 ||| (((slab31[(c >>> 152)%64]?).getD 0 ||| (0 <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128)) <<< 128))
end Grid.Sheet.FourCorner.Incidence.ActualSeats38
end
section
namespace Grid.Sheet.FourCorner.Incidence
open Grid
def balances (menu:Nat → Nat)(q:Board)(sw:List (Nat×Nat)):Prop:=
 ∀a b,(a,b)∈sw → supports q (menu a) → supports q (menu b)
def honestStep (menu:Nat → Nat)(paid:Nat)(sw:List (Nat×Nat)):BitProgram.Step → Bool
 | .fork f=>covers (menu f.room) f && reached menu f && BitProgram.allowedEnds paid f
 | .sweep a b=>decide ((a,b)∈sw) && paid.testBit b
theorem soundOriginalStep (menu:Nat → Nat)(q:Board)(paid:Nat)(bad:out menu q paid)(sw:List (Nat×Nat))(due:balances menu q sw)(x:BitProgram.Step)
 (checked:honestStep menu paid sw x=true):¬supports q (menu (BitProgram.parent x)):=by
 cases x with
 | fork f=>
   obtain ⟨parts,done⟩:=Bool.and_eq_true_iff.mp checked
   obtain ⟨cover,reaching⟩:=Bool.and_eq_true_iff.mp parts
   exact fullPhysicalFork menu q paid bad f cover reaching done
 | sweep a b=>
   obtain ⟨valid,settled⟩:=Bool.and_eq_true_iff.mp checked
   exact fun h=>bad b settled (due a b (of_decide_eq_true valid) h)
def runPage (menu:Nat → Nat)(sw:List (Nat×Nat)):List BitProgram.Step → Nat → Bool
 | [],_=>true
 | x::xs,done=>honestStep menu done sw x && runPage menu sw xs (done ||| 2^(BitProgram.parent x))
theorem pageIsTrue (menu:Nat → Nat)(q:Board)(sw:List (Nat×Nat))(pay:balances menu q sw)(xs:List BitProgram.Step):
 ∀done:Nat, out menu q done → runPage menu sw xs done=true → out menu q (BitProgram.roll xs done):=by
 induction xs with
 | nil=>intro done h _;exact h
 | cons x xs ih=>
   intro done h check
   obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp check
   apply ih (done ||| 2^(BitProgram.parent x)) ?_ b
   intro i seen
   rw [Nat.testBit_or,Nat.testBit_two_pow] at seen
   obtain old|new:=Bool.or_eq_true_iff.mp seen
   · exact h i old
   · have en:BitProgram.parent x=i:=of_decide_eq_true new
     rw [←en]
     exact soundOriginalStep menu q done h sw pay x a
end Grid.Sheet.FourCorner.Incidence
end
section
namespace Grid.Sheet.FourCorner.Incidence.CodedOriginal
open Grid
def chairSetsP0:Array Nat:=#[65828,0x80010000000000,0x400000000000000,0x2000000000000000,0x4000000000000000,0x6480010000010124,256,0x10000000000,0x80000000000000,0x80010000000100,0x402000000010200,24,0x2000000000000024,0x800000000000,0x4400000000000000,64,0x4000000000000040,36,65792,0x6480000000000000]
def chairSetsP1:Array Nat:=#[0x6480000000010124,258,0x480000000000102,0x4000000400000,0x8080000000,2,0x80000000000100,32,0x400800000000000,0x4000000000,0x80000000,0xffffffffffffffff,0x4080000000000000,4,292,0x6000800000000124,34,0x2000800000000122,0x4000000000000,0x2000000000000]
def chairSetsP2:Array Nat:=#[1024,16777264,4294967296,0x2400000101000030,4202496,4311744512,8192,0x40000000010200,0x4000000000000042,8388608,0x800000800120,0x4000000000000100,0x442000000000000,0x2000800000000000,0x18004242001800,0x180000000000,512,0x1800000101000018,0x24660000662400,32768]
def chairSetsP3:Array Nat:=#[16,0x80000010,0x2000000004000,16384,0x20000020400,0x800000800024,32832,0x2000010000000004,8388640,0x2000800000800000,8454144,0x10000008000,0x800000000004,0x4000000000008100,0x10000800000,0x10000800024,0x10000800020,4194304,0x200000000000000,131072]
def chairSetsP4:Array Nat:=#[0x400000000000,0x400000022000,0x20400000000000,0x20400000022000,139264,0x400000000400,2048,0x10000000000000,0x10000000000800,0x8000000000,0x8100000000,6442450960,0x800000100000000,520,40,16777216,0x8001000028,8,16777224,0x80000018]
def chairSetsP5:Array Nat:=#[0x800008000000000,0x800008180000018,16777248,0x800000000000000,0x1000000000000000,0x1800008101000038,4294967304,0x20000000000000,0x1864428181400000,0x30424202020c00,0x40000000000000,0x40000000000200,0x1800008181000018,0x40008080402000,0x1824428101422408,0x181c40c3c3023018,0x200000000000,0x3c00008081800230,0x800000000020,65536]
def chairSetsP6:Array Nat:=#[0x800000010000,0x1c40018180810024,6459228672,0x40800000000000,0x3000000000000000,0x3c40808181000238,4325376,0x44400000420000,0x1000008081000238,0x20420000402000,0x40000022000,2359296,0x600000000010004,260,0x400000000010004,8388614,0x2000000000800000,0x1800008101000008,0x81000000,0x1000008101000008]
def chairSetsP7:Array Nat:=#[524288,68157440,9126805504,0x102000000000,0x102224180800,0x240000200000,8589934592,0x800000000002400,0x4000000422000,0x1800000101000000,0x4040001800,0x24400000422400,6459228168,16785408,0x240000240000,65544,0x80400000000,4299161600,0x8080000018,33554432]
def chairSetsP8:Array Nat:=#[0x18000000000000,0x18000002000000,0x24020000400000,0x24020000422600,9216,262144,0x20000000000,0x240000000000,0x24400000000000,0x24660000462400,0x1800000000400000,0x3000008000000004,0x1000000100000010,0x1800000080000004,528,0x800000101000210,0x1800000080000000,0x20000400400,0x1000008000000000,6]
def chairSetsP9:Array Nat:=#[66060,0x8080800000,0x408080000200,0x80800000,0x80000000000004,4311745536,3072,48,0x400010000000000,0x480000000010000,0x480000000000000,0x8000000200,0x8000000210,0x400000002000,0x400000000000020,0x1800000000000000,0x1800000000000600,0x1800008080000000,33685504,0x100000008080000c]
def chairSetsP10:Array Nat:=#[0x4020000000400,8388632,0x4428080000800,0x1800c2c2001a10,8589934600,0x8000000000000,0xc000000002000,0x10100000000,0xc02000000000000,0xc02010101000000,0x24420000422400,0xc0000018,0x4100000000,0x180000c1c0000018,8388644,0x1000000101000000,0x4020000400000,4096,0x8000000001800,0x8000000000800]
def chairSetsP11:Array Nat:=#[0x40000000,2097152,0x404043c0000,0x80000000c0000,0x8040242241000,0x40202241800,0x1c24241c0000,0x20000020000,0x20000022400,1032,0x1000000181022408,8623489024,0x18244202001800,0x4420000000000,0x1800000180000010,0x420000400000,0x420000422000,0x8101000010,0x400000020000,0x200000200000]
def chairSetsP12:Array Nat:=#[140288,20971520,0x1000008001422400,0x18244002001800,0x142000040000,0x420000000000,0x420000402000,0x4400000000000,0x4420000002000,0x8001000000,2363392,2365440,0x80424180000,0x1800008000000010,0x20000000000010,0x20000000002000,4311744528,0x800000080000000,4311744536,0x20000420000]
def chairSetsP13:Array Nat:=#[0x182020180000,0x1800008181000008,0x18004040001800,0x2000000002000,0x2000080000008,0x408080400000,0x24400000420400,0x4000002020400,0x2008000000000,0x1802008000000000,25165824,0x1000808080000000,0x1000808081810000,0x2000000000200,0x1000000000000200,0x2000000000210,0x804000000000000,65540,0x810000810004,0x1000000100000000]
def chairSetsP14:Array Nat:=#[0x800000800004,8388612]
def chairSetsG0:Array (Array Nat):=#[chairSetsP0,chairSetsP1,chairSetsP2,chairSetsP3,chairSetsP4,chairSetsP5,chairSetsP6,chairSetsP7,chairSetsP8,chairSetsP9,chairSetsP10,chairSetsP11,chairSetsP12,chairSetsP13,chairSetsP14]
def chairSetsAll:Array (Array (Array Nat)):=#[chairSetsG0]
def chairSetsRead (i:Nat):Nat:=(((chairSetsAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev chairSets:Nat→Nat:=chairSetsRead
def forcedSeatsP0:Array Nat:=#[8108,0x1facf53ebf,0x1face93f7f,8127,1,31306271,6687,18988511,7578,32849585,7121,18988542,4542,8103,5095,7123,7115,5579,4535,20873143]
def forcedSeatsP1:Array Nat:=#[7655,4652,20872671,32849567,33140862,4663,4635,70837501403,4465,32849551,6671,70837501431,27328147,4215,7678,5118,6536,6094,32045612,21102419]
def forcedSeatsP2:Array Nat:=#[4255,32840703,29171583,4639,32840671,29171551,7320,0x1a0fe9ac47,4790,0x1a0fe9ac62,6158,0x1a0fc5ae8e,0x1a0fc5ae93bd1f4e,0x1a0fe9ac49,4793,0x1a0fc5ae93f51bec,0x1a0fc5aeac,6719,4952,7857]
def forcedSeatsP3:Array Nat:=#[7835,0x1f9b1be077,0x105ff9b5cbbfe1b7,18608055,76088864679,78048203103,78059976159,78053686239,4671,20873151,4222,7288,22854606,4677,6089,6683,5111,20484365,20486093,5005]
def forcedSeatsP4:Array Nat:=#[5043,7257,4478,29144574,4519,31846783,7775,7807,5528,7512,7763,7827,5612,29146988,4966,5222,7078,5234,7538,4965]
def forcedSeatsP5:Array Nat:=#[5221,6757,4978,4741,4786,7090,4828,4857,7481,7452,7454,6198,6646,6200,6648,6136,6123,17645867,0x17eb0d4115,72277473237]
def forcedSeatsP6:Array Nat:=#[6165,7893,19174919,6613,5675,6635,17907925,5653,17479667,4275,6169,7961,71589511411,71589249331,4267,17479731,17480179,17481459,17481523,5657]
def forcedSeatsP7:Array Nat:=#[4936,7304,7566,18218579,29146963,0x115fe53bcbf7f,4273,6705,7258,29687450,4204,7584,6998,4359,70849444844,32816095,6673,5137,27333695,32816127]
def forcedSeatsP8:Array Nat:=#[27333663,27333681,4715,4337,4401,6641,29732529,7921,7061,7317,7573,17219774,19054683,29732511,29490775,7191,21233150,27105236,4935,8063]
def forcedSeatsP9:Array Nat:=#[17506163,17506155,5631,4818,5330,27560016,4797,17855357,7933,20214041,7923,27084745,6153,17855301,5637,7096,27084779,27084787,5617,5192]
def forcedSeatsP10:Array Nat:=#[7897,4295,4760,8049,4686,5588,5183,5151,4704,5509,6149,5733,4728,4792,4781,4338,5214,5278,5534,6750]
def forcedSeatsP11:Array Nat:=#[5511,7879,7943,4238,6606,4693,4697,5164,4361,21172395,7915,7979,6643,6131,7987,8014,4372,4308,17222175,17221087]
def forcedSeatsP12:Array Nat:=#[17167404,17907965,17645885,17907954,17907913,17907911,17170284,17220639,4679,6087,6599,7047,27327561,29686316,7496,0x1ef8c49a0f,31323180,8044,21155711,31453343]
def forcedSeatsP13:Array Nat:=#[29686303,4286,29686335,7887,22876511,22876543,7247,22936113,31376447,7679,31379135,7660,7647,7839,4366,4430,29686321,6728,4744,31323185]
def forcedSeatsP14:Array Nat:=#[31322495,7852,4743,6776,18159060,6700,7368,7021,5646,4937,6616,7896,7960,4287,4241,7992,7928,6988,5452,4774]
def forcedSeatsP15:Array Nat:=#[7334,6105,7329,5541,7072,19673884,19935993,19673913,7417,19935964,7388,19935966,6576,7472,7390,26938654,6034,4342,5686,30040737]
def forcedSeatsP16:Array Nat:=#[17847137,30040749,30040765,17847136,5216,17704480,25253856,24991776,32284448,17855877,23208184,17704504,92429119778,25253858,24991778,92429119800,25253880,24991800,92426761085,92429119798]
def forcedSeatsP17:Array Nat:=#[25253878,24991798,92426761062,92426761061,92426761074,4293,32284437,0x1ec9f158197d4,6612,32284441,20214025,5641,17503731,24988121,17503723,25463384,4331,4395,7167,6617]
def forcedSeatsP18:Array Nat:=#[5171,7155,23157216,17847142,5542,17847141,25463397,17847154,27088440,23157240,25387234,27088418,17786914,23157193,27088438,7957,0x1ec9f156199d4,6100,7064,20214050]
def forcedSeatsP19:Array Nat:=#[24988130,7906,7970,27560018,20214072,28937592,20214070,24988150,7926,7990,28937597,17505267,17505259,7124,7153,4984,32308344,4297,32308297,29687531]
def forcedSeatsP20:Array Nat:=#[5134,4313,4723,31375486,7130,17294828,17295916,70847671276,5585,4433]
def forcedSeatsG0:Array (Array Nat):=#[forcedSeatsP0,forcedSeatsP1,forcedSeatsP2,forcedSeatsP3,forcedSeatsP4,forcedSeatsP5,forcedSeatsP6,forcedSeatsP7,forcedSeatsP8,forcedSeatsP9,forcedSeatsP10,forcedSeatsP11,forcedSeatsP12,forcedSeatsP13,forcedSeatsP14,forcedSeatsP15,forcedSeatsP16,forcedSeatsP17,forcedSeatsP18,forcedSeatsP19]
def forcedSeatsG1:Array (Array Nat):=#[forcedSeatsP20]
def forcedSeatsAll:Array (Array (Array Nat)):=#[forcedSeatsG0,forcedSeatsG1]
def forcedSeatsRead (i:Nat):Nat:=(((forcedSeatsAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev forcedSeats:Nat→Nat:=forcedSeatsRead
def exitsP0:Array Nat:=#[0x25e040126181202ca5010169470202f3f608052624080ad15810128a6038234c80603e2980a06c5f0100aa34018134d40201e99c0202d1880003a2e00003,0x2161404645c081048a04c099110903f23a04072468080ec240441a9200803714a0406a48c1e0dc54038088e10681315c0c0422981608c93028188b102033,0x3ae19036774081945306033a01020613fc040c681c08175020102fa100205941a170162ec2c08d050102b8be020514321509e8580812d098542390e02021,0x4fe210ce0e8081c54408005a8507837342040227201a04cd6810109cb0f8233661e0126c03a02cdc810369b60e06f3a8040d27443608ce70680d9da02019,0x3240e10263c0820c5f09c3f8780201d1fe2603e1ec081e4a80943d8b7020754da240ee4e0081e89a8102f237118214ec220469f01a0853c85011a8202065,0x2b2040da558381bcae0104ca8b1709b2c40412a0e85a03c1d0b01b9a41581b2be041265a008234de00c0983a1500f0742906e5940822cb88104296e14087,0x6c0416611408274798d44f84e020ad2523401e3d86602c990c85584b020a70b40413a3e46227c2e810509aa180a30e40413a3f05e27c810103a07502062,0x240417a03c082fc0d8105c8e41d0bb03c0403a0fc0c07c108100e8421c81f04e0416a090082dc15010388b41c00b1ce3706e0b408284a68d851839020b1,0x1922b0363a8821bc69038088cf2001314c041823607e04c330f81f8d51e86702a1106a0c0200dc04810048571e00b0060408a0300811c03010048331d80b,0x108040322043206c450100c8870d01b11a041aa1800835c4b010328932306717a041a22e80834c63010668c322813180440363302a3243190c1b899210c7,0x3f04a0f63b40839484010738db020e138a491c6378080d44e1201b89f0209d33c4713e1a408374510106f851020d90d8041b61f8081b81e0100605402002,0x2e8041f2660083ecbd0107e977280ff300041f25f4083ec9d93c7aa612707b4bc4d1e64f8083b4c1930779410201d3364b03e4b0083a4a20107590502079,0x4aa0422e88808444f194c63a582906f3cc0421a8940843cf6010849e90210b3e4042127bc0842cdf810829f50210734e042027080840cca8104ea5b2889f,0x26a562564c8aa1bc2f0109693e0212b2760408e8e8080f5399501fa400212547a0424e918084852181091a4c0211d4920423e94808465278108da1f02115,0x3f0042967d4c84fcf918c5da013113d3fc6127e1cc0851505180a1a072f93f4085e17642cba314841706390e2d9392225a2764bcb24d4961609b9382b931,0x41a6e2be75008575081b4af9d70216142c6c2be84cd656ced010aca193515b3c6042aa780d250cee9a0519e9339513cc042a67bc082e4f61985d9fb3294d,0x34e7a2ea690085dcd6810b89aa02173372792da6d8f02acd99dc3d9b03b0f337e750f26f0e81ece41ccb49c53916738471156738e02a4e59bc559d10215d,0x2be8430e60106654be810c997a410ab2ee0431e619021e4c1a003d98f021893187f2fe624fc61ccd810c09983e96732a7c2fe648085ecd0810b299e3d967,0x2825935e5291c6a4a3810d59500206129a040c65591a2e4a9a305d95c0217d2b28b2fe5d008694b8a28d196e4499f2d6882ce5a10e2acb2a18cd962428f3,0x1260436e288086c44f810d98e74b02e156040044092a2747b2504f91a4988522e9210e480082148e8a0439230200d24c9101e4a5204e45f23c9d9442c1ad]
def exitsP1:Array Nat:=#[0x120983a6078087340d810e7827021c9048043960cc0871418010e384b021c1090043861bc086f436010df87b020e90f0041d6210086e46f25cdd896021b5,0x42043c21993e0dc1fa78ef8094e81d0d29c03e00c0876407a58ed800020350849b06e018080d422a681b80c020f1180991e60540875409010eb818021d1,0x1e6a733e2354c02c2b810f78f0529670a8043d6144381bc76a90798ff519870c0041c236d4438c1b010f2863021e7054043ba0e54277c16810ee83c501df,0x1624642626408834540110788702209138044161f808814450110387227a0110204406138087f46c2a8dd8fc5489b1f2a82861d4087ec2e810fa85a021f3,0x2d6ab10e30d5e4e4722b89d8c90221918c0443633008024752b4058d20221519e0442e2d0341946aab0338ba0208516eab10e2b8087645e810ed8a502211,0x9a8b3253344084ae6d010d6cd72c9af9c0042fb375165fe732c878ce34c8f3a38b10fe378088846d811118ff020212d0b004641408874810110f93223085,0x9003901b1f56603e418109ace92c13791804153225042ae47811168325aa2f92a04453248088ae4d81054c983c0ab93c0444a0c96889e50a645ccec590bb,0x954b601b29d6603e568109acef2c13796c041532cd042ae5c811168325aa2f97e044532f0088ae6281054cc23c0ab9900444a0c96889e65a645ccf2590bb,0x88ebc33f189762ee2fae851c4d02249a1ab94971a0089163281123c74022418e20447f1b8088ee358111bd135c233a20b72b7290081423d0101747702004,0x840c01570757e1ee0d010c5c290219d84cbe33f0b0083c62e2f479c320225d85e044bf0e0089661a8112dc3e02255876044af110089462081129c4a0224d,0x7d40418af9d8c31df8010cebed3c99f7ec040f2fcd8a1edfe0103cbf96207b7fe0428302d8650e0881134c0e0226b82e044cb051845fe2cb045dc2302261,0x564043bac859c77d5a81062b24668c75a0cc4daae0089bd7a01006b456580f64e04142f319428d95010c2bcf649877b00433af559067ded8109ec086393f,0x35a0450a6a808a0d8db4d3fa0a0227940e044f68c4089d54134855a7f68937498044e2924089cd2781070a58680e3528040f496c081b957810eeb1e679df,0x2880454650408a7d3b36d4da736d137510d952e9c1b04fc9f0114994a0218548cd730e5b8082853cb58519770228d2e8045165c40854d3e35451a046a0e3,0x342e33be3a8080b47381017908020e1348e21c642c08384d3b8471938022ad26a043e68a1c059d00b7c4393b022a945cde3468adba67d36b709b947022a5,0x6b48b2fed5c08aedb3010b2b63741676d80433ada4f267dbd8115ab78739a36eae633edc8e81edb7b9443b81022b16fc04566e1d322c5c2390598ae021dd,0x36cee59a6cc08b3d7d3b478af7760f36000401abf59603d833ad64b03022cb6600458acb408b1daa01160b51751a369cbe33ed2dd21edb00115eb5d02173,0x73e042e6e71165fdcc8115dba80216574ae82ceeb808675d59e4cfbbd022b5774e7346eddcc67dda1d03dbb17288778604562f0008acde4a6458bc6720b3,0x9fced0fe6fddeb34de01167b0c768f1612ec1e6c480803587b2c07b1875ac962a04596cd808b159981163b96022c1726ea346e417c67dc6ba43dba2022bd,0x16e045a22d008b4c5d010c2a0d7a9871da0430a841e861c78010c2a137998722e0405a865e43cd0b3c4c39c20207a372040a06c0080b8e43c0329c54b067]
def exitsP2:Array Nat:=#[0x3c045b2391f650c70be8b38a87c87b08af81c6120081b8588100203c02002096043ba4399c77c27010ee9117b9df0a20401a451ec03c348116a866022d7,0x10f0201e236027745f400efd257f87f01e0413227c5c26c06010d68a27f1af00c0403a295fa07c018116e809022df0000413a18df827c0c0103101502050,0x36045ca0cc08b9c1f810170120200a0ae0403a5ea0c07c3a91970872110230df0510e1e0080750e4100f87e020050f60400e2100821440c0c4388a0200d,0xa090a5e314c08bce8501042d0749087072040da176121bc1b010368608406f0420433a67a0e67c120105c9fe1d0bb054045da09c08bbc180117482d022eb,0xa6e5835b4d0b26bea044d80d3d022ffa75121e6b7c08be55f44405adc880235d10f5eab061c02d72c3411ae2861df5dc043babad9e77d788100e8be8581f,0x3cc0404278e1e08cf6011849e986b0b3e5193ba7be0077d6501036ac78c06f678043ba2fa2e77da101182b3f0230780b16532f7a2aa6e98c5042d2e49087,0x2be0462a57008c5cbe8114caa06da9b39604532a8e36a6ce8811889ce0230f5531a146985f038cea010171800200a3b40403a75c0c07cf00100e9dd1c81f,0x198042223240844c79811928cf8e0c74bcec1e6a2dda61c8d01070a52710e32400464247408c8ca681070a55708e32a60463a54008c7cac8118c9560231b,0x4d48d13699d182ec69011988fc023331320465a35408cbc2d0119489c0232b120040f4108081d04b01166893022cf180465c22f52cb8c630100e8c38e81f,0x32a046a664808d3cb1011a499b0234b246044aa5940895c930105ca64908bb25e0468a4b008d0c948119fa859017f1ec043a2a9a3e74c7c8119cacd8f337,0x4440410a90e4a21cfa81022a25020473f6046ba7e008d7cc18104ea8e2889f312046b261808d6cc7810e098c021c3330046aaa764868d4d48ccfa9791167,0xab66427f5f250686bcc9cd1e2d9707f366820f26c25a1ece74b0509e9958a34392a3a28665274db1ca0d0b60939a347a0410a8ea4c21d0f81088a4002113,0xa63390eb4ba701de9b810acd349b95ba80046db4f66ccde9d4d4add4c02369a933466f51a66d9ea1cc8add5202365a9f316cf56260d86aa811b1d5e9793d,0x22e046f654c08140a8010171b9968a936c821567b256264e8cb04dab294b7555f2a6eef567c615e94f4c3bd802371a4b3c6e723c08a0695cecafd289d337,0x181421461e00828461d04518900239111a0471e05a802ec634fc518a80238914a0471633008e1464811c38f0023811da047063d808df479811bf91a02379,0xc0474e03008e8404811d18150239d0240473e0f008e6454d20d184ca38ab099460f628e8a5fc515109f816a18bb0720472e12c08504451a4a185d020a1,0x16f521760cc085b4265445584ca807b1754f1e606c08ea41b0118784ca70ab0994d0f62f6983cc07810c48a3a597f1474a30e00c084d443d249b800023a5,0x1080430a27eb261c378105c90eac0bb0e404172446ae2ec2b811d8875023af1ce5f27e452ac2ec24011d485a0230f09955156132a81ec7554c79830020b9,0x4200430aaa59261cf0011daa160216b4275f2feab2bc3cccda480e9e64981f2105926a678b04dc70810d090bae9a31395c0f24d6b61ec40810d08e4ad1a3,0x5047f2fea2c080b54459479a0db21875220418aa398c31d4a0114ce27b1a9b52e0416a1eac42dd4e810b2a9ab09675400416a1eac02dd53010c8aa302193]
def exitsP3:Array Nat:=#[0xa032a6eed6acc4a5e781095a618519d6bb0733e99c083153233463a6d0217d4d48b2fe9cc080b53801017a790219d4ecc833e9fc08ee53e011dda850217d,0x2b2047a658808f34af811e796b023c915348346132d459cb4011e3965023c35e32b1328ea5826d7bda4eeaf4b41df5fa8b2cabeace59c12811ded04949d3,0x99732fe7cae461cea011f284cb8967099702fe6f0082e40b5bc5d9a1023e137e047bf5fedca6c0b5b45d956023d9348047aebbad84dc0b5ac5d95c023d1,0x942047d729c0808202810022d62c9419fd7a286b70086856ca0cd1adfbc965469782ceb9408685715dcd1aeb0217d099762fe8dc08594265d4b39f5ba189,0x7098135eb13003cd6381124e30bfa4b5a0047eab36fc68d655f4cfa31be16770f7b1e6b4c084d64f5249bb8d023f1714047e700808fb5ff811f7ca4023e9,0x6e40480ead408615bc324c3abb024015700480687c08ff5bf618d7b7b5d8bb4440427ae04be4fd15811faa28c29a344b8433e7bf0659d60e0879a2e023f9,0x7bd8a06ef9c080d5f26241bbed020a97d482156fc0090241962205bf6024057e60480eff009035fc81207b6c020a96d278156dbc090241961e05b7502405,0x3000478e5f408f0d9e4ac4ca589609b685693bacfed077da422cb2b45b396704a0477b4365274e854a9bbc981c9e192a043c6f6e146764dc1ccfbe102035,0x2d6f17669c08f84e2811efd82b729b02d6d1765b808f64d5011ebb39b613702d6b1765d008f44b8811e997a023cd2ee0479e60c08f2454d20d184cb5167,0x64883346caaf2595295e0b3b30021a165b77346cd8085f4265d8bfa5502165099752ce7fae8624265ccbf9fbb91873ae047ca132e259c265c0bf9c2020b9,0x62b7d33e93ef859dd8dec79b1e0213596d4926eedc08fc5da011f9c2f023ed858047df2f008fa65c811f5cbf0202086404008c84b250683de8a1b27021a1,0x7518635ee95762ed200109ebab2f93f492047ea91b0a68d21e10cf9f8c1967619821e693008fe5d7604d7b0fc00f3624044938cefe92d8d811fab18bf1a3,0x658881708c090161001203c290240d84c0481ee58082a5c99e055b990240906587816e7c09015ce01203b0002185744c930ec18090058181201a3d023fd,0x6a92b146f2654745e34a4e9cd1941a199d273472c16c78656810f1c088519d9670733f038080d605e281bc14020358238906f068082a60ba0855c1d02409,0xb58046d36a668cded34cdb3da39915bb64046cb6be62d9edc4c1b0db502363b7d2f27b6ecc84ff0dca0d0e18939a3c852e0fe811041e500cb43da5b960a1,0x90d296eb20e54dde89cf8c2d109e987a2c046e361678dceb081140d8b9d95fb113a66f646721d6c74e03bd9702159b29372b768008db6cecd99bd9a9a95b,0x20a0471240808e2c99011c292f0238728e0470251008e0ca6811be94a0237f330046f265408dece5810281c80202e4152d15281d042adabcac4ca5e9609b,0x99471561328c1ec51d14bf8ffa213f02d431761a408e5c3f010a08d8349431320414249a8428c5a01050929a08a31bc0472236c08e3c0b5005d92c9f8a3,0x994e1561329a1ec91d307983f021891474b2fe28e9461c120109a8d5a49370300474a09c08e9c16811d082a023a308a0473a10808e7c36011cc8a9a41a3,0x1620475e4f8be4fcc95585d87b023a912c0461e132aa2ac265503d941a98f30c004172476a42ec31810b684ca88ab099500f64829e3cc27011d48660230f]
def exitsP4:Array Nat:=#[0x6a29303e618b24d4ee9609b938021a13135d3463e6b81e4d6d6c3d8cf021a12775a346348086147e564c38ab020b9319581762b8082e4c7d5c5d893023b1,0xc79635371ac082d43d5885bc71021658dd612cf1d0082d43d5805bc7a021918ee04326ef4086163eb24c3b4b023b5786042d6f02be5fe40578799da4901d,0x882042fb0f9165fe2381016c440202f89a0433b1299067e29811dcc50023bb8b2042fb158fe5fe2f81016c5cb28f37756430f194083163131863c6802299,0x9e4048333bc0906e7c0120acf502417918048233ec0904e610102f4aa020509240405cf30080826433894cc50212b86b0a33b32e0e67e1d81062c38668c7,0xae60485f464090a6b501215d1f020a1a386714735008976910112fcda024259ae0484f38c09086706384fcdd2507b9138d30f3b00907674e304fce6c58bb,0xbf59130f80c091170001223dc166441c180487f824090ef03640efdca02435b8ee73475b71e67ee201219dd00202db9a0405f5c0089a6e981135d640242d,0xc3d930438e44408f120100ee210f01fbb80430b7654661ef101016ddf0202fbd0048a37940914ef701226deb0244fbee048937d1d468ef8e4871dfd02185,0xcc7998cb9e33031f3ac9843e6902461ccc968c795c9eb77360116fe5d0245dcb4048bf9800916725e5c1be54cb01fca39518f9388d15f1b0201ae48ca037]
def exitsG0:Array (Array Nat):=#[exitsP0,exitsP1,exitsP2,exitsP3,exitsP4]
def exitsAll:Array (Array (Array Nat)):=#[exitsG0]
def exitsRead (i:Nat):Nat:=(((exitsAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
def exits (i:Nat):Nat:=(exitsRead (i/16) >>> (31*(i%16)))%2^31
def controlsP0:Array Nat:=#[0x203f38a03039b8b42034d8ba203058be00012831202c984a2029386e0001c8712025f07220208874201d88c42018a0ca2014d0dc0005c153400cf9706001f972,0x2083397a207fb9a8307899ac000420cf207539082071b916206c791e206989223062d926205fb938205bf13c2056a13e2052c156404af95a4043f96000028039,0x20bd88e220b8c0e650aef8e850a5f8ec0003c8f120a0f8f2209d38f60006d10d109a01b42097604e20927050208e4052208a887a000500d10005a1412087f168,0x20fcd0040000400d20f8c01020f4f81220f1f81420ec781630e7601a20e3c81c20de281e20da482650d0702e20cd103420c9b03c20c4383e20c0d04c000388ad,0x3141a836213db8542138d8582134885c0001805f2131f060212cd0643127f87e511cf884211938884111b88c210c58282108d80e210488060000000321018800,0x2184c12a2180c91a217ca90e217998f8217558fc316e6900216bb8d22166d8d42162f0d6215e48c8215be8ae2156289e21527092214fc094214a906a21468046,0x21c698b221c2c0b431bdf8ca31b6f8d0000681b721b339a021afa97c21aad98021a6998421a28988219f898c3199f16a2194d16c2190f944218df9482188a14c,0x4210a91e220d59263207c12a2203b13021fef13421fae13631f5c93821f0e13a31eb913c21e6294221e3914641db294a21d7915241cf31560002b87321cb60ae,0x226af8bc2267f8c0226298c2225ec0c6225a70d82256a0dc225240e0224ec8e4823f98e84236c8f822339900322ca9044225590a2220a912221c39162219591a,0x22a6380422a27008229eb00e229ac0102297c8142292481a228fe822228bc0322287684a22830052227e4058227a28642277f06c2272d09a0002e0ad226f88b8,0x22ff607422fae06e22f6f06622f2c85a22ee685452e4a84ca2d1883422cd583e22c8584022c5882422c0f81c32bbf81e22b6881622b3f00622aef80222ab6000,0x132e03660002400f232bf8902327f0942322f8aa231ff0ae0006d8cd000b91b700025969231ab8962316d8822312f886230ff888230ad88c2307f0782302a07c,0x2358c300000c13032354cb0423519b08234ccb0a2348ab0e23455b1223403b14000dab17000cd2fb233dfb342338c3382334cb3c23303b40000d9345000d9b65,0x439bead8239682dc2392b2de638692f03380faf8237dfb182378c31c000c831f2374cb2023719b24236ccb262368ab2a23655b2e23603b30000db333235dfafc,0x23e04290000a629323dd8a9823d8aa9c23d59aa023d15aa423cdc2a823c8e2aa33c22ab643ba4aba23b79ac223b2cac623afcac823ab2acc23a792d023a36ad4,0x2417e91e3410295c240c9176240901882405618a000ab1b9000721932400f9c823fdf9ca23f8a1cc23f471ce23f189e023ecc1f823e83a1a000a321d23e4ca8c,0x2466aa5224623a56000d3a5b000748770001c829245f6072245aa0742456c89c2452a8b0444a70b2444238d08432f0d2242f90da242b68dc5421c0f4341b28fa,0x54a95a7424a4aa7e24a03a82000d4287249cf920000789252498a1e2249589fc24907200248cc2040008c22144859a30447cca3824799a402474aa44546b5a48,0x34ebe8a034e5f8ba24e1612c000d493114de035224daf9260007912b24d6a1e424d38a0824ce720c24cac2100009722544c39a5c44baca6424b79a6c24b2aa70,0x2530400a252d6008252870042524480225207800551638103511f014250df8302508f832250560342500a0360001204724fc704824f8387a24f4487c24f1909e]
def controlsP1:Array Nat:=#[0x2568c016256470182560401c255c3820255888120000e02b2555f838354ff03a254af84e254760502542f854253ff858253b605c000d585f153803562534c00c,0x259cc3763596737a000e0b81000e1383000799013590f9e64589f9ea2584f9f0258189f4000b81f7257c7ae025798b58000dc35d2575f82c2570f826256c7824,0x45cc393225c8893625c4f93825c1f93c25bd614025b8f94425b561480005e14d0007617925b1f9d8000899dd25ad8a2625a8c22825a4422c000dcaaf25a18b72,0x2615908c26102866260c983c2608f8602605f0642601608025fd888445f4a08825f0c8a225ecc0bc25e8a8c025e470de25e040e225dc48e625d8f0ea25d5c0fe,0x2664897a2661f17e265df96a2658a16c2654794e2650c952264d610226498906663cc10a2638e1102635c8ec263048c2462870c4262568ca461c40a4261928a6,0x269d830a2698f3763692e37a468bcb802686e3882683038c267f2b90267bc394001073a91678041c2674c8e026713122266c61342669c168000e92430005ea97,0x26e3902826dfe83226db683e46d3085026ce606026ca307026c7808826c250a026be20a426bb98bc26b6c8e226b3312626ae614826abb1cc26a6928e36a0f290,0x273c2856273990582735284a472d304c5723b03a271fe8304717c020570d1022000050133707c0142702280a26ff280226fa900026f618080000580f86e70016,0x277ea9aa377959ae277589b22770c1b6276d99b82768c9ba276559be2760a9c0275c39c4475449600005094127518942274cc1122748c8b02744a0962740a868,0x47cb292847c3311627be60e427ba90e857b100ec27ad30f227a999f627a4c9fa379e61fe279bfa8827967a3c2792a196278ec99a278b999e2786c9a22782c1a6,0x280a29e0280661e22802325e27ff82ac27fb8b1800102b1b27f6c2ae27f2c9e427eea1e827eaa9ea0007c1ef27e7b1f027e249f237dd117a37d7c14e27d39138,0x28539a9e284ecaa0284ac2a4000912a92846aa4428435a48283eaa4a283a3a4e283649ce000751d33831e9d4282d316a5823b16c381dc17228189174580f11da,0x38a3c154289f913a4897292c488f311a288a60f4288690f8587d00fc2879310228759a282870ca2c386a62302867fb0c28627b10285f8a92285aa2962856ca9a,0x28e4918858db120c28d62a1228d2621428ce327a28cb82ca28c78b280010332b28c2c2cc28beca1628baa21a28b6aa1c00088a2128b3b22228ae4a2438a9118e,0x2926a2b42922cab8291f9abc291acabe2916c2c2000982c72912aa60290f5a64290aaa6629063a6a29024a0000081a0538fdea0628f9317e58efb18038e9c186,0x3960e3ba4959cbc02954e3c8295103cc294d2bd02949c3d40010ac131946042a2942c930293f3158293a61922937c28600103b372933fb1c292e7b20292b8ab0,0x29a9686649a10878299c6094299830ae299580cc299050da298c20de298999102984c9322981315c297c623a2979b30429749362396ef364296b83962966f3b6,0x2a03287249fb307459f1b06229ede85249e5c04059db10420000d83539d5c03629d0282a29cd281829c8901029c4181e0000e02f89b5003829b1904829ade854,0x2a438aea2a3ec2ee2a3b9af02a36caf22a335af62a2eaaf82a2a3afc4a224a7e0008d2332a1f8a342a1ac13c2a16c9042a12a0d02a0ea8a62a0a288a2a07908c,0x2a8e3b384a864b3c3a81c3422a7d2b482a79934c2a7493504a6cfb082a69fb2c2a647b302a60a2ce2a5ccad22a599ad62a54cada2a50c2de2a4caae23a475ae6]
def controlsP2:Array Nat:=#[0x2ad58be42ad0a3e82accc3ec2ac8cbf03ac39bf42abecbfa2abaabfe4ab274024aab5bd62aa6abdc2aa2e3e02a9e43a0000e6b992a9af39a2a962b662a93cb6a,0x112c530011344b3afa8c4c2af7f4422af26c462aee7c3a5ae5643e0010bc412ae0d42e2addf4242ad87c14000f9419]
def controlsG0:Array (Array Nat):=#[controlsP0,controlsP1,controlsP2]
def controlsAll:Array (Array (Array Nat)):=#[controlsG0]
def controlsRead (i:Nat):Nat:=(((controlsAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
def controls (i:Nat):Nat:=(controlsRead (i/16) >>> (32*(i%16)))%2^32
def fin (n:Nat):Cell:=⟨n%64,Nat.mod_lt _ (by decide)⟩
def physicalForces:Nat → Nat → List (Cell×Cell)
 | 0,_=>[]
 | fuel+1,w=>if w<=1 then [] else (fin w,fin (w >>> 6))::physicalForces fuel (w >>> 12)
def originalExit (n:Nat):BitProgram.Exit:=
 let w:=exits n
 let pick:=w%2^11
 let own:=forcedSeats ((w >>> 11)%2^9)
 let g:=w >>> 20
 ⟨if pick%2=0 then .pin (fin (pick/2)) else .window (chairSets (pick/4)) (pick%4=3),physicalForces 5 own,
   if g%3=0 then .next (g/3) else if g%3=1 then .empty (fin (g/3)) else .emptyChair (fin (g/3))⟩
def order (n:Nat):BitProgram.Step:=
 let w:=controls n
 let r:=(w/2)%2^10
 if w%2=1 then .sweep r (w >>> 11) else
 let i:=fin (w >>> 11)
 let k:=(w >>> 17)%2^11
 let m:=w >>> 28
 .fork ⟨r,i,(List.range m).map fun j=>originalExit (k+j)⟩
def segment (start amount:Nat):List BitProgram.Step:=(List.range amount).map fun n=>order (start+n)
def certifiedSweeps38:List (Nat×Nat):=[(219,370),(102,219),(7,72),(434,435),(418,434),(381,410),(395,437),(385,386),(409,438),(399,400),(329,332),(270,326),(201,228),(220,342),(20,57),(59,233),(301,423),(272,280),(146,241),(323,424),(274,302),(149,242),(152,425),(35,36),(47,427),(21,28),(430,440),(251,368),(128,243),(449,450),(448,449),(343,441),(238,275),(188,236),(166,188),(331,189)]
end Grid.Sheet.FourCorner.Incidence.CodedOriginal
end
section
namespace Grid.Sheet.FourCorner.Incidence.CausalPaidRoom38
open Grid Incidence.CodedOriginal
abbrev room:= ActualSeats38.exactChairBoard
abbrev receipts:= certifiedSweeps38
abbrev fullPage0:List BitProgram.Step:=segment 184 42
theorem group0:runPage room receipts fullPage0 0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008=true:=by decide +kernel
theorem settled0 (q:Board)(f:balances room q receipts)(h:out room q 0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008):out room q 0x4d5ffa5fffffffffffffeffa5d74aa4b57abb95eaeea29eaaa2d0af0feffffdcf479fbd2aa4927ed45b951cd89cf03faa91f22a678082a088:=by
 have p:=pageIsTrue room q receipts f fullPage0 _ h group0
 have k:BitProgram.roll fullPage0 0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008=0x4d5ffa5fffffffffffffeffa5d74aa4b57abb95eaeea29eaaa2d0af0feffffdcf479fbd2aa4927ed45b951cd89cf03faa91f22a678082a088:=by decide +kernel
 rwa [k] at p
abbrev fullPage42:List BitProgram.Step:=segment 226 42
theorem group42:runPage room receipts fullPage42 0x4d5ffa5fffffffffffffeffa5d74aa4b57abb95eaeea29eaaa2d0af0feffffdcf479fbd2aa4927ed45b951cd89cf03faa91f22a678082a088=true:=by decide +kernel
theorem settled42 (q:Board)(f:balances room q receipts)(h:out room q 0x4d5ffa5fffffffffffffeffa5d74aa4b57abb95eaeea29eaaa2d0af0feffffdcf479fbd2aa4927ed45b951cd89cf03faa91f22a678082a088):out room q 0x4d5ffa5fffffffffffffeffffff7ff7f57abb95eaeea2feaab2d1afffffffffff4f9ffd2aa492fed47f957fd89ff07faa97f22a678092a088:=by
 have p:=pageIsTrue room q receipts f fullPage42 _ h group42
 have k:BitProgram.roll fullPage42 0x4d5ffa5fffffffffffffeffa5d74aa4b57abb95eaeea29eaaa2d0af0feffffdcf479fbd2aa4927ed45b951cd89cf03faa91f22a678082a088=0x4d5ffa5fffffffffffffeffffff7ff7f57abb95eaeea2feaab2d1afffffffffff4f9ffd2aa492fed47f957fd89ff07faa97f22a678092a088:=by decide +kernel
 rwa [k] at p
abbrev fullPage84:List BitProgram.Step:=segment 268 42
theorem group84:runPage room receipts fullPage84 0x4d5ffa5fffffffffffffeffffff7ff7f57abb95eaeea2feaab2d1afffffffffff4f9ffd2aa492fed47f957fd89ff07faa97f22a678092a088=true:=by decide +kernel
theorem settled84 (q:Board)(f:balances room q receipts)(h:out room q 0x4d5ffa5fffffffffffffeffffff7ff7f57abb95eaeea2feaab2d1afffffffffff4f9ffd2aa492fed47f957fd89ff07faa97f22a678092a088):out room q 0x4d5ffa7fffffffffffffeffffff7ff7ffffffffffffa7fffff2d7afffffffffff4f9ffd2aa5fffed47f957fd8bff1ffaafff22a7f8892a088:=by
 have p:=pageIsTrue room q receipts f fullPage84 _ h group84
 have k:BitProgram.roll fullPage84 0x4d5ffa5fffffffffffffeffffff7ff7f57abb95eaeea2feaab2d1afffffffffff4f9ffd2aa492fed47f957fd89ff07faa97f22a678092a088=0x4d5ffa7fffffffffffffeffffff7ff7ffffffffffffa7fffff2d7afffffffffff4f9ffd2aa5fffed47f957fd8bff1ffaafff22a7f8892a088:=by decide +kernel
 rwa [k] at p
abbrev fullPage126:List BitProgram.Step:=segment 310 42
theorem group126:runPage room receipts fullPage126 0x4d5ffa7fffffffffffffeffffff7ff7ffffffffffffa7fffff2d7afffffffffff4f9ffd2aa5fffed47f957fd8bff1ffaafff22a7f8892a088=true:=by decide +kernel
theorem settled126 (q:Board)(f:balances room q receipts)(h:out room q 0x4d5ffa7fffffffffffffeffffff7ff7ffffffffffffa7fffff2d7afffffffffff4f9ffd2aa5fffed47f957fd8bff1ffaafff22a7f8892a088):out room q 0x7fdffffffffffffffffffffffff7ff7ffffffffffffa7ffffffffafffffffffff4f9ffd2aa5fffed57f957fd8bff1ffaafff2ffffbfffffff:=by
 have p:=pageIsTrue room q receipts f fullPage126 _ h group126
 have k:BitProgram.roll fullPage126 0x4d5ffa7fffffffffffffeffffff7ff7ffffffffffffa7fffff2d7afffffffffff4f9ffd2aa5fffed47f957fd8bff1ffaafff22a7f8892a088=0x7fdffffffffffffffffffffffff7ff7ffffffffffffa7ffffffffafffffffffff4f9ffd2aa5fffed57f957fd8bff1ffaafff2ffffbfffffff:=by decide +kernel
 rwa [k] at p
abbrev fullPage168:List BitProgram.Step:=segment 352 42
theorem group168:runPage room receipts fullPage168 0x7fdffffffffffffffffffffffff7ff7ffffffffffffa7ffffffffafffffffffff4f9ffd2aa5fffed57f957fd8bff1ffaafff2ffffbfffffff=true:=by decide +kernel
theorem settled168 (q:Board)(f:balances room q receipts)(h:out room q 0x7fdffffffffffffffffffffffff7ff7ffffffffffffa7ffffffffafffffffffff4f9ffd2aa5fffed57f957fd8bff1ffaafff2ffffbfffffff):out room q 0x7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff5f9ffd7fffffffffffffffffffffffffffffffffffffffff:=by
 have p:=pageIsTrue room q receipts f fullPage168 _ h group168
 have k:BitProgram.roll fullPage168 0x7fdffffffffffffffffffffffff7ff7ffffffffffffa7ffffffffafffffffffff4f9ffd2aa5fffed57f957fd8bff1ffaafff2ffffbfffffff=0x7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff5f9ffd7fffffffffffffffffffffffffffffffffffffffff:=by decide +kernel
 rwa [k] at p
abbrev fullPage210:List BitProgram.Step:=segment 394 7
theorem group210:runPage room receipts fullPage210 0x7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff5f9ffd7fffffffffffffffffffffffffffffffffffffffff=true:=by decide +kernel
theorem settled210 (q:Board)(f:balances room q receipts)(h:out room q 0x7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff5f9ffd7fffffffffffffffffffffffffffffffffffffffff):out room q 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by
 have p:=pageIsTrue room q receipts f fullPage210 _ h group210
 have k:BitProgram.roll fullPage210 0x7fffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffff5f9ffd7fffffffffffffffffffffffffffffffffffffffff=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by decide +kernel
 rwa [k] at p
theorem realInitialRoomExcluded (q:Board)(f:balances room q receipts)(funded:out room q 0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008):¬supports q (room 331):=by
 have s0:=settled0 q f funded
 have s42:=settled42 q f s0
 have s84:=settled84 q f s42
 have s126:=settled126 q f s84
 have s168:=settled168 q f s126
 have s210:=settled210 q f s168
 exact s210 331 (by decide)
end Grid.Sheet.FourCorner.Incidence.CausalPaidRoom38
end
section
open Finset
namespace Del8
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
end Del8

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
namespace Grid
theorem gridRows (q : Board) (rs : List Row) :
    moment (RowSum q rs) rs.length = (rs.map fun r=>Del8.x (q r.1)).sum ∧
    moment (ColSum q rs) rs.length = (rs.map fun r=>Del8.y (q r.1)).sum := by
  induction rs with
  | nil => simp [moment,RowSum,ColSum]
  | cons a rs ih =>
    obtain ⟨rx,ry⟩:=ih
    simp only [RowSum,ColSum,List.map_cons,List.sum_cons,List.length_cons,Del8.x,Del8.y,moment,Nat.cast_succ,Nat.cast_add] at *
    constructor <;> simp only [row,col] at * <;> linarith
theorem trueBank (q : Board) (d : Nat) (scale : Int) (w : Del8.Wage) (rs : List Row)
    (once : (rs.map Prod.fst).Nodup) (allRows : (rs.map Prod.fst).toFinset=Del8.labels d)
    (outside : ∀i∉Del8.labels d,w d i (q i)=0) :
    Del8.bank scale w q d =
      (scale*d.totient)*(moment (RowSum q rs) rs.length^2+moment (ColSum q rs) rs.length^2)+payRows q (w d) rs := by
  have sumx : (∑i∈Del8.labels d,Del8.x (q i))=(rs.map fun r=>Del8.x (q r.1)).sum := by
    rw [←allRows,List.sum_toFinset _ once]; simp [List.map_map,Function.comp_def]
  have sumy : (∑i∈Del8.labels d,Del8.y (q i))=(rs.map fun r=>Del8.y (q r.1)).sum := by
    rw [←allRows,List.sum_toFinset _ once]; simp [List.map_map,Function.comp_def]
  have sw : (∑ i,w d i (q i))=∑i∈Del8.labels d,w d i (q i) :=
    (Finset.sum_subset (subset_univ _) (fun i _ h=>outside i h)).symm
  rw [←allRows,List.sum_toFinset _ once] at sw
  have g:=gridRows q rs
  simp [Del8.bank,Del8.scatter,sumx,sumy,sw,g.1,g.2,payRows,List.map_map,Function.comp_def,mul_assoc]
/-- A real seat salary is counted once per label and once per seat. Signed
donor-pair terms are allowed, but their total across divisors must cancel. -/
theorem original_funded (q : Board) (scale : Int) (positive : 0 < scale) (w : Del8.Wage)
    (rent chair fee : Cell→Int) (pair low : Nat→Int)
    (placement : ∀i,Del8.prize scale w i (q i)+fee i≤rent i+chair (q i))
    (income : ∀d∈Icc 1 32,low d≤Del8.bank scale w q d+pair d)
    (balanced : ∑ d∈Icc 1 32,pair d=0)
    (cash : (∑i,rent i) + (∑s,chair s) < scale*550472+(∑i,fee i)+(∑d∈Icc 1 32,low d)) :
    Del8.original q ≤ 550468 := by
  by_contra! h
  have hh : 550472≤OriginalGridArithmetic.registered q :=
    OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q h
  change 550472 ≤ Del8.original q at hh
  have large := mul_le_mul_of_nonneg_left hh (le_of_lt positive)
  have pay := Finset.sum_le_sum (s:=univ) (fun i _=>placement i)
  have get := Finset.sum_le_sum income
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at pay
  have swapped : (∑i,chair (q i))=∑i,chair i := Equiv.sum_comp q chair
  rw [swapped] at pay
  rw [Finset.sum_add_distrib,balanced,add_zero] at get
  have exactB:=Del8.exactPayroll q scale w
  linarith
end Grid
end
section
namespace Grid.SmallDonor
open Grid
structure Offer where
  seat : Cell
  x : Int
  y : Int
  pay : Int
def offered (w:Cell→Cell→Int) (r:Row) : List Offer :=
  r.2.map fun s=>⟨s,Del8.x s,Del8.y s,w r.1 s⟩
def exact (k floor:Int) (us:List Cell) (x y paid:Int) : List (List Offer)→Bool
  | []=>decide (floor≤k*(x^2+y^2)+paid)
  | r::t=>r.all fun o=>if o.seat∈us then true else exact k floor (o.seat::us) (x+o.x) (y+o.y) (paid+o.pay) t
theorem on_board (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (us:List Cell) (x y paid:Int) (once:(rs.map Prod.fst).Nodup)
    (fresh:∀r∈rs,q r.1∉us) (fit:fits q rs)
    (receipt:exact k floor us x y paid (rs.map (offered w))=true) :
    floor ≤ k*((x+(rs.map fun r=>Del8.x (q r.1)).sum)^2+(y+(rs.map fun r=>Del8.y (q r.1)).sum)^2) + (paid+payRows q w rs) := by
  induction rs generalizing us x y paid with
  | nil=>simpa [payRows] using of_decide_eq_true receipt
  | cons r rs ih=>
    have hnot:q r.1∉us:=fresh r (List.mem_cons_self ..)
    have hseat:q r.1∈r.2:=fit r (List.mem_cons_self ..)
    let o:Offer:=⟨q r.1,Del8.x (q r.1),Del8.y (q r.1),w r.1 (q r.1)⟩
    have mem:o∈offered w r:=List.mem_map.mpr ⟨q r.1,hseat,rfl⟩
    have ch:=List.all_eq_true.mp receipt o mem
    have step:exact k floor (q r.1::us) (x+Del8.x (q r.1)) (y+Del8.y (q r.1)) (paid+w r.1 (q r.1)) (rs.map (offered w))=true:=by
      simpa only [o,hnot,if_false] using ch
    obtain ⟨nd,ndt⟩:=List.nodup_cons.mp once
    have fn : ∀j∈rs,q j.1∉q r.1::us := by
      intro j hj h
      rcases List.mem_cons.mp h with ej|memu
      · exact nd (List.mem_map.mpr ⟨j,hj,q.injective ej⟩)
      · exact fresh j (List.mem_cons_of_mem _ hj) memu
    have go:=ih (q r.1::us) _ _ _ ndt fn (fun j hj=>fit j (List.mem_cons_of_mem _ hj)) step
    simpa only [payRows,List.map_cons,List.sum_cons,add_assoc] using go
theorem approved (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs)
    (receipt:exact k floor [] 0 0 0 (rs.map (offered w))=true) : floor≤realBill q w rs k := by
  have v:=on_board q rs w k floor [] 0 0 0 once (by simp) fit receipt
  obtain ⟨a,b⟩:=gridRows q rs
  simpa only [realBill,a,b,zero_add] using v
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
def leastOffer (v : Offer → Int) : List Offer → Int
  | [] => 1000000000000000
  | o::r => min (v o) (leastOffer v r)
theorem least_le (v:Offer→Int) (o:Offer) {r:List Offer} (ho:o∈r) : leastOffer v r ≤ v o := by
  induction r with
  | nil => simp at ho
  | cons a r ih =>
    rcases List.mem_cons.mp ho with eq|inc
    · subst o;exact min_le_left .. 
    · exact le_trans (min_le_right ..) (ih inc)
def honestSuffix (k:Int) : List (List Offer) → Int → Int → Int
  | [],x,y => k*(x^2+y^2)
  | r::t,x,y => leastOffer (fun o=>o.pay+honestSuffix k t (x+o.x) (y+o.y)) r
theorem suffix_lower (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k x y:Int) (fit:fits q rs) :
    honestSuffix k (rs.map (offered w)) x y ≤
      k*((x+(rs.map fun r=>Del8.x (q r.1)).sum)^2+(y+(rs.map fun r=>Del8.y (q r.1)).sum)^2)+payRows q w rs := by
  induction rs generalizing x y with
  | nil => simp [honestSuffix,payRows]
  | cons r rs ih =>
    let o:Offer:=⟨q r.1,Del8.x (q r.1),Del8.y (q r.1),w r.1 (q r.1)⟩
    have mem:o∈offered w r:=List.mem_map.mpr ⟨q r.1,fit r (List.mem_cons_self ..),rfl⟩
    have low:=least_le (fun p=>p.pay+honestSuffix k (rs.map (offered w)) (x+p.x) (y+p.y)) o mem
    have rest:=ih (x+o.x) (y+o.y) (fun j hj=>fit j (List.mem_cons_of_mem _ hj))
    change leastOffer _ (offered w r) ≤ _
    have final:=le_trans low (add_le_add_right rest o.pay)
    simpa only [o,payRows,List.map_cons,List.sum_cons,add_assoc,add_left_comm,add_comm] using final
def solventSuffix (k floor:Int) (used:List Cell) (x y paid:Int) : List (List Offer)→Bool
  | []=>decide (floor≤paid+k*(x^2+y^2))
  | r::rs=>if floor≤paid+honestSuffix k (r::rs) x y then true else r.all fun o=>
        if o.seat∈used then true else solventSuffix k floor (o.seat::used) (x+o.x) (y+o.y) (paid+o.pay) rs
theorem solvent_board (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (us:List Cell) (x y paid:Int) (once:(rs.map Prod.fst).Nodup)
    (fresh:∀r∈rs,q r.1∉us) (fit:fits q rs)
    (recp:solventSuffix k floor us x y paid (rs.map (offered w))=true) :
    floor ≤ k*((x+(rs.map fun r=>Del8.x (q r.1)).sum)^2+(y+(rs.map fun r=>Del8.y (q r.1)).sum)^2)+(paid+payRows q w rs) := by
  induction rs generalizing us x y paid with
  | nil => simpa [solventSuffix,payRows,add_comm] using of_decide_eq_true recp
  | cons r rs ih =>
    by_cases funded:floor≤paid+honestSuffix k ((r::rs).map (offered w)) x y
    · have low:=suffix_lower q (r::rs) w k x y fit
      linarith only [funded,low]
    · have visits:=recp
      simp only [List.map_cons,solventSuffix] at visits
      simp only [List.map_cons] at funded
      rw [if_neg funded] at visits
      have hnot:q r.1∉us:=fresh r (List.mem_cons_self ..)
      have hseat:q r.1∈r.2:=fit r (List.mem_cons_self ..)
      let o:Offer:=⟨q r.1,Del8.x (q r.1),Del8.y (q r.1),w r.1 (q r.1)⟩
      have mem:o∈offered w r:=List.mem_map.mpr ⟨q r.1,hseat,rfl⟩
      have one:=List.all_eq_true.mp visits o mem
      have step:solventSuffix k floor (q r.1::us) (x+Del8.x (q r.1)) (y+Del8.y (q r.1)) (paid+w r.1 (q r.1)) (rs.map (offered w))=true:=by
        simpa only [o,hnot,if_false] using one
      obtain ⟨nd,ndt⟩:=List.nodup_cons.mp once
      have fn : ∀j∈rs,q j.1∉q r.1::us := by
        intro j hj h
        rcases List.mem_cons.mp h with ej|memu
        · exact nd (List.mem_map.mpr ⟨j,hj,q.injective ej⟩)
        · exact fresh j (List.mem_cons_of_mem _ hj) memu
      have go:=ih (q r.1::us) _ _ _ ndt fn (fun j hj=>fit j (List.mem_cons_of_mem _ hj)) step
      simpa only [payRows,List.map_cons,List.sum_cons,add_assoc] using go
theorem actual_bank_by_suffix (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs)
    (receipt:solventSuffix k floor [] 0 0 0 (rs.map (offered w))=true) : floor≤realBill q w rs k := by
  have v:=solvent_board q rs w k floor [] 0 0 0 once (by simp) fit receipt
  obtain ⟨a,b⟩:=gridRows q rs
  simpa only [realBill,a,b,zero_add] using v
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
structure PlacedBill where
  seats:List Cell
  value:Int
  deriving DecidableEq
def seated (s:Cell) (b:PlacedBill) : PlacedBill := ⟨s::b.seats,b.value⟩
def priced (k cap:Int) (us:List Cell) (x y w:Int) : List (List Offer) → List PlacedBill
  | []=> let v:=k*(x^2+y^2)+w
         if v ≤ cap then [⟨[],v⟩] else []
  | r::rs=> if cap < w+honestSuffix k (r::rs) x y then [] else r.flatMap fun o=>
        if o.seat∈us then [] else (priced k cap (o.seat::us) (x+o.x) (y+o.y) (w+o.pay) rs).map (seated o.seat)
def displayed (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k x y p:Int) : Int :=
   k*((x+(rs.map fun r=>Del8.x (q r.1)).sum)^2+(y+(rs.map fun r=>Del8.y (q r.1)).sum)^2)+(p+payRows q w rs)
theorem true_price_listed (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k cap:Int) (us:List Cell) (x y p:Int)
    (once:(rs.map Prod.fst).Nodup) (fresh:∀r∈rs,q r.1∉us) (fit:fits q rs)
    (cheap:displayed q rs w k x y p  ≤  cap) :
    (⟨rs.map (fun r=>q r.1),displayed q rs w k x y p⟩:PlacedBill) ∈ priced k cap us x y p (rs.map (offered w)) := by
  induction rs generalizing us x y p with
  | nil =>
    have h:k*(x^2+y^2)+p ≤ cap:=by simpa [displayed,payRows] using cheap
    simp [priced,displayed,payRows,h]
  | cons r rs ih =>
    let o:Offer:=⟨q r.1,Del8.x (q r.1),Del8.y (q r.1),w r.1 (q r.1)⟩
    have inc:o ∈ offered w r:=List.mem_map.mpr ⟨q r.1,fit r (List.mem_cons_self ..),rfl⟩
    have lo:=suffix_lower q (r::rs) w k x y fit
    have stay:¬cap < p+honestSuffix k (((r::rs).map (offered w))) x y:=by
      unfold displayed at cheap
      linarith only [lo,cheap]
    have low:displayed q (r::rs) w k x y p=
        displayed q rs w k (x+o.x) (y+o.y) (p+o.pay):=by
      simp only [displayed,o,List.map_cons,List.sum_cons,payRows,add_assoc]
    have nof:o.seat∉us:=fresh r (List.mem_cons_self ..)
    obtain ⟨nd,ndt⟩:=List.nodup_cons.mp once
    have more:∀j∈rs,q j.1∉o.seat::us:=by
      intro j hj h
      rcases List.mem_cons.mp h with eq|u
      · exact nd (List.mem_map.mpr ⟨j,hj,q.injective eq⟩)
      · exact fresh j (List.mem_cons_of_mem _ hj) u
    have next:=ih (o.seat::us) (x+o.x) (y+o.y) (p+o.pay) ndt more (fun j hj=>fit j (List.mem_cons_of_mem _ hj)) (low ▸ cheap)
    simp only [List.map_cons] at stay ⊢
    rw [priced,if_neg stay];apply List.mem_flatMap.mpr;refine ⟨o,inc,?_⟩
    simp only [if_neg nof];apply List.mem_map.mpr
    exact ⟨_,next,by simp [seated,o,low]⟩
theorem true_original_listed (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k cap:Int)
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs) (cheap:realBill q w rs k ≤ cap) :
    (⟨rs.map (fun r=>q r.1),realBill q w rs k⟩:PlacedBill) ∈ priced k cap [] 0 0 0 (rs.map (offered w)) := by
  obtain ⟨a,b⟩:=gridRows q rs
  have eq:displayed q rs w k 0 0 0=realBill q w rs k:=by simp [displayed,realBill,a,b]
  rw [←eq];exact true_price_listed q rs w k cap [] 0 0 0 once (by simp) fit (eq ▸ cheap)
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
structure PhysicalWindow where
  x0:Int
  y0:Int
  nx:Nat
  ny:Nat
def onWindow (w:PhysicalWindow) (f:Int→Int→Int) : Int→Int→Int :=
  let a:Vector (Vector Int w.ny) w.nx := Vector.ofFn fun i=>Vector.ofFn fun j=>f (w.x0+2*(i.val:Int)) (w.y0+2*(j.val:Int))
  fun x y=>
    let i:=((x-w.x0)/2).toNat
    let j:=((y-w.y0)/2).toNat
    if hi:i<w.nx then
      if hj:j<w.ny then
        if x=w.x0+2*(i:Int) ∧ y=w.y0+2*(j:Int) then (a.get ⟨i,hi⟩).get ⟨j,hj⟩ else f x y
      else f x y
    else f x y
theorem window_exact (w:PhysicalWindow) (f:Int→Int→Int) : onWindow w f=f := by
  funext x y
  dsimp only [onWindow]
  split
  · split
    · split
      · rename_i h
        simp only [Vector.get_eq_getElem,Vector.getElem_ofFn]
        rw [←h.1,←h.2]
      · rfl
    · rfl
  · rfl
structure CashLine where
  low : Int→Int→Int
  solve : List Cell→Int→Int→Int→Bool
def buildCash (k floor:Int) : List (PhysicalWindow × List Offer) → CashLine
  | []=>⟨fun x y=>k*(x^2+y^2),fun _ x y paid=>decide (floor≤paid+k*(x^2+y^2))⟩
  | (w,r)::t=>
    let rest:=buildCash k floor t
    let low:=onWindow w fun x y=>leastOffer (fun o=>o.pay+rest.low (x+o.x) (y+o.y)) r
    ⟨low,fun us x y paid=>if floor≤paid+low x y then true else r.all fun o=>
        if o.seat∈us then true else rest.solve (o.seat::us) (x+o.x) (y+o.y) (paid+o.pay)⟩
theorem built_correct (k floor:Int) (parts:List (PhysicalWindow × List Offer)) :
    (buildCash k floor parts).low=honestSuffix k (parts.map Prod.snd) ∧
    ∀ us x y paid,(buildCash k floor parts).solve us x y paid=solventSuffix k floor us x y paid (parts.map Prod.snd) := by
  induction parts with
  | nil=>exact ⟨rfl,fun _ _ _ _=>rfl⟩
  | cons a t ih=>
    rcases a with ⟨w,r⟩
    obtain ⟨al,ck⟩:=ih
    constructor
    · funext x y; simp only [buildCash,window_exact,al,List.map_cons,honestSuffix]
    · intro us x y paid
      simp only [buildCash,List.map_cons,window_exact,al,ck,solventSuffix,honestSuffix]
      rfl
theorem cached_real_divisor (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (parts:List (PhysicalWindow × List Offer)) (rows:parts.map Prod.snd=rs.map (offered w))
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs)
    (rc:(buildCash k floor parts).solve [] 0 0 0=true) : floor≤realBill q w rs k := by
  apply actual_bank_by_suffix q rs w k floor once fit
  rw [←rows,←(built_correct k floor parts).2 [] 0 0 0]
  exact rc
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
def growWindow (w:PhysicalWindow) : List Offer → PhysicalWindow
  | []=>w
  | o::r=>
    let a:=r.foldl (fun v u=>min v u.x) o.x
    let b:=r.foldl (fun v u=>max v u.x) o.x
    let c:=r.foldl (fun v u=>min v u.y) o.y
    let e:=r.foldl (fun v u=>max v u.y) o.y
    ⟨w.x0+a,w.y0+c,w.nx+((b-a)/2).toNat,w.ny+((e-c)/2).toNat⟩
def exactWindows (w:PhysicalWindow) : List (List Offer)→List (PhysicalWindow × List Offer)
  | []=>[]
  | r::t=>(w,r)::exactWindows (growWindow w r) t
theorem window_rows (w:PhysicalWindow) (ll:List (List Offer)) : (exactWindows w ll).map Prod.snd=ll:= by
  induction ll generalizing w with
  | nil=>rfl
  | cons r t ih=>simp [exactWindows,ih]
def orderedRows (rs:List Row) : List Row := rs.insertionSort (fun a b=>a.2.length≤b.2.length)
theorem schedule_perm (rs:List Row) : (orderedRows rs).Perm rs:=by apply List.perm_insertionSort
def actualParts (w:Cell→Cell→Int) (rs:List Row) := exactWindows ⟨0,0,1,1⟩ ((orderedRows rs).map (offered w))
def earns (w:Cell→Cell→Int) (k floor:Int) (rs:List Row) : Bool :=
  (buildCash k floor (actualParts w rs)).solve [] 0 0 0
theorem real_payout (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs) (r:earns w k floor rs=true) : floor≤realBill q w rs k := by
  let ss:=orderedRows rs
  have p:ss.Perm rs:=schedule_perm rs
  have eq:realBill q w ss k=realBill q w rs k:=by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←eq];apply cached_real_divisor q ss w k floor (actualParts w rs)
  · exact window_rows _ _
  · exact (p.map Prod.fst).nodup_iff.mpr once
  · intro j hj;exact fit j (p.mem_iff.mp hj)
  · exact r
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
structure PriceLine where
  low : Int→Int→Int
  scan : List Cell→Int→Int→Int→List PlacedBill
end Grid.SmallDonor
end
section
namespace Grid.SmallDonor
open Grid
def tiltFrom (first:Offer) : List Offer → Int × Int
  | []=>(0,0)
  | r::t=>
    let det:=first.x*r.y-first.y*r.x
    if det=0 then tiltFrom first t else
      ((-first.pay*r.y+first.y*r.pay)/det,(-first.x*r.pay+first.pay*r.x)/det)
def infer (rs:List Row) (w:Cell→Cell→Int) : Int × Int :=
  match rs.flatMap (offered w) with
  | []=>(0,0)
  | a::r=>tiltFrom a r
def paidOriginal (rs:List Row) (w:Cell→Cell→Int) (k floor:Int) : Bool :=
  if 0 ≤ k ∧ floor ≤ salaries w rs then true
  else if floor ≤ paidBox rs w k 0 0 then true
  else let h:=infer rs w
       if floor ≤ paidBox rs w k h.1 h.2 then true
       else if (rs.map (fun x=>x.2.length)).prod ≤ 1450 then SmallDonor.exact k floor [] 0 0 0 (rs.map (offered w))
       else earns w k floor rs
theorem fundedOriginal (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k floor:Int)
    (once:(rs.map Prod.fst).Nodup) (fit:fits q rs) (r:paidOriginal rs w k floor=true) : floor ≤ realBill q w rs k := by
  unfold paidOriginal at r
  split at r
  · rename_i h
    obtain ⟨hk,hh⟩:=h
    have low:=salary_under q w rs fit
    unfold realBill
    have sq:0 ≤ k*(moment (RowSum q rs) rs.length^2+moment (ColSum q rs) rs.length^2):=by positivity
    linarith
  · split at r
    · rename_i h;exact le_trans h (original_box_paid rs q fit w k 0 0)
    · dsimp only at r
      split at r
      · rename_i h;exact le_trans h (original_box_paid rs q fit w k _ _)
      · split at r
        · exact approved q rs w k floor once fit r
        · exact real_payout q rs w k floor once fit r
end Grid.SmallDonor
end
section
open Finset
namespace Grid.Sheet
open Grid
def ids (d : Nat) : List Cell := match d with
  | 1 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
  | 2 => [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63]
  | 3 => [2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47, 50, 53, 56, 59, 62]
  | 4 => [3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59, 63]
  | 5 => [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54, 59]
  | 6 => [5, 11, 17, 23, 29, 35, 41, 47, 53, 59]
  | 7 => [6, 13, 20, 27, 34, 41, 48, 55, 62]
  | 8 => [7, 15, 23, 31, 39, 47, 55, 63]
  | 9 => [8, 17, 26, 35, 44, 53, 62]
  | 10 => [9, 19, 29, 39, 49, 59]
  | 11 => [10, 21, 32, 43, 54]
  | 12 => [11, 23, 35, 47, 59]
  | 13 => [12, 25, 38, 51]
  | 14 => [13, 27, 41, 55]
  | 15 => [14, 29, 44, 59]
  | 16 => [15, 31, 47, 63]
  | 17 => [16, 33, 50]
  | 18 => [17, 35, 53]
  | 19 => [18, 37, 56]
  | 20 => [19, 39, 59]
  | 21 => [20, 41, 62]
  | 22 => [21, 43]
  | 23 => [22, 45]
  | 24 => [23, 47]
  | 25 => [24, 49]
  | 26 => [25, 51]
  | 27 => [26, 53]
  | 28 => [27, 55]
  | 29 => [28, 57]
  | 30 => [29, 59]
  | 31 => [30, 61]
  | 32 => [31, 63]
  | _ => []

def weight (d : Nat) : Int := match d with
  | 1 => 64
  | 2 => 64
  | 3 => 128
  | 4 => 128
  | 5 => 256
  | 6 => 128
  | 7 => 384
  | 8 => 256
  | 9 => 384
  | 10 => 256
  | 11 => 640
  | 12 => 256
  | 13 => 768
  | 14 => 384
  | 15 => 512
  | 16 => 512
  | 17 => 1024
  | 18 => 384
  | 19 => 1152
  | 20 => 512
  | 21 => 768
  | 22 => 640
  | 23 => 1408
  | 24 => 512
  | 25 => 1280
  | 26 => 768
  | 27 => 1152
  | 28 => 768
  | 29 => 1792
  | 30 => 512
  | 31 => 1920
  | 32 => 1024
  | _ => 0

def massPrice (i : Cell) : Int := match i.val with
  | 0 => 4096
  | 1 => 6144
  | 2 => 6784
  | 3 => 8192
  | 4 => 7168
  | 5 => 10112
  | 6 => 7552
  | 7 => 10240
  | 8 => 9472
  | 9 => 10752
  | 10 => 7296
  | 11 => 13440
  | 12 => 7168
  | 13 => 11136
  | 14 => 11904
  | 15 => 12288
  | 16 => 7168
  | 17 => 13952
  | 18 => 7552
  | 19 => 14336
  | 20 => 12544
  | 21 => 10624
  | 22 => 6912
  | 23 => 16512
  | 24 => 9728
  | 25 => 10752
  | 26 => 11776
  | 27 => 14720
  | 28 => 7680
  | 29 => 17792
  | 30 => 7936
  | 31 => 14336
  | 32 => 9984
  | 33 => 9216
  | 34 => 10624
  | 35 => 17280
  | 36 => 4096
  | 37 => 9600
  | 38 => 9856
  | 39 => 16384
  | 40 => 4096
  | 41 => 17408
  | 42 => 4096
  | 43 => 12672
  | 44 => 14592
  | 45 => 8960
  | 46 => 4096
  | 47 => 18560
  | 48 => 7552
  | 49 => 13312
  | 50 => 9856
  | 51 => 12800
  | 52 => 4096
  | 53 => 16256
  | 54 => 10368
  | 55 => 16768
  | 56 => 10240
  | 57 => 9728
  | 58 => 4096
  | 59 => 22656
  | 60 => 4096
  | 61 => 9984
  | 62 => 15232
  | 63 => 14336
  | _ => 0

def memberDivs (i : Cell) : List Nat := match i.val with
  | 0 => [1]
  | 1 => [1, 2]
  | 2 => [1, 3]
  | 3 => [1, 2, 4]
  | 4 => [1, 5]
  | 5 => [1, 2, 3, 6]
  | 6 => [1, 7]
  | 7 => [1, 2, 4, 8]
  | 8 => [1, 3, 9]
  | 9 => [1, 2, 5, 10]
  | 10 => [1, 11]
  | 11 => [1, 2, 3, 4, 6, 12]
  | 12 => [1, 13]
  | 13 => [1, 2, 7, 14]
  | 14 => [1, 3, 5, 15]
  | 15 => [1, 2, 4, 8, 16]
  | 16 => [1, 17]
  | 17 => [1, 2, 3, 6, 9, 18]
  | 18 => [1, 19]
  | 19 => [1, 2, 4, 5, 10, 20]
  | 20 => [1, 3, 7, 21]
  | 21 => [1, 2, 11, 22]
  | 22 => [1, 23]
  | 23 => [1, 2, 3, 4, 6, 8, 12, 24]
  | 24 => [1, 5, 25]
  | 25 => [1, 2, 13, 26]
  | 26 => [1, 3, 9, 27]
  | 27 => [1, 2, 4, 7, 14, 28]
  | 28 => [1, 29]
  | 29 => [1, 2, 3, 5, 6, 10, 15, 30]
  | 30 => [1, 31]
  | 31 => [1, 2, 4, 8, 16, 32]
  | 32 => [1, 3, 11]
  | 33 => [1, 2, 17]
  | 34 => [1, 5, 7]
  | 35 => [1, 2, 3, 4, 6, 9, 12, 18]
  | 36 => [1]
  | 37 => [1, 2, 19]
  | 38 => [1, 3, 13]
  | 39 => [1, 2, 4, 5, 8, 10, 20]
  | 40 => [1]
  | 41 => [1, 2, 3, 6, 7, 14, 21]
  | 42 => [1]
  | 43 => [1, 2, 4, 11, 22]
  | 44 => [1, 3, 5, 9, 15]
  | 45 => [1, 2, 23]
  | 46 => [1]
  | 47 => [1, 2, 3, 4, 6, 8, 12, 16, 24]
  | 48 => [1, 7]
  | 49 => [1, 2, 5, 10, 25]
  | 50 => [1, 3, 17]
  | 51 => [1, 2, 4, 13, 26]
  | 52 => [1]
  | 53 => [1, 2, 3, 6, 9, 18, 27]
  | 54 => [1, 5, 11]
  | 55 => [1, 2, 4, 7, 8, 14, 28]
  | 56 => [1, 3, 19]
  | 57 => [1, 2, 29]
  | 58 => [1]
  | 59 => [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30]
  | 60 => [1]
  | 61 => [1, 2, 31]
  | 62 => [1, 3, 7, 9, 21]
  | 63 => [1, 2, 4, 8, 16, 32]
  | _ => []
theorem exactMembers : ∀i:Cell, (memberDivs i).Nodup ∧ (memberDivs i).toFinset=(Icc 1 32).filter (fun d=>d∣i.val+1) := by decide +kernel
theorem sizesOfDivisors : ∀ j:Fin 32, (Del8.labels (j.val+1)).card=64/(j.val+1) := by decide +kernel
theorem cardExact (d:Nat) (hd:d∈Icc 1 32) : (Del8.labels d).card=64/d := by
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  let j:Fin 32:=⟨d-1,by omega⟩
  have he:j.val+1=d:=by dsimp [j]; omega
  simpa only [he] using sizesOfDivisors j
theorem paidMassTable : ∀i:Cell, (64:Int)*((memberDivs i).map (fun d=>(d.totient:Int)*(64/d:Nat))).sum=massPrice i := by decide +kernel
theorem trueMass (i:Cell) : (64:Int)*Del8.mass i=massPrice i := by
  rw [←paidMassTable i]
  congr 1
  unfold Del8.mass
  simp only [Del8.labels,mem_filter,mem_univ,true_and]
  have changeCard : (∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*((univ.filter (fun j:Cell=>d∣j.val+1)).card:Int) else 0) = ∑d∈Icc 1 32,if d∣i.val+1 then (d.totient:Int)*(64/d:Nat) else 0 := by
    apply sum_congr rfl; intro d hd; change _ = _; rw [show (univ.filter (fun j:Cell=>d∣j.val+1)).card=64/d from cardExact d hd]
  rw [changeCard,←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]

def rows (A : Cell → List Cell) (d : Nat) : List Row := (ids d).map fun i=>(i,A i)
def numbered (w : Del8.Wage) (d:Nat) (i s:Cell) : Int := if i∈Del8.labels d then w d i s else 0
theorem rowsList (A : Cell → List Cell) (d : Nat) : ((rows A d).map Prod.fst)=ids d := by simp [rows,List.map_map,Function.comp_def]
theorem listCorrect : ∀z : Fin 32, let d:=z.val+1; (ids d).Nodup ∧ (ids d).toFinset=Del8.labels d ∧ weight d=(64:Int)*d.totient := by decide +kernel
theorem rowsFit (q:Board) (A:Cell→List Cell) (fit:∀i,q i∈A i) (d:Nat) : fits q (rows A d) := by
  intro r h
  obtain ⟨i,hi,e⟩:=List.mem_map.mp h
  subst r
  exact fit i
theorem bank_is_measured (A : Cell → List Cell) (den:Int) (w:Del8.Wage) (d:Nat) (hd:1≤d) (hu:d≤32) (q:Board) :
    Del8.bank (den*64) (numbered w) q d=realBill q (w d) (rows A d) (den*weight d) := by
  let z:Fin 32 := ⟨d-1,by omega⟩
  have he:z.val+1=d:=by dsimp [z];omega
  have hc:=listCorrect z
  change (ids (z.val+1)).Nodup ∧ (ids (z.val+1)).toFinset=Del8.labels (z.val+1) ∧ weight (z.val+1)=(64:Int)*(z.val+1).totient at hc
  rw [he] at hc
  have one:((rows A d).map Prod.fst).Nodup := by rw [rowsList];exact hc.1
  have allD:((rows A d).map Prod.fst).toFinset=Del8.labels d:=by rw [rowsList];exact hc.2.1
  have no:∀i∉Del8.labels d,numbered w d i (q i)=0:=by intro i hi;simp [numbered,hi]
  have pays:payRows q (numbered w d) (rows A d)=payRows q (w d) (rows A d):=by
    unfold payRows
    congr 1
    apply List.map_congr_left
    intro x hx
    have e:x.1∈Del8.labels d:=by rw [←allD];exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simp [numbered,e]
  rw [trueBank q d (den*64) (numbered w) (rows A d) one allD no,pays]
  simp [realBill,hc.2.2,mul_assoc]

def quickPay (den:Int) (w:Del8.Wage) (i s:Cell) : Int := den*massPrice i * (Del8.x s^2+Del8.y s^2)+((memberDivs i).map (fun d=>w d i s)).sum
theorem truePay (den:Int) (w:Del8.Wage) (i s:Cell) : Del8.prize (den*64) (numbered w) i s=quickPay den w i s := by
  unfold Del8.prize quickPay Del8.moment
  rw [←mul_assoc, mul_assoc den 64 (Del8.mass i), trueMass]
  congr 1
  simp only [numbered,Del8.labels,mem_filter,mem_univ,true_and]
  rw [←sum_filter,←(exactMembers i).2,List.sum_toFinset _ (exactMembers i).1]
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
def realBanks (A:Cell→List Cell) (den:Int) (w:Del8.Wage) (income:Nat→Int) (a:Nat) : Bool :=
  (List.range 4).all fun j => let d:=a+j+1; SmallDonor.paidOriginal (rows A d) (w d) (den*weight d) (income d)
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
theorem bill_ignores_passbook (q:Board) (A B:Cell→List Cell) (den:Int) (w:Del8.Wage) (d:Nat)
    (hd:d∈Icc 1 32) :
    realBill q (w d) (rows A d) (den*weight d) = realBill q (w d) (rows B d) (den*weight d) := by
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  exact (bank_is_measured A den w d hl hu q).symm.trans (bank_is_measured B den w d hl hu q)
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
structure Tariff where
 den:Int
 wage:Del8.Wage
 rent:Cell→Int
 chair:Cell→Int
 income:Nat→Int
 fare:Cell→Cell→Int
 domain:Cell→List Cell
 menu:Nat→Cell→Nat
def live (b:Tariff)(k:Nat)(i:Cell):List Cell:=(List.finRange 64).filter fun s=>(b.menu k i).testBit s.val
structure Grounded (b:Tariff) : Prop where
 positive:0<b.den*64
 fareNonneg:∀i s,0≤b.fare i s
 farePhysical:∀i s,s∈b.domain i → b.fare i s=b.rent i+b.chair s-quickPay b.den b.wage i s
 incomePhysical:∀q:Board,(∀i,q i∈b.domain i) → ∀d∈Icc 1 32,b.income d≤realBill q (b.wage d) (rows b.domain d) (b.den*weight d)
structure Earned where
 donor:Nat
 value:Int
 witness:AffinePanel.Gate
def dividend (b:Tariff)(k:Nat)(g:Earned):Bool:= decide (g.donor∈Icc 1 32) &&
 AffinePanel.valid (b.wage g.donor) (b.den*weight g.donor) g.value g.witness (rows (live b k) g.donor)
def money (b:Tariff): List Earned → Nat → Int
 | [],d=>b.income d
 | g::gs,d=>if d=g.donor then g.value else money b gs d
structure ActualTicket where
 site : Nat
 row : List (Cell × Int)
 col : List (Cell × Int)
 support : List Earned
def pay (v:List (Cell × Int))(i:Cell):Int:=(v.lookup i).getD 0
def checkedRow (b:Tariff)(t:ActualTicket)(i:Cell):Bool:=
 (decide (pay t.row i=0) && t.col.isEmpty) ||
 (live b t.site i).all fun s=>decide (pay t.row i+pay t.col s ≤ b.fare i s)
end Grid.Sheet.FourCorner
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
theorem financialConstructor (k:Int)(w:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(fare:Cell→Cell→Int)(domain:Cell→List Cell)(menu:Nat→Cell→Nat)
 (pos:0<k*64)(noLoss:∀i s,0≤fare i s)
 (numbers:∀i s,s∈domain i → fare i s=r i+c s-quickPay k w i s)
 (donors:∀q:Board,(∀i,q i∈domain i)→∀d∈Icc 1 32,income d≤realBill q (w d) (rows domain d) (k*weight d)):
 Grounded (Tariff.mk k w r c income fare domain menu):=by
   exact ⟨pos,noLoss,numbers,donors⟩
end Grid.Sheet.FourCorner
end
section
namespace Grid.Sheet.FourCorner
open Grid
def angle:Array (Int × Int):=#[(0,0),(255,383),(1418,1535),((-3841),3839),((-1537),2015),(99,(-2561)),((-1281),(-1281)),((-3841),(-1647)),(511,447),((-3073),1023),((-2593),3071),(6143,(-1)),(6085,(-6145)),((-387),(-512)),(1535,0),((-14),(-28)),(2559,(-7681)),(1535,(-1537)),((-513),(-75)),(100,(-512)),(43,767),((-257),469),(511,(-513)),(512,1241),((-214),707),((-1280),1279),(1535,639),((-1),4607),(1279,(-454)),(1535,(-1009)),((-2561),1023),(1023,3072),((-3841),(-3841)),(0,3071),(2303,(-3978)),(3839,3839),(3839,(-1)),((-1025),(-2561)),((-5121),1452),((-2899),2286),(1023,1022),(3071,(-4609)),(189,180),(2015,(-1537)),((-148),(-257)),(145,255),(469,(-255)),((-641),2559),(630,(-257)),((-1),(-3073)),((-1711),(-1025)),(892,(-257)),(767,(-769)),((-513),383),(37,(-1)),(2303,(-32)),((-145),1535),((-144),19999999),((-257),84),((-3073),2943),((-172),(-1943)),(63,511),(3583,(-3585)),(3071,(-1537)),((-513),(-860)),(2798,(-3214)),(1535,1022),((-513),127),(296,(-513)),((-13),38),((-1627),2559),((-5121),780),((-3700),(-3584)),((-3073),(-1)),((-1537),(-1879)),(1096,1535),((-1025),1023),((-126),165),(1023,1364),((-257),(-769)),(2815,(-2817)),(763,1023),((-4097),(-2459)),((-3585),3531),((-1537),4607),((-1537),(-1)),(1535,(-513)),((-257),(-155)),(1023,(-1028)),(73,(-1)),(0,(-59)),((-114),(-1537)),((-2561),(-1537)),((-257),159),((-513),(-675)),(511,(-1537)),((-5121),4073),((-1),2047),((-513),(-2561)),((-20000001),2),(377,(-249)),(511,255),((-331),768),(1535,421),((-2561),(-428)),((-769),711),((-1921),2559),((-4071),1678),(3840,3840),(3327,255),(7,(-8)),((-7169),3391)]
def mask:Array Nat:=#[32832,0x810000810024,98598,554067558936,32768,0x400000000000000,2,32838,70,4,64,6,8388608,36,4311744512,24,7883782950632448,0x40000000000000,512,0x80800000000000,32,4294967296,16777216,536,65828,0x804020101020600,0x60408080402000,16,0x80000000000000,551907500048,8,65792,0x4020101022618,4194304,1099511627776,256,140312,0x800000000000,70368744177664,2199023255552,275951648768,12935233536,4202496,131072,7192,65536,65830,0x40008181000218,556215042584,2164260864,0x1040008000000000,0xc00000100000000,2147483664,520,8454144,0x4020000020400,0x80000000008000,551903297536,16920,0x800000800000,66,65540,0x800000000000000,556215042048,0x1800000101000200,0x40008000000000,2147483648,0x800000100000000,0x4420000420400,70368748371968,1024,0x80800000010124,0x800000010124,38,28,1099511628034,155226740736,0x81c06060c0000,1613764608,6755684016199680,8192,0x4020000422400,1099511693574,258,2203318222848,16918040,32800,564053776876092,1099511693312,1099511726374,6755399441055744,0x4020200020400,8216,1103806595072,33688576,8388610,72851268963328,3072,562949953421312,274877906944,549755813888,7881299347898368,2207646744576,4340736,838647036936,70644702395392,137975824384,17246978048,1572864,0x200010000010104,0x4020000000000,39582420959232,132096,9078117754732544,132104,16777752,0x8040200000000,1109661696,8625854464,0x4000000000000,2199027590144,0x8040202000000,1076107264,268288,556219245080,2199023386624,9216,0xc00000000000000,1103806660612,8388640,0x200010000000000,8388644,2211958635544,551920074752,8623491072,4096,1099520081952,0x80000000800000,284575143936,8454180,0x400010000010004,1103815049224,1099520016384,65538,8454148,6144,4311745048,840794520600,4311745040,8623489024,551911752252,70644700020736,8623620096,15360,2207646878720,0x80000000800020,2207613193216,4295032836,0x400010000000000,2155872268,12,1099511693318,0x80000000810020,0x80010000810020,0x400010000010000,70920647475200,2048,33554432,1653587640332,8454176,70368748512256,4334592,4203520,536870912,1099511693314,1655735123996,1099520081956,2207646875648,8388656,8623495168,26819457456128,65972412880896,0x24420000422400,562954265166344,131584,1099511693316,140288,0x4000000020400,4311744520,8589934592,0x8000202001800,1107296256,4398046511104,2097152,0x800000101000208,0x8000000000000,70918499991576,35598301659136,71196603318272,15384,0x4424040421c00,275955989504,0x800000101000000,70918499991552,17179869184,556223496192,556215050776,563506168472088,562954265174552,0x802000101002208,562954265165824,8728,0x802000101000000,4311885336,4316079640,0x40408000400000,0x60400081422618,262144,16842780,0x808000800000,8623621120,35460323737600,1073741824,2101248,8388612,786432,2155872284,605552640,2199023264768,537919488,17592186044416,0xc0404000000,3932160,2164260872,439801878528,71041024,439801090048,0x808081810200,556219368456,551924401160,70920651669504,1032,33560576,9240,39857296506880,30803572555776,30803505446912,607911936,8796093022208,4415293489152,0xc0400000000,556215042056,26526254891008,8627427328,137976348672,3151872,70643622084608,1073747968,528,1103823438364,33686528]
def cut:Array Nat:=#[268533761,402817089,229506,192,540639491,3801409,671383937,738197954,738197762,8053064194,8124072512,642,8254784194,393922,8392672000,8459715392,897,8589935553,939951105,1006634050,8795522178,1073743041,1140851457,8992589057,580,138675520,9194112384,9261024704,541425923,296451,1342801472,9529459648,1275102848,9663678144,9735472903,9798485511,1477084992,9932113792,1544226759,10071212615,10138255750,134645760,10267658304,1481442567,5079430,10473963780,1140850950,1610614914,1811941568,428288,1884324609,1951467842,10938745666,2081358465,11072962945,2417068417,11208296897,11275373057,11341564481,11408607873,11476667073,11542956801,134220608,2945,1817676611,11816896707,11878597443,2618493056,297920,986048,199680,2752187456,939590592,12349410433,12415700161,12488247425,12550180097,12617090433,12689541953,12751277377,12823725313,12890800705,262980,13019154753,134218115,134218112,2885684608,13287557312,2954235328,1409287040,73698116,13556780547,3020590656,13690831744,13757910656,3093758211,13898187009,256,960,745079426,134218880,12489197889,14300186753,14362119425,14429029761,14501481281,14563216705,14635664641,14702740033,1444096,1953401154,14898168642,3154118788,141558019,7373121,1073743617,3221226432,1476658436,15375401540,15435106625,2370,15569290176,1744831298,1639940,200384,15837694784,15904802048,15971910208,7831810,16106326210,3841,8254390658,16307653440,1442626,16443248392,3423013186,16583951105,67931972,3968,16777216896,16844752000,16911632256,16979362372,17053813057,545227011,402654272,429056,336269248,67110336,12349804545,17515450433,17591044417,17658120321,17717563521,17792305985,17856890113,17919805121,17985767297,18060706369,12415865025,18193451329,18259609729,18321542401,18388452737,18460904257,18522639681,18595087617,18662163009,3904,3700165441,403247360,3758099904,3825208768,19058921792,9341060,19202411332,19269486788,19327353668,132,589956,1903232,19605326528,19672404352,9634054,335745473,402654977,19931533825,805307649,20067354368,20132727104,20209535808,20276578496,20335956544,3648,20468204288,20535317120,2819296068,546963777,20738641601,4161865923,20871709315,641,21005402432,21073463488,136052995,1476395329,21273514689,2281703169,4228415491,21485291715,21552365955,4227860992,21676757760,627520,21811663744,2281706433,21944600961,22022391873,22089438209,2881,10849088,134419520,2102404,22425273604,10977670,576,4362802369,4373153539,22750462211,22817571459,22885237123,939527944,950764354,539036484,536876288,23220262208,723142,23365255558,23421717319,1487865604,1487832836,11537223,23700933443,1275070080,23823648448,3098673542,23958588231,1488127748,1488094980,11799367,24238066499,24305010817,9503430,4565603716,146178758,24573774145,134419905,671094274,235074,24831264000,24909481664,5760,25031612096,1153106182,1153141057,671091522,2214659587,2216920579,25436555009,25513756993,25569463169,2214921731,134546947,134219715,25837241155,25916606209,25983682881,26040568705,26117866880,134218624,26239567296,26307494724,26374605121,4442095875,1476398594,134906628,147226883,80150849,1745522369,2281702592,38656,26977765698,202560,6016,13271430,27246499780,6144,4227864640,27460895492,27514634628,13369732,27662320006,27729303682,591119,27850769671,2954270912,4966062336,4429186176,28118745858,28199420290,1287,28319941891,28389508992,134218698,28521270854,28588377030,2684355712,28736620866,28792193794,28857008514,6464,28991035776,29058144704,1744831360,5120,2484113537,2433,29393684929,29460797953,5302421376,29125248262,5369043521,6784,29796342464,29863451392,14617036,29997664972,14682570,30134078154,5436637954,1477215503,1491207431,2282029825,30470111809,3691551553,2350848897,30668757953,30736190081,30804024321,1154113,30939224961,31004296065,31074126465,31140879489,1744837824,134782208,31339846976,2560,31476751744,31541173697,31623612801,31678078465,1351232,31810592384,2080939584,31944056512,7041,32093670081,32160715137,32227755138,1946163456,134258432,1280,2753282,32563660034,32615432578,8002,32749133698,134225730,32883351426,32950452803,163904,5435826112,33151983616,33219715136,605260097,1546330247,134678663,33488150599,33570752643,33622368451,1679361921,14619660,553388490,33904628746,553454032,134946241,34092359937,34158512193,335552832,1140851265,3649,34426848129,34493957057,2954266497,68559232,34712199616,671291200,1275103744,34897043904,34963719439,2969896204,35100787975,1141671687,35232358919,1140859463,35368605191,35434300679,1158193731,35569931779,35652044035,8832,1920,8897,3908,6400,8961,1796,205633,710,939524675,36375110535,4227860160,134226884,36575152832,2180,36708557828,1007361280,36842772672,5972698176,18062785,37062117825,3626830274,37196433474,9344,4160752001,37379646657,1745260096,37514061056,67839296,37648770112,3105423948,9600,2214593094,9665,37983626753,38050735681,9856,38186026756,38252055364,67702604,69963596,85887818,38539231818,35367191815,1476396295,1965064963,38807799043,1140893383,1495302915,38990809923,39076365571,39143444352,9984,39259768580,39325797188,4418,39460020034,39527128962,39594239811,6107497219,1411204,4698081412,39880395588,136357761,39996891841,731072,10240,40198244098,40284916546,135276609,40399642689,40467933315,40535394435,305347,2350098627,40754940737,5637146755,40869301059,1941571,41023506177,41073641601,41157660033,41205174849,41291777408,10499,41406177859,41473606915,4717909505,41607824641,41694790528,1140852480,1946233152,41878989184,1141711431,2281702145,3087011402,42162782794,2752,10250,87788364,42413457996,42479913807,42547020737,42479911873,155061071,42769156935,67111759,42882991041,67535809,155224911,43104865095,43171916224,1728,33546,43352982284,43421338444,706,43554046528,1744836864,43688068800,10753,991425,43889199937,4563412679,4584907331,44090721539,6375352007,6396944963,44294931715,1799,44426273287,1477847175,1476855555,44628121091,44716262147,44783338755,1477126727,1477248771,44966054019,45051972995,45118883075,45186154817,45253040257,45320046721,5972699777,10945,994049,45566921409,1163139330,45723357314,45768443778,45857549120,11138,426880,46036682176,156732228,46172635716,207809,22213034689,46375371523,36037658304,240641,11328,156997124,46707769732,329476,5973410690,1944704,46976378880,429632,47110628608,3087698432,47244848320,38184944897,336451,47445972483,4700801153,47603387201,47649587905,872417026,590785,2081456897,47918057600,206849,1121856,48120114432,11584,11650,48319606210,48409057538,48476131458,48519907010,48586819457,821888,48721047040,48788145088,9154,671090048,134218438,695044228,2887,24021123,49258636291,1476406851,1768949895,49483320711,2183,6600884995,6131122947,1747067463,49794782727,49862060099,5639,49996278659,50063409731,10307,1141802759,50289050375,50356130176,50423138433,67928774,941622208,2080382401,50667433601,11969,50826186626,50868850242,50935836418,2617251457,51069857601,137211777,3256257,51271181377,51363295232,51430371392,1140852484,51539610304,134942532,1476405315,1477116679,51833310023,2350849473,51942361729,52010425345,6778618758,52145325958,52212434817,1477126211,159782407,49191357251,3515287424,2961536,52614794816,52680656576,159979012,52815364868,2281701953,134947399,53041567239,12480,53150232384,1479356674,53310427266,577,3288346944,3690999104,26156481,53646100929,6066017282,6929943364,53824651652,536876551,53955700803,1744841604,160629446,205764,26477254,54317516033,4228188801,54426503873,4160762241,54559519169,1140852481,872416704,160959300,199489,602625,12865,1127042,55096390338,55190360194,55257433794,55297902466,2142850,55434883330,55501951106,55593186048,2483041089,134224000,55767479168,603072,439296,55968796224,137212992,56103012032,4429221444,56264656196,56331699588,56398743236,56465819524,137344128,56572785856,570624,56706991232,56774100864,161973572,56935974276,56976245700,57070125377,3692072513,57176916865,57244844993,721856,57378081607,28019527,57540348739,406061827,875856650,134219137,57780932419,2114,201090,57982059267,1141051778,58144624769,873235212,671094275,672925825,58413189953,58455328064,335549959,1505007872,58653357376,58744672384,58787792960,1746941312,58921586816,1140851648,1169688903,59151713031,59218758467,1478407616,59324446016,59391348864,1505233219,59554366211,59621706567,29136391,59755828739,1455616,1505624839,59928382279,723079,60091665223,60158839619,1505791363,60292957505,7169,163722816,13953,1677724483,60602713473,771,29657538,2498,29721347,60964540545,1762427457,1143511297,2883,61203481985,4257780098,14017,61434594432,431872,61538833927,61606527751,61568944963,1170899719,3117058887,61904554115,61971631491,1476395779,62100114243,62173091969,37983628353,62277035585,3905,62412066944,1141061376,7144081540,62612572996,30606022,3154122244,62813897412,2245296838,62978754882,2128,67110208,405996300,402667328,14144,30947206,63417890758,63515887492,14337,2122,11841,134232128,1544514,31197060,63985910531,19269508,31294211,64156284992,64254447745,3251276615,64387582083,64454659459,4228855936,14092862016,939524672,64724501250,64791577154,39460836354,64894472578,64961384259,1140865216,1709514178,65162906050,134781826,65296935682,31918915,65462993475,67970,65565571330,65633290306,833856,32114754,65834000258,32181059,66000093763,66067110145,66133984641,732740,1477392385,14720,66371795392,66437790208,66504886977,32507970,2013267329,402668100,14976,66841250178,66907736514,1653440,67041757066,32737162,67208742790,14848,67310192522,32868234,67477309318,67544354689,1141837952,15104,67713667394,67780151746,5502929281,604992,67114503,100341251,723075,68207020867,68282980481,1140853122,68383947650,68386274242,2281716738,68585260930,15426,68720041409,68820109697,68887152705,68921007105,69021340673,29796337546,14550922,69222991750,4227867712,9280,69391125185,69491528065,212096,135563969,69692985729,69760061314,441536,69860333063,69928026887,69894507331,1174962951,3255339847,70230116483,70297193859,6039803399,1479344899,70498683715,70565763201,15616,2080385472,70733302465,70834360705,69760716674,134292484,724359,71069010051,71135825283,1477119367,71270043011,71371491200,1309934528,1309972609,736576,71605172736,34997130,736640,71806500288,35096266,1476401792,72007825920,35194570,169444678,72244266374,72311277254,15872,72410480192,72477587968,35423114,736896,72678915520,35522250,34997962,169805126,72982889862,73049900742,73116880769,16064,60867741057,35785539,1476395788,1512243978,1029952,73551331072,73618669376,2281715520,73752657792,73820749760,2282176513,73957589057,74057156673,74124170241,61206921985,74224732993,16512,6948522305,74424959169,74527146753,1309939841,1677923844,2214592902,2251096452,74826713410,213248]
def actualTree (d:Nat):Nat→Nat→AffinePanel.Gate
 | 0,_=>.empty
 | fuel+1,n=>if n<112 then
   let pair:=angle[n]?.getD (0,0)
   .plane pair.1 pair.2
  else
   let code:=cut[n-112]?.getD 0
   let i:Cell:=⟨(d*(code%64+1)-1)%64,by omega⟩
   .owns i (mask[((code >>> 6)%512)]?.getD 0) (actualTree d fuel ((code >>> 15)%2048)) (actualTree d fuel (code >>> 26))
end Grid.Sheet.FourCorner
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
def actualPhysicalRowsOnly : Array (List Cell) := #[[0],[1,2,3,4,5,9,16,23,24,31,32,39,40,58,59,60,61],[1,2,5,6,16,23,40,55,58],[1,2,5,6,16,23,40,55,58,61],[1,2,5,6,16,40,55,58,61],[1,2,5,6,23,55],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,49,54,58,59,60,61],[2,3,4,5,9,14,23,31,39,54],[2,3,4,5,9,16,23,24,31,32,39,40,54,58,59,60,61],[2,5,6,16,23,40,55,58,61],[2,5,9,14,16,23,40,49,54,58,61],[3,4,5,9,14,23,24,31,39,54,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[5,23,40,58,61],[7],[8],[9,16,24,32,40,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[15],[18,19,20,21,26,29,34,37,42,43,44,45],[19,20,26,27,28],[20,26,27,28,29],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[34,35,36,37,43],[35,36,37,43,44],[47],[48],[56],[57],[62],[63]]
def pr (bits origin code:Nat) (vs:Array Int) (n:Nat) : Int := vs[((code >>> (bits*(n-origin))) % 2^bits)]?.getD 0
def close (s:Cell):Nat:=min s.val (63-s.val)
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom38
def den:Int := 1
def actualRowSlots : Array Nat := #[31,30,27,24,27,13,26,18,16,18,27,39,27,12,7,23,27,1,27,20,8,18,27,40,14,6,11,4,24,44,24,2,13,25,18,43,32,15,13,29,33,41,34,7,3,24,35,21,28,9,13,7,36,22,18,42,17,19,37,0,38,19,5,10]
def possible (i : Cell) : List Cell := (actualPhysicalRowsOnly[actualRowSlots[i.val]?.getD 0]?).getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-43)*Del8.x s+(-171)*Del8.y s
  | 5 => (-131)*Del8.x s+98*Del8.y s
  | 6 => (match i.val with | 5 => (pr 5 0 0x643844823213291552A1D6F9329594DCD #[-7082,-6826,-4987,-4608,-3840,-3754,-3333,-2855,-2816,-2081,-1313,-1029,-769,-629,-544,-513,-257,-1,0,130,2048,3072] ((possible i).idxOf s)) | 17 => (pr 4 0 0x5614999938929979 #[-5769,-4963,-4533,-4151,-3575,-1453,-1090,-937,-815,0] ((possible i).idxOf s)) | _ => 0)
  | 8 => (match i.val with | 7 => (pr 5 0 0x196A285A380A4489E6F4A1CC #[-1516,-3994,-3830,-3400,-3236,-2970,-2540,-1618,-1024,0,102,1126,1618,1720,2642,3072,3338,3502,3932,4096] ((possible i).idxOf s)) | 15 => (pr 4 0 581064275305 #[532,-3400,-2970,-2806,-2304,-2212,-1618,-1280,-492,0,2150] ((possible i).idxOf s)) | 31 => (pr 4 0 9956460096 #[0,-3994,-3134,-2212,1024,2580,4096,4956,5120] ((possible i).idxOf s)) | 63 => (pr 4 0 622278756 #[-1086,-5018,-4158,-3236,0,1556,3072,3932,4096] ((possible i).idxOf s)) | _ => 0)
  | 9 => (-480)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 4 0 0x6EBE9EE5321ACDEE874 #[-6657,-6844,-6755,-6332,-6241,-6112,-6047,-5952,-5219,-4949,-990,-762,-547,-349,0] ((possible i).idxOf s)) | 19 => (pr 2 0 624 #[32768,-91,0,16384] ((possible i).idxOf s)) | 49 => (pr 4 0 0x4804346661294A75 #[-3328,-1664,-1536,-22,0,898,1024,1728,1903,2048,2816] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 4 0 229268596836 #[-38794,-38663,-21663,-12266,-5717,-5373,0,7552,8192,10532] ((possible i).idxOf s)) | 27 => (pr 3 0 5290276 #[-2897,-18767,-15411,-6709,0] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 4 0 0x52CDAC8371BCC9C64C #[41,-4628,-3372,-3148,-3086,-2765,-2053,-1851,-1112,-1044,-624,-281,0,8192] ((possible i).idxOf s)) | 44 => (pr 4 0 22389467249 #[3584,0,666,1086,1154,2304,2370,3072,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 1211503191 #[20512,-24064,-22529,-21836,-8162,0,692,4608,19818] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 2238931236 #[19818,-2387,-693,0,10240,21174,30028,41654,42348] ((possible i).idxOf s)) | _ => (pr 4 0 298055127841 #[-5166,-7195,-3079,-1926,-1715,0,1536,3970,3971] ((possible i).idxOf s)))
  | 17 => (match i.val with | 33 => (pr 1 10 68719476876 #[0,-1] s.val) | 50 => (pr 4 0 0xB2BB25129BB39BB421B1AB2786 #[-1450,-2561,-2560,-1449,-1318,-891,-629,-446,-288,-284,-1,0] ((possible i).idxOf s)) | _ => (pr 1 11 4194304 #[0,1024] s.val))
  | 18 => (match i.val with | 17 => (pr 4 0 0x9621B4D5B3ABCB87 #[-11594,-18756,-17871,-15744,-11264,-10240,-9389,-8192,-7673,-7192,-4096,0,2048,4096] ((possible i).idxOf s)) | _ => 0)
  | 19 => (match i.val with | 37 => (pr 4 0 0x35525187558775646775888 #[2048,-436,-307,-124,-59,0,2,1024,4096] ((possible i).idxOf s)) | 56 => (pr 4 0 0x86616657047266766344 #[0,-190,128,256,1024,1472,2048,4096,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0x16CB35EA27ED89EE674 #[-1701,-2193,-2158,-1992,-1927,-1840,-1639,-1634,-1596,-1517,-458,-221,-105,-104,0] ((possible i).idxOf s)))
  | 20 => (match i.val with | 19 => (pr 2 0 3105 #[0,-98304,-81920,-32768] (s.val/8)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 4243481 #[15104,0,690,12288,14336] (close s)) | _ => (pr 3 2 0x100000000002007AC #[0,-7737,-4955,-4531,-4358,-690,-349] s.val))
  | 22 => (match i.val with | 43 => (pr 4 0 0xA94E15D7C862E38CB6 #[-1638,-2608,-2325,-2321,-2318,-1981,0,232,256,512,1024,2560,3072,4096,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0x3877277606170877054 #[0,-736,-721,-256,1640,2320,2328,4096,8192] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 2 10 0xC20000000040820000 #[0,32,6144,7168] s.val) | _ => (pr 3 11 0x1128000404000804000D2400000 #[6144,-30,0,608,1024] s.val))
  | 25 => (match i.val with | 49 => (pr 4 0 0x986B4A7982351782 #[1536,-236,0,1024,1244,2048,2560,3072,4096,5120,6144,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0xDE988B8A088CD83B61275480C #[3072,-5812,-1477,-1033,-676,-627,-535,-506,0,709,768,1024,2048,4096,8192] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 4 0 0x982D53C8C861D47BA6 #[-1638,-2325,-2318,-1917,-1692,-1326,0,256,1024,2048,3072,3584,4096,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0x430C091090A482B079B005B96B #[4096,-3298,-3249,-2491,-2321,-2035,-681,-396,-120,0,4,6144,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 4 0 521377251923 #[43250,-96663,-88355,-85582,-61887,-35931,-31199,-6400,0,61682] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 2969589 #[-72652,-89774,-81611,-57344,-55729,-37632,-20480,0] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 5 0 0x6F784415B9E86BE092988F79D8A #[-3498,-5550,-5507,-5506,-5503,-5502,-5374,-5373,-3497,-3351,-2677,-2357,-2336,-2332,-25,0,32] ((possible i).idxOf s)) | _ => (pr 3 0 0x1B0050BB71181B0 #[8192,-517,-260,-251,-163,-30,0,32] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 4 0 0x3CC3138BC5ACD6342CC397 #[-6826,-6937,-6913,-6912,-6898,-6825,-6679,-6005,-5685,-5664,-5660,-25,0,32] ((possible i).idxOf s)) | _ => (pr 2 10 0xC30300C10000008300C0C3 #[0,-30,32,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 338114181 #[-16171,-36307,-34072,-24918,-20485,-6041,0,264,2499] ((possible i).idxOf s)) | _ => (pr 4 0 5678327856 #[0,-15205,-12970,3465,3684,8116,20480,21366,23601] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7843,28323,34723,62935,39063,119202,45474,127926,99843,146016,40866,778194,38563,170174,207791,230400,38563,318266,43840,347992,240347,146675,36003,507764,106494,150754,242759,376288,48802,1743385,55458,351467,114851,88738,145858,1275164,7843,101797,110499,1212775,7843,1705984,7843,250467,367045,82082,7843,1817984,45474,288295,107938,257891,7843,1206304,133058,1241386,127478,102050,7843,2222017,7843,108706,413978,351177]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,715590,485324,386165,386846,484977,712438,0,0,386530,224606,150878,150878,224605,397158,0,483512,224605,90462,33117,33117,90648,224606,483441,384787,150955,33117,349,349,33117,150878,386854,384525,150878,33117,349,349,33117,150878,386853,483944,224606,90462,33117,33117,90462,224605,0,715106,385640,224606,150878,150878,224606,405323,710520,0,0,482406,384522,384525,482059,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-3509,768,40,288,-4217,1280,6656,0,13604,2089,27884,-513,9984,667,17408,19968,2560,5632,2048,5829,751,66290,0,0,0,0,-12706]:Array Int)[i]?.getD 0
end PhysicalRoom38
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom38
open Grid
theorem allRawBanks(q:Board)(fit:∀i,q i∈possible i)(d:Nat)(hd:d∈Icc 1 32) : income d≤realBill q (wage d) (rows possible d) (den*weight d) := by
  have nums:∀j:Fin 8,realBanks possible den wage income (j.val*4)=true:=by intro j;fin_cases j <;> decide +kernel
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  let j:Fin 8:=⟨(d-1)/4,by omega⟩
  have rc:=List.all_eq_true.mp (nums j) ((d-1)%4) (List.mem_range.mpr (by omega))
  have he:j.val*4+(d-1)%4+1=d:=by dsimp [j];omega
  dsimp only at rc
  rw [he] at rc
  apply SmallDonor.fundedOriginal q _ _ _ _ _ (rowsFit q possible fit d) rc
  rw [rowsList]
  let z:Fin 32:=⟨d-1,by omega⟩
  have e:z.val+1=d:=by dsimp [z];omega
  simpa only [e] using (listCorrect z).1
end Grid.Sheet.Prices.PhysicalRoom38
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.SectionedFare
open Grid
def fares:Array Int:=#[0,1,2,3,4,5,6,9,25,30,39,45,61,67,69,75,77,90,127,128,137,150,158,167,173,175,176,186,187,195,199,201,205,206,220,225,228,238,250,253,273,284,293,310,337,342,348,358,396,402,414,417,424,429,435,438,439,463,475,479,489,511,512,516,524,559,582,584,600,602,619,658,663,673,681,695,700,753,768,777,792,795,826,840,854,856,857,859,864,865,875,898,925,956,961,972,976,991,992,998,1007,1023,1025,1029,1071,1081,1102,1110,1112,1113,1125,1164,1188,1190,1191,1207,1208,1243,1244,1247,1275,1277,1284,1291,1300,1308,1373,1406,1410,1437,1443,1454,1500,1519,1535,1541,1542,1544,1596,1597,1627,1633,1648,1658,1669,1676,1719,1752,1769,1803,1816,1819,1836,1875,1876,1881,1888,1895,1932,2005,2016,2020,2035,2044,2047,2048,2049,2051,2059,2060,2092,2114,2118,2125,2126,2128,2177,2181,2217,2219,2221,2224,2233,2272,2275,2276,2303,2335,2366,2382,2410,2439,2477,2486,2497,2504,2505,2536,2560,2561,2588,2603,2637,2638,2709,2816,2820,2849,2853,2917,2919,2952,3016,3071,3072,3073,3075,3118,3127,3150,3204,3214,3258,3259,3320,3332,3339,3388,3392,3635,3644,3670,3672,3673,3685,3788,3823,3840,3841,3864,3866,3941,3969,4009,4085,4095,4096,4104,4130,4168,4194,4197,4202,4217,4229,4231,4269,4271,4274,4326,4412,4435,4441,4475,4492,4514,4545,4547,4552,4553,4554,4555,4579,4608,4648,4693,4778,4791,4800,4801,4832,4836,4860,4920,4929,4950,4956,4964,4998,5001,5005,5043,5054,5065,5101,5120,5121,5161,5197,5198,5203,5209,5248,5256,5299,5306,5448,5513,5557,5600,5695,5696,5697,5761,5913,5937,5944,5968,5969,5971,6003,6035,6101,6145,6177,6222,6256,6318,6322,6351,6459,6473,6511,6583,6584,6784,6849,6986,7044,7046,7168,7169,7200,7408,7414,7425,7497,7670,7717,8020,8028,8193,8285,8287,8298,8365,8379,8540,8604,8655,8715,8887,8892,9150,9217,9294,9310,9344,9609,9628,9739,9741,9792,9887,9912,9996,10064,10131,10187,10197,10285,10305,10373,10650,10671,10760,10879,11248,11928,11965,12296,12333,12606,12609,12809,12850,13095,13569,13904,14316,14857,15068,15187,16092,16843,17390,18470,18925,19991,20146,20243,20461,20974,21193,21567,23022,27518,30963,36693,36824,39074,46552,47117,49086,53517,56284,66018,67152,68398,80950,82099,102222,105782,109907,126444,129217,136566]
def table:Array Nat:=#[0,0x2be000057c000000000000000000000000000000000000000000002c8000057c0000000000000000000000000000000000000000,0x16cb6000000000001ae000035c0000005b0000000002d800005b0000000002da0000001be000035c000000000016cb60000000000000000000000000,0x2e6732cda00000005de9a00004d2c200002480000000000e00002340000000000000005ca9800004c2bc0000002dc4f1b5800000000000000000000000,0xf8818000000000008851309c0000000374580000171f4000034c1e0000121e600000000007100c400000000000ce6a0000000000000000000000000,0x12d8e80000000065e2359aabb5fc00003840000000019a0062d50000000002a89b4a55000000000254760019c0000000007c00006049d277b0000400000000062180000000,0xd56a800000000001aa0000354000000001aa000035420000000036d56a8000000000000000000000000000000000000000000,0xbf6c80000000067640000054a360000394000000002a6002500000000000000da0100000000000000cc002280000000024400005c51600003997c00000000000008000000,0x183be000000000001dd1c791780000004580000000000200005400000000014d57005400000000015d5b0045c000000000000000001db1c7917afc0000000018dc20000000,0x330000000000063a8800005002a000047800000000276002900000000000000113a0000000000000045004a4000000002700000451ee000044c000000000001e018000000,0xa552800000000000006532800000000294ca00001954a0000294ca00001955a000000036653280000000000000a5528000000000000000000000000,0,0xd76b80000000000002000000400000035c000000001ae000035c000000001b6000000038000000400000000000d76b8000000000000000000000000,0x1a20000000000068400000000000000000000000000000009a80000000000000001200000000000001a30c8000000000000000000000000000033c0000000d022978000000,0x4c421800000005d400000000000000000000000000000bd0080000000000000691d80000000000000c701000000000000006f00598000000000000000000dc3a32aa40000,0x258dc4f11c00000066800000000000000000000000000000010000000000000000b00000000000000000ea00000000000000011000000000000002ce00000000000000000000,0xd76b80000000000002000000400000035c0000000014c000035c000000001b6000000038000000400000000000d76b8000000000000000000000000,0x2ed8fc962c0000000000000000000000000000000000000185c1000000000000018ca7800000000000018701000000000000013900000000000002d40000000013ca4a26ac00,0xd208000000000000a88478bc00000008502000027480000000102000021c1400000001c81408140000000000000150000000000000000000000000,0x194000000000000000000000000000000000000d38000000000000000000000000000000000000035400000000000,0x6580000000000000000000000000000000000000000000000000008000000000000000390000000000000000005f4000000002b00000001742d013000000,0x138000000006227c00004f93000004f40000000027c00000000000000000000008000000000000063004f8000000002f0000041a7a00004f93e00000000001000000000,0x6633000000000000cc0000198000000198120000000cc0000198000000000d400000011800002980000000000066330000000000000000000000000,0,0xbc430000000006540121950a00000000980000000007200703d00000000024ae3513b00000000027504000000000000028c0000000b4fb8492294000000000d0720000000,0x24c000bcc80000005f26e00005d15400004d8000000002e95101800000000000000009800000000000007182cdc000000002f57f003e66c00004dd2400000027e000051c0000,0x69800000000000000000358000000000000000001af000000000000000000000000000000000000d280000000000001b4006a00000000036400000035c00006cc0000,0x35a00006c40000d480000000000000000000000000000001b00000000000000000000000000000000000000000000000000001ab00000000000000000000002b800006834800,0x1ec00003d80000003d50e00001e9ec00000240000000000000000000000000001600003d8fc00001e1ea0000001ea00003d80000000000000000000000,0,0x14a0000294000000291ac00003594a0000024000000000000000000000000000160000295bc00003594800000014800002940000000000000000000000,0x8000000000000000000000000000000001000000000000000000000000000000000000010000000000000001000000000000000000002a00000000006a00,0x1a0c0000000006700343a1804f60000000000000000020061d0c000000002861a6250c0000000028a37000040000000000000006280143a180562000000000c24b0000000,0x2000000000000000000000000000001000000000000000000000000000,0x20e800000000666e000005ed0400005ac000000002f2002e80000000000000002580000000000000000058c000000002de0000602c400005a4ca0000000003c020000000,0,0,0x1028080000000000024d86c0ac00000000800000000070008729c000000001b14887a9c0000000015f4e0000400000000018000000000a75380dfe0000000010b780000000,0xb55a00000000067c032894005c400000000000000000200864a000000000250b586ca000000000256c100004000000000000000640012894005fc0000000010a778000000,0,0,0,0,0x4533200c0000006440000000020e0000000000000000002e2c00000000000000064a80000000000000160000000000000000020052c000000002240000000683d000040000,0xee000010800000000000000000000000000000000000000020000000000000000000000000000000000005d8000000000000000000000000000000000000092e000016c0000,0x14a0000294000000291ec000049d4a000000000000000000000000000000000016000029662000049d4800000014800002940000000000000000000000,0,0,0xd56a800000000001aa0000354000000001aa000035420000000036d56a8000000000000000000000000000000000000000000,0x92d25b10c00000066000000000000000000000000000000006780000000000000f16400000000000000d111800000000000003f000000000000023e00000003ecb590080000,0x6d3580000000066c00c66300120000000000000000000005c3180000000018c6c5cb1800000000194750000000000000000000061800c76300156000000000b74f0000000,0x4534280c00000064c000000001fa000000000000000000294e00000000000000254a80000000000000320000000000000000020056800000000246000000068651f0040000,0,0,0x20e80000000066666000050904000049000000000282002e8000000000000000258000000000000000004000000000025c0000601f80000454ca0000000003c020000000,0,0x300000000000625340000268fa000026400000000134002bd7400000000000033ed74000000000001400268000000001320000595320000269260000000007c230000000,0xe97380000000000100000020c00000020000000000106008d02000000000000e88c80000000000016eb001fc000000000f20000000fe00001e40000000000118840000000,0,0,0,0x562a0000000000009c00001380000001400000000009c0051820000000000005550800000000000165f001380000000009a00000009c000013800000000000a0488000000,0x598000000000000000000000000000000000002399200002b00000,0x200000000000000000000000000000000000000000000001000000000000000000000000000000000000010000000000000001000000000000000000002280000000000000]
def fare (i s:Cell):Int:=fares[((table[i.val]?.getD 0) >>> (9*s.val))%512]?.getD 0
def incident (a:Nat):Bool:=(List.range 8).all fun j=>
 let i:Cell:=⟨(a+j)%64,by omega⟩
 (Prices.PhysicalRoom38.possible i).all fun s=>decide (fare i s=Prices.PhysicalRoom38.rent i+Prices.PhysicalRoom38.chair s-quickPay Prices.PhysicalRoom38.den Prices.PhysicalRoom38.wage i s)
theorem faresVerified:∀p:Fin 8,incident (p.val*8)=true:=by intro p;fin_cases p <;> decide +kernel
theorem concreteFares (i s:Cell)(hs:s∈Prices.PhysicalRoom38.possible i):fare i s=Prices.PhysicalRoom38.rent i+Prices.PhysicalRoom38.chair s-quickPay Prices.PhysicalRoom38.den Prices.PhysicalRoom38.wage i s:=by
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have h:=List.all_eq_true.mp (faresVerified j) (i.val%8) (List.mem_range.mpr (by omega))
 have e:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 dsimp only at h
 rw [e] at h
 exact of_decide_eq_true (List.all_eq_true.mp h s hs)
theorem noNegativeCost:∀i s:Cell,0≤fare i s:=by decide +kernel
end Grid.Sheet.FourCorner.Room38.SectionedFare
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSource
open Grid
open Room38.SectionedFare
abbrev fastBook:Tariff:=⟨Prices.PhysicalRoom38.den,Prices.PhysicalRoom38.wage,Prices.PhysicalRoom38.rent,Prices.PhysicalRoom38.chair,Prices.PhysicalRoom38.income,fare,Prices.PhysicalRoom38.possible,fun h i=>Incidence.rowAt (Incidence.ActualSeats38.exactChairBoard h) i⟩
theorem fastGrounded:Grounded fastBook:=
 financialConstructor Prices.PhysicalRoom38.den Prices.PhysicalRoom38.wage Prices.PhysicalRoom38.rent Prices.PhysicalRoom38.chair Prices.PhysicalRoom38.income fare Prices.PhysicalRoom38.possible (fun h i=>Incidence.rowAt (Incidence.ActualSeats38.exactChairBoard h) i) (by decide +kernel) noNegativeCost concreteFares Prices.PhysicalRoom38.allRawBanks
theorem originalAtRoot (q:Board)(orig:∀i,q i∈fastBook.domain i):PackedOwnership.fits q (fastBook.menu 331):=by
 have all:(List.finRange 64).all (fun i=>(fastBook.domain i).all fun s=>(fastBook.menu 331 i).testBit s.val)=true:=by decide +kernel
 intro i;exact List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange _)) (q i) (orig i)
theorem corresponds (q:Board)(n:Nat):Incidence.supports q (Incidence.ActualSeats38.exactChairBoard n) ↔ PackedOwnership.fits q (fastBook.menu n):=by
 constructor
 · intro h i;exact (Incidence.trueBit _ i (q i)).trans (h i)
 · intro h i;exact (Incidence.trueBit _ i (q i)).symm.trans (h i)
end Grid.Sheet.FourCorner.Room38.OneSource
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSource
open Grid Incidence
abbrev allTerminals:Nat:=0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008
theorem financiallyComplete (q:Board)(orig:∀i,q i∈fastBook.domain i)
 (moves:550468 < Del8.original q → BitProgram.usable fastBook.menu q CodedOriginal.certifiedSweeps38)
 (bills:550468 < Del8.original q → BitProgram.excluded fastBook.menu q allTerminals):
 Del8.original q ≤ 550468:=by
 by_contra no
 have high:550468<Del8.original q:=lt_of_not_ge no
 have all:Incidence.balances Incidence.ActualSeats38.exactChairBoard q CodedOriginal.certifiedSweeps38:=by
   intro i j h x
   exact (corresponds q j).mpr (moves high i j h ((corresponds q i).mp x))
 have out:Incidence.out Incidence.ActualSeats38.exactChairBoard q allTerminals:=fun n hn x=>bills high n hn ((corresponds q n).mp x)
 exact CausalPaidRoom38.realInitialRoomExcluded q all out ((corresponds q 331).mpr (originalAtRoot q orig))
end Grid.Sheet.FourCorner.Room38.OneSource
end
section
namespace Grid.Sheet.FastPhysicalAxis
open Grid
def val (k h m t:Int):Int:=k*(2*t-7*m)^2-h*(2*t-7*m)
def jump (k h m t:Int):Int:=4*k*(2*t+1-7*m)-2*h
theorem integerVertex (k h m lo hi v t:Int)(hk:0≤k)(inside:lo≤t ∧ t≤hi)
 (left:v≤lo ∨ jump k h m (v-1)≤0)(right:hi≤v ∨ 0≤jump k h m v):val k h m v≤val k h m t:=by
 have ident:val k h m t-val k h m v=(t-v)*(4*k*(t+v-7*m)-2*h):=by unfold val; ring
 by_cases p:v<t
 · have r:0≤jump k h m v:=right.resolve_left (by omega)
   have nn:0≤4*k*(t-v-1):=mul_nonneg (by omega) (by omega)
   have factor:0≤4*k*(t+v-7*m)-2*h:=by unfold jump at r; nlinarith only [r,nn]
   have d:=mul_nonneg (show 0≤t-v by omega) factor
   omega
 · by_cases eq:t=v
   · simp [eq]
   · have l:jump k h m (v-1)≤0:=left.resolve_left (by omega)
     have nn:0≤4*k*(v-t-1):=mul_nonneg (by omega) (by omega)
     have factor:4*k*(t+v-7*m)-2*h≤0:=by unfold jump at l;nlinarith only [l,nn]
     have d:=mul_nonneg_of_nonpos_of_nonpos (show t-v≤0 by omega) factor
     omega
def vertex (k h m lo hi:Int):Int:=max lo (min hi ((14*k*m+h+2*k)/(4*k)))
def eligible (k h m lo hi v:Int):Prop:=
  0≤k ∧ (v≤lo ∨ jump k h m (v-1)≤0) ∧ (hi≤v ∨ 0≤jump k h m v)
instance(k h m lo hi v:Int):Decidable (eligible k h m lo hi v):=inferInstanceAs (Decidable (_ ∧ (_ ∨ _) ∧ (_ ∨ _)))
def cost (b:Bool)(rs:List Row)(k h:Int):Int:=
 let lo:Int:=lb b rs;let hi:Int:=ub b rs;let m:Int:=rs.length;let v:=vertex k h m lo hi
 if eligible k h m lo hi v then val k h m v else axisCost b rs k h
theorem trueCost (b:Bool)(rs:List Row)(q:Board)(fit:fits q rs)(k h:Int):
 cost b rs k h≤axisFare k h rs.length ((rs.map fun r=>axis b (q r.1)).sum):=by
 let t:Nat:=(rs.map fun r=>axis b (q r.1)).sum
 have bounds:lb b rs≤t ∧ t≤ub b rs:=framed b q rs fit
 have it:(lb b rs:Int)≤(t:Int) ∧ (t:Int)≤(ub b rs:Int):=by exact_mod_cast bounds
 unfold cost
 dsimp only
 split
 next ok=> exact integerVertex k h rs.length _ _ _ t ok.1 it ok.2.1 ok.2.2
 next=>exact axis_under b rs q fit k h
def box (rs:List Row)(w:Cell→Cell→Int)(k x y:Int):Int:=
 salaries (carry w x y) rs+cost false rs k x+cost true rs k y
theorem realBox (rs:List Row)(q:Board)(fit:fits q rs)(w:Cell→Cell→Int)(k x y:Int):box rs w k x y≤realBill q w rs k:=by
 have a:=trueCost false rs q fit k x
 have b:=trueCost true rs q fit k y
 change cost false rs k x ≤ axisFare k x rs.length (RowSum q rs) at a
 change cost true rs k y ≤ axisFare k y rs.length (ColSum q rs) at b
 have z:=salary_under q (carry w x y) rs fit
 rw [tilt] at z
 unfold axisFare at a b
 unfold box realBill
 linarith
end Grid.Sheet.FastPhysicalAxis
end
section
open Finset
namespace Grid.Sheet.FourCorner.FiveClaims
open Grid
structure Claim where
 cash:Int
 loR:Nat
 hiR:Nat
 loC:Nat
 hiC:Nat
deriving Inhabited
def lived (g:Claim)(salary:Int)(r c:Nat):Prop:=g.cash ≤ salary ∧ g.loR ≤ r ∧ r ≤ g.hiR ∧ g.loC ≤ c ∧ c ≤ g.hiC
instance(g:Claim)(s:Int)(r c:Nat):Decidable (lived g s r c):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
end Grid.Sheet.FourCorner.FiveClaims
end
section
namespace Grid.Sheet.FourCorner.FiveClaims
open Grid
structure Coupon where
 tile:Cell
 allowance:Nat
 value:Claim
def certified (origin:Cell→List Cell)(w:Cell→Cell→Int)(x y:Int)(v:Coupon):Bool:=
 (origin v.tile).all fun s=> !(v.allowance.testBit s.val) || decide (lived v.value (carry w x y v.tile s) (row s) (col s))
theorem authenticatedSeat (origin:Cell→List Cell)(w:Cell→Cell→Int)(x y:Int)(v:Coupon)(valid:certified origin w x y v=true)
 (s:Cell)(present:s∈origin v.tile)(allowed:v.allowance.testBit s.val=true):
 lived v.value (carry w x y v.tile s) (row s) (col s):=by
 have rr:=List.all_eq_true.mp valid s present
 simpa only [allowed,Bool.not_true,Bool.false_or,decide_eq_true_eq] using rr
def chosen (base:Cell→Claim):List Coupon → Cell → Claim
 | [],i=>base i
 | v::vs,i=>if i=v.tile then v.value else chosen base vs i
def inside (M:Cell→Nat)(v:Coupon):Bool:=decide ((M v.tile &&& v.allowance)=M v.tile)
theorem subsetCoupon (M:Cell→Nat)(q:Board)(fit:PackedOwnership.fits q M)(v:Coupon)(ok:inside M v=true):
 v.allowance.testBit (q v.tile).val=true:=by
 have e:(M v.tile &&& v.allowance)=M v.tile:=of_decide_eq_true ok
 have scalar:=congrArg (fun z:Nat=>z.testBit (q v.tile).val) e
 simpa only [Nat.testBit_and,fit v.tile,Bool.true_and] using scalar
theorem enough (origin:Cell→List Cell)(w:Cell→Cell→Int)(x y:Int)(d:Nat)(base:Cell→Claim)(M:Cell→Nat)(q:Board)
 (orig:∀i,q i∈origin i)(fit:PackedOwnership.fits q M)
 (starting:∀i∈ids d,lived (base i) (carry w x y i (q i)) (row (q i)) (col (q i))):
 ∀cs:List Coupon,(∀c∈cs,certified origin w x y c=true)→cs.all (inside M)=true →
 ∀i∈ids d,lived (chosen base cs i) (carry w x y i (q i)) (row (q i)) (col (q i)):=by
 intro cs
 induction cs with
 | nil=>intro _ _;exact starting
 | cons h t ih=>
   intro auth ch i mi
   obtain ⟨step,later⟩:=Bool.and_eq_true_iff.mp ch
   by_cases e:i=h.tile
   · subst i;simp only [chosen,if_pos rfl]
     exact authenticatedSeat origin w x y h (auth h (List.mem_cons_self ..)) (q h.tile) (orig h.tile) (subsetCoupon M q fit h step)
   · simp only [chosen,if_neg e]
     exact ih (fun c m=>auth c (List.mem_cons_of_mem _ m)) later i mi
end Grid.Sheet.FourCorner.FiveClaims
end
section
namespace Grid.Sheet.FourCorner.FiveClaims
open Grid
structure Catalog where
 angles:Nat → Int × Int
 original:Nat → Cell → Claim
 coupon:Nat → Coupon
structure Page where
 slope:Nat
 receipts:List Nat
inductive Tree where
 | fee (r:Page)
 | empty (i:Cell)
 | split (i:Cell)(mask:Nat)(yes no:Tree)
end Grid.Sheet.FourCorner.FiveClaims
end
section
namespace Grid.Sheet.FourCorner.FiveClaims
open Grid
end Grid.Sheet.FourCorner.FiveClaims
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
end Grid.Sheet.FourCorner
end
section
namespace Grid.Sheet.FourCorner
open Grid
theorem liveFromBits (b:Tariff)(q:Board)(n:Nat):PackedOwnership.fits q (b.menu n) ↔ ∀i,q i∈live b n i:=by
 constructor
 · intro h i; exact List.mem_filter.mpr ⟨List.mem_finRange _,h i⟩
 · intro h i; exact (List.mem_filter.mp (h i)).2
theorem combinePaid (b:Tariff)(q:Board)(s t:Nat)(hs:BitProgram.excluded b.menu q s)(ht:BitProgram.excluded b.menu q t):
 BitProgram.excluded b.menu q (s ||| t):=by
 intro n hn
 rw [Nat.testBit_or] at hn
 exact (Bool.or_eq_true_iff.mp hn).elim (hs n) (ht n)
def seedTickets:List ActualTicket → Nat
 | []=>0
 | x::xs=>2^x.site ||| seedTickets xs
end Grid.Sheet.FourCorner
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
theorem unlistedSalary (s:Cell)(xs:List (Cell × Int))(missing:∀p∈xs,p.1≠s):pay xs s=0:=by
 induction xs with
 | nil=>rfl
 | cons z zs ih=>
   have a:z.1≠s:=missing _ (by simp)
   have b:∀p∈zs,p.1≠s:=fun x h=>missing x (by simp [h])
   rcases z with ⟨i,c⟩
   change i≠s at a
   have f:(s==i)=false:=by cases e:(s==i) with
                         | false=>rfl
                         | true=>exact (a (eq_of_beq e).symm).elim
   simpa only [pay,List.lookup_cons,f] using ih b
def sparseRow (b:Tariff)(t:ActualTicket)(i:Cell):Bool:=
 if pay t.row i≤0 then t.col.all fun p=>
    !(b.menu t.site i).testBit p.1.val || decide (pay t.row i+pay t.col p.1≤b.fare i p.1)
 else (live b t.site i).all fun s=>decide (pay t.row i+pay t.col s≤b.fare i s)
theorem genuineSparseRow (b:Tariff)(honest:Grounded b)(t:ActualTicket)(i:Cell)(ok:sparseRow b t i=true):checkedRow b t i=true:=by
 apply Bool.or_eq_true_iff.mpr;right
 by_cases credit:pay t.row i≤0
 · have line:=ok
   simp only [sparseRow,if_pos credit] at line
   apply List.all_eq_true.mpr
   intro s hs
   have inside:(b.menu t.site i).testBit s.val=true:=(List.mem_filter.mp hs).2
   by_cases here:∃p∈t.col,p.1=s
   · obtain ⟨p,hp,e⟩:=here
     have hd:=List.all_eq_true.mp line p hp
     simpa only [e,inside,Bool.not_true,Bool.false_or] using hd
   · have none:∀p∈t.col,p.1≠s:=fun p hp e=>here ⟨p,hp,e⟩
     have zero:=unlistedSalary s t.col none
     apply decide_eq_true
     have floor:=honest.fareNonneg i s
     omega
 · simpa only [sparseRow,if_neg credit] using ok
end Grid.Sheet.FourCorner
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid Sheet.AffinePanel
def fastValid (w:Cell → Cell → Int)(k price:Int):Gate → List Row → Bool
 | .plane x y,rs=>decide (price ≤ FastPhysicalAxis.box rs w k x y)
 | .empty,rs=>rs.any fun r=>r.2.isEmpty
 | .owns i m a b,rs=>
    fastValid w k price a (cutRows rs i (fun s=>m.testBit s.val)) &&
    fastValid w k price b (cutRows rs i (fun s=> !(m.testBit s.val)))
theorem fastPaid (q:Board)(w:Cell → Cell → Int)(k price:Int)(t:Gate)(rs:List Row)
 (h:fits q rs)(ok:fastValid w k price t rs=true):price ≤ realBill q w rs k:=by
 induction t generalizing rs with
 | plane x y=>exact le_trans (of_decide_eq_true ok) (FastPhysicalAxis.realBox rs q h w k x y)
 | empty=>
   obtain ⟨r,hr,he⟩:=List.any_eq_true.mp ok
   have e:r.2=[]:=List.isEmpty_iff.mp he
   have bad:=h r hr
   simp [e] at bad
 | owns i m a b ha hb=>
   obtain ⟨yes,no⟩:=Bool.and_eq_true_iff.mp ok
   cases p:m.testBit (q i).val with
   | true=>
     have f:=cut_fits rs q h i (fun s=>m.testBit s.val) p
     simpa only [cut_bill] using ha _ f yes
   | false=>
     have v:(!(m.testBit (q i).val))=true:=by rw [p];rfl
     have f:=cut_fits rs q h i (fun s=> !(m.testBit s.val)) v
     simpa only [cut_bill] using hb _ f no

def authenticDividend (b:Tariff)(k:Nat)(g:Earned):Bool:= decide (g.donor∈Icc 1 32) &&
 fastValid (b.wage g.donor) (b.den*weight g.donor) g.value g.witness (rows (live b k) g.donor)
theorem actualIncome (b:Tariff)(honest:Grounded b)(q:Board)(fit:∀i,q i∈b.domain i)(k:Nat)(usingMenu:∀i,q i∈live b k i):
 ∀gs:List Earned,gs.all (authenticDividend b k)=true → ∀d∈Icc 1 32,money b gs d≤realBill q (b.wage d) (rows b.domain d) (b.den*weight d):=by
 intro gs
 induction gs with
 | nil=>intro _;exact honest.incomePhysical q fit
 | cons g gs ih=>
   intro test d hd
   obtain ⟨this,later⟩:=Bool.and_eq_true_iff.mp test
   obtain ⟨_,cash⟩:=Bool.and_eq_true_iff.mp this
   by_cases e:d=g.donor
   · subst d
     simp only [money,if_pos rfl]
     rw [bill_ignores_passbook q b.domain (live b k) b.den b.wage g.donor hd]
     exact fastPaid q (b.wage g.donor) (b.den*weight g.donor) g.value g.witness (rows (live b k) g.donor) (rowsFit q (live b k) usingMenu g.donor) cash
   · simpa only [money,if_neg e] using ih later d hd
def trueTicket (b:Tariff)(t:ActualTicket):Bool:=t.support.all (authenticDividend b t.site) && (List.finRange 64).all (sparseRow b t) &&
 decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
theorem settlesActual (b:Tariff)(honest:Grounded b)(q:Board)(genuine:∀i,q i∈b.domain i)(t:ActualTicket)(sits:∀i,q i∈live b t.site i)(ok:trueTicket b t=true):
 Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨financial,fees⟩:=Bool.and_eq_true_iff.mp both
 have trueCash:=actualIncome b honest q genuine t.site sits t.support financial
 let posted:=fun s=>b.chair s-pay t.col s
 apply original_funded q (b.den*64) honest.positive (numbered b.wage) b.rent posted (pay t.row) (fun _=>0) (money b t.support)
 · intro i
   have e:=genuineSparseRow b honest t i (List.all_eq_true.mp fees i (List.mem_finRange _))
   have cost:pay t.row i + pay t.col (q i) ≤ b.fare i (q i):=by
    obtain small|full:=Bool.or_eq_true_iff.mp e
    · obtain ⟨row,col⟩:=Bool.and_eq_true_iff.mp small
      have rr:pay t.row i=0:=of_decide_eq_true row
      have cc:t.col=[]:=List.isEmpty_iff.mp col
      rw [rr,cc]
      simpa [pay] using honest.fareNonneg i (q i)
    · exact of_decide_eq_true (List.all_eq_true.mp full (q i) (sits i))
   rw [honest.farePhysical i (q i) (genuine i)] at cost
   rw [truePay];unfold posted;omega
 · intro d hd
   rw [add_zero,bank_is_measured b.domain b.den b.wage d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q]
   exact trueCash d hd
 · simp
 · simp only [posted,Finset.sum_sub_distrib]
   have finalPrice := of_decide_eq_true total
   linarith
theorem fromActualSparsePay (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q):
 ∀ts:List ActualTicket,ts.all (trueTicket b)=true → BitProgram.excluded b.menu q (seedTickets ts):=by
 intro ts
 induction ts with
 | nil=>intro _ n h;simp [seedTickets] at h
 | cons t ts ih=>
   intro test
   obtain ⟨yes,next⟩:=Bool.and_eq_true_iff.mp test
   apply combinePaid
   · intro k hk
     have e:k=t.site:=by symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hk
     subst k
     intro fit
     exact (not_le_of_gt high) (settlesActual b honest q orig t ((liveFromBits b q t.site).mp fit) yes)
   · exact ih next
end Grid.Sheet.FourCorner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
def paysDonor (b:Tariff)(q:Board)(g:Earned):Prop:=g.value ≤ realBill q (b.wage g.donor) (rows b.domain g.donor) (b.den*weight g.donor)
theorem fromSeparatePayrolls (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(gs:List Earned)
 (verified:∀g∈gs,paysDonor b q g):∀d∈Icc 1 32,money b gs d ≤ realBill q (b.wage d) (rows b.domain d) (b.den*weight d):=by
 induction gs with
 | nil=>exact honest.incomePhysical q orig
 | cons g tail ih=>
   intro d hd
   by_cases e:d=g.donor
   · subst d
     rw [money,if_pos rfl]
     exact verified g (List.mem_cons_self ..)
   · simpa only [money,if_neg e] using ih (fun h hh=>verified h (List.mem_cons_of_mem _ hh)) d hd
end Grid.Sheet.FourCorner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
structure PhysicalDual where
 row : Array Int
 column : Array Int
 gap : Int
end Grid.Sheet.FourCorner
end
section
namespace Grid.Sheet.FourCorner
open Grid
def eightPhysicalPayrollRows : Array (Array Int) := #[#[0,0,0,(-1),(-1),(-1),(-1),0,0,(-1),(-1),(-1),0,(-1),(-1),(-1),0,(-1),(-1),(-1),0,0,0,(-1),(-1),0,(-4181),(-1),(-1),(-1),(-1),(-1),0,(-1),0,(-1),0,0,0,(-1),0,(-1),0,0,(-1),(-1),0,(-1),(-1),(-1),(-1),0,0,(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),(-1),(-1)],#[1,1,1,0,0,1,1,1,1,1,1,1,1,0,1,1,1,0,1,0,0,1,1,0,0,1,0,0,0,0,1,1,0,1,0,0,0,0,1,0,1,1,1,0,0,1,0,1,1,1,1,1,1,1,4181,1,1,1,1,1,0,1,1,1],#[0,0,0,8,9,(-755),(-1),(-760),(-754),(-757),(-1),3419,0,(-583),(-759),(-756),0,(-756),(-1),(-759),(-760),(-760),0,3419,(-755),(-760),(-759),3419,(-1),3419,(-1),(-759),(-754),(-755),(-758),3419,0,(-754),(-754),3419,0,3419,0,(-758),(-759),(-1),0,3419,(-1),(-757),(-755),(-758),0,3419,(-758),3419,(-757),(-1),0,3419,0,(-1),(-759),(-759)],#[(-3419),759,759,758,760,756,(-3419),(-3419),(-3419),757,755,1,1,754,583,(-3419),759,754,1,0,0,(-9),755,758,758,(-8),0,0,0,0,1,761,758,1,0,0,0,0,1,760,757,755,1,0,0,1,754,(-3419),(-3419),756,755,1,1,755,759,759,(-3419),(-3419),759,757,760,759,(-3419),(-3419)],#[0,0,0,(-1),(-1),(-8),(-1),(-12),(-7),(-10),(-1),(-1),0,(-4181),(-12),(-9),0,(-9),(-1),(-12),(-13),(-13),0,(-1),(-8),(-13),(-12),(-1),(-1),(-1),(-1),(-12),(-7),(-8),(-11),(-1),0,(-7),(-7),(-1),0,(-1),0,(-11),(-12),(-1),0,(-1),(-1),(-10),(-8),(-11),0,(-1),(-11),(-1),(-10),(-1),0,(-1),0,(-1),(-12),(-12)],#[1,12,12,11,12,9,1,1,1,10,8,1,1,7,4181,1,12,7,1,0,0,1,8,11,11,1,0,0,0,0,1,14,11,1,0,0,0,0,1,13,10,8,1,0,0,1,7,1,1,9,8,1,1,8,12,12,1,1,12,10,13,12,1,1],#[0,0,0,8,(-70),512,(-1),1595,0,1598,(-1),4110,0,1772,1596,1599,0,1599,(-1),1596,1595,1595,0,4110,(-1),1595,1596,4110,(-1),4110,(-1),1596,0,(-1),1597,4110,0,0,0,4110,0,4110,0,1597,1596,(-1),0,4110,(-1),1598,(-1),1597,0,4110,1597,4110,1598,(-1),0,4110,0,(-1),1596,1596],#[(-4110),(-1596),(-1596),(-1597),(-1595),(-1599),(-4110),(-4110),(-4110),(-1598),(-512),1,1,0,(-1772),(-4110),(-1596),0,1,0,0,70,1,(-1597),(-1597),(-8),0,0,0,0,1,(-1594),(-1597),1,0,0,0,0,1,(-1595),(-1598),1,1,0,0,1,0,(-4110),(-4110),(-1599),1,1,1,1,(-1596),(-1596),(-4110),(-4110),(-1596),(-1598),(-1595),(-1596),(-4110),(-4110)]]
def wageAt (n k : Nat) : Int := (((eightPhysicalPayrollRows[n-38]?).getD #[])[k]?).getD 0
end Grid.Sheet.FourCorner
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
structure DirectPayroll where
 row : Cell→Int
 column : Cell→Int
 gap : Int
def directPayroll (r c:Nat)(g:Int):DirectPayroll:=⟨fun i=>wageAt r i.val,fun i=>wageAt c i.val,g⟩
def actualRow (a:DirectPayroll)(i:Cell):Int:=a.row i
def actualCol (a:DirectPayroll)(i:Cell):Int:=a.column i
def canPayChairs (b:Tariff)(old:Nat)(a:DirectPayroll):Bool:=(List.finRange 64).all fun i=>
 (live b old i).all fun s=>decide (actualRow a i+actualCol a s≤b.fare i s)
def budgetBalanced (b:Tariff)(extras:List Earned)(a:DirectPayroll):Bool:= decide
 ((∑i,b.rent i)+(∑s,b.chair s) = (b.den*64)*550472+(∑i,actualRow a i)+(∑s,actualCol a s)+(∑d∈Icc 1 32,money b extras d)+a.gap)
theorem noOverdraft (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old:Nat)(fit:∀i,q i∈live b old i)
 (extra:List Earned)(validIncome:extra.all (authenticDividend b old)=true)(a:DirectPayroll)(canPay:canPayChairs b old a=true)
 (total:budgetBalanced b extra a=true)(i:Cell)(price:a.gap < b.fare i (q i)-actualRow a i-actualCol a (q i)):Del8.original q ≤ 550468:=by
 let newRow:=fun j:Cell=>actualRow a j + (if j=i then a.gap+1 else 0)
 let newChair:=fun s:Cell=>b.chair s-actualCol a s
 have payAt:∀j:Cell,newRow j+actualCol a (q j)≤b.fare j (q j):=by
   intro j
   have h:actualRow a j+actualCol a (q j)≤b.fare j (q j):=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp canPay j (List.mem_finRange _)) (q j) (fit j))
   by_cases e:j=i
   · rw [e]
     change actualRow a i+(if i=i then a.gap+1 else 0)+actualCol a (q i)≤b.fare i (q i)
     rw [if_pos rfl]
     omega
   · simpa only [newRow,if_neg e,add_zero] using h
 have genuine:=actualIncome b honest q orig old fit extra validIncome
 apply original_funded q (b.den*64) honest.positive (numbered b.wage) b.rent newChair newRow (fun _=>0) (money b extra)
 · intro j
   have h:=payAt j
   rw [honest.farePhysical j (q j) (orig j)] at h
   rw [truePay];unfold newChair;omega
 · intro d hd
   rw [add_zero,bank_is_measured b.domain b.den b.wage d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q]
   exact genuine d hd
 · simp
 · have totalPay:=of_decide_eq_true total
   have raised:(∑j:Cell,newRow j)=(∑j:Cell,actualRow a j)+(a.gap+1):=by
    simp [newRow,Finset.sum_add_distrib]
   simp only [newChair,Finset.sum_sub_distrib,raised]
   linarith
def exactSweep (b:Tariff)(old fresh:Nat)(extras:List Earned)(duals:List DirectPayroll):Bool:=
 extras.all (authenticDividend b old) && duals.all (fun a=>canPayChairs b old a && budgetBalanced b extras a) &&
 (List.finRange 64).all fun i=>(live b old i).all fun s=>
   (b.menu fresh i).testBit s.val || duals.any fun a=>decide (a.gap < b.fare i s-actualRow a i-actualCol a s)
theorem honestSweep (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old fresh:Nat)(fit:∀i,q i∈live b old i)
 (high:550468 < Del8.original q)(extras:List Earned)(duals:List DirectPayroll)(ok:exactSweep b old fresh extras duals=true):
 ∀i,q i∈live b fresh i:=by
 obtain ⟨hb,routes⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨income,rt⟩:=Bool.and_eq_true_iff.mp hb
 intro i
 have x:=List.all_eq_true.mp (List.all_eq_true.mp routes i (List.mem_finRange _)) (q i) (fit i)
 obtain yes|no:=Bool.or_eq_true_iff.mp x
 · exact List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
 · obtain ⟨a,ma,moneyEnough⟩:=List.any_eq_true.mp no
   obtain ⟨aff,total⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rt a ma)
   exact ((not_le_of_gt high) (noOverdraft b honest q orig old fit extras income a aff total i (of_decide_eq_true moneyEnough))).elim
end Grid.Sheet.FourCorner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
def sweepWithIndependentIncomes (b:Tariff)(old fresh:Nat)(extras:List Earned)(duals:List DirectPayroll):Bool:=
 duals.all (fun a=>canPayChairs b old a && budgetBalanced b extras a) &&
 (List.finRange 64).all fun i=>(live b old i).all fun s=>
   (b.menu fresh i).testBit s.val || duals.any fun a=>decide (a.gap < b.fare i s-actualRow a i-actualCol a s)
end Grid.Sheet.FourCorner.CompactInvoice
end
section
namespace Grid.Sheet.FourCorner.SparseChairBytes
open Grid
def B0:Array (List Nat):=#[[],[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2],[3],[0,3],[1,3],[0,1,3],[2,3],[0,2,3],[1,2,3],[0,1,2,3]]
def B1:Array (List Nat):=#[[4],[0,4],[1,4],[0,1,4],[2,4],[0,2,4],[1,2,4],[0,1,2,4],[3,4],[0,3,4],[1,3,4],[0,1,3,4],[2,3,4],[0,2,3,4],[1,2,3,4],[0,1,2,3,4]]
def B2:Array (List Nat):=#[[5],[0,5],[1,5],[0,1,5],[2,5],[0,2,5],[1,2,5],[0,1,2,5],[3,5],[0,3,5],[1,3,5],[0,1,3,5],[2,3,5],[0,2,3,5],[1,2,3,5],[0,1,2,3,5]]
def B3:Array (List Nat):=#[[4,5],[0,4,5],[1,4,5],[0,1,4,5],[2,4,5],[0,2,4,5],[1,2,4,5],[0,1,2,4,5],[3,4,5],[0,3,4,5],[1,3,4,5],[0,1,3,4,5],[2,3,4,5],[0,2,3,4,5],[1,2,3,4,5],[0,1,2,3,4,5]]
def B4:Array (List Nat):=#[[6],[0,6],[1,6],[0,1,6],[2,6],[0,2,6],[1,2,6],[0,1,2,6],[3,6],[0,3,6],[1,3,6],[0,1,3,6],[2,3,6],[0,2,3,6],[1,2,3,6],[0,1,2,3,6]]
def B5:Array (List Nat):=#[[4,6],[0,4,6],[1,4,6],[0,1,4,6],[2,4,6],[0,2,4,6],[1,2,4,6],[0,1,2,4,6],[3,4,6],[0,3,4,6],[1,3,4,6],[0,1,3,4,6],[2,3,4,6],[0,2,3,4,6],[1,2,3,4,6],[0,1,2,3,4,6]]
def B6:Array (List Nat):=#[[5,6],[0,5,6],[1,5,6],[0,1,5,6],[2,5,6],[0,2,5,6],[1,2,5,6],[0,1,2,5,6],[3,5,6],[0,3,5,6],[1,3,5,6],[0,1,3,5,6],[2,3,5,6],[0,2,3,5,6],[1,2,3,5,6],[0,1,2,3,5,6]]
def B7:Array (List Nat):=#[[4,5,6],[0,4,5,6],[1,4,5,6],[0,1,4,5,6],[2,4,5,6],[0,2,4,5,6],[1,2,4,5,6],[0,1,2,4,5,6],[3,4,5,6],[0,3,4,5,6],[1,3,4,5,6],[0,1,3,4,5,6],[2,3,4,5,6],[0,2,3,4,5,6],[1,2,3,4,5,6],[0,1,2,3,4,5,6]]
def B8:Array (List Nat):=#[[7],[0,7],[1,7],[0,1,7],[2,7],[0,2,7],[1,2,7],[0,1,2,7],[3,7],[0,3,7],[1,3,7],[0,1,3,7],[2,3,7],[0,2,3,7],[1,2,3,7],[0,1,2,3,7]]
def B9:Array (List Nat):=#[[4,7],[0,4,7],[1,4,7],[0,1,4,7],[2,4,7],[0,2,4,7],[1,2,4,7],[0,1,2,4,7],[3,4,7],[0,3,4,7],[1,3,4,7],[0,1,3,4,7],[2,3,4,7],[0,2,3,4,7],[1,2,3,4,7],[0,1,2,3,4,7]]
def B10:Array (List Nat):=#[[5,7],[0,5,7],[1,5,7],[0,1,5,7],[2,5,7],[0,2,5,7],[1,2,5,7],[0,1,2,5,7],[3,5,7],[0,3,5,7],[1,3,5,7],[0,1,3,5,7],[2,3,5,7],[0,2,3,5,7],[1,2,3,5,7],[0,1,2,3,5,7]]
def B11:Array (List Nat):=#[[4,5,7],[0,4,5,7],[1,4,5,7],[0,1,4,5,7],[2,4,5,7],[0,2,4,5,7],[1,2,4,5,7],[0,1,2,4,5,7],[3,4,5,7],[0,3,4,5,7],[1,3,4,5,7],[0,1,3,4,5,7],[2,3,4,5,7],[0,2,3,4,5,7],[1,2,3,4,5,7],[0,1,2,3,4,5,7]]
def B12:Array (List Nat):=#[[6,7],[0,6,7],[1,6,7],[0,1,6,7],[2,6,7],[0,2,6,7],[1,2,6,7],[0,1,2,6,7],[3,6,7],[0,3,6,7],[1,3,6,7],[0,1,3,6,7],[2,3,6,7],[0,2,3,6,7],[1,2,3,6,7],[0,1,2,3,6,7]]
def B13:Array (List Nat):=#[[4,6,7],[0,4,6,7],[1,4,6,7],[0,1,4,6,7],[2,4,6,7],[0,2,4,6,7],[1,2,4,6,7],[0,1,2,4,6,7],[3,4,6,7],[0,3,4,6,7],[1,3,4,6,7],[0,1,3,4,6,7],[2,3,4,6,7],[0,2,3,4,6,7],[1,2,3,4,6,7],[0,1,2,3,4,6,7]]
def B14:Array (List Nat):=#[[5,6,7],[0,5,6,7],[1,5,6,7],[0,1,5,6,7],[2,5,6,7],[0,2,5,6,7],[1,2,5,6,7],[0,1,2,5,6,7],[3,5,6,7],[0,3,5,6,7],[1,3,5,6,7],[0,1,3,5,6,7],[2,3,5,6,7],[0,2,3,5,6,7],[1,2,3,5,6,7],[0,1,2,3,5,6,7]]
def B15:Array (List Nat):=#[[4,5,6,7],[0,4,5,6,7],[1,4,5,6,7],[0,1,4,5,6,7],[2,4,5,6,7],[0,2,4,5,6,7],[1,2,4,5,6,7],[0,1,2,4,5,6,7],[3,4,5,6,7],[0,3,4,5,6,7],[1,3,4,5,6,7],[0,1,3,4,5,6,7],[2,3,4,5,6,7],[0,2,3,4,5,6,7],[1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7]]
def bytes:Array (Array (List Nat)):=#[B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15]
def lookup (b:Nat):List Nat:=(((bytes[b/16]?).getD #[])[b%16]?).getD []
theorem everyEnumeratedByteContainsTheGenuineSeat :
 ∀(a:Fin 256)(s:Fin 8),a.val.testBit s.val=true → s.val∈lookup a.val:=by decide +kernel
def sample (M:Nat)(j:Fin 8):Nat:=(M >>> (8*j.val))%256
def cell (j:Fin 8)(off:Nat):Cell:=⟨(8*j.val+off)%64, Nat.mod_lt _ (by decide)⟩
def test (M:Nat)(p:Cell → Bool):Bool:=(List.finRange 8).all fun j=>(lookup (sample M j)).all fun a=>p (cell j a)
theorem correct (M:Nat)(p:Cell → Bool)(ok:test M p=true)(s:Cell)(present:M.testBit s.val=true):p s=true:=by
 let j:Fin 8:=⟨s.val/8,by have :=s.isLt;omega⟩
 let w:Fin 256:=⟨sample M j,Nat.mod_lt _ (by decide)⟩
 let off:Fin 8:=⟨s.val%8,Nat.mod_lt _ (by decide)⟩
 have coord:8*j.val+off.val=s.val:=by dsimp [j,off];omega
 have bit:w.val.testBit off.val=true:=by
   change ((M >>> (8*j.val)) % 2^8).testBit off.val=true
   rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
   simpa [off.isLt,coord,Nat.add_comm] using present
 have h:=everyEnumeratedByteContainsTheGenuineSeat w off bit
 have g:=List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) off.val h
 have addr:cell j off.val=s:=by apply Fin.ext; change (8*j.val+off.val)%64=s.val;rw [coord,Nat.mod_eq_of_lt s.isLt]
 rwa [addr] at g
end Grid.Sheet.FourCorner.SparseChairBytes
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
def onlyOccupiedRow (b:Tariff)(old:Nat)(a:DirectPayroll):Bool:=(List.finRange 64).all fun i=>
 SparseChairBytes.test (b.menu old i) (fun s=>decide (actualRow a i+actualCol a s ≤ b.fare i s))
theorem originalFees (b:Tariff)(old:Nat)(a:DirectPayroll)(v:onlyOccupiedRow b old a=true):canPayChairs b old a=true:=by
 apply List.all_eq_true.mpr
 intro i hi
 apply List.all_eq_true.mpr
 intro s hs
 exact SparseChairBytes.correct _ _ (List.all_eq_true.mp v i hi) s (List.mem_filter.mp hs).2
def auditedWages (b:Tariff)(old fresh:Nat)(xs:List Earned)(ps:List DirectPayroll):Bool:=
 ps.all (fun a=>onlyOccupiedRow b old a && budgetBalanced b xs a) &&
 (List.finRange 64).all fun i=>SparseChairBytes.test (b.menu old i) fun s=>
   (b.menu fresh i).testBit s.val || ps.any fun a=>decide (a.gap < b.fare i s-actualRow a i-actualCol a s)
theorem honorsAllPhysicalPlacements (b:Tariff)(old fresh:Nat)(xs:List Earned)(ps:List DirectPayroll)
 (v:auditedWages b old fresh xs ps=true):sweepWithIndependentIncomes b old fresh xs ps=true:=by
 obtain ⟨first,routes⟩:=Bool.and_eq_true_iff.mp v
 apply Bool.and_eq_true_iff.mpr
 constructor
 · apply List.all_eq_true.mpr
   intro a ha
   obtain ⟨f,c⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp first a ha)
   exact Bool.and_eq_true_iff.mpr ⟨originalFees b old a f,c⟩
 · apply List.all_eq_true.mpr
   intro i hi
   apply List.all_eq_true.mpr
   intro s hs
   exact SparseChairBytes.correct _ _ (List.all_eq_true.mp routes i hi) s (List.mem_filter.mp hs).2
end Grid.Sheet.FourCorner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
theorem genuineEasyShare (b:Tariff)(old fresh:Nat)(extras:List Earned)(duals:List DirectPayroll)
 (dividend:extras.all (authenticDividend b old)=true)(income:auditedWages b old fresh extras duals=true) :
 exactSweep b old fresh extras duals=true:=by
 obtain ⟨hb,routes⟩:=Bool.and_eq_true_iff.mp (honorsAllPhysicalPlacements b old fresh extras duals income)
 exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dividend,hb⟩,routes⟩
end Grid.Sheet.FourCorner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.FourCorner.CompactInvoice
open Grid
def positiveExpenses (b:Tariff)(old:Nat)(a:DirectPayroll):Bool:=(List.finRange 64).all fun i=>
 let base:=actualRow a i
 SparseChairBytes.test (b.menu old i) fun s=>
   let p:=base+actualCol a s
   decide (p≤0) || decide (p≤b.fare i s)
theorem genuineExpenses (b:Tariff)(honest:Grounded b)(old:Nat)(a:DirectPayroll)(v:positiveExpenses b old a=true):canPayChairs b old a=true:=by
 apply List.all_eq_true.mpr
 intro i hi
 apply List.all_eq_true.mpr
 intro s hs
 have use:=SparseChairBytes.correct _ _ (List.all_eq_true.mp v i hi) s (List.mem_filter.mp hs).2
 obtain small|paid:=Bool.or_eq_true_iff.mp use
 · exact decide_eq_true (le_trans (of_decide_eq_true small) (honest.fareNonneg i s))
 · exact paid
def actuallyRemoved (b:Tariff)(old fresh:Nat)(i:Cell):Nat:=PackedOwnership.strip (b.menu old i) (b.menu fresh i)
def exactSparseFinancialTransfer (b:Tariff)(old fresh:Nat)(xs:List Earned)(ps:List DirectPayroll):Bool:=
 ps.all (fun a=>positiveExpenses b old a && budgetBalanced b xs a) &&
 (List.finRange 64).all fun i=>SparseChairBytes.test (actuallyRemoved b old fresh i) fun s=>
 ps.any fun a=>decide (a.gap < b.fare i s-actualRow a i-actualCol a s)
theorem noNegativeChargeIsNeeded (b:Tariff)(honest:Grounded b)(old fresh:Nat)(xs:List Earned)(ps:List DirectPayroll)
 (v:exactSparseFinancialTransfer b old fresh xs ps=true)(realIncome:xs.all (authenticDividend b old)=true):
 exactSweep b old fresh xs ps=true:=by
 obtain ⟨fee,move⟩:=Bool.and_eq_true_iff.mp v
 apply Bool.and_eq_true_iff.mpr
 constructor
 · apply Bool.and_eq_true_iff.mpr
   refine ⟨realIncome,List.all_eq_true.mpr ?_⟩
   intro a ha
   obtain ⟨e,g⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp fee a ha)
   exact Bool.and_eq_true_iff.mpr ⟨genuineExpenses b honest old a e,g⟩
 · apply List.all_eq_true.mpr
   intro i hi
   apply List.all_eq_true.mpr
   intro s hs
   cases e:(b.menu fresh i).testBit s.val with
   | true=>simp [e]
   | false=>
     have lost:(actuallyRemoved b old fresh i).testBit s.val=true:=PackedOwnership.stripRetains _ _ _ (List.mem_filter.mp hs).2 e
     have enough:=SparseChairBytes.correct _ _ (List.all_eq_true.mp move i hi) s lost
     simpa only [e,Bool.false_or] using enough
end Grid.Sheet.FourCorner.CompactInvoice
end
section
namespace Grid.Sheet.FourCorner.CompactInvoice.Actual94
open Grid
def actualPriceP0:Array Int:=#[(-4418),(-4275),(-4181),(-4110),(-3974),(-3650),(-3592),(-3507),(-3419),(-3393),(-3350),(-3220),(-2869),(-2866),(-2816),(-2797),(-2662),(-2562),(-2561),(-2560)]
def actualPriceP1:Array Int:=#[(-2558),(-2488),(-2487),(-2486),(-2482),(-2481),(-2441),(-2435),(-2405),(-2292),(-2238),(-2236),(-2165),(-2150),(-2139),(-2124),(-2123),(-2119),(-2113),(-2079)]
def actualPriceP2:Array Int:=#[(-2070),(-2068),(-2062),(-2058),(-2054),(-2048),(-2047),(-2013),(-1973),(-1971),(-1875),(-1874),(-1868),(-1836),(-1835),(-1796),(-1794),(-1772),(-1681),(-1650)]
def actualPriceP3:Array Int:=#[(-1648),(-1640),(-1639),(-1638),(-1636),(-1635),(-1634),(-1632),(-1629),(-1605),(-1603),(-1601),(-1600),(-1599),(-1598),(-1597),(-1596),(-1595),(-1594),(-1593)]
def actualPriceP4:Array Int:=#[(-1592),(-1591),(-1552),(-1517),(-1472),(-1461),(-1459),(-1452),(-1395),(-1356),(-1325),(-1324),(-1281),(-1259),(-1254),(-1221),(-1192),(-1181),(-1178),(-1173)]
def actualPriceP5:Array Int:=#[(-1171),(-1156),(-1145),(-1144),(-1143),(-1142),(-1086),(-1068),(-1025),(-1024),(-1023),(-1022),(-1021),(-1017),(-1016),(-1015),(-1014),(-1013),(-1012),(-965)]
def actualPriceP6:Array Int:=#[(-951),(-929),(-928),(-915),(-907),(-902),(-899),(-887),(-867),(-866),(-861),(-859),(-858),(-857),(-856),(-855),(-854),(-847),(-844),(-843)]
def actualPriceP7:Array Int:=#[(-842),(-841),(-840),(-832),(-824),(-822),(-796),(-795),(-793),(-784),(-768),(-760),(-759),(-758),(-757),(-756),(-755),(-754),(-752),(-747)]
def actualPriceP8:Array Int:=#[(-746),(-745),(-744),(-743),(-738),(-737),(-736),(-735),(-730),(-705),(-704),(-702),(-701),(-700),(-699),(-698),(-697),(-696),(-694),(-690)]
def actualPriceP9:Array Int:=#[(-689),(-688),(-687),(-686),(-685),(-683),(-682),(-681),(-679),(-665),(-661),(-656),(-617),(-616),(-615),(-614),(-612),(-611),(-600),(-590)]
def actualPriceP10:Array Int:=#[(-588),(-583),(-557),(-556),(-555),(-554),(-552),(-551),(-533),(-515),(-514),(-513),(-512),(-510),(-507),(-506),(-505),(-504),(-501),(-499)]
def actualPriceP11:Array Int:=#[(-498),(-497),(-496),(-467),(-464),(-462),(-460),(-457),(-438),(-437),(-436),(-434),(-431),(-430),(-429),(-428),(-427),(-426),(-425),(-424)]
def actualPriceP12:Array Int:=#[(-423),(-422),(-420),(-419),(-417),(-408),(-401),(-400),(-399),(-398),(-397),(-395),(-393),(-390),(-389),(-368),(-365),(-359),(-351),(-350)]
def actualPriceP13:Array Int:=#[(-349),(-348),(-336),(-332),(-330),(-318),(-288),(-284),(-283),(-277),(-273),(-269),(-266),(-262),(-259),(-256),(-250),(-248),(-247),(-246)]
def actualPriceP14:Array Int:=#[(-245),(-244),(-242),(-238),(-215),(-205),(-201),(-200),(-184),(-183),(-180),(-179),(-176),(-173),(-165),(-144),(-125),(-105),(-104),(-100)]
def actualPriceP15:Array Int:=#[(-99),(-98),(-97),(-96),(-95),(-94),(-92),(-91),(-90),(-89),(-88),(-87),(-86),(-85),(-84),(-83),(-70),(-68),(-59),(-43)]
def actualPriceP16:Array Int:=#[(-40),(-36),(-34),(-14),(-13),(-12),(-11),(-10),(-9),(-8),(-7),(-4),(-3),(-2),(-1),0,1,2,3,4]
def actualPriceP17:Array Int:=#[5,7,8,9,10,11,12,13,14,18,34,40,43,61,68,70,83,84,85,86]
def actualPriceP18:Array Int:=#[87,88,89,90,91,92,94,95,96,97,98,99,100,104,105,125,146,165,173,176]
def actualPriceP19:Array Int:=#[179,180,182,183,184,201,206,215,240,242,244,245,246,247,248,250,262,266,268,269]
def actualPriceP20:Array Int:=#[270,275,278,283,284,318,330,332,336,337,348,349,350,351,359,364,365,370,389,390]
def actualPriceP21:Array Int:=#[391,393,395,397,398,399,400,401,402,408,419,420,421,422,423,425,426,427,428,429]
def actualPriceP22:Array Int:=#[430,431,432,434,436,437,438,439,440,442,443,446,457,460,462,464,467,468,497,498]
def actualPriceP23:Array Int:=#[499,501,504,505,506,507,508,510,512,513,515,534,551,552,554,555,556,557,558,581]
def actualPriceP24:Array Int:=#[583,588,590,606,611,612,614,615,616,617,618,620,656,661,662,663,665,666,679,681]
def actualPriceP25:Array Int:=#[682,683,685,686,687,688,689,690,694,696,697,698,699,700,701,702,704,705,706,730]
def actualPriceP26:Array Int:=#[735,736,737,738,739,743,744,746,747,748,754,755,756,757,758,759,760,761,768,771]
def actualPriceP27:Array Int:=#[784,794,795,796,797,802,822,823,824,832,834,841,842,843,844,847,854,855,856,857]
def actualPriceP28:Array Int:=#[858,859,860,861,866,867,888,899,902,904,907,915,928,929,930,950,951,960,965,968]
def actualPriceP29:Array Int:=#[1012,1013,1014,1015,1016,1017,1021,1022,1023,1024,1025,1066,1068,1086,1088,1112,1124,1142,1143,1144]
def actualPriceP30:Array Int:=#[1146,1156,1173,1178,1182,1183,1192,1193,1194,1207,1221,1246,1254,1255,1259,1260,1261,1281,1324,1325]
def actualPriceP31:Array Int:=#[1328,1356,1413,1414,1453,1459,1461,1467,1473,1484,1499,1517,1552,1592,1593,1594,1595,1596,1597,1598]
def actualPriceP32:Array Int:=#[1599,1600,1601,1603,1605,1608,1629,1632,1634,1636,1637,1638,1639,1640,1652,1681,1682,1772,1794,1796]
def actualPriceP33:Array Int:=#[1835,1836,1837,1841,1868,1874,1875,1903,1971,1973,2013,2015,2045,2048,2054,2055,2060,2062,2063,2065]
def actualPriceP34:Array Int:=#[2070,2079,2113,2114,2115,2117,2125,2126,2139,2150,2165,2236,2238,2292,2293,2294,2375,2405,2435,2436]
def actualPriceP35:Array Int:=#[2441,2481,2482,2483,2486,2487,2488,2489,2490,2494,2526,2558,2559,2560,2561,2562,2563,2565,2595,2662]
def actualPriceP36:Array Int:=#[2663,2665,2669,2797,2798,2816,2817,2866,2869,3063,3220,3221,3350,3393,3419,3507,3592,3650,3974,3976]
def actualPriceP37:Array Int:=#[4110,4181,4275,4418]
def actualPriceG0:Array (Array Int):=#[actualPriceP0,actualPriceP1,actualPriceP2,actualPriceP3,actualPriceP4,actualPriceP5,actualPriceP6,actualPriceP7,actualPriceP8,actualPriceP9,actualPriceP10,actualPriceP11,actualPriceP12,actualPriceP13,actualPriceP14,actualPriceP15,actualPriceP16,actualPriceP17,actualPriceP18,actualPriceP19]
def actualPriceG1:Array (Array Int):=#[actualPriceP20,actualPriceP21,actualPriceP22,actualPriceP23,actualPriceP24,actualPriceP25,actualPriceP26,actualPriceP27,actualPriceP28,actualPriceP29,actualPriceP30,actualPriceP31,actualPriceP32,actualPriceP33,actualPriceP34,actualPriceP35,actualPriceP36,actualPriceP37]
def actualPriceAll:Array (Array (Array Int)):=#[actualPriceG0,actualPriceG1]
def actualPriceRead (i:Nat):Int:=(((actualPriceAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev actualPrice:Nat→Int:=actualPriceRead
def changedSeatsP0:Array Nat:=#[8192,67108864,0x20000020000,0x810000800004,0x810101000000,0x2000000000000,0x20000040a8800,0xc004242021000,0x40000000810040,0x40800000000000,0x100106100324a00,0x144006702300820,0x144006703300320,0x14e0867833042a0,0x800c08080822200,0x8a0828820000000,0x100081818181021c,0x1004c08181422408,0x180080010180021c,0x1804410100420400]
def changedSeatsP1:Array Nat:=#[0x1824420181422608,0x1824c08181422618,0x188080818181021c,0x188281818181023c,0x1c24418181c3261c,0x1c8a65c3c3a72a3c,0x2000800001000000,0x2400810000800000,0x3ce6438181c3663e,0x4000000084000800,0x4148180402004a80,0x4480810000810106,0x48a092882c8ae900,0x48a88a882c9a6900,0x48a89a88a88a2800,0x8000000080000000,0x800008008c004000,0x8004080002004300,0x8008080000204220,0x8008080082200000]
def changedSeatsP2:Array Nat:=#[0x800a080082204800,0x804a086582204a80,0x810c086302204200,0x814a18048230c3a0,0x814e0867833042a0,0xa204280252004240,0xa34b3865d23acfd8,0xc00a080080104800,0xc08210008c0a8800,0xc14a18048232ca80,0xc14e1867873ae3a0,0xc1800000000080c1,0xc8a09288a88aaa00,0xc8a09288ac8a2800,0xc8a29288ac8aa800,0xc8a29288ac8aa810,0xc8a29288ac8ae800,0xc8a29288ac8ae880,0xc8aa9a88a88ae800,0xc8aa9a88ac9ae800]
def changedSeatsP3:Array Nat:=#[0xc8aa9a88ac9ae910,0xc8aa9a88acaaea80,0xc8aa9a88acbae880,0xc8aa9a88aebae800,0xc8aa9a88afbae880,0xc8ea9a8caebaeba0,0xc9aa9a88ac8aaa00,0xc9e0928caebae980,0xc9e2928caebaeb90,0xc9ea9a8cadbaea00,0xc9ea9a8caebaea20,0xc9ea9a8caebaea80,0xc9ea9a8caebaeaa0,0xc9ea9a8caebaeba0,0xc9ea9a8caebaebb8,0xc9ea9a8cafbaea00,0xc9ea9a8cafbaeaa0,0xc9ea9a8cafbaeaa8,0xc9ea9a8cafbaeba0,0xc9ea9aacafbaebb0]
def changedSeatsP4:Array Nat:=#[0xc9ea9accadbafba8,0xc9ee9aefafbaeba0,0xc9ee9aefafbaeba8,0xc9ee9aefafbceba0,0xc9eebaeffffaffb8,0xe74182808080c1ef,0xe78180000081c1e3,0xe7c180000081c1e3,0xe7c181000021c1e7,0xe7c302000000c3e3,0xe7c381000000c3f7,0xe7c381000080c3c7,0xe7c381000081c1e7,0xe7c381008081c3e7,0xe7c381808081c1ff,0xe7c3838080a1c1ef,0xe7e381818081c1ff,0xebefba8effbeeef8,0xebefbaefffbffff8,0xef8300000081c1e3]
def changedSeatsP5:Array Nat:=#[0xefc381000081c3ef,0xefc381010081c3f7,0xefc381808081c3ef,0xf7c383818181c7ff,0xffc381818181c3ff,0xffc381818181c7ef,0xffc381818181c7ff,0xffc381818381c7ff,0xffc3818183a3c7ff,0xffc382818101c1f3,0xffc383010181c3ff,0xffc383818181e3ff,0xffc383818381c3ff,0xffc383818381c7ff,0xffc3c38181e1e7ff,0xffcbe5c3c3a7efff,0xffe381818181c3ef,0xffe381818181c7ff,0xffe381818181e3ff,0xffe381818181ebff]
def changedSeatsP6:Array Nat:=#[0xffe383818181c7ff,0xffe383818181e3ff,0xffe7838180a1ebff,0xffe7c38181c3e7ff,0xffe7c38183c3e7ff,0xffe7e3e1e3e3efff,0xfff7438181c3f7ff,0xffffe7e3c3e7ffff]
def changedSeatsG0:Array (Array Nat):=#[changedSeatsP0,changedSeatsP1,changedSeatsP2,changedSeatsP3,changedSeatsP4,changedSeatsP5,changedSeatsP6]
def changedSeatsAll:Array (Array (Array Nat)):=#[changedSeatsG0]
def changedSeatsRead (i:Nat):Nat:=(((changedSeatsAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev changedSeats:Nat→Nat:=changedSeatsRead
def parentOffsetMaskP0:Array Nat:=#[0xac35a18886682ee8c0843b16807b62a404e04f004d89b830613105fa20209503440cf86382300bb03fc124014c1a803f81a806200000,0xc865e3d08c5877997402612b9000a5700004adc03414b804727700664de003c99c02e128063a2390bd443011207dc1f30ed843f1c007,0x249e44c7939896fa650f3c4af1d2c9424cad23c87da33945143f27e48323d3cfd074b9f191313d021d87583d28e2074c9b5032e34905,0x14cb85f9d8ecf60b0d1e7b5f228a2b944e516ecc862d618a35aa37bcb1e54f95d0a6c2af10375481fdca525d11424741a82932f4fc25,0x46f4e9dd1e1cda2bb41ada7513f72e747c8dce124ab93a08d71331aedfe5cd5bb0b51b7522746ca3496d546671a34899338108e66730,0xc123455023f4a51c7dada38f959f11ac3d3a2cc778c4822ce86d23f90883d4a06c7753fd15487d92912fae4c75f4c94c3df192c7a931,0x934e64772970b9b5239690a3a415345463b6838aa1cf894d59da484338a8e8e70d8d1ce0b0a39bf5feb33a3d325ec775caca7c993759,0x1184e0093084037dff8049bdd00477b6f5e6ee00275ca807bb6d00a368a015ecc5adad8f3569afe388d5bc6f5eb28b9ad5b96f0a952e,0xb3a0cfc833c9f746693cc7cb278479610c8f2ba111e564404ca8854f945081f268016e468013c8400558ee008f1d607d6283dd0c2b7a,0x17c433c6b87801470a8065dfa9b7bbbf35db6f5fa66cdbe80d9a004db2601df5c1fa6ea6bee3d398e69a4b1a8f48e4416908025d1a00,0x8f916611f21cb23e41a047c7f3c8f8f6711f1dcd11e2e00]
def parentOffsetMaskG0:Array (Array Nat):=#[parentOffsetMaskP0]
def parentOffsetMaskAll:Array (Array (Array Nat)):=#[parentOffsetMaskG0]
def parentOffsetMaskRead (i:Nat):Nat:=(((parentOffsetMaskAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
def parentOffsetMask (i:Nat):Nat:=(parentOffsetMaskRead (i/16) >>> (27*(i%16)))%2^27
def newValueP0:Array Nat:=#[0x50cb051caf2c43152cb152cac2ccae51cb352d6c,0x8dcae2ccb32b9458dd452d0af2b0b38dcac2b0b1,0x2b8b42b8b52b0b32bd478dd472ccac8dcb62ccb3,0x7edff7e87e7e602802027fdfb1f8ae2d9448dd44,0x802024cd58801fd7ed53561fb809f8a71fb5715a,0x7ed5c56dfb7fc7e7f9fb54d587ee008095a54d58,0x5394e5394e5394e1f9f880200809fd1f87e7e9fd,0x5394e53a8e5399967d4e5394e5394e5454e5394e,0x5394e6594e5394e5394e539985394e5394e5394e,0x54150541505410854150541505415041950a3ab8,0x541505415054150541505415054150541500f150,0x5395093d50155504195054150541505403b54150,0x539505414f9c9505414e541505394e5414e5414e,0x591695a1675a59e545695456454166545515d550,0x542d85915054166542d85416f59d64542d854564,0x5c6d85916f591705915059ed85496e592d85c550,0x4b9015394e535384c00c4bd3b4ed3b4e13103166,0x539394ed4e535394ed2a5354c4ed365394d5393b,0x4b9394ed3b4d80c031304d94e53938031375394d,0x2b0ae90a425395053550ac14f67d535454e0880c]
def newValueP1:Array Nat:=#[0x90a4290cac9086790a42908ac90a422b2422bcad,0x80877806031dc771de021dc77962021dc772ac66,0xa95655aaa55a16ba96a51de57809ff1dc771de00,0xa9aa5a96a759568a956f596a5a96a559ea5a96a5,0xa9384e82a4e82a0a9360a82a0a93a4dc2a0a967,0x2aab22b9a0acab20a9304e1350a82a0a82a4dc2a,0x80e05080a9ac8aaac8abac8a92aeb22a6b22aeb2,0x820580e0008020810204002080e050820408020,0x60ed75aad75cdc45a2d75a1685b6595ad66b5ed7,0x4dd374d12d0356a892d75ced75a16bb5d725a2d7,0x4b13938c0d195354dd37035372400d4ed2c0340d,0x6d2c6759729c6715c1725d80d471354dd320340d,0x75a71955779c6669c5706d27195a715d2715d174,0x158563bd2f4acd11a4566d2719c570959709c5b1,0x4b456158ef3492b4b5284bc563c456159294bc68,0xa88aa3bcb22b2a22a456174564bd2b3b45615868,0x2a892a8894a8ca9342a2248a9a8892a88aaa8893,0x809fc0b20675e058161f0b2210b220815b38742c,0x4acab2acab2acab2acab282c87e048102c0b02c,0x755d5756ca755d5755d575412048120481204812]
def newValueP2:Array Nat:=#[0x755d5755d5755d5755d5755d5755d5755d5755d5,0x34cd334cd334cd334cd334dd5755d5755d5755d5,0x34cd334cd334cd334cd334cd334cd334cd334cd3,0x53a7f9f14e7513c55a4d1b4d334cd334cd334cd3,0xb914eb927d9f14eb927c9f27d53a80a027da46e4,0xb927e53a7f53ae453a7d9fae4b92e49f94e9f54e,0xc031244d12c4c130039f67d53ae453a7fb927e,0x139505244b12d635414f130030e54f540d412803,0xc031304c5404900c0353d505404a135505404b,0xb4ed3b4ed3b4ed3b52d3b4e7d00c031304d1284c,0x3e95a56d39f6d3b4e94a92d3a5683b4ed3b4e96,0x4280f03c0f0d83503c0f1300f03c0f03c460ac35,0x5399d53d9c5394e5380f03c361300f03c0f0d40f,0x6714f53d9c53d9b5394e6719c6714e541816754e,0x541025750340d046694e5399d6719c5fd4e53a63,0x5411f40d50541034115054103541505414f4154f,0x741d09267391a1a55d4040d02541055411e53d50,0x741d0742468f5d0741d0919d091a46741d28d647,0x1d07935cd78f1d07422b742467423e8d1d094a3e,0x1d55f1d0d7521131e8d735cd71c4d735cd735c74]
def newValueP3:Array Nat:=#[0x35cd735c74224d735cd71e8d7200d735c811d074,0x53d4f5394e53d4f53d4f53d4f5394e538335394f,0xa655053d4f5414f53d505415053d4f5414eab54e,0x4852d4b52d4b52d4b5374ba765995753d5054150,0x4b52d4892d4b5614b5244b52d4b52d489684b521,0x5c9726017d5c9725c92e4b52d4952d4912d4892d,0x5c97f5ed805ed7d4dd485f9725c9724e5725c972,0x271725c9725ed685c9725c9725c9725c9724f972,0xb789825c9cb789725c9826c9b260c9b789a27497,0x2649c26ade26099b7ade2749db78992709d262de,0x2008022148621685e1702098262de26ade266de,0x84a138561885a1985a1684e1285c087821284e15,0x75008022178621585c080221785e1384e1402008,0x65dcd7454e77dd1735d0731cb72d4e951d3905cc,0x55cdb41cd8540dc368dd36950360d536cd635dcf,0xa7a9ea7abba7a9ea7a9e9fa9ea7e7e9fe9ea7a74,0xbc641344e0bc2faea9ea7a9ea7a7c9f69eb3a7c,0x6c2f12c2f0bc541304b1302f5201b0bc2f0bc2f,0x5415098d505415054c5354d500bc2f0bc2f0bc2f,0x6d9515414e5394b9dd4e5394e52d4e5394f53953]
def newValueP4:Array Nat:=#[0xafabeafa81a867e55d50771dd7794f538ca32cca,0xafabeafabea0280afabeafa7eafa7e9fabeafabe,0x601812c4b1241806280afabea06bea02bea0abe,0x6018060180602e11c491244b134180601806018,0x7c1f07c1f07c5f07c157060181284b1201806018,0x2f4bdb69f07c1f07c29d7c2da7c1f07c2db7c1f0,0x2f4bd02cbd2f4bd2f54802cbd2f4bd2f4bd2f431,0x97a5e9787f9765e97a5e2765e97a272f4bd0c0bd,0x1826097a5e97a5e2791b97a5e27a5e97a5e97e5e,0x1806084e36182121806018060180602346161060,0x330cd33cce97e601806084860180601806018060,0x761d8765da774cd330ce33ccf330ce33cca338ca,0x8e2382e1922d8b9775da765d9761d976dde76dd9,0x2dcb92ea6b8e2388e0b52e6382d4b78e2392dcb8,0x8e0878e0b78e0b52e4b68e2752d6388e0ba2ea38,0x1f47d7d1f57d87d1f47d94df87e5fa1f47d9aa38,0x7d5f57dc7d1f5f4435f87ddf77e1f71f5f57d05b,0x98a6221cba8ece11f47d1f5f98b47d1f47d16c7d,0x98a629888621a6298a62212622108498a6298a62,0x1ee308b85f17c8698a6298886988842226298884]
def newValueP5:Array Nat:=#[0x7d62c8c22e8c62e8c23217c5f7185f17c5f17c5f,0x541510195117c5f8be3017c5f17c5f17c5f17c5f,0x542e05414e53d50541505354e77d4e5394e54150,0x52945515445254451145521485140251d4a51549,0x5655a56945515475194652547515465294a51949,0x5595856d5957159565565555ab95555595855d5a,0xad6b5ad6b5ad6935695b5615a5695a5595655d55,0xad682ad6b5ad684adeb5ad6b5a098bad67f9feb5,0x741d11c260741dadab5ad685ad684ad682ab2b5,0x4501d0741d0744a1144b1141d1241d0741d0741d,0xaa6a9aa6a9adeb60741d124450dc1d0741d0741d,0x9e7eaa6a9aa6a9aa67eaa6a9aa67eaa6a9aa6a9,0x12c2709c4b09c2709c4d12c2709c2709c2709c27,0x430e242d0b540e0508df37d4e4fd4e4f42709c27,0x725c56519464d625415071ce33895042d515410b,0x7b1ec5e5ec7b0845414f715605799454194721c5,0x7b1ec7b1ec215eca6dec7b1ec20dec7b1ec7b1ec,0x2fcbf2fe2f2fcbf498bf2fcbf2fe308c4bf2fc83,0xab2aaaaaaaaaaaaaaa922fcbf2fcbf2fcbf8c4bf,0xabaafaaaaaabaaaaaaaaaa2abaaaaaaa98baaa79]
def newValueP6:Array Nat:=#[0xe026098260982608c2609aacaaaaaa6aaaaa2aa,0x982609914098260982614025144280982409826,0x310c0308c330cc1312abab026098260a43209826,0x7a5ea54c95308c031141300c5314c2310c554cc0,0x795e57914c79de77a1e7535e5791d9791e5799e8,0x88ca588a22294a429ee55414e53802539e9871eb,0x374a888a22888a637a2288a2229222290a488a22,0x2460b81d9172891374dd888a5888a6888dc43a22,0x244912460b8260c825cb72891246088289124491,0x495219b94e50091245cb82e0a24491245ca246a0,0x4e12048120481104e52043d0f481204812048120,0x48111481104e1204812044120481384e92044538,0x6015060180601806019063580601804852048112,0x6018059d806018f6319057d8c6356659d8e60180,0x6d9b56d580601806317a60180601806016759d80,0x6ddb56d5b56d98b6d5b66d9b56d5b56d5b56d5b9,0x6d9b56d5b96d5b66d5b76e1b56d5b76d5b56d5b6,0x3acec3b0ec3b0ec3b0ec3b0ec3b0ec3aceb3b0ec,0x3ace83b0ec3b0ec3b0ec3b0ec3b0ec3aceb3b15f,0x69da86a1a769da769da769dab6a1a769cec3b0ec]
def newValueP7:Array Nat:=#[0x69da96a9a769da969da769da86a5a769da76a18b,0x3e8fa3e8fa3e8fa3e4f93e8fa6a1a769dab69da8,0x3e9143e8fa3e8fa3e8f93e4fa3e4fa3e8fa3e8fa,0x7b5ed7c1a96a1b76d8fa3e8fa3e4f63e8fa3e8fa,0x7b5ed7b5ee7b5ed7b45a365ed15def7b5ed7b5ed,0x2f8bd2f9272f8be7bded7b5ed7b4ff5e1ed7b4c6,0x2f9ce2f8be2f8be9b1e39c0be684be2f8be2f8be,0x6b9ae6b9ae6b9ae53dae6b8be2f8be2f8be2f8be,0x6b9ae6e5ae6b9ae6cdaf6b9ae6b9b26b9af6c1ae,0x3ccf33ccf33a4f33cdb06b9ae6b9ae6cdae6e5ba,0x3ccf33ccf23b8f357cee3ccea3ccf33ccf33ccf3,0x689a2689a2688f33ccf33c0f33ccf33ccf33ccf3,0x689a2699a3689a2689a562da268da4689a2689a2,0x3dcfe3f9a4689a2689a2699a26adac689a26ada2,0x3f4fb3f8fb3f8f83f8fe3f8fe3f8fe3f8fe3f8fe,0x7bcfe3f8fe3f0fe3f8fe3f8fe3f9143f8fe3f8fe,0xb8ae2b8ae29f2e2b8e7db8ae253da3691af6c1ee,0x10581284b12c049fae2b8ae29fee29fee2b8ae2,0x104c0100401004010045404d138040100401004,0x96a5a96899968992665a9687c26a5a9698226804]
def newValueP8:Array Nat:=#[0x18c6326e5a9689c9689b96a5a26e5a96a5a26c9b,0x8e86318d1d85a1485e148506318c6318c6318e15,0x54551548425495118c6318e1684e1418c6385063,0x5354f5314d5354e54d51545525454e5395153953,0xa1e87a1e87a1e87a1e87a1d4da214c5354d5394d,0x10c4210c43a2a87a1e87a1e89a1e87a1e87a1e8a,0x1404310c4310c4310c431004113c4310c4310c43,0x8360f83e0d8360d8420d8361083a0f7504310c43,0x83e0d83e678360d83e0d8360d83e118360d8360f,0x28c9f28ca328ca3280a0284a328e118360d8360d,0x28ca328ca328ca328c9f280a02855f280a0288a3,0x9eebdaf6bdaf6bdafebdaf4a328ca3280a328ca3,0x64190644f064199eabdaf6bdaf6bdb66bdaf6bd,0x8a91a06419064190641913c19064190644f06419,0x99a29a426699a6689e6689e2999a688a62a99a66,0x1745da3e6699a2a99a2999a278a266a5e2799a66,0x22c8b2308b1743a1745d6148a1745d174f42348e,0x896251745d1748d2285d1745d0e85d22c5d1748c,0x89625896258966f8962589665896258962589626,0x23c5e23c8f23c8f1788f23c8f23c8f9708f23e64]
def newValueP9:Array Nat:=#[0x61ae17859561edfb8586259862588f23c8f23c8f,0xb86e125896b85862589662ae17898861c96b8587,0x46082015898cee161ae161ae16189661ee161987,0x4611686a1a4540501e1a869190140531cc846519,0x14050151945e1a869090151986a1a4651946119,0x6f1bc6f1bc6f5bc6f1bc6f1bc6f0050140546519,0x985bc6f1be6f1bc6f1bc6f5bc6f1bc6f9bc6f1be,0x398e6398e6398e6398e66fdbc6f1bc6f1bc6f1bd,0x398e6394e6398e6398e6390e6398e6398e6398e6,0xa864496dbc708e6398e6398e6398e6398e6398e6,0x91248b56d5b5645b5645912d5b5678b5ad5b5644,0x3a47b56d5912d5912d591245b56d5916d5b56d5,0x1d8751cc720380e1880e0380e0380e1d8761d40e,0x380e1d8760380e0380e03852038760b4761d875,0x8fdbe6f9be6f94e5394eb9d5054150001505400e,0x6f9be6f9be6f9be6f9bf6f9be6f9be6fdbe6f9be,0x705be6f9be6f9be6f9c06f9be6f9bf6f9be6f9be,0x390e4390e4390e4390e4390e4390e4390e4390e4,0x390e4390e4390e4390e4390e4390e4390e4390e4,0x548d4350d4351505415004dbe70ce4390e4390e4]
def newValueP10:Array Nat:=#[0x541d4392c9b25d47514d539d4751d454c13544d4,0x6f9be6f9be6f9be54ce4390e439152390e439150,0x53d5653d5552d4f53d4d5495355150545516f9be,0x2f06e1b6dd1b46cb74bb1b06dad2dd1b09353d56,0xb746cb746cb746c1b6dd1b06db76ddb746c1c2dd,0x92e4a0241e93809025f27ce1e93a4d6b4091bcf5,0x264e938090240993a4c9380993a4e93a4d93a4d,0xb9ee7b9ee7b9e46b9ee79b651916e6b9d4f02409,0x53c0000476000000005911000a1ae7b9ee7b9e44,0x3915254150750e40000000000000001d8741a800,0xb706eb70bbb72dc2e478acedc1b54f559be6f953,0x7c0a029f37d6500286d1aedcb72dcb706bb72dc,0xb02c06f80a0280a9340a0280a9424002a4d9300a,0xb02c0b02c0b06c0b02c1b02c0b02c0b06c0b02c0,0xb12c0b02c0b02c0b02c2b02c0b02c3b02c0b02c0,0x5c1705c1705ce405c1705c1705c1705c1705c17,0x5c1705c1705c1705c1705c1705c1505c1605c17,0xb3ecfa32989a5be54d5154150541d43901705c17,0xb3ecfa2ed0b3ecfb3e8d79acfa328bb3ecfb3ed0,0x7010042d1b3ecfa2ecfa2ecfa2eb9b3ecfa32cf]
def newValueP11:Array Nat:=#[0xfc3e0fc3d04042040101701004010040100d03f,0xaf010040100fc3e0401004010040c3040100fc10,0xb1ec7b1ec8b1ec7b1ec7a36c7b1ec7b22c7b1eb1,0x50140681205014b2ac7b1ec7b1ecbb2ac7b1ecc,0x50140501405014044140fc14050140501405014,0x5394d5495086d515415154550398140501408414,0x5f1bc398e648d2348ce648d2339ce73994f48dbc,0x556c7b36cfb49bc5f14e5f1bc6f1bc6ed7c5f17c,0x14f55ac0b154f5554f]
def newValueG0:Array (Array Nat):=#[newValueP0,newValueP1,newValueP2,newValueP3,newValueP4,newValueP5,newValueP6,newValueP7,newValueP8,newValueP9,newValueP10,newValueP11]
def newValueAll:Array (Array (Array Nat)):=#[newValueG0]
def newValueRead (i:Nat):Nat:=(((newValueAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
def newValue (i:Nat):Nat:=(newValueRead (i/16) >>> (10*(i%16)))%2^10
def presentBefore (x:Nat):Nat:=
 let y:=x-((x >>> 1) &&& 0x5555555555555555)
 let z:=(y &&& 0x3333333333333333)+((y >>> 2) &&& 0x3333333333333333)
 let a:=(z+(z >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
 let b:=a+(a >>> 8)
 let c:=b+(b >>> 16)
 (c+(c >>> 32))%128
def priceOn:Nat → Nat → Nat → Int
 | 0,_,_=>0
 | fuel+1,r,s=>
   let p:=parentOffsetMask r
   let m:=changedSeats (p >>> 20)
   if m.testBit s then actualPrice (newValue (((p >>> 8)%2^12)+(presentBefore (m%2^s))))
   else if p%2^8=0 then 0 else priceOn fuel ((p%2^8)-1) s
def wage (n s:Nat):Int:=priceOn 7 n s
def whichP0:Array Nat:=#[0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,0x3e3d3c3b3a39373837363534333231302f2e2d2c2b2a29282726252423222120,0x5b5a595857565554535251504e4f4e4d4c4b494a49484746444544434241403f,0x767574737271706f6e6d6c6b6a696867636661655f64636261605f5e5b5d595c,0x91908f8e8d8c868b848a8889888786858483818281807f7e7d7c7a7b7a797877,0x98a696a5a0a49ea39ca29aa1a09f9e9d9c9b9a999897969594939192]
def whichG0:Array (Array Nat):=#[whichP0]
def whichAll:Array (Array (Array Nat)):=#[whichG0]
def whichRead (i:Nat):Nat:=(((whichAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
def which (i:Nat):Nat:=(whichRead (i/16) >>> (16*(i%16)))%2^16
def paycheck (n:Nat)(gap:Int):DirectPayroll:=
 let ids:=which n
 ⟨fun i=>wage (ids%2^8) i.val,fun s=>wage (ids >>> 8) s.val,gap⟩
end Grid.Sheet.FourCorner.CompactInvoice.Actual94
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep219
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2383,actualTree 9 3 769⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 26 (-475)]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 219)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 219 370 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 219 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 370 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 219 370 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 219 370 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep219
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep102
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1243,actualTree 9 2 539⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 15 1911]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 102)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 102 219 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 102 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 219 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 102 219 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 102 219 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep102

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep7
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 15 2866,CompactInvoice.Actual94.paycheck 44 2866]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 7)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 7 72 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 7 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 72 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 7 72 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 7 72 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep7

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep434
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨15,2090,actualTree 15 1 0⟩,⟨10,(-4017),actualTree 10 2 645⟩,⟨4,140,actualTree 4 4 648⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 19 (-63)]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 434)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 434 435 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 434 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 435 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 434 435 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 434 435 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep434
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep418
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨15,2090,actualTree 15 1 0⟩,⟨10,(-4025),actualTree 10 3 693⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 19 85,CompactInvoice.Actual94.paycheck 45 85]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 418)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 418 434 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 418 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 434 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 418 434 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 418 434 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep418

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep381
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨15,2090,actualTree 15 1 0⟩,⟨10,(-4040),actualTree 10 3 693⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 25 1883,CompactInvoice.Actual94.paycheck 14 1889]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 381)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 381 410 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 381 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 410 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 381 410 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 381 410 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep381

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep395
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨8,1629,actualTree 8 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 34 466,CompactInvoice.Actual94.paycheck 37 466,CompactInvoice.Actual94.paycheck 20 478,CompactInvoice.Actual94.paycheck 46 466,CompactInvoice.Actual94.paycheck 47 466]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 395)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 395 437 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 395 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 437 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 395 437 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 395 437 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep395
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep385
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2163,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 34 2292]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 385)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 385 386 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 385 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 386 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 385 386 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 385 386 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep385

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep409
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨8,1629,actualTree 8 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 35 466,CompactInvoice.Actual94.paycheck 38 466,CompactInvoice.Actual94.paycheck 20 478,CompactInvoice.Actual94.paycheck 48 466,CompactInvoice.Actual94.paycheck 49 466]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 409)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 409 438 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 409 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 438 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 409 438 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 409 438 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep409

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep399
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2163,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 35 2292]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 399)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 399 400 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 399 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 400 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 399 400 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 399 400 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep399
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep329
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1979,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 25 2482]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 329)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 329 332 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 329 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 332 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 329 332 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 329 332 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep329

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep270
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2381,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 31 2080]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 270)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 270 326 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 270 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 326 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 270 326 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 270 326 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep270

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep201
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2335,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 14 2132]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 201)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 201 228 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 201 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 228 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 201 228 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 201 228 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep201

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep220
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2541,actualTree 15 1 40⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 23 1515,CompactInvoice.Actual94.paycheck 39 1515]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 220)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 220 342 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 220 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 342 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 220 342 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 220 342 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep220

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep20
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1203,actualTree 9 2 539⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 20 3264,CompactInvoice.Actual94.paycheck 14 3264]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 20)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 20 57 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 20 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 57 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 20 57 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 20 57 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep20

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep59
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨10,(-4029),actualTree 10 6 788⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 18 1872]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 59)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 59 233 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 59 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 233 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 59 233 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 59 233 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep59
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep301
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨8,1629,actualTree 8 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 33 478,CompactInvoice.Actual94.paycheck 27 466,CompactInvoice.Actual94.paycheck 51 458,CompactInvoice.Actual94.paycheck 52 458]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 301)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 301 423 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 301 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 423 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 301 423 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 301 423 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep301

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep272
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2334,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 40 2113,CompactInvoice.Actual94.paycheck 50 2113]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 272)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 272 280 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 272 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 280 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 272 280 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 272 280 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep272

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep146
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2376,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 27 2079,CompactInvoice.Actual94.paycheck 14 2091]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 146)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 146 241 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 146 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 241 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 146 241 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 146 241 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep146

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep323
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 0⟩,⟨8,1629,actualTree 8 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 33 478,CompactInvoice.Actual94.paycheck 28 466,CompactInvoice.Actual94.paycheck 54 458,CompactInvoice.Actual94.paycheck 55 458]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 323)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 323 424 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 323 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 424 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 323 424 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 323 424 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep323

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep274
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2334,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 41 2113,CompactInvoice.Actual94.paycheck 53 2113]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 274)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 274 302 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 274 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 302 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 274 302 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 274 302 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep274

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep149
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2376,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 28 2079,CompactInvoice.Actual94.paycheck 14 2091]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 149)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 149 242 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 149 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 242 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 149 242 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 149 242 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep149
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep152
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨16,30444,actualTree 16 1 0⟩,⟨32,(-12077),actualTree 32 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 24 556,CompactInvoice.Actual94.paycheck 29 556,CompactInvoice.Actual94.paycheck 14 990]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 152)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 152 425 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 152 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 425 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 152 425 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 152 425 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep152

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep35
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 14 4179]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 35)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 35 36 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 35 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 36 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 35 36 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 35 36 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep35

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep47
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 2⟩,⟨15,2537,actualTree 15 1 40⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 16 16]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 47)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 47 427 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 47 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 427 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 47 427 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 47 427 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep47

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep21
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 56 3974]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 21)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 21 28 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 21 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 28 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 21 28 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 21 28 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep21

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep430
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 33⟩,⟨10,(-3772),actualTree 10 3 817⟩,⟨25,6144,actualTree 25 2 818⟩,⟨15,2090,actualTree 15 1 78⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 60 782,CompactInvoice.Actual94.paycheck 36 1304,CompactInvoice.Actual94.paycheck 42 782,CompactInvoice.Actual94.paycheck 14 1306]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 430)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 430 440 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 430 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 440 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 430 440 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 430 440 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep430

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep251
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2400,actualTree 9 1 33⟩,⟨10,(-3793),actualTree 10 5 689⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 58 1632,CompactInvoice.Actual94.paycheck 59 1632]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 251)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 251 368 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 251 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 368 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 251 368 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 251 368 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep251
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep128
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,2386,actualTree 9 4 587⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 57 2079,CompactInvoice.Actual94.paycheck 36 2079]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 128)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 128 243 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 128 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 243 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 128 243 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 128 243 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep128

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep449
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2304,actualTree 15 1 0⟩,⟨4,170,actualTree 4 8 644⟩,⟨10,(-4215),actualTree 10 2 210⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 21 (-352)]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 449)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 449 450 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 449 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 450 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 449 450 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 449 450 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep449

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep448
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2279,actualTree 15 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 21 (-155)]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 448)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 448 449 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 448 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 449 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 448 449 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 448 449 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep448

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep343
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2279,actualTree 15 1 88⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 17 545]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 343)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 343 441 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 343 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 441 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 343 441 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 343 441 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep343

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep238
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2284,actualTree 15 1 88⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 22 2013,CompactInvoice.Actual94.paycheck 30 2013,CompactInvoice.Actual94.paycheck 62 2013,CompactInvoice.Actual94.paycheck 63 2013]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 238)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 238 275 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 238 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 275 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 238 275 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 238 275 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep238

open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep188
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[⟨9,1248,actualTree 9 1 0⟩,⟨15,2238,actualTree 15 1 88⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 61 2481]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 188)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 188 236 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 188 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 236 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 188 236 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 188 236 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep188
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep166
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 32 3590]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 166)=true:=by rfl
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 166 188 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 166 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 188 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 166 188 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 166 188 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep166

namespace Grid.Sheet.FourCorner.Room38.OneSourceSweep331
open Grid CompactInvoice Room38.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 38 39 4179,CompactInvoice.directPayroll 40 41 4179,CompactInvoice.directPayroll 42 43 4179,CompactInvoice.directPayroll 44 45 4179]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 331)=true:=by decide +kernel
theorem realWages:CompactInvoice.auditedWages fastBook 331 189 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 331 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 189 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 331 189 fit high earnings payments (CompactInvoice.genuineEasyShare fastBook 331 189 earnings payments localCoin realWages)
end Grid.Sheet.FourCorner.Room38.OneSourceSweep331
end
section
namespace Grid.Sheet.FourCorner.Room38.SectionedPayEdges
open Grid
def permitted: List (Nat × Nat) := [(331,189),(7,72),(102,219),(219,370),(20,57),(201,228),(270,326),(329,332),(381,410),(418,434),(434,435),(385,386),(395,437),(399,400),(409,438),(220,342),(59,233),(35,36),(146,241),(272,280),(301,423),(149,242),(274,302),(323,424),(152,425),(21,28),(47,427),(128,243),(251,368),(430,440),(166,188),(188,236),(238,275),(343,441),(448,449),(449,450)]
end Grid.Sheet.FourCorner.Room38.SectionedPayEdges
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid
open Room38.OneSource
open Room38.SectionedPayEdges
theorem sweepsSound (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.usable fastBook.menu q permitted:=by
 intro n m mem fit
 simp only [permitted,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p
 · cases p
   exact (liveFromBits fastBook q 189).mpr (Room38.OneSourceSweep331.pass q orig ((liveFromBits fastBook q 331).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 72).mpr (Room38.OneSourceSweep7.pass q orig ((liveFromBits fastBook q 7).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 219).mpr (Room38.OneSourceSweep102.pass q orig ((liveFromBits fastBook q 102).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 370).mpr (Room38.OneSourceSweep219.pass q orig ((liveFromBits fastBook q 219).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 57).mpr (Room38.OneSourceSweep20.pass q orig ((liveFromBits fastBook q 20).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 228).mpr (Room38.OneSourceSweep201.pass q orig ((liveFromBits fastBook q 201).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 326).mpr (Room38.OneSourceSweep270.pass q orig ((liveFromBits fastBook q 270).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 332).mpr (Room38.OneSourceSweep329.pass q orig ((liveFromBits fastBook q 329).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 410).mpr (Room38.OneSourceSweep381.pass q orig ((liveFromBits fastBook q 381).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 434).mpr (Room38.OneSourceSweep418.pass q orig ((liveFromBits fastBook q 418).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 435).mpr (Room38.OneSourceSweep434.pass q orig ((liveFromBits fastBook q 434).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 386).mpr (Room38.OneSourceSweep385.pass q orig ((liveFromBits fastBook q 385).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 437).mpr (Room38.OneSourceSweep395.pass q orig ((liveFromBits fastBook q 395).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 400).mpr (Room38.OneSourceSweep399.pass q orig ((liveFromBits fastBook q 399).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 438).mpr (Room38.OneSourceSweep409.pass q orig ((liveFromBits fastBook q 409).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 342).mpr (Room38.OneSourceSweep220.pass q orig ((liveFromBits fastBook q 220).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 233).mpr (Room38.OneSourceSweep59.pass q orig ((liveFromBits fastBook q 59).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 36).mpr (Room38.OneSourceSweep35.pass q orig ((liveFromBits fastBook q 35).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 241).mpr (Room38.OneSourceSweep146.pass q orig ((liveFromBits fastBook q 146).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 280).mpr (Room38.OneSourceSweep272.pass q orig ((liveFromBits fastBook q 272).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 423).mpr (Room38.OneSourceSweep301.pass q orig ((liveFromBits fastBook q 301).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 242).mpr (Room38.OneSourceSweep149.pass q orig ((liveFromBits fastBook q 149).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 302).mpr (Room38.OneSourceSweep274.pass q orig ((liveFromBits fastBook q 274).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 424).mpr (Room38.OneSourceSweep323.pass q orig ((liveFromBits fastBook q 323).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 425).mpr (Room38.OneSourceSweep152.pass q orig ((liveFromBits fastBook q 152).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 28).mpr (Room38.OneSourceSweep21.pass q orig ((liveFromBits fastBook q 21).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 427).mpr (Room38.OneSourceSweep47.pass q orig ((liveFromBits fastBook q 47).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 243).mpr (Room38.OneSourceSweep128.pass q orig ((liveFromBits fastBook q 128).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 368).mpr (Room38.OneSourceSweep251.pass q orig ((liveFromBits fastBook q 251).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 440).mpr (Room38.OneSourceSweep430.pass q orig ((liveFromBits fastBook q 430).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 188).mpr (Room38.OneSourceSweep166.pass q orig ((liveFromBits fastBook q 166).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 236).mpr (Room38.OneSourceSweep188.pass q orig ((liveFromBits fastBook q 188).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 275).mpr (Room38.OneSourceSweep238.pass q orig ((liveFromBits fastBook q 238).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 441).mpr (Room38.OneSourceSweep343.pass q orig ((liveFromBits fastBook q 343).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 449).mpr (Room38.OneSourceSweep448.pass q orig ((liveFromBits fastBook q 448).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 450).mpr (Room38.OneSourceSweep449.pass q orig ((liveFromBits fastBook q 449).mp fit) high)
end Grid.Sheet.FourCorner.Room38.OneSourceMoney
end
section
open Finset
namespace Grid.Sheet.FourCorner.RootSolvent
open Grid CompactInvoice
def chairs (b:Tariff)(k:Nat)(i:Cell):List Cell:=(b.domain i).filter fun s=>(b.menu k i).testBit s.val
theorem sits (b:Tariff)(k:Nat)(q:Board)(orig:∀i,q i∈b.domain i)(fit:PackedOwnership.fits q (b.menu k)):∀i,q i∈chairs b k i:=fun i=>List.mem_filter.mpr ⟨orig i,fit i⟩
def claim (b:Tariff)(k:Nat)(g:Earned):Bool:= decide (g.donor∈Icc 1 32) &&
 fastValid (b.wage g.donor) (b.den*weight g.donor) g.value g.witness (rows (chairs b k) g.donor)
theorem genuine (b:Tariff)(k:Nat)(q:Board)(orig:∀i,q i∈b.domain i)(fit:PackedOwnership.fits q (b.menu k))(g:Earned)(v:claim b k g=true):paysDonor b q g:=by
 obtain ⟨d,h⟩:=Bool.and_eq_true_iff.mp v
 unfold paysDonor
 rw [bill_ignores_passbook q b.domain (chairs b k) b.den b.wage g.donor (of_decide_eq_true d)]
 exact fastPaid q _ _ _ _ _ (rowsFit q _ (sits b k q orig fit) _) h
def cheapRow (b:Tariff)(t:ActualTicket)(i:Cell):Bool:=
 if pay t.row i≤0 then t.col.all fun p=>
    !(b.menu t.site i).testBit p.1.val || decide (pay t.row i+pay t.col p.1≤b.fare i p.1)
 else (chairs b t.site i).all fun s=>decide (pay t.row i+pay t.col s≤b.fare i s)
theorem actualRow (b:Tariff)(h:Grounded b)(q:Board)(t:ActualTicket)(orig:∀i,q i∈b.domain i)(fit:PackedOwnership.fits q (b.menu t.site))(i:Cell)(ok:cheapRow b t i=true):pay t.row i+pay t.col (q i)≤b.fare i (q i):=by
 by_cases credit:pay t.row i≤0
 · simp only [cheapRow,if_pos credit] at ok
   by_cases e:∃p∈t.col,p.1=q i
   · obtain ⟨p,hp,e⟩:=e
     have a:=List.all_eq_true.mp ok p hp
     simpa only [e,fit i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a
   · have z:=unlistedSalary (q i) t.col (fun p hp e0=>e ⟨p,hp,e0⟩)
     have z0:=h.fareNonneg i (q i)
     omega
 · simp only [cheapRow,if_neg credit] at ok
   exact of_decide_eq_true (List.all_eq_true.mp ok (q i) (sits b t.site q orig fit i))
def moneyFinal (b:Tariff)(t:ActualTicket):Bool:=decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
def ticket (b:Tariff)(t:ActualTicket):Bool:=t.support.all (claim b t.site) && (List.finRange 64).all (cheapRow b t) && moneyFinal b t
theorem settles (b:Tariff)(h:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(t:ActualTicket)(fit:PackedOwnership.fits q (b.menu t.site))(ok:ticket b t=true):Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨divs,fees⟩:=Bool.and_eq_true_iff.mp both
 have trueCash:=fromSeparatePayrolls b h q orig t.support (fun g hg=>genuine b t.site q orig fit g (List.all_eq_true.mp divs g hg))
 let posted:=fun s=>b.chair s-pay t.col s
 apply original_funded q (b.den*64) h.positive (numbered b.wage) b.rent posted (pay t.row) (fun _=>0) (money b t.support)
 · intro i
   have cost:=actualRow b h q t orig fit i (List.all_eq_true.mp fees i (List.mem_finRange _))
   rw [h.farePhysical i (q i) (orig i)] at cost
   rw [truePay];unfold posted;omega
 · intro d hd
   rw [add_zero,bank_is_measured b.domain b.den b.wage d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q]
   exact trueCash d hd
 · simp
 · simp only [posted,Finset.sum_sub_distrib]
   have totalPay:= of_decide_eq_true total
   linarith
theorem allActual (b:Tariff)(h:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q):
 ∀ts:List ActualTicket,ts.all (ticket b)=true → BitProgram.excluded b.menu q (seedTickets ts):=by
 intro ts
 induction ts with
 | nil=>intro _ n h;simp [seedTickets] at h
 | cons t ts ih=>
   intro test
   obtain ⟨yes,next⟩:=Bool.and_eq_true_iff.mp test
   apply combinePaid
   · intro k hk
     have e:k=t.site:=by symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hk
     subst k
     intro fit
     exact (not_le_of_gt high) (settles b h q orig t fit yes)
   · exact ih next
end Grid.Sheet.FourCorner.RootSolvent
end
section
open Finset
namespace Grid.Sheet.FourCorner.RootSolvent
open Grid CompactInvoice
/-- Each named tile/seat amends its later entry, rather than charging the same coordinate twice. -/
def amendments : List (Cell × Int) → Int
 | []=>0
 | (j,w)::xs=>w-pay xs j+amendments xs
theorem amendmentsFundExactlyTheRealSlots (xs:List (Cell×Int)):(∑i:Cell,pay xs i)=amendments xs:=by
 induction xs with
 | nil=>simp [amendments,pay]
 | cons x xs ih=>
   obtain ⟨j,w⟩:=x
   have e:∀i:Cell,pay ((j,w)::xs) i=pay xs i+(if i=j then w-pay xs j else 0):=by
    intro i
    by_cases h:i=j
    · subst i;simp [pay,List.lookup_cons]
    · have h':(i==j)=false:=by simpa using h
      simp [pay,List.lookup_cons,h,h']
   simp_rw [e]
   rw [Finset.sum_add_distrib,ih]
   simp [amendments];ring
/-- Repeat claims for a physical divisor replace its previous value, not its original baseline twice. -/
def coupons (b:Tariff):List Earned → Int
 | []=>0
 | g::gs=>(if g.donor∈Icc 1 32 then g.value-money b gs g.donor else 0)+coupons b gs
theorem couponsAreTrueDivisorIncome (b:Tariff)(gs:List Earned):
 (∑d∈Icc 1 32,money b gs d)=(∑d∈Icc 1 32,b.income d)+coupons b gs:=by
 induction gs with
 | nil=>simp [coupons,money]
 | cons g gs ih=>
   have e:∀d,money b (g::gs) d=money b gs d+(if d=g.donor then g.value-money b gs g.donor else 0):=by
    intro d;by_cases h:d=g.donor <;> simp [money,h]
   simp_rw [e]
   rw [Finset.sum_add_distrib,ih]
   simp [coupons];ring
def deficit (b:Tariff):Int:=(∑i,b.rent i)+(∑s,b.chair s)-(b.den*64)*550472-(∑d∈Icc 1 32,b.income d)
def signedTicket (b:Tariff)(base:Int)(t:ActualTicket):Bool:=t.support.all (claim b t.site) && (List.finRange 64).all (cheapRow b t) && decide (base<amendments t.row+amendments t.col+coupons b t.support)
theorem authenticatedTerminal (b:Tariff)(base:Int)(real:deficit b=base)(t:ActualTicket)(v:signedTicket b base t=true):ticket b t=true:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp v
 apply Bool.and_eq_true_iff.mpr
 refine ⟨both,?_⟩
 apply decide_eq_true
 have e0:=amendmentsFundExactlyTheRealSlots t.row
 have e1:=amendmentsFundExactlyTheRealSlots t.col
 have e2:=couponsAreTrueDivisorIncome b t.support
 have small:=of_decide_eq_true total
 unfold deficit at real
 linarith
theorem paidShortList (b:Tariff)(h:Grounded b)(base:Int)(real:deficit b=base)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q)(ts:List ActualTicket)(ok:ts.all (signedTicket b base)=true):BitProgram.excluded b.menu q (seedTickets ts):=
 allActual b h q orig high ts (List.all_eq_true.mpr (fun t m=>authenticatedTerminal b base real t (List.all_eq_true.mp ok t m)))
end Grid.Sheet.FourCorner.RootSolvent
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSource
theorem realDeficit:RootSolvent.deficit fastBook=4182:=by decide +kernel
end Grid.Sheet.FourCorner.Room38.OneSource
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix0:List ActualTicket:=[⟨3,[(14,2)],[(31,1),(61,1)],[⟨15,6268,actualTree 15 2 729⟩]⟩,⟨13,[(14,475)],[(31,1),(61,1)],[⟨15,5795,actualTree 15 2 685⟩]⟩,⟨15,[(8,961)],[(31,1)],[⟨9,3509,actualTree 9 3 732⟩]⟩,⟨17,[(7,2709)],[(31,1)],[⟨8,1513,actualTree 8 6 752⟩]⟩,⟨23,[(7,2410)],[(31,1)],[⟨8,1812,actualTree 8 3 805⟩]⟩,⟨31,[(17,2),(51,1)],[(31,1)],[⟨32,1311,actualTree 32 1 6⟩]⟩]
theorem paidPage0 : directSix0.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix0):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix0 paidPage0
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix1:List ActualTicket:=[⟨32,[(17,2),(51,1)],[(31,1)],[⟨32,747,actualTree 32 1 71⟩]⟩,⟨33,[(9,150),(15,1),(49,2)],[(31,1)],[⟨10,(-188),actualTree 10 2 770⟩]⟩,⟨34,[(63,1)],[(31,1)],[⟨21,95575,actualTree 21 1 0⟩]⟩,⟨37,[(17,2),(31,1),(51,2),(62,2118)],[(5,201),(31,1)],[⟨9,2146,actualTree 9 4 697⟩]⟩,⟨38,[(17,2),(51,1),(63,1)],[(5,201),(31,1)],[⟨9,9630,actualTree 9 1 31⟩]⟩,⟨41,[(17,2),(51,1)],[(5,201),(16,1),(31,1)],[⟨9,4265,actualTree 9 2 593⟩]⟩]
theorem paidPage1 : directSix1.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix1):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix1 paidPage1
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix2:List ActualTicket:=[⟨43,[(17,2),(51,2)],[(5,201),(31,1)],[⟨32,3460,actualTree 32 1 0⟩]⟩,⟨45,[(17,2),(31,1),(51,1),(63,1)],[(5,201),(31,1)],[⟨32,241801,actualTree 32 1 0⟩]⟩,⟨49,[],[(31,1)],[⟨16,33038,actualTree 16 1 39⟩]⟩,⟨52,[(5,1769)],[],[⟨6,(-1095),actualTree 6 3 625⟩]⟩,⟨53,[(24,273)],[(31,1)],[⟨25,9738,actualTree 25 2 627⟩]⟩,⟨54,[(8,3841)],[(31,1)],[⟨9,629,actualTree 9 3 595⟩]⟩]
theorem paidPage2 : directSix2.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix2):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix2 paidPage2
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix3:List ActualTicket:=[⟨55,[(44,2),(49,2)],[(16,1),(31,1)],[⟨9,4465,actualTree 9 2 541⟩]⟩,⟨56,[(7,2)],[],[⟨8,4221,actualTree 8 3 791⟩]⟩,⟨60,[(20,2),(63,1)],[(31,1)],[⟨15,57978,actualTree 15 1 32⟩]⟩,⟨63,[],[(2,1),(16,1),(31,1)],[⟨15,5427,actualTree 15 2 564⟩,⟨9,1130,actualTree 9 2 565⟩]⟩,⟨65,[(44,2),(49,2)],[(16,1),(31,1)],[⟨9,4465,actualTree 9 3 706⟩]⟩,⟨67,[(49,201)],[(2,1),(31,1),(40,1)],[⟨10,6973,actualTree 10 1 70⟩]⟩]
theorem paidPage3 : directSix3.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix3):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix3 paidPage3
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix4:List ActualTicket:=[⟨69,[(20,1191),(51,1)],[(31,1)],[⟨9,2089,actualTree 9 4 571⟩,⟨21,21157,actualTree 21 1 0⟩]⟩,⟨71,[(50,2114)],[(31,1)],[⟨17,1601,actualTree 17 1 0⟩]⟩,⟨73,[(15,1),(49,2),(63,1)],[(31,1),(49,1291)],[⟨16,30771,actualTree 16 4 692⟩]⟩,⟨75,[(7,681),(20,1)],[],[⟨8,3541,actualTree 8 3 781⟩]⟩,⟨76,[(7,3635)],[(31,1)],[⟨8,587,actualTree 8 3 773⟩]⟩,⟨77,[(20,2)],[(16,1),(31,1)],[⟨21,130211,actualTree 21 1 5⟩]⟩]
theorem paidPage4 : directSix4.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix4):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix4 paidPage4
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix5:List ActualTicket:=[⟨84,[(37,3075)],[(31,1)],[⟨19,1774,actualTree 19 7 725⟩]⟩,⟨86,[(15,1),(49,2)],[(31,1),(49,1291)],[⟨16,41031,actualTree 16 1 96⟩]⟩,⟨90,[(63,1)],[(31,1)],[⟨32,8714,actualTree 32 1 32⟩]⟩,⟨91,[(31,1),(63,1)],[(2,1),(31,1)],[⟨32,(-2249),actualTree 32 1 49⟩]⟩,⟨92,[(31,429),(44,1247),(63,1)],[(2,1),(16,2),(31,1)],[⟨32,24818,actualTree 32 1 32⟩]⟩,⟨95,[(24,273)],[(2,1),(31,1)],[⟨25,47448,actualTree 25 1 60⟩]⟩]
theorem paidPage5 : directSix5.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix5):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix5 paidPage5
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix6:List ActualTicket:=[⟨99,[(14,1081)],[(31,1)],[⟨15,6598,actualTree 15 1 80⟩]⟩,⟨100,[],[(31,1)],[⟨15,6362,actualTree 15 1 80⟩]⟩,⟨103,[],[(16,1),(31,1)],[⟨15,90419,actualTree 15 1 108⟩]⟩,⟨106,[(30,2047)],[(16,1),(31,1),(61,1)],[⟨31,1255,actualTree 31 1 0⟩,⟨9,1166,actualTree 9 2 539⟩]⟩,⟨107,[(30,3072)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨31,148,actualTree 31 3 814⟩]⟩,⟨108,[(30,2047)],[(16,1),(31,1),(61,1)],[⟨31,1255,actualTree 31 1 0⟩,⟨9,1166,actualTree 9 2 539⟩]⟩]
theorem paidPage6 : directSix6.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix6):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix6 paidPage6
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix7:List ActualTicket:=[⟨112,[(14,2)],[(2,1),(31,1)],[⟨15,6268,actualTree 15 4 601⟩]⟩,⟨114,[],[(2,1),(31,1)],[⟨9,4469,actualTree 9 2 698⟩]⟩,⟨116,[(8,1)],[(2,1),(31,1)],[⟨10,137,actualTree 10 1 2⟩]⟩,⟨119,[(3,8),(4,9),(5,512),(6,(-1)),(7,1595),(9,1598),(10,(-1)),(11,5268),(13,5268),(14,1596),(15,1599),(17,1599),(18,(-1)),(19,1596),(20,1595),(21,1595),(23,5268),(24,(-1)),(25,1595),(26,5268),(27,5268),(28,(-1)),(29,5268),(30,(-1)),(31,1596),(33,(-1)),(34,1597),(35,5268),(39,5268),(41,5268),(43,1597),(44,1596),(45,(-1)),(47,5268),(48,(-1)),(49,1598),(50,(-1)),(51,1597),(53,5268),(54,1597),(55,5268),(56,1598),(57,5268),(59,5268),(61,(-1)),(62,1596),(63,1596)],[(0,(-5268)),(1,(-1596)),(2,(-1596)),(3,(-1597)),(4,(-1595)),(5,(-1599)),(6,(-5268)),(7,(-5268)),(8,(-5268)),(9,(-1598)),(10,(-512)),(11,1),(12,1),(14,(-5268)),(15,(-5268)),(16,(-1596)),(18,1),(21,(-9)),(22,1),(23,(-1597)),(24,(-1597)),(25,(-8)),(30,1),(31,(-1594)),(32,(-1597)),(33,1),(38,1),(39,(-1595)),(40,(-1598)),(41,1),(42,1),(45,1),(47,(-5268)),(48,(-5268)),(49,(-1599)),(50,1),(51,1),(52,1),(53,1),(54,(-5268)),(55,(-1596)),(56,(-5268)),(57,(-5268)),(58,(-1596)),(59,(-1598)),(60,(-1595)),(61,(-1596)),(62,(-5268)),(63,(-5268))],[]⟩,⟨120,[(15,1),(49,2),(63,1)],[(31,1),(49,1291)],[⟨32,33312,actualTree 32 1 7⟩]⟩,⟨121,[(15,1),(31,1),(49,225),(62,2118)],[(31,1),(49,1291)],[⟨9,68640,actualTree 9 1 0⟩]⟩]
theorem paidPage7 : directSix7.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix7):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix7 paidPage7
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix8:List ActualTicket:=[⟨123,[(56,1875)],[(16,1),(31,1),(61,1)],[⟨19,2012,actualTree 19 5 801⟩,⟨9,1248,actualTree 9 2 539⟩]⟩,⟨124,[(56,1876)],[(16,1),(31,1),(61,1)],[⟨19,2011,actualTree 19 5 555⟩,⟨9,1248,actualTree 9 2 539⟩]⟩,⟨126,[(17,2),(49,2),(51,1),(63,1)],[(5,199),(31,1)],[⟨16,31861,actualTree 16 1 0⟩]⟩,⟨130,[(44,898)],[(16,1),(31,1)],[⟨9,3571,actualTree 9 2 753⟩]⟩,⟨132,[(49,2217)],[(31,1),(40,1)],[⟨10,(-2381),actualTree 10 8 851⟩,⟨25,5957,actualTree 25 4 854⟩]⟩,⟨134,[(24,2035)],[],[⟨25,7977,actualTree 25 3 597⟩]⟩]
theorem paidPage8 : directSix8.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix8):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix8 paidPage8
end Grid.Sheet.FourCorner.Room38.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix9:List ActualTicket:=[⟨135,[(24,3388)],[(31,1)],[⟨25,6623,actualTree 25 3 655⟩]⟩,⟨137,[(28,4095)],[(31,1)],[⟨29,87,actualTree 29 1 0⟩]⟩,⟨138,[(15,1932),(56,3)],[(31,1),(49,150)],[⟨16,29981,actualTree 16 5 711⟩]⟩,⟨139,[],[(31,1)],[⟨9,4470,actualTree 9 1 0⟩]⟩,⟨140,[(25,1719)],[(16,1),(31,1)],[⟨26,2471,actualTree 26 2 690⟩,⟨9,1030,actualTree 9 2 539⟩]⟩,⟨141,[(21,2005)],[(16,1),(31,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨22,3482,actualTree 22 2 690⟩,⟨15,2383,actualTree 15 1 81⟩]⟩]
theorem paidPage9 : directSix9.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix9):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix9 paidPage9
end Grid.Sheet.FourCorner.Room38.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix10:List ActualTicket:=[⟨142,[(37,3075)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨19,812,actualTree 19 2 699⟩]⟩,⟨145,[(20,2),(51,1),(63,2)],[(31,1)],[⟨32,(-8529),actualTree 32 1 0⟩]⟩,⟨148,[(20,2),(49,2),(63,1)],[(31,1)],[⟨32,(-8529),actualTree 32 1 0⟩]⟩,⟨151,[(14,1),(20,2),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨15,4153,actualTree 15 2 537⟩]⟩,⟨154,[(7,2439),(8,1)],[(2,1),(31,1)],[⟨8,1781,actualTree 8 6 584⟩]⟩,⟨157,[(8,1),(17,2),(31,1),(49,2),(51,1)],[(31,1)],[⟨32,(-8531),actualTree 32 2 815⟩]⟩]
theorem paidPage10 : directSix10.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix10):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix10 paidPage10
end Grid.Sheet.FourCorner.Room38.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix11:List ActualTicket:=[⟨159,[(8,1),(17,2),(49,2),(51,1),(63,1)],[(31,1)],[⟨32,(-8531),actualTree 32 2 623⟩]⟩,⟨161,[(8,1),(17,2),(51,1)],[(16,1),(31,1)],[⟨9,4465,actualTree 9 1 0⟩]⟩,⟨163,[(8,1),(17,2),(51,1)],[(31,1)],[⟨32,(-8528),actualTree 32 1 2⟩]⟩,⟨165,[(8,1),(17,2),(31,1),(51,1)],[(31,1)],[⟨32,(-8529),actualTree 32 1 22⟩]⟩,⟨168,[(15,2177)],[(31,1)],[⟨16,29889,actualTree 16 9 622⟩]⟩,⟨170,[(24,875),(37,1)],[(31,1)],[⟨25,9135,actualTree 25 2 694⟩]⟩]
theorem paidPage11 : directSix11.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix11):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix11 paidPage11
end Grid.Sheet.FourCorner.Room38.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix12:List ActualTicket:=[⟨171,[(14,2060),(31,1)],[(31,1),(61,1)],[⟨15,3584,actualTree 15 1 81⟩,⟨9,913,actualTree 9 2 539⟩]⟩,⟨172,[(14,1023),(56,1752)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨15,2534,actualTree 15 1 81⟩]⟩,⟨173,[(61,1676)],[(16,1),(31,1),(61,1)],[⟨31,1675,actualTree 31 2 713⟩,⟨9,1117,actualTree 9 2 539⟩]⟩,⟨175,[(7,1),(20,342),(63,1)],[(31,1)],[⟨21,20309,actualTree 21 1 0⟩,⟨8,3537,actualTree 8 3 740⟩]⟩,⟨176,[(7,1596),(9,3),(20,342),(63,1)],[(9,2),(31,1)],[⟨21,20309,actualTree 21 1 0⟩,⟨10,(-2320),actualTree 10 3 548⟩]⟩,⟨177,[(7,1596),(20,342),(50,1932),(63,1)],[(31,1)],[⟨17,(-202),actualTree 17 1 0⟩]⟩]
theorem paidPage12 : directSix12.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix12):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix12 paidPage12
end Grid.Sheet.FourCorner.Room38.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room38.OneSourceMoney
open Grid Room38.OneSource
def directSix13:List ActualTicket:=[⟨178,[(7,1596),(20,342),(61,1676),(63,1)],[(31,1)],[⟨31,567,actualTree 31 1 0⟩]⟩,⟨179,[(7,1596),(20,2),(61,2016),(63,1)],[(31,1)],[⟨31,567,actualTree 31 1 0⟩]⟩,⟨180,[(17,2),(31,1),(49,2),(51,1)],[(5,199),(31,1)],[⟨16,31861,actualTree 16 1 0⟩]⟩,⟨183,[(20,2303)],[(31,1)],[⟨21,21847,actualTree 21 3 650⟩]⟩,⟨184,[(14,1),(20,1)],[(16,1),(61,1)],[⟨15,6268,actualTree 15 1 0⟩]⟩,⟨185,[(7,3118),(56,3)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨8,139,actualTree 8 1 22⟩]⟩]
theorem paidPage13 : directSix13.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix13):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix13 paidPage13
end Grid.Sheet.FourCorner.Room38.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room38.RootBudget
open Grid Room38.OneSource
def directSix14:List ActualTicket:=[⟨186,[(7,2439)],[(16,1),(31,1),(61,1)],[⟨8,1781,actualTree 8 2 626⟩]⟩,⟨190,[(17,1544)],[(31,1)],[⟨18,11527,actualTree 18 1 0⟩,⟨6,(-2414),actualTree 6 1 100⟩]⟩,⟨192,[(62,2219)],[(31,1)],[⟨21,21931,actualTree 21 3 701⟩]⟩,⟨193,[],[(31,1)],[⟨32,(-8524),actualTree 32 1 37⟩]⟩,⟨194,[(50,1932)],[(16,1),(31,1),(61,1)],[⟨17,1418,actualTree 17 1 0⟩,⟨9,605,actualTree 9 2 539⟩]⟩,⟨195,[(18,1658)],[(16,1),(31,1),(61,1)],[⟨19,2746,actualTree 19 7 829⟩,⟨9,731,actualTree 9 2 539⟩]⟩]
theorem paidPage14 : directSix14.all (RootSolvent.ticket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix14):=RootSolvent.allActual fastBook fastGrounded q orig high directSix14 paidPage14
end Grid.Sheet.FourCorner.Room38.RootBudget

namespace Grid.Sheet.FourCorner.Room38.RootBudget
open Grid Room38.OneSource
def directSix15:List ActualTicket:=[⟨198,[(14,1),(25,1719)],[(2,1),(31,1)],[⟨26,3212,actualTree 26 1 74⟩]⟩,⟨199,[(14,1),(21,2005)],[(2,1),(31,1)],[⟨22,4735,actualTree 22 2 830⟩]⟩,⟨200,[(14,1023),(32,2181)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨15,2105,actualTree 15 1 81⟩]⟩,⟨202,[(7,1),(20,342)],[(2,1),(31,1)],[⟨21,23806,actualTree 21 1 0⟩]⟩,⟨203,[(7,2410),(8,1),(9,3),(14,1)],[(2,1),(31,1)],[⟨8,1806,actualTree 8 7 532⟩]⟩,⟨204,[(9,4104),(37,1)],[(31,1)],[⟨10,(-4140),actualTree 10 1 0⟩]⟩]
theorem paidPage15 : directSix15.all (RootSolvent.ticket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix15):=RootSolvent.allActual fastBook fastGrounded q orig high directSix15 paidPage15
end Grid.Sheet.FourCorner.Room38.RootBudget
end
section
namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix16:List ActualTicket:=[⟨205,[(8,3840),(37,1)],[(31,1)],[⟨9,629,actualTree 9 1 10⟩]⟩,⟨206,[(8,961)],[(31,1)],[⟨9,3509,actualTree 9 4 810⟩]⟩,⟨207,[(7,1596)],[(16,1),(31,1),(61,1)],[⟨8,2518,actualTree 8 5 738⟩,⟨9,394,actualTree 9 2 539⟩]⟩,⟨208,[(8,1),(30,2047)],[(16,1),(31,1),(61,1)],[⟨31,1255,actualTree 31 1 0⟩,⟨9,1165,actualTree 9 2 539⟩]⟩,⟨209,[(30,2048)],[(16,1),(31,1),(61,1)],[⟨31,1255,actualTree 31 1 0⟩,⟨9,1165,actualTree 9 2 539⟩]⟩,⟨210,[(30,2048)],[(16,1),(31,1),(61,1)],[⟨31,1255,actualTree 31 1 0⟩,⟨9,1165,actualTree 9 2 539⟩]⟩]
theorem paidPage16 : directSix16.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix16):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix16 paidPage16
end Grid.Sheet.FourCorner.Room38.SingleAmendment

namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix17:List ActualTicket:=[⟨211,[(5,2),(45,2048)],[(16,1),(31,1),(61,1)],[⟨23,6656,actualTree 23 1 7⟩,⟨9,1248,actualTree 9 2 539⟩,⟨6,(-3363),actualTree 6 4 728⟩]⟩,⟨212,[(5,2),(56,1876)],[(16,1),(31,1),(61,1)],[⟨19,2009,actualTree 19 1 90⟩,⟨9,1248,actualTree 9 2 539⟩]⟩,⟨213,[(5,1029)],[(16,1),(31,1),(61,1)],[⟨6,(-954),actualTree 6 1 0⟩,⟨9,884,actualTree 9 2 539⟩]⟩,⟨214,[(5,1881)],[(16,1),(31,1),(61,1)],[⟨6,(-1631),actualTree 6 1 0⟩,⟨9,709,actualTree 9 2 539⟩]⟩,⟨215,[(14,2561)],[(31,1)],[⟨15,3710,actualTree 15 2 712⟩]⟩,⟨216,[(30,3072)],[(16,1),(31,1),(61,1)],[⟨9,1248,actualTree 9 2 539⟩,⟨31,148,actualTree 31 3 558⟩]⟩]
theorem paidPage17 : directSix17.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix17):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix17 paidPage17
end Grid.Sheet.FourCorner.Room38.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix18:List ActualTicket:=[⟨217,[(20,2)],[(2,1),(31,1)],[⟨21,24147,actualTree 21 1 0⟩]⟩,⟨218,[(15,1),(25,2092)],[(31,1)],[⟨26,2840,actualTree 26 3 135⟩]⟩,⟨221,[(20,1),(24,3320)],[],[⟨25,6691,actualTree 25 2 535⟩]⟩,⟨222,[(24,1535),(56,3)],[(31,1)],[⟨25,8473,actualTree 25 2 538⟩]⟩,⟨223,[(24,2366)],[(31,1)],[⟨25,7645,actualTree 25 2 538⟩]⟩,⟨224,[(8,961),(30,2048)],[(2,1),(31,1)],[⟨31,1172,actualTree 31 1 0⟩]⟩]
theorem paidPage18 : directSix18.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix18):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix18 paidPage18
end Grid.Sheet.FourCorner.Room38.SingleAmendment

namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix19:List ActualTicket:=[⟨225,[(8,961),(56,1876)],[(2,1),(31,1),(59,167)],[⟨19,1844,actualTree 19 1 0⟩]⟩,⟨226,[(45,4096)],[(31,1)],[⟨23,5718,actualTree 23 1 0⟩]⟩,⟨227,[(5,2),(7,3644),(8,1)],[(2,1),(31,1)],[⟨8,574,actualTree 8 8 676⟩]⟩,⟨232,[(14,1023),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨15,3133,actualTree 15 2 534⟩]⟩,⟨233,[(31,1),(62,2118)],[(31,1)],[⟨9,2351,actualTree 9 3 546⟩]⟩,⟨234,[(8,1)],[(2,1),(31,1)],[⟨32,(-8526),actualTree 32 1 63⟩]⟩]
theorem paidPage19 : directSix19.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets19 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix19):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix19 paidPage19
end Grid.Sheet.FourCorner.Room38.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix20:List ActualTicket:=[⟨235,[(8,1),(31,1)],[(2,1),(31,1)],[⟨9,1440,actualTree 9 1 0⟩,⟨32,(-9679),actualTree 32 1 17⟩]⟩,⟨237,[(8,1),(17,2),(31,1),(44,582),(51,1)],[(16,1),(31,1)],[⟨32,(-9112),actualTree 32 1 0⟩]⟩,⟨239,[(8,3969)],[(31,1)],[⟨9,501,actualTree 9 4 803⟩]⟩,⟨244,[(8,1),(31,1)],[(2,1),(31,1)],[⟨9,4467,actualTree 9 1 0⟩]⟩,⟨246,[(8,1),(31,1),(63,1)],[(2,1),(31,1),(58,3)],[⟨9,1440,actualTree 9 1 0⟩,⟨32,(-9683),actualTree 32 1 5⟩]⟩,⟨247,[(8,1),(31,1)],[(2,1),(31,1),(58,3)],[⟨9,4464,actualTree 9 1 0⟩]⟩]
theorem paidPage20 : directSix20.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets20 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix20):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix20 paidPage20
end Grid.Sheet.FourCorner.Room38.SingleAmendment

namespace Grid.Sheet.FourCorner.Room38.SingleAmendment
open Grid Room38.OneSource
def directSix21:List ActualTicket:=[⟨249,[(8,1),(31,1),(63,1)],[(2,1),(31,1),(58,3)],[⟨9,1440,actualTree 9 1 0⟩,⟨32,(-9683),actualTree 32 1 17⟩]⟩,⟨253,[(7,1596),(20,342),(31,1),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨21,20093,actualTree 21 1 0⟩]⟩,⟨255,[(14,1),(20,2),(31,1),(43,1),(49,673),(51,1),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨25,5980,actualTree 25 1 0⟩,⟨15,3326,actualTree 15 2 537⟩]⟩,⟨257,[(14,1),(20,2),(31,1),(43,1),(49,2),(51,1),(63,2)],[(16,1),(31,1),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨15,4147,actualTree 15 2 537⟩]⟩,⟨259,[(7,1596),(20,342),(31,2),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨21,20093,actualTree 21 1 0⟩]⟩,⟨261,[(14,1),(20,2),(31,2),(43,1),(49,673),(51,1),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨25,5980,actualTree 25 1 0⟩,⟨15,3326,actualTree 15 2 537⟩]⟩]
theorem paidPage21 : directSix21.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets21 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix21):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix21 paidPage21
end Grid.Sheet.FourCorner.Room38.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix22:List ActualTicket:=[⟨263,[(14,1),(20,2),(31,2),(43,1),(49,2),(51,1),(63,1)],[(16,1),(31,1),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨15,4147,actualTree 15 2 537⟩]⟩,⟨265,[(0,(-8)),(1,(-8)),(2,(-8)),(5,(-250)),(6,(-9)),(7,(-2)),(8,(-762)),(10,(-9)),(12,(-8)),(16,(-8)),(18,(-9)),(20,(-3)),(21,(-3)),(22,(-8)),(24,(-763)),(25,(-3)),(28,(-9)),(30,(-9)),(31,(-4)),(32,(-762)),(33,(-763)),(34,(-1)),(36,(-8)),(38,(-762)),(40,(-8)),(42,(-8)),(43,(-3)),(45,(-9)),(46,(-8)),(48,(-9)),(49,(-2)),(50,(-763)),(51,(-3)),(52,(-8)),(54,(-1)),(57,(-9)),(58,(-8)),(60,(-8)),(61,(-9)),(63,(-4))],[(2,4),(3,3),(4,2),(10,250),(11,9),(12,9),(13,762),(16,5),(17,762),(18,9),(19,8),(20,8),(22,763),(23,3),(24,1),(25,2128),(26,8),(27,8),(28,8),(29,8),(30,9),(31,4),(32,1),(33,9),(34,8),(35,8),(36,8),(37,8),(38,9),(39,3),(40,2),(41,763),(42,9),(43,8),(44,8),(45,9),(46,762),(50,763),(51,9),(52,9),(53,763),(60,3),(61,5)],[⟨19,2360,actualTree 19 4 795⟩]⟩,⟨266,[(31,1),(63,1)],[(2,1),(31,1)],[⟨32,(-2249),actualTree 32 1 49⟩]⟩,⟨267,[(63,1)],[(31,1),(61,2)],[⟨32,8714,actualTree 32 1 32⟩]⟩,⟨268,[(20,1191),(51,1),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨21,21157,actualTree 21 1 0⟩]⟩,⟨271,[(20,2),(31,1),(43,1),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨25,26915,actualTree 25 1 82⟩]⟩]
theorem paidPage22 : directSix22.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets22 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix22):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix22 paidPage22
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix23:List ActualTicket:=[⟨273,[(20,2),(31,2),(43,1),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨25,26915,actualTree 25 1 82⟩]⟩,⟨277,[(8,1),(17,2),(24,250),(31,1),(44,582),(51,1)],[(5,423),(31,1)],[⟨25,7791,actualTree 25 2 789⟩,⟨9,1248,actualTree 9 1 0⟩]⟩,⟨279,[(49,673),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨10,(-2777),actualTree 10 1 2⟩]⟩,⟨281,[(20,2),(31,1),(43,1),(49,2),(51,1803),(63,2)],[(16,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,1599,actualTree 26 1 25⟩]⟩,⟨282,[(20,2),(31,1),(43,1),(49,2),(51,1519),(56,3),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,426,actualTree 4 4 629⟩,⟨26,1024,actualTree 26 1 14⟩]⟩,⟨283,[(20,2),(31,1),(43,1),(49,2),(51,840),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,2048,actualTree 26 1 14⟩]⟩]
theorem paidPage23 : directSix23.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets23 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix23):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix23 paidPage23
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix24:List ActualTicket:=[⟨285,[(20,2),(31,1),(43,1),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨26,13493,actualTree 26 1 104⟩]⟩,⟨286,[(20,2),(25,1190),(31,1),(43,1),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨13,870,actualTree 13 5 591⟩]⟩,⟨287,[(20,2),(31,1),(43,1),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨26,3655,actualTree 26 1 17⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨289,[(20,2),(31,1),(43,1),(49,2),(51,1888),(63,2)],[(16,1),(31,1)],[⟨26,71560,actualTree 26 1 108⟩]⟩,⟨291,[(20,2),(21,253),(31,1),(43,1),(49,2),(51,1),(56,3),(63,2)],[(16,1),(31,128),(39,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4234,actualTree 22 2 796⟩]⟩,⟨293,[(20,2),(31,1),(43,1),(49,516),(51,238),(63,2)],[(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨10,(-3643),actualTree 10 3 703⟩,⟨4,421,actualTree 4 3 705⟩,⟨25,6144,actualTree 25 1 0⟩]⟩]
theorem paidPage24 : directSix24.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets24 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix24):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix24 paidPage24
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix25:List ActualTicket:=[⟨294,[(20,2),(31,1),(43,1803),(49,2),(51,1),(63,2)],[(16,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,3072,actualTree 22 1 25⟩]⟩,⟨295,[(20,2),(31,1),(43,1007),(49,2),(51,1),(56,3),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,426,actualTree 4 4 563⟩,⟨10,(-3802),actualTree 10 3 560⟩,⟨22,2832,actualTree 22 1 28⟩]⟩,⟨296,[(20,2),(25,3),(31,1),(43,840),(49,2),(51,1),(63,2)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4112,actualTree 22 1 26⟩]⟩,⟨298,[(20,2),(31,1),(43,2),(49,2),(51,1),(63,2)],[(31,128),(39,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4490,actualTree 22 2 544⟩]⟩,⟨300,[(7,1596),(9,199),(20,2),(31,1),(43,2),(49,2),(51,1),(63,2)],[(9,2),(31,1)],[⟨10,9829,actualTree 10 1 6⟩]⟩,⟨303,[(20,2),(31,2),(43,1),(49,2),(51,1803),(63,1)],[(16,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,1599,actualTree 26 1 25⟩]⟩]
theorem paidPage25 : directSix25.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets25 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix25):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix25 paidPage25
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix26:List ActualTicket:=[⟨304,[(20,2),(31,2),(43,1),(49,2),(51,1519),(56,3),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,426,actualTree 4 4 629⟩,⟨26,1024,actualTree 26 1 14⟩]⟩,⟨305,[(20,2),(31,2),(43,1),(49,2),(51,840),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,2048,actualTree 26 1 14⟩]⟩,⟨307,[(20,2),(31,2),(43,1),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨26,13493,actualTree 26 1 104⟩]⟩,⟨308,[(20,2),(25,1190),(31,2),(43,1),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨13,870,actualTree 13 5 591⟩]⟩,⟨309,[(20,2),(31,2),(43,1),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨26,3655,actualTree 26 1 17⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨311,[(20,2),(31,2),(43,1),(49,2),(51,1888),(63,1)],[(16,1),(31,1)],[⟨26,71560,actualTree 26 1 108⟩]⟩]
theorem paidPage26 : directSix26.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets26 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix26):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix26 paidPage26
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix27:List ActualTicket:=[⟨313,[(20,2),(21,253),(31,2),(43,1),(49,2),(51,1),(56,3),(63,1)],[(16,1),(31,128),(39,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4234,actualTree 22 2 796⟩]⟩,⟨315,[(20,2),(31,2),(43,1),(49,516),(51,238),(63,1)],[(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨10,(-3643),actualTree 10 3 703⟩,⟨4,421,actualTree 4 3 705⟩,⟨25,6144,actualTree 25 1 0⟩]⟩,⟨316,[(20,2),(31,2),(43,1803),(49,2),(51,1),(63,1)],[(16,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,3072,actualTree 22 1 25⟩]⟩,⟨317,[(20,2),(31,2),(43,1007),(49,2),(51,1),(56,3),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,426,actualTree 4 4 563⟩,⟨10,(-3802),actualTree 10 3 560⟩,⟨22,2832,actualTree 22 1 28⟩]⟩,⟨318,[(20,2),(25,3),(31,2),(43,840),(49,2),(51,1),(63,1)],[(16,1),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4112,actualTree 22 1 26⟩]⟩,⟨320,[(20,2),(31,2),(43,2),(49,2),(51,1),(63,1)],[(31,128),(39,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4490,actualTree 22 2 544⟩]⟩]
theorem paidPage27 : directSix27.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets27 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix27):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix27 paidPage27
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix28:List ActualTicket:=[⟨322,[(7,1596),(9,199),(20,2),(31,2),(43,2),(49,2),(51,1),(63,1)],[(9,2),(31,1)],[⟨10,9829,actualTree 10 1 6⟩]⟩,⟨324,[(5,396),(24,663),(63,1)],[(16,2),(31,1)],[⟨25,20902,actualTree 25 1 7⟩]⟩,⟨325,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-1)),(45,(-1)),(48,(-1)),(50,(-1)),(54,(-1)),(57,(-1)),(61,(-1))],[(3,1),(4,3),(11,1),(12,1),(16,2),(18,1),(22,1),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨8,2105,actualTree 8 3 741⟩]⟩,⟨327,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(28,(-1)),(30,(-1)),(31,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1)),(63,(-1))],[(2,1),(3,3),(11,1),(12,1),(16,5),(18,1),(22,1),(23,3),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(59,167),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,2644,actualTree 26 2 716⟩]⟩,⟨330,[(8,1),(17,2),(31,1),(44,582),(51,1)],[(5,423),(31,1)],[⟨9,23712,actualTree 9 1 0⟩]⟩,⟨333,[(8,1),(49,225),(51,1),(63,1)],[(16,1),(31,1)],[⟨25,128741,actualTree 25 1 20⟩]⟩]
theorem paidPage28 : directSix28.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets28 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix28):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix28 paidPage28
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix29:List ActualTicket:=[⟨335,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-6)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(31,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1)),(63,(-1))],[(2,1),(3,3),(11,1),(12,1),(16,5),(18,1),(22,1),(23,3),(24,1),(30,1),(31,7),(32,1),(33,1),(38,1),(39,6),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(59,253),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4366,actualTree 22 2 716⟩]⟩,⟨337,[(6,(-1)),(10,(-1)),(18,(-1)),(24,(-1)),(28,(-1)),(30,(-1)),(31,(-99999996)),(33,(-1)),(43,(-99999998)),(45,(-1)),(48,(-1)),(49,(-99999994)),(50,(-1)),(57,(-1)),(61,(-1)),(63,(-99999996))],[(2,99999996),(11,1),(12,1),(16,100000000),(18,1),(22,1),(23,99999998),(30,1),(31,1803),(33,1),(38,1),(40,99999994),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(61,99999997)],[]⟩,⟨339,[(6,(-1)),(10,(-1)),(18,(-1)),(24,(-1)),(28,(-1)),(30,(-1)),(31,(-99999996)),(33,(-1)),(45,(-1)),(48,(-1)),(49,(-99999994)),(50,(-1)),(51,(-99999998)),(57,(-1)),(61,(-1)),(63,(-99999996))],[(2,99999996),(11,1),(12,1),(16,100000000),(18,1),(22,1),(23,99999998),(30,1),(31,1803),(33,1),(38,1),(40,99999994),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(61,99999997)],[]⟩,⟨342,[(44,1247)],[(16,1),(31,1)],[⟨9,3222,actualTree 9 2 630⟩]⟩,⟨344,[(63,1)],[(16,2),(31,1)],[⟨9,11616,actualTree 9 1 0⟩]⟩,⟨345,[(8,1),(56,1875),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨19,2118,actualTree 19 1 54⟩]⟩]
theorem paidPage29 : directSix29.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets29 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix29):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix29 paidPage29
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
open Finset
namespace Grid.Sheet.FourCorner.RootSolvent
open Grid CompactInvoice
def useCatalogue : AffinePanel.Gate → Bool
 | .empty=>true
 | _=>false
def exactSmall (b:Tariff)(k:Nat)(g:Earned):Bool:=
 decide (g.donor∈Icc 1 32) &&
 (SmallDonor.priced (b.den*weight g.donor) (g.value-1) [] 0 0 0 ((rows (chairs b k) g.donor).map (SmallDonor.offered (b.wage g.donor)))).isEmpty
theorem exactInputReallyPays (b:Tariff)(k:Nat)(q:Board)(orig:∀i,q i∈b.domain i)(f:PackedOwnership.fits q (b.menu k))(g:Earned)(ok:exactSmall b k g=true):paysDonor b q g:=by
 obtain ⟨d,empty⟩:=Bool.and_eq_true_iff.mp ok
 have hd:g.donor∈Icc 1 32:=of_decide_eq_true d
 unfold paysDonor
 rw [bill_ignores_passbook q b.domain (chairs b k) b.den b.wage g.donor hd]
 by_contra no
 have cheap:realBill q (b.wage g.donor) (rows (chairs b k) g.donor) (b.den*weight g.donor) ≤ g.value-1:=by omega
 have num:=Finset.mem_Icc.mp hd
 let idx:Fin 32:=⟨g.donor-1,by omega⟩
 have correct:= (listCorrect idx).1
 have ident:idx.val+1=g.donor:=by dsimp [idx];omega
 rw [ident] at correct
 have nd:((rows (chairs b k) g.donor).map Prod.fst).Nodup:=by rw [rowsList];exact correct
 have hit:=SmallDonor.true_original_listed q _ _ _ _ nd (rowsFit q _ (sits b k q orig f) _) cheap
 rw [List.isEmpty_iff.mp empty] at hit
 simp at hit
def mixedClaim (b:Tariff)(k:Nat)(g:Earned):Bool:=if useCatalogue g.witness then exactSmall b k g else claim b k g
theorem trueMixedClaim (b:Tariff)(k:Nat)(q:Board)(orig:∀i,q i∈b.domain i)(fit:PackedOwnership.fits q (b.menu k))(g:Earned)(v:mixedClaim b k g=true):paysDonor b q g:=by
 by_cases h:useCatalogue g.witness
 · exact exactInputReallyPays b k q orig fit g (by simpa only [mixedClaim,if_pos h] using v)
 · exact genuine b k q orig fit g (by simpa only [mixedClaim,if_neg h] using v)
def mixedTicket (b:Tariff)(base:Int)(t:ActualTicket):Bool:=t.support.all (mixedClaim b t.site) && (List.finRange 64).all (cheapRow b t) && decide (base<amendments t.row+amendments t.col+coupons b t.support)
theorem settleWithMarkedTuples (b:Tariff)(h:Grounded b)(base:Int)(real:deficit b=base)(q:Board)(orig:∀i,q i∈b.domain i)(t:ActualTicket)(fit:PackedOwnership.fits q (b.menu t.site))(ok:mixedTicket b base t=true):Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨divs,fees⟩:=Bool.and_eq_true_iff.mp both
 have trueCash:=fromSeparatePayrolls b h q orig t.support (fun g hg=>trueMixedClaim b t.site q orig fit g (List.all_eq_true.mp divs g hg))
 let posted:=fun s=>b.chair s-pay t.col s
 apply original_funded q (b.den*64) h.positive (numbered b.wage) b.rent posted (pay t.row) (fun _=>0) (money b t.support)
 · intro i
   have cost:=actualRow b h q t orig fit i (List.all_eq_true.mp fees i (List.mem_finRange _))
   rw [h.farePhysical i (q i) (orig i)] at cost
   rw [truePay];unfold posted;omega
 · intro d hd
   rw [add_zero,bank_is_measured b.domain b.den b.wage d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q]
   exact trueCash d hd
 · simp
 · simp only [posted,Finset.sum_sub_distrib]
   have totalPay:= of_decide_eq_true total
   have hr:=amendmentsFundExactlyTheRealSlots t.row
   have hc:=amendmentsFundExactlyTheRealSlots t.col
   have hb:=couponsAreTrueDivisorIncome b t.support
   unfold deficit at real
   linarith
theorem fromMixedPhysicalTickets (b:Tariff)(h:Grounded b)(base:Int)(real:deficit b=base)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q):
 ∀ts:List ActualTicket,ts.all (mixedTicket b base)=true → BitProgram.excluded b.menu q (seedTickets ts):=by
 intro ts
 induction ts with
 | nil=>intro _ n h;simp [seedTickets] at h
 | cons t ts ih=>
   intro test
   obtain ⟨yes,next⟩:=Bool.and_eq_true_iff.mp test
   apply combinePaid
   · intro k hk
     have e:k=t.site:=by symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hk
     subst k
     intro fit
     exact (not_le_of_gt high) (settleWithMarkedTuples b h base real q orig t fit yes)
   · exact ih next
end Grid.Sheet.FourCorner.RootSolvent
end
section
namespace Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
open Grid Room38.OneSource
def directSix30:List ActualTicket:=[⟨346,[(0,(-1274)),(1,(-1274)),(2,(-1274)),(3,(-1266)),(4,(-1265)),(5,(-762)),(6,(-1275)),(10,(-1275)),(12,(-1274)),(16,(-1274)),(18,(-1275)),(20,(-3)),(21,(-3)),(22,(-1274)),(24,(-1275)),(25,(-3)),(30,(-1275)),(31,(-1)),(32,(-1274)),(33,(-1275)),(34,(-1)),(36,(-1274)),(37,(-1274)),(38,(-1274)),(40,(-1274)),(42,(-1274)),(43,(-3)),(45,(-1275)),(46,(-1274)),(48,(-1275)),(50,(-1275)),(51,(-3)),(52,(-1274)),(54,(-1)),(57,(-1275)),(58,(-1274)),(60,(-1274)),(61,(-1275)),(63,(-1))],[(2,1),(3,3),(10,762),(11,1275),(12,1275),(13,1274),(16,5),(17,1274),(18,1275),(19,1274),(20,1274),(21,1265),(22,1275),(23,3),(24,1),(25,1266),(26,1274),(27,1274),(28,1274),(29,1274),(30,1275),(31,4),(32,1),(33,1275),(34,1274),(35,1274),(36,1274),(37,1274),(38,1275),(39,3),(41,1),(42,1275),(43,1274),(44,1274),(45,1275),(46,1274),(50,1275),(51,1275),(52,1275),(53,1275),(60,3),(61,2)],[⟨9,2400,.empty⟩,⟨29,1277,.empty⟩]⟩,⟨348,[(0,(-846)),(1,(-846)),(2,(-846)),(3,(-838)),(4,(-837)),(6,(-847)),(7,(-3)),(10,(-847)),(12,(-846)),(16,(-846)),(18,(-847)),(20,(-3)),(21,(-3)),(22,(-846)),(24,(-1601)),(25,(-3)),(28,(-847)),(30,(-847)),(31,(-1)),(32,(-1600)),(33,(-1601)),(36,(-846)),(37,(-1600)),(38,(-1600)),(40,(-846)),(42,(-846)),(43,(-3)),(45,(-847)),(46,(-846)),(48,(-847)),(50,(-1601)),(51,(-3)),(52,(-846)),(57,(-847)),(58,(-846)),(60,(-846)),(61,(-847)),(63,(-1))],[(2,1),(3,3),(4,3),(10,1601),(11,847),(12,847),(13,1600),(16,5),(17,1600),(18,847),(19,846),(20,846),(21,837),(22,1601),(23,3),(24,1244),(25,838),(26,846),(27,846),(28,846),(29,846),(30,847),(31,4),(33,847),(34,846),(35,846),(36,846),(37,846),(38,847),(39,3),(41,1),(42,847),(43,846),(44,846),(45,847),(46,1600),(50,1601),(51,847),(52,847),(53,1601),(60,2),(61,2)],[⟨9,2400,.empty⟩]⟩,⟨350,[(8,1),(9,3),(63,1)],[(16,2),(31,1)],[⟨10,(-1236),actualTree 10 1 37⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨351,[(6,(-1)),(10,(-1)),(18,(-1)),(24,(-1)),(28,(-1)),(30,(-1)),(33,(-1)),(45,(-1)),(48,(-1)),(50,(-1)),(57,(-1)),(61,(-1))],[(11,1),(12,1),(16,2),(18,1),(22,1),(30,1),(31,1208),(33,1),(38,1),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(61,1)],[⟨9,2400,.empty⟩,⟨10,(-3262),.empty⟩]⟩,⟨352,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-2)),(21,(-2)),(24,(-1)),(25,(-2)),(28,(-1)),(30,(-1)),(33,(-1)),(43,(-2)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-2)),(57,(-1)),(61,(-1))],[(3,2),(11,1),(12,1),(16,4),(18,1),(22,1),(23,2),(30,1),(31,3),(32,90),(33,1),(38,1),(39,2),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,2),(61,1)],[⟨10,7787,.empty⟩]⟩,⟨354,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(31,(-99999996)),(33,(-1)),(34,(-1)),(43,(-99999998)),(45,(-1)),(48,(-1)),(49,(-99999994)),(50,(-1)),(54,(-1)),(57,(-1)),(61,(-1)),(63,(-99999996))],[(2,99999996),(3,3),(11,1),(12,1),(16,100000000),(18,1),(22,1),(23,99999998),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(40,99999994),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(59,1519),(60,3),(61,99999997)],[]⟩]
theorem paidPage30 : directSix30.all (RootSolvent.mixedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets30 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix30):=RootSolvent.fromMixedPhysicalTickets fastBook fastGrounded 4182 realDeficit q orig high directSix30 paidPage30
end Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices

namespace Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
open Grid Room38.OneSource
def directSix31:List ActualTicket:=[⟨357,[(0,(-1277)),(1,(-1277)),(2,(-1277)),(3,(-1269)),(4,(-1268)),(5,(-765)),(6,(-1278)),(10,(-1278)),(12,(-1277)),(16,(-1277)),(18,(-1278)),(20,(-3)),(21,(-3)),(22,(-1277)),(24,(-1278)),(25,(-3)),(28,(-1278)),(30,(-1278)),(31,(-1)),(32,(-1277)),(33,(-1278)),(34,(-1)),(36,(-1277)),(37,(-1277)),(38,(-1277)),(40,(-1277)),(42,(-1277)),(43,(-3)),(45,(-1278)),(46,(-1277)),(48,(-1278)),(50,(-1278)),(51,(-3)),(52,(-1277)),(54,(-1)),(58,(-1277)),(60,(-1277)),(61,(-1278)),(63,(-1))],[(2,1),(3,3),(10,765),(11,1278),(12,1278),(13,1277),(16,5),(17,1277),(18,1278),(19,1277),(20,1277),(21,1268),(22,1278),(23,3),(24,1),(25,1269),(26,1277),(27,1277),(28,1277),(29,1277),(30,1278),(31,4),(32,1),(33,1278),(34,1277),(35,1277),(36,1277),(37,1277),(38,1278),(39,3),(41,1),(42,1278),(43,1277),(44,1277),(45,1278),(46,1277),(50,1278),(51,1278),(52,1278),(53,1278),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨29,788,actualTree 29 4 776⟩]⟩,⟨359,[(0,(-2050)),(1,(-2050)),(2,(-2050)),(3,(-2042)),(4,(-2041)),(5,(-2292)),(6,(-2051)),(7,(-1207)),(8,(-2)),(9,(-1008)),(10,(-2051)),(12,(-2050)),(16,(-2050)),(18,(-2051)),(20,(-1206)),(21,(-1206)),(22,(-2050)),(24,(-2804)),(25,(-1203)),(28,(-2051)),(30,(-2051)),(31,(-1201)),(32,(-2804)),(33,(-2804)),(34,(-1199)),(36,(-2050)),(38,(-2804)),(40,(-2050)),(42,(-2050)),(43,(-1203)),(45,(-2051)),(46,(-2050)),(48,(-2051)),(49,(-1199)),(50,(-2804)),(51,(-1203)),(52,(-2050)),(54,(-1199)),(56,(-1196)),(57,(-2051)),(58,(-2050)),(60,(-2050)),(61,(-2051)),(63,(-1201))],[(2,1201),(3,1203),(4,1207),(10,2292),(11,2051),(12,2051),(13,2804),(16,1205),(17,2804),(18,2051),(19,2050),(20,2050),(21,2041),(22,2804),(23,1203),(24,1199),(25,2042),(26,2050),(27,2050),(28,2050),(29,2050),(30,2051),(31,1207),(32,1199),(33,2051),(34,2050),(35,2050),(36,2050),(37,2050),(38,2051),(39,1206),(40,1199),(41,3),(42,2051),(43,2050),(44,2050),(45,2051),(46,2804),(50,2804),(51,2051),(52,2051),(53,2804),(59,1008),(60,1199),(61,1202)],[⟨9,2400,.empty⟩]⟩,⟨361,[(0,(-1963)),(1,(-1963)),(2,(-1963)),(3,(-1955)),(4,(-1954)),(5,(-2205)),(6,(-1964)),(7,(-1120)),(9,(-921)),(10,(-1964)),(12,(-1963)),(16,(-1963)),(18,(-1964)),(20,(-1119)),(21,(-1119)),(22,(-1963)),(24,(-2718)),(25,(-1116)),(28,(-1964)),(30,(-1964)),(31,(-1114)),(32,(-2717)),(33,(-2718)),(34,(-1112)),(36,(-1963)),(37,(-2717)),(38,(-2717)),(40,(-1963)),(42,(-1963)),(43,(-1116)),(45,(-1964)),(46,(-1963)),(48,(-1964)),(49,(-1112)),(51,(-1116)),(52,(-1963)),(54,(-1112)),(56,(-1109)),(57,(-1964)),(58,(-1963)),(60,(-1963)),(61,(-1964)),(63,(-1114))],[(2,1114),(3,1116),(4,1120),(10,2205),(11,1964),(12,1964),(13,2717),(16,1118),(17,2717),(18,1964),(19,1963),(20,1963),(21,1954),(22,2718),(23,1116),(24,1112),(25,1955),(26,1963),(27,1963),(28,1963),(29,1963),(30,1964),(31,1120),(32,1112),(33,1964),(34,1963),(35,1963),(36,1963),(37,1963),(38,1964),(39,1119),(40,1112),(41,1),(42,1964),(43,1963),(44,1963),(45,1964),(46,2717),(50,2718),(51,1964),(52,1964),(53,2718),(59,921),(60,1112),(61,1115)],[⟨9,2400,.empty⟩]⟩,⟨363,[(0,(-2047)),(1,(-2047)),(2,(-2047)),(3,(-2039)),(4,(-2038)),(5,(-1535)),(6,(-2048)),(7,(-450)),(9,(-251)),(10,(-2048)),(12,(-2047)),(16,(-2047)),(18,(-2048)),(20,(-449)),(21,(-449)),(22,(-2047)),(24,(-2048)),(25,(-446)),(28,(-2048)),(30,(-2048)),(31,(-444)),(32,(-2047)),(33,(-2048)),(34,(-442)),(36,(-2047)),(37,(-2047)),(38,(-2047)),(40,(-2047)),(42,(-2047)),(43,(-446)),(46,(-2047)),(48,(-2048)),(49,(-442)),(50,(-2048)),(51,(-446)),(52,(-2047)),(54,(-442)),(56,(-439)),(57,(-2048)),(58,(-2047)),(60,(-2047)),(61,(-2048)),(63,(-444))],[(2,444),(3,446),(4,450),(10,1535),(11,2048),(12,2048),(13,2047),(16,448),(17,2047),(18,2048),(19,2047),(20,2047),(21,2038),(22,2048),(23,446),(24,442),(25,2039),(26,2047),(27,2047),(28,2047),(29,2047),(30,2048),(31,450),(32,442),(33,2048),(34,2047),(35,2047),(36,2047),(37,2047),(38,2048),(39,449),(40,442),(41,1),(42,2048),(43,2047),(44,2047),(45,2048),(46,2047),(50,2048),(51,2048),(52,2048),(53,2048),(59,251),(60,442),(61,445)],[⟨9,2400,actualTree 9 1 0⟩,⟨23,5650,actualTree 23 3 812⟩]⟩,⟨365,[(0,(-1796)),(1,(-1796)),(2,(-1796)),(3,(-1788)),(4,(-1787)),(5,(-1284)),(6,(-1797)),(7,(-199)),(10,(-1797)),(12,(-1796)),(16,(-1796)),(18,(-1797)),(20,(-198)),(21,(-198)),(22,(-1796)),(24,(-1797)),(25,(-195)),(28,(-1797)),(30,(-1797)),(31,(-193)),(32,(-1796)),(33,(-1797)),(34,(-191)),(36,(-1796)),(37,(-1796)),(38,(-1796)),(40,(-1796)),(42,(-1796)),(43,(-195)),(45,(-1797)),(46,(-1796)),(48,(-1797)),(49,(-191)),(50,(-1797)),(51,(-195)),(52,(-1796)),(54,(-191)),(56,(-188)),(57,(-1797)),(58,(-1796)),(60,(-1796)),(63,(-193))],[(2,193),(3,195),(4,199),(10,1284),(11,1797),(12,1797),(13,1796),(16,197),(17,1796),(18,1797),(19,1796),(20,1796),(21,1787),(22,1797),(23,195),(24,191),(25,1788),(26,1796),(27,1796),(28,1796),(29,1796),(30,1797),(31,199),(32,191),(33,1797),(34,1796),(35,1796),(36,1796),(37,1796),(38,1797),(39,198),(40,191),(41,1),(42,1797),(43,1796),(44,1796),(45,1797),(46,1796),(50,1797),(51,1797),(52,1797),(53,1797),(59,854),(60,191),(61,194)],[⟨9,2400,.empty⟩]⟩,⟨369,[(5,(-652)),(6,(-1)),(7,(-654)),(9,(-654)),(10,(-1)),(14,(-654)),(18,(-1)),(20,(-655)),(21,(-655)),(24,(-652)),(25,(-655)),(28,(-1)),(30,(-1)),(32,(-651)),(33,(-652)),(34,(-653)),(37,(-651)),(38,(-651)),(43,(-655)),(45,(-1)),(48,(-1)),(49,(-141)),(50,(-652)),(51,(-655)),(54,(-653)),(56,(-652)),(57,(-1)),(61,(-1))],[(2,143),(3,655),(4,654),(9,654),(10,652),(11,1),(12,1),(13,651),(16,657),(17,651),(18,1),(22,652),(23,2),(24,653),(30,1),(31,656),(32,653),(33,1),(38,1),(39,655),(40,1),(41,1),(42,1),(45,1),(46,651),(49,804),(50,652),(51,1),(52,1),(53,652),(58,658),(59,652),(60,655)],[⟨9,2400,.empty⟩,⟨16,29546,.empty⟩]⟩]
theorem paidPage31 : directSix31.all (RootSolvent.mixedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets31 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix31):=RootSolvent.fromMixedPhysicalTickets fastBook fastGrounded 4182 realDeficit q orig high directSix31 paidPage31
end Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
open Grid Room38.OneSource
def directSix32:List ActualTicket:=[⟨370,[(0,(-99997955)),(1,(-99997955)),(2,(-99997955)),(3,(-99997947)),(4,(-99997946)),(5,(-99998690)),(6,(-99997956)),(7,(-99998689)),(8,(-99998709)),(9,(-99998692)),(10,(-99997956)),(12,(-99997955)),(14,(-99998692)),(16,(-99997955)),(18,(-99997956)),(20,(-99998690)),(21,(-99998690)),(22,(-99997955)),(24,(-99998710)),(25,(-99998690)),(28,(-99997956)),(30,(-99997956)),(32,(-99998709)),(33,(-99998710)),(34,(-99998688)),(36,(-99997955)),(37,(-99998709)),(38,(-99998709)),(40,(-99997955)),(42,(-99997955)),(43,(-99998690)),(45,(-99997956)),(46,(-99997955)),(48,(-99997956)),(49,(-99998465)),(50,(-99998710)),(51,(-99998690)),(52,(-99997955)),(54,(-99998688)),(56,(-99998692)),(57,(-99997956)),(58,(-99997955)),(60,(-99997955)),(61,(-99997956))],[(2,99998467),(3,99998690),(4,99998689),(9,99998692),(10,99998690),(11,99997956),(12,99997956),(13,99998709),(17,99998709),(18,99997956),(19,99997955),(20,99997955),(21,99997946),(22,99998710),(23,99998690),(24,99998688),(25,99997947),(26,99997955),(27,99997955),(28,99997955),(29,99997955),(30,99997956),(31,99998691),(32,99998688),(33,99997956),(34,99997955),(35,99997955),(36,99997955),(37,99997955),(38,99997956),(39,99998690),(40,1),(41,99998710),(42,99997956),(43,99997955),(44,99997955),(45,99997956),(46,99998709),(49,100000000),(50,99998710),(51,99997956),(52,99997956),(53,99998710),(59,99998692),(60,99998690),(61,99998692)],[]⟩,⟨371,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(31,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1)),(63,(-1))],[(2,1),(3,3),(10,1),(11,1),(12,1),(13,768),(16,5),(18,1),(22,1),(23,3),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,2)],[⟨9,2400,.empty⟩,⟨8,1658,.empty⟩]⟩,⟨372,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-181)),(21,(-181)),(24,(-1)),(28,(-1)),(30,(-1)),(31,(-179)),(32,(-1)),(33,(-1)),(34,(-177)),(38,(-1)),(43,(-181)),(45,(-1)),(48,(-1)),(49,(-177)),(50,(-1)),(51,(-181)),(54,(-177)),(56,(-174)),(57,(-1)),(61,(-1)),(63,(-179))],[(2,179),(3,181),(11,1),(12,1),(13,1597),(16,183),(17,1),(18,1),(22,1),(23,181),(24,177),(30,1),(31,182),(32,177),(33,1),(38,1),(39,181),(40,177),(41,1),(42,1),(45,1),(46,1),(50,1),(51,1),(52,1),(53,1),(60,177),(61,180)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,1218,actualTree 26 2 653⟩]⟩,⟨373,[(0,(-512)),(1,(-512)),(2,(-512)),(3,(-504)),(4,(-503)),(6,(-513)),(10,(-513)),(12,(-512)),(16,(-512)),(18,(-513)),(20,(-3)),(21,(-3)),(22,(-512)),(24,(-513)),(25,(-3)),(28,(-513)),(30,(-513)),(31,(-1)),(32,(-512)),(33,(-513)),(34,(-1)),(36,(-512)),(37,(-512)),(38,(-512)),(40,(-512)),(42,(-512)),(43,(-3)),(45,(-513)),(46,(-512)),(48,(-513)),(50,(-513)),(51,(-3)),(52,(-512)),(54,(-1)),(57,(-513)),(58,(-512)),(60,(-512)),(63,(-1))],[(2,1),(3,3),(10,768),(11,513),(12,513),(13,512),(16,5),(17,512),(18,513),(19,512),(20,512),(21,503),(22,513),(23,3),(24,1),(25,504),(26,512),(27,512),(28,512),(29,512),(30,513),(31,4),(32,1),(33,513),(34,512),(35,512),(36,512),(37,512),(38,513),(39,3),(41,1),(42,513),(43,512),(44,512),(45,513),(46,512),(50,513),(51,513),(52,513),(53,513),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨31,768,actualTree 31 2 533⟩,⟨6,(-3376),actualTree 6 2 534⟩]⟩,⟨374,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(31,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(63,(-1))],[(2,1),(3,3),(11,1),(12,1),(13,768),(16,5),(18,1),(22,1),(23,3),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,2)],[⟨9,2400,.empty⟩,⟨8,1658,.empty⟩]⟩,⟨375,[(0,(-1024)),(1,(-1024)),(2,(-1024)),(3,(-1016)),(4,(-1015)),(5,(-512)),(6,(-1025)),(10,(-1025)),(12,(-1024)),(16,(-1024)),(18,(-1025)),(20,(-3)),(21,(-3)),(24,(-1025)),(25,(-3)),(28,(-1025)),(30,(-1025)),(31,(-1)),(32,(-1024)),(33,(-1025)),(34,(-1)),(36,(-1024)),(37,(-1024)),(38,(-1024)),(40,(-1024)),(42,(-1024)),(43,(-3)),(45,(-1025)),(46,(-1024)),(48,(-1025)),(50,(-1025)),(51,(-3)),(52,(-1024)),(54,(-1)),(57,(-1025)),(58,(-1024)),(60,(-1024)),(61,(-1025)),(63,(-1))],[(2,1),(3,3),(10,512),(11,1025),(12,1025),(13,1024),(16,5),(17,1024),(18,1025),(19,1024),(20,1024),(21,1015),(22,1025),(23,3),(24,1),(25,1016),(26,1024),(27,1024),(28,1024),(29,1024),(30,1025),(31,4),(32,1),(33,1025),(34,1024),(35,1024),(36,1024),(37,1024),(38,1025),(39,3),(41,1),(42,1025),(43,1024),(44,1024),(45,1025),(46,1024),(50,1025),(51,1025),(52,1025),(53,1025),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨23,6672,actualTree 23 5 767⟩]⟩]
theorem paidPage32 : directSix32.all (RootSolvent.mixedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets32 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix32):=RootSolvent.fromMixedPhysicalTickets fastBook fastGrounded 4182 realDeficit q orig high directSix32 paidPage32
end Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices

namespace Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
open Grid Room38.OneSource
def directSix33:List ActualTicket:=[⟨377,[(8,1),(18,1437),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨19,1995,actualTree 19 1 110⟩]⟩,⟨378,[(0,(-523)),(1,(-523)),(2,(-523)),(3,(-515)),(4,(-514)),(5,(-11)),(6,(-524)),(10,(-524)),(12,(-523)),(16,(-523)),(20,(-3)),(21,(-3)),(22,(-523)),(24,(-524)),(25,(-3)),(28,(-524)),(30,(-524)),(31,(-1)),(32,(-523)),(33,(-524)),(34,(-1)),(36,(-523)),(37,(-523)),(38,(-523)),(40,(-523)),(42,(-523)),(43,(-3)),(45,(-524)),(46,(-523)),(48,(-524)),(50,(-524)),(51,(-3)),(52,(-523)),(54,(-1)),(57,(-524)),(58,(-523)),(60,(-523)),(61,(-524)),(63,(-1))],[(2,1),(3,3),(10,11),(11,524),(12,524),(13,523),(16,5),(17,523),(18,524),(19,523),(20,523),(21,514),(22,524),(23,3),(24,1),(25,515),(26,523),(27,523),(28,523),(29,523),(30,524),(31,4),(32,1),(33,524),(34,523),(35,523),(36,523),(37,523),(38,524),(39,3),(41,1),(42,524),(43,523),(44,523),(45,524),(46,523),(50,524),(51,524),(52,524),(53,524),(60,3),(61,2)],[⟨9,2400,.empty⟩,⟨19,2304,.empty⟩]⟩,⟨379,[(8,1),(18,1437),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨19,2129,actualTree 19 1 54⟩]⟩,⟨383,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(49,(-2)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1))],[(2,4),(3,3),(11,1),(12,1),(16,5),(18,1),(22,1),(23,2),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(40,2),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,1)],[⟨32,123979,.empty⟩]⟩,⟨387,[(8,1),(31,2),(49,2),(51,1),(63,1)],[(16,1),(31,1),(61,1)],[⟨26,3835,actualTree 26 1 17⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨390,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-127)),(21,(-127)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-123)),(43,(-127)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-127)),(54,(-123)),(56,(-120)),(57,(-1)),(61,(-1))],[(2,2),(3,127),(11,1),(12,1),(16,129),(18,1),(22,1),(23,2),(24,123),(30,1),(31,128),(32,123),(33,1),(38,1),(39,127),(40,1),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(60,123),(61,129)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,2684,actualTree 26 2 730⟩]⟩]
theorem paidPage33 : directSix33.all (RootSolvent.mixedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets33 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix33):=RootSolvent.fromMixedPhysicalTickets fastBook fastGrounded 4182 realDeficit q orig high directSix33 paidPage33
end Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix34:List ActualTicket:=[⟨392,[(8,1),(31,2),(49,2),(51,1),(63,1)],[(16,1),(31,1),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4622,actualTree 22 1 17⟩]⟩,⟨397,[(8,1),(31,1),(49,2),(63,1)],[(16,2),(31,1)],[⟨32,89643,actualTree 32 1 0⟩]⟩,⟨401,[(8,1),(31,1),(49,2),(51,1),(63,2)],[(16,1),(31,1),(61,1)],[⟨26,3835,actualTree 26 1 17⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨404,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-127)),(21,(-127)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-123)),(43,(-127)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-127)),(54,(-123)),(56,(-120)),(57,(-1)),(61,(-1))],[(2,2),(3,127),(11,1),(12,1),(16,129),(18,1),(22,1),(23,2),(24,123),(30,1),(31,128),(32,123),(33,1),(38,1),(39,127),(40,1),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(60,123),(61,129)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,2684,actualTree 26 2 730⟩]⟩,⟨406,[(8,1),(31,1),(49,2),(51,1),(63,2)],[(16,1),(31,1),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨22,4622,actualTree 22 1 17⟩]⟩,⟨411,[(8,1),(63,1)],[(16,2),(31,1),(61,2)],[⟨32,20601,actualTree 32 1 32⟩]⟩]
theorem paidPage34 : directSix34.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets34 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix34):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix34 paidPage34
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix35:List ActualTicket:=[⟨413,[(8,1),(63,1)],[(16,2),(31,1)],[⟨25,27333,actualTree 25 1 0⟩]⟩,⟨415,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-5)),(21,(-5)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-1)),(43,(-5)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-5)),(54,(-1)),(57,(-1)),(61,(-1))],[(3,5),(11,1),(12,1),(16,7),(18,1),(23,5),(24,1190),(30,1),(31,6),(32,1),(33,1),(38,1),(39,5),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨26,1626,actualTree 26 2 540⟩]⟩,⟨417,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-3)),(21,(-3)),(25,(-3)),(28,(-1)),(30,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1))],[(3,3),(11,1),(12,1),(16,5),(18,1),(23,3),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨8,1658,actualTree 8 1 0⟩,⟨10,(-3770),actualTree 10 2 537⟩]⟩,⟨419,[(8,1),(31,2),(49,2),(51,1),(63,1)],[(16,1),(31,1),(61,1)],[⟨25,51487,actualTree 25 1 82⟩]⟩,⟨420,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-184)),(21,(-184)),(25,(-181)),(28,(-1)),(30,(-1)),(32,(-1)),(33,(-1)),(34,(-177)),(38,(-1)),(43,(-1)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-1)),(54,(-177)),(56,(-174)),(57,(-1)),(61,(-1))],[(2,2),(3,181),(4,185),(11,1),(12,1),(13,1597),(16,3),(17,1),(18,1),(22,1),(23,2),(24,177),(30,1),(31,185),(32,177),(33,1),(38,1),(39,184),(40,1),(41,1),(42,1),(45,1),(46,1),(50,1),(51,1),(52,1),(60,177),(61,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,460,actualTree 4 4 575⟩]⟩,⟨421,[(8,1),(31,1),(49,2),(51,1),(63,2)],[(16,1),(31,1),(61,1)],[⟨25,51487,actualTree 25 1 82⟩]⟩]
theorem paidPage35 : directSix35.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets35 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix35):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix35 paidPage35
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix36:List ActualTicket:=[⟨422,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-184)),(21,(-184)),(25,(-181)),(28,(-1)),(30,(-1)),(32,(-1)),(33,(-1)),(34,(-177)),(38,(-1)),(43,(-1)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-1)),(54,(-177)),(56,(-174)),(57,(-1)),(61,(-1))],[(2,2),(3,181),(4,185),(11,1),(12,1),(13,1597),(16,3),(17,1),(18,1),(22,1),(23,2),(24,177),(30,1),(31,185),(32,177),(33,1),(38,1),(39,184),(40,1),(41,1),(42,1),(45,1),(46,1),(50,1),(51,1),(52,1),(60,177),(61,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨4,460,actualTree 4 4 575⟩]⟩,⟨423,[(20,2),(31,1),(43,2),(49,2),(51,2),(63,2)],[(31,1)],[⟨4,27482,actualTree 4 1 20⟩]⟩,⟨424,[(20,2),(31,2),(43,2),(49,2),(51,2),(63,1)],[(31,1)],[⟨4,27482,actualTree 4 1 20⟩]⟩,⟨426,[(14,1),(20,2),(31,429),(63,1)],[(2,1),(31,1)],[⟨8,3706,actualTree 8 1 0⟩,⟨32,(-12075),actualTree 32 1 0⟩]⟩,⟨429,[(8,1),(31,1),(49,2),(63,1)],[(16,2),(31,1),(58,3)],[⟨10,(-1338),actualTree 10 1 6⟩,⟨9,2400,actualTree 9 1 20⟩]⟩,⟨431,[(8,1),(16,2049),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨17,510,actualTree 17 1 0⟩]⟩]
theorem paidPage36 : directSix36.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets36 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix36):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix36 paidPage36
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
open Grid Room38.OneSource
def directSix37:List ActualTicket:=[⟨432,[(6,(-1)),(10,(-1)),(20,(-3)),(21,(-3)),(24,(-1)),(25,(-3)),(28,(-1)),(30,(-1)),(31,(-1)),(33,(-1)),(34,(-1)),(43,(-3)),(45,(-1)),(48,(-1)),(50,(-1)),(51,(-3)),(54,(-1)),(57,(-1)),(61,(-1)),(63,(-1))],[(2,1),(3,3),(11,293),(12,1),(16,5),(18,1),(22,1),(23,3),(24,1),(30,1),(31,4),(32,1),(33,1),(38,1),(39,3),(41,1),(42,1),(45,1),(50,1),(51,1),(52,1),(53,1),(60,3),(61,2)],[⟨9,2400,actualTree 9 1 0⟩,⟨19,2439,actualTree 19 6 760⟩]⟩,⟨433,[(8,1),(18,1437),(63,1)],[(16,2),(31,1)],[⟨9,2400,actualTree 9 1 0⟩,⟨19,2069,actualTree 19 1 110⟩]⟩,⟨436,[(7,1597),(8,1),(20,1),(21,1),(25,3),(37,2),(56,3),(63,1)],[(16,2)],[⟨22,28160,actualTree 22 1 104⟩]⟩,⟨437,[(8,1),(31,2),(43,2),(49,2),(51,2),(63,1)],[(31,1)],[⟨4,2982,actualTree 4 1 46⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨438,[(8,1),(31,1),(43,2),(49,2),(51,2),(63,2)],[(31,1)],[⟨4,2982,actualTree 4 1 46⟩,⟨9,2400,actualTree 9 1 0⟩]⟩,⟨439,[(9,150),(15,1),(17,2),(31,1),(44,1247),(49,201),(51,1)],[(31,1)],[⟨25,51673,actualTree 25 1 3⟩]⟩]
theorem paidPage37 : directSix37.all (RootSolvent.signedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets37 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix37):=RootSolvent.paidShortList fastBook fastGrounded 4182 realDeficit q orig high directSix37 paidPage37
end Grid.Sheet.FourCorner.Room38.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
open Grid Room38.OneSource
def directSix38:List ActualTicket:=[⟨440,[(8,1),(31,1),(49,516),(63,1)],[(2,1),(31,1),(58,3)],[⟨9,2400,actualTree 9 1 0⟩,⟨8,1587,actualTree 8 2 754⟩]⟩,⟨442,[(6,(-1)),(10,(-1)),(15,(-150)),(18,(-1)),(24,(-513)),(28,(-1)),(30,(-1)),(32,(-512)),(33,(-513)),(37,(-512)),(38,(-512)),(45,(-1)),(48,(-1)),(50,(-513)),(57,(-1)),(61,(-1))],[(2,2),(5,424),(10,961),(11,1),(12,1),(13,512),(16,1),(17,512),(18,1),(22,513),(23,2),(30,1),(31,1),(33,1),(38,1),(40,151),(41,513),(42,1),(45,1),(46,512),(49,150),(50,513),(51,1),(52,1),(53,513),(58,582)],[⟨9,1248,actualTree 9 1 0⟩,⟨10,(-3384),actualTree 10 1 53⟩]⟩,⟨444,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-1)),(21,(-1)),(25,(-1)),(28,(-1)),(30,(-1)),(32,(-512)),(33,(-513)),(37,(-512)),(38,(-512)),(43,(-1)),(45,(-1)),(48,(-1)),(50,(-513)),(51,(-1)),(57,(-1)),(61,(-1))],[(2,2),(3,1),(5,425),(10,961),(11,1),(12,1),(13,512),(16,1),(17,512),(18,1),(22,513),(23,2),(30,1),(31,2),(33,1),(38,1),(39,1),(41,513),(42,1),(45,1),(46,512),(50,513),(51,1),(52,1),(58,582),(60,1)],[⟨25,104353,.empty⟩]⟩,⟨446,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-1)),(21,(-1)),(25,(-1)),(28,(-1)),(30,(-1)),(32,(-512)),(33,(-513)),(37,(-510)),(38,(-512)),(43,(-1)),(45,(-1)),(48,(-1)),(50,(-513)),(51,(-1)),(57,(-1)),(61,(-1))],[(2,2),(3,1),(4,475),(5,425),(10,961),(11,1),(12,1),(13,510),(16,1),(17,512),(18,1),(23,2),(30,1),(31,2),(33,1),(38,1),(39,1),(41,513),(42,1),(45,1),(46,512),(50,513),(51,1),(52,1),(53,513),(58,582),(60,1)],[⟨8,2088,.empty⟩]⟩,⟨447,[(6,(-1)),(10,(-1)),(18,(-1)),(20,(-1)),(21,(-1)),(25,(-1)),(28,(-1)),(30,(-1)),(32,(-512)),(33,(-513)),(37,(-510)),(38,(-512)),(43,(-1)),(45,(-1)),(48,(-1)),(50,(-513)),(51,(-1)),(57,(-1)),(61,(-1))],[(2,2),(3,1),(5,425),(10,961),(11,1),(12,1),(13,510),(16,1),(17,512),(18,1),(23,2),(30,1),(31,2),(33,1),(38,1),(39,1),(41,513),(42,1),(45,1),(46,512),(50,513),(51,1),(52,1),(53,513),(58,582),(60,1)],[⟨15,36076,.empty⟩]⟩,⟨450,[(6,(-1)),(10,(-1)),(18,(-1)),(28,(-1)),(30,(-1)),(32,(-99999999)),(33,(-100000000)),(37,(-99999997)),(38,(-99999999)),(45,(-1)),(48,(-1)),(50,(-100000000)),(57,(-1)),(61,(-1))],[(2,1),(5,1125),(9,2),(10,961),(11,1),(12,1),(13,99999997),(16,1),(17,99999999),(18,1),(23,2),(30,1),(31,1),(33,1),(38,1),(41,100000000),(42,1),(45,1),(46,99999999),(50,100000000),(51,1),(52,1),(53,100000000),(58,582)],[]⟩]
theorem paidPage38 : directSix38.all (RootSolvent.mixedTicket fastBook 4182)=true:=by decide +kernel
theorem sixPhysicalTickets38 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix38):=RootSolvent.fromMixedPhysicalTickets fastBook fastGrounded 4182 realDeficit q orig high directSix38 paidPage38
end Grid.Sheet.FourCorner.Room38.FinalMarkedInvoices
end
section
namespace Grid.Sheet.FourCorner.Room38.SettledPorts
open Grid Room38.OneSource
theorem boughtLiteral0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x8082a008:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets0 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix0=0x8082a008:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x26700000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets1 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix1=0x26700000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x72280000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets2 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix2=0x72280000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xa9180000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets3 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix3=0xa9180000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3aa00000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets4 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix4=0x3aa00000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x9c5000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets5 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix5=0x9c5000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1c98000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets6 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix6=0x1c98000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3950000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets7 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix7=0x3950000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x5458000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets8 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix8=0x5458000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3e8000000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets9 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix9=0x3e8000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2492400000000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets10 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix10=0x2492400000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x52a8000000000000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets11 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix11=0x52a8000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3b8000000000000000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets12 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix12=0x3b8000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x39c00000000000000000000000000000000000000000000:=by
 have all:=Room38.OneSourceMoney.sixPhysicalTickets13 q orig high
 have e:seedTickets Room38.OneSourceMoney.directSix13=0x39c00000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xf440000000000000000000000000000000000000000000000:=by
 have all:=Room38.RootBudget.sixPhysicalTickets14 q orig high
 have e:seedTickets Room38.RootBudget.directSix14=0xf440000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1dc0000000000000000000000000000000000000000000000000:=by
 have all:=Room38.RootBudget.sixPhysicalTickets15 q orig high
 have e:seedTickets Room38.RootBudget.directSix15=0x1dc0000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x7e000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets16 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix16=0x7e000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1f80000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets17 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix17=0x1f80000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1e6000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets18 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix18=0x1e6000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral19 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x70e00000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets19 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix19=0x70e00000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral20 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xd0a80000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets20 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix20=0xd0a80000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral21 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2aa200000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SingleAmendment.sixPhysicalTickets21 q orig high
 have e:seedTickets Room38.SingleAmendment.directSix21=0x2aa200000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral22 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x9e800000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets22 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix22=0x9e800000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral23 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xea200000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets23 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix23=0xea200000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral24 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2ae00000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets24 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix24=0x2ae00000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral25 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x95c0000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets25 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix25=0x95c0000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral26 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xbb0000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets26 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix26=0xbb0000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral27 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x17a000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets27 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix27=0x17a000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral28 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x24b400000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets28 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix28=0x24b400000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral29 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x34a800000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets29 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix29=0x34a800000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral30 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x5d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.FinalMarkedInvoices.sixPhysicalTickets30 q orig high
 have e:seedTickets Room38.FinalMarkedInvoices.directSix30=0x5d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral31 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x22aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.FinalMarkedInvoices.sixPhysicalTickets31 q orig high
 have e:seedTickets Room38.FinalMarkedInvoices.directSix31=0x22aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral32 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.FinalMarkedInvoices.sixPhysicalTickets32 q orig high
 have e:seedTickets Room38.FinalMarkedInvoices.directSix32=0xfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral33 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x488e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.FinalMarkedInvoices.sixPhysicalTickets33 q orig high
 have e:seedTickets Room38.FinalMarkedInvoices.directSix33=0x488e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral34 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x8522100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets34 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix34=0x8522100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral35 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets35 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix35=0x3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral36 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xa5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets36 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix36=0xa5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral37 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xf3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.SmallHonestInvoices.sixPhysicalTickets37 q orig high
 have e:seedTickets Room38.SmallHonestInvoices.directSix37=0xf3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral38 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x4d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room38.FinalMarkedInvoices.sixPhysicalTickets38 q orig high
 have e:seedTickets Room38.FinalMarkedInvoices.directSix38=0x4d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem fullTerminalIncome (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x4d5f3a5faa85221488efe2aa5d74aa4b57abb95eaeea29eaaa2d0af0fe7fffdcf479fbd2aa4927ed45b951c989c503aaa91f22a678082a008:=by
 have p0:=boughtLiteral0 q orig high
 have p1:=combinePaid fastBook q _ _ p0 (boughtLiteral1 q orig high)
 have p2:=combinePaid fastBook q _ _ p1 (boughtLiteral2 q orig high)
 have p3:=combinePaid fastBook q _ _ p2 (boughtLiteral3 q orig high)
 have p4:=combinePaid fastBook q _ _ p3 (boughtLiteral4 q orig high)
 have p5:=combinePaid fastBook q _ _ p4 (boughtLiteral5 q orig high)
 have p6:=combinePaid fastBook q _ _ p5 (boughtLiteral6 q orig high)
 have p7:=combinePaid fastBook q _ _ p6 (boughtLiteral7 q orig high)
 have p8:=combinePaid fastBook q _ _ p7 (boughtLiteral8 q orig high)
 have p9:=combinePaid fastBook q _ _ p8 (boughtLiteral9 q orig high)
 have p10:=combinePaid fastBook q _ _ p9 (boughtLiteral10 q orig high)
 have p11:=combinePaid fastBook q _ _ p10 (boughtLiteral11 q orig high)
 have p12:=combinePaid fastBook q _ _ p11 (boughtLiteral12 q orig high)
 have p13:=combinePaid fastBook q _ _ p12 (boughtLiteral13 q orig high)
 have p14:=combinePaid fastBook q _ _ p13 (boughtLiteral14 q orig high)
 have p15:=combinePaid fastBook q _ _ p14 (boughtLiteral15 q orig high)
 have p16:=combinePaid fastBook q _ _ p15 (boughtLiteral16 q orig high)
 have p17:=combinePaid fastBook q _ _ p16 (boughtLiteral17 q orig high)
 have p18:=combinePaid fastBook q _ _ p17 (boughtLiteral18 q orig high)
 have p19:=combinePaid fastBook q _ _ p18 (boughtLiteral19 q orig high)
 have p20:=combinePaid fastBook q _ _ p19 (boughtLiteral20 q orig high)
 have p21:=combinePaid fastBook q _ _ p20 (boughtLiteral21 q orig high)
 have p22:=combinePaid fastBook q _ _ p21 (boughtLiteral22 q orig high)
 have p23:=combinePaid fastBook q _ _ p22 (boughtLiteral23 q orig high)
 have p24:=combinePaid fastBook q _ _ p23 (boughtLiteral24 q orig high)
 have p25:=combinePaid fastBook q _ _ p24 (boughtLiteral25 q orig high)
 have p26:=combinePaid fastBook q _ _ p25 (boughtLiteral26 q orig high)
 have p27:=combinePaid fastBook q _ _ p26 (boughtLiteral27 q orig high)
 have p28:=combinePaid fastBook q _ _ p27 (boughtLiteral28 q orig high)
 have p29:=combinePaid fastBook q _ _ p28 (boughtLiteral29 q orig high)
 have p30:=combinePaid fastBook q _ _ p29 (boughtLiteral30 q orig high)
 have p31:=combinePaid fastBook q _ _ p30 (boughtLiteral31 q orig high)
 have p32:=combinePaid fastBook q _ _ p31 (boughtLiteral32 q orig high)
 have p33:=combinePaid fastBook q _ _ p32 (boughtLiteral33 q orig high)
 have p34:=combinePaid fastBook q _ _ p33 (boughtLiteral34 q orig high)
 have p35:=combinePaid fastBook q _ _ p34 (boughtLiteral35 q orig high)
 have p36:=combinePaid fastBook q _ _ p35 (boughtLiteral36 q orig high)
 have p37:=combinePaid fastBook q _ _ p36 (boughtLiteral37 q orig high)
 have p38:=combinePaid fastBook q _ _ p37 (boughtLiteral38 q orig high)
 exact p38
end Grid.Sheet.FourCorner.Room38.SettledPorts
end
section
namespace Grid.Sheet.FourCorner.Room38.FullEntrance
open Grid Room38.OneSource
theorem entirePhysicalTransfer (q:Board)(fit:∀i,q i∈fastBook.domain i)(high:550468<Del8.original q):
 BitProgram.usable fastBook.menu q Incidence.CodedOriginal.certifiedSweeps38:=by
 have edges:Incidence.CodedOriginal.certifiedSweeps38.all (fun p=>decide (p∈Room38.SectionedPayEdges.permitted))=true:=by decide +kernel
 intro i j h x
 exact Room38.OneSourceMoney.sweepsSound q fit high i j (of_decide_eq_true (List.all_eq_true.mp edges (i,j) h)) x
theorem entireRoom (q:Board)(fit:∀i,q i∈fastBook.domain i):Del8.original q≤550468:=
 financiallyComplete q fit (entirePhysicalTransfer q fit) (Room38.SettledPorts.fullTerminalIncome q fit)
end Grid.Sheet.FourCorner.Room38.FullEntrance
end
open Grid Grid.Sheet.FourCorner.Room38.OneSource
def arena : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x2000800000000000,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181023e,0x183c66663c1800,0x2400810000800020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x1000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x2480810000010066,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x480810000810066,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4000000000000000,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x2480810000810066,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x100,0x1866428181426618,0x200000000000000,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000800066,0x2480810000810064]
def permittedChair (i s:Fin 64):Bool:=((arena[i.val]?).getD 0).testBit s.val
theorem physicalEntry (i s:Fin 64)(ok:permittedChair i s=true)(pin:i=11 ↔ s=47) : s∈fastBook.domain i:=by
 have verified : ∀j:Fin 64,(List.finRange 64).all (fun k=>decide ((permittedChair j k=true ∧ (j=11 ↔ k=47)) → k∈fastBook.domain j))=true:=by intro j; fin_cases j <;> decide +kernel
 exact (of_decide_eq_true (List.all_eq_true.mp (verified i) s (List.mem_finRange _))) ⟨ok,pin⟩
theorem upper (q:Equiv.Perm (Fin 64))(ok:∀i,permittedChair i (q i)=true)(pin:q 11=47) : Del8.original q ≤ 550468:=by
 apply Grid.Sheet.FourCorner.Room38.FullEntrance.entireRoom
 intro i
 apply physicalEntry i _ (ok i) ⟨fun h=>h ▸ pin,fun h=>q.injective (h.trans pin.symm)⟩
end ExactPhysicalTileTwelveAt47

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
 intro q fits pin
 exact ExactPhysicalTileTwelveAt47.upper q fits pin
