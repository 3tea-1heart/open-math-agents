import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Tile 12 at seat 61. Complete exact upper bound for all numbered boards in the indicated physical seat arena. -/
namespace ExactPhysicalTileTwelveAt61
section
namespace Grid
abbrev Cell := Fin 64
abbrev Board := Cell ≃ Cell
abbrev Row := Cell × List Cell
def row (s : Cell) : Nat := s.val / 8
def col (s : Cell) : Nat := s.val % 8
def moment (a n : Nat) : Int := 2*(a:Int)-7*(n:Int)
def step (m u v g a b : Nat) : Nat := (g+u*a+v*b)%m
theorem comp (m u v g a b c d : Nat) :
    step m u v (step m u v g a b) c d = step m u v g (a+c) (b+d) := by
  simp only [step]
  rw [Nat.add_assoc ((g+u*a+v*b)%m) (u*c) (v*d),Nat.mod_add_mod]
  congr 1 <;> ring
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
theorem read_init (m : Nat) (f : Nat → Int) (g : Nat) (hg : g < m) : lookup (init m f) g=f g := by
  simp [lookup,init,hg]
/-- Compute one array of lower wages for every possible accumulated physical row/column index. -/
def table (m u v : Nat) (w : Cell → Cell → Int) (T : Array Int) : List Row → Array Int
 | [] => T
 | r::rs =>
   let tail := table m u v w T rs
   init m (fun g => low r.2 (fun s => w r.1 s + lookup tail (step m u v g (row s) (col s))))
theorem covered (m u v : Nat) (hm : 0 < m) (w : Cell → Cell → Int) (T : Array Int)
    (rs : List Row) (q : Board) (fit : fits q rs) (g : Nat) (hg : g < m) :
    lookup (table m u v w T rs) g ≤
      payRows q w rs + lookup T (step m u v g (RowSum q rs) (ColSum q rs)) := by
  induction rs generalizing g with
  | nil => simp [table,payRows,RowSum,ColSum,step,Nat.mod_eq_of_lt hg]
  | cons r rs ih =>
    obtain ⟨i,S⟩:=r
    have fs : q i∈S := fit _ (List.mem_cons_self ..)
    have ft : fits q rs := fun x hx => fit x (List.mem_cons_of_mem _ hx)
    have h := ih ft (step m u v g (row (q i)) (col (q i))) (Nat.mod_lt _ hm)
    rw [comp] at h
    rw [table,read_init _ _ _ hg]
    exact le_trans (low_le _ _ _ fs) (by simpa [payRows,RowSum,ColSum,add_assoc] using h)
/-- The final left-hand count is the actual numbered squared centroid, not the relaxed price used to select the finite channel. -/
theorem square_income (m u v : Nat) (hm : 0 < m) (w : Cell → Cell → Int) (T : Array Int)
    (rs : List Row) (q : Board) (fit : fits q rs) (k minimum : Int)
    (budget : minimum ≤ lookup (table m u v w T rs) 0)
    (terminal : lookup T (step m u v 0 (RowSum q rs) (ColSum q rs)) ≤
       k*(moment (RowSum q rs) rs.length ^ 2 + moment (ColSum q rs) rs.length ^ 2)) :
  minimum ≤ k*(moment (RowSum q rs) rs.length ^ 2 + moment (ColSum q rs) rs.length ^ 2) + payRows q w rs := by
  have h := covered m u v hm w T rs q fit 0 hm
  linarith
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
def ceilingScan (m u v : Nat) (rs : List Row) (k p t : Int) (T : Array Int) : Bool :=
  let lr:=lb false rs
  let lc:=lb true rs
  (List.range (ub false rs + 1 - lr)).all fun x=>
    (List.range (ub true rs + 1 - lc)).all fun y=>
      let X:=moment (lr+x) rs.length
      let Y:=moment (lc+y) rs.length
      decide (lookup T (step m u v 0 (lr+x) (lc+y)) ≤ k*(X^2+Y^2)-p*X-t*Y)
theorem numberedIncome (m u v : Nat) (hm : 0 < m) (w : Cell→Cell→Int) (T : Array Int)
    (rs : List Row) (q : Board) (fit : fits q rs) (k p t minimum : Int)
    (budget : minimum ≤ lookup (table m u v (carry w p t) T rs) 0)
    (bounds : ceilingScan m u v rs k p t T=true) :
  minimum ≤ k*(moment (RowSum q rs) rs.length ^ 2 + moment (ColSum q rs) rs.length ^ 2) + payRows q w rs := by
  have rowBound := framed false q rs fit
  have colBound := framed true q rs fit
  change lb false rs ≤ RowSum q rs ∧ RowSum q rs ≤ ub false rs at rowBound
  change lb true rs ≤ ColSum q rs ∧ ColSum q rs ≤ ub true rs at colBound
  have hr : RowSum q rs - lb false rs < ub false rs+1-lb false rs := by omega
  have hc : ColSum q rs - lb true rs < ub true rs+1-lb true rs := by omega
  have R := List.all_eq_true.mp bounds _ (List.mem_range.mpr hr)
  have S := of_decide_eq_true (List.all_eq_true.mp R _ (List.mem_range.mpr hc))
  have er:lb false rs+(RowSum q rs-lb false rs)=RowSum q rs:=by omega
  have ec:lb true rs+(ColSum q rs-lb true rs)=ColSum q rs:=by omega
  rw [er,ec] at S
  have h := covered m u v hm (carry w p t) T rs q fit 0 hm
  rw [tilt] at h
  linarith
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
def kept (ss : Cell) (v : Cell) : Bool := decide (v=ss)
def missed (ss : Cell) (v : Cell) : Bool := decide (v≠ss)
def rectPay (w : Cell→Cell→Int) (k floor : Int) : RectCover→ List Row → Bool
| .leaf h g,rs => decide (floor ≤ paidBox rs w k h g)
| .part i C yes no,rs => rectPay w k floor yes (cutRows rs i C.contains) &&
    rectPay w k floor no (cutRows rs i (fun s=> !(C.contains s)))
| .apart i h s no yes,rs => decide (i ≠ h) && rectPay w k floor no (cutRows rs i (missed s)) &&
      rectPay w k floor yes (cutRows (cutRows rs i (kept s)) h (missed s))
theorem rect_original (w : Cell→Cell→Int) (k floor : Int) (q : Board) (t : RectCover) (rs : List Row)
    (fr : fits q rs) (cert : rectPay w k floor t rs=true) : floor ≤ realBill q w rs k := by
  induction t generalizing rs with
  | leaf h g => exact le_trans (of_decide_eq_true cert) (original_box_paid _ q fr w k h g)
  | part i C yes no iy ino =>
    obtain ⟨cy,cn⟩:=Bool.and_eq_true_iff.mp cert
    cases h:C.contains (q i) with
    | true => simpa only [cut_bill] using iy _ (cut_fits rs q fr i C.contains h) cy
    | false =>
      have hn : (!C.contains (q i))=true := by rw [h]; rfl
      simpa only [cut_bill] using ino _ (cut_fits rs q fr i (fun s=> !(C.contains s)) hn) cn
  | apart i h s no yes ino iy =>
    obtain ⟨hn,cy⟩:=Bool.and_eq_true_iff.mp cert
    obtain ⟨hne,cn⟩:=Bool.and_eq_true_iff.mp hn
    have ne : i≠h := of_decide_eq_true hne
    by_cases hit:q i=s
    · have other:q h≠s:=by intro he; exact ne (q.injective (hit.trans he.symm))
      have f1:=cut_fits rs q fr i (kept s) (by simp [kept,hit])
      have f2:=cut_fits _ q f1 h (missed s) (by simp [missed,other])
      simpa only [cut_bill] using iy _ f2 cy
    · have f1:=cut_fits rs q fr i (missed s) (by simp [missed,hit])
      simpa only [cut_bill] using ino _ f1 cn
end Grid
end
section
namespace Grid
inductive SquareBook where
  | paid (m u v:Nat) (p t:Int) (endLedger:Array Int)
  | empty
  | apart (i h s:Cell) (no yes:SquareBook)
def bookPay (w:Cell→Cell→Int) (k floor:Int) : SquareBook→ List Row→Bool
  | .paid m u v p t T,rs => decide (0 < m) && ceilingScan m u v rs k p t T &&
      decide (floor≤lookup (table m u v (carry w p t) T rs) 0)
  | .empty,rs=> rs.any (fun r=>r.2.isEmpty)
  | .apart i h s no yes,rs=> decide (i≠h) && bookPay w k floor no (cutRows rs i (missed s)) &&
      bookPay w k floor yes (cutRows (cutRows rs i (kept s)) h (missed s))
theorem book_real (w:Cell→Cell→Int) (k floor:Int) (q:Board) (p:SquareBook) (rs:List Row)
    (fr:fits q rs) (checked:bookPay w k floor p rs=true) : floor≤realBill q w rs k := by
  induction p generalizing rs with
  | paid m u v h g T =>
    obtain ⟨prior,budget⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨pos,ends⟩:=Bool.and_eq_true_iff.mp prior
    exact numberedIncome m u v (of_decide_eq_true pos) w T rs q fr k h g floor (of_decide_eq_true budget) ends
  | empty =>
    obtain ⟨r,hr,h0⟩:=List.any_eq_true.mp checked
    have e:r.2=[]:=List.isEmpty_iff.mp h0
    have bad:=fr r hr
    simp [e] at bad
  | apart i h s no yes ino iy =>
    obtain ⟨hn,cy⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨hne,cn⟩:=Bool.and_eq_true_iff.mp hn
    have ne : i≠h := of_decide_eq_true hne
    by_cases hit:q i=s
    · have other:q h≠s:=by intro he;exact ne (q.injective (hit.trans he.symm))
      have f1:=cut_fits rs q fr i (kept s) (by simp [kept,hit])
      have f2:=cut_fits _ q f1 h (missed s) (by simp [missed,other])
      simpa only [cut_bill] using iy _ f2 cy
    · have f1:=cut_fits rs q fr i (missed s) (by simp [missed,hit])
      simpa only [cut_bill] using ino _ f1 cn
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
theorem pinned (q:Board)(A:M)(fit:fits q A)(i s:Cell)(owned:q i=s):fits q (pin A i s):=by
 intro j
 by_cases hj:j=i
 · subst j;simp [pin,Nat.testBit_and,Nat.testBit_two_pow,←owned,fit i]
 · have hq:(q j).val ≠ s.val:=by
     intro e;apply hj;apply q.injective;rw [owned];exact Fin.ext e
   have hb:(2^s.val:Nat).testBit (q j).val =false:=by simp [Nat.testBit_two_pow,hq,Ne.symm hq]
   simpa [pin,hj] using stripRetains _ _ _ (fit j) hb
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
def result (menu:Nat→M) (q:Board):Goal→Prop
 | .next n=>fits q (menu n)
 | .empty _ | .emptyChair _=>False
def terminal (menu:Nat→M):Goal→M→Bool
 | .empty i,A=>decide (A i=0)
 | .emptyChair s,A=>(List.finRange 64).all fun i=> !(A i).testBit s.val
 | .next n,A=>(List.finRange 64).all fun i=>decide ((A i &&& menu n i) = A i)
theorem finish (menu:Nat→M) (q:Board)(goal:Goal)(A:M)(fit:fits q A)(ok:terminal menu goal A=true):result menu q goal:=by
 cases goal with
 | empty i=>
   have x:=fit i
   rw [of_decide_eq_true ok] at x
   simp at x
 | emptyChair s=>
   obtain ⟨i,hi⟩:=q.surjective s
   have yes:=fit i
   rw [hi] at yes
   have no:=List.all_eq_true.mp ok i (List.mem_finRange i)
   simp [yes] at no
 | next n=>
   intro i
   have h:=of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange i))
   have v:=congrArg (fun m:Nat=>m.testBit (q i).val) h
   change (A i &&& menu n i).testBit (q i).val=(A i).testBit (q i).val at v
   change (menu n i).testBit (q i).val = true
   simpa only [Nat.testBit_and,fit i,Bool.true_and] using v
def check (menu:Nat→M) (g:Goal):List (Cell × Cell)→M→Bool
 | [],A=>terminal menu g A
 | (i,s)::ops,A=>sole A i s && check menu g ops (pin A i s)
theorem replay (menu:Nat→M) (q:Board)(g:Goal)(ops:List (Cell × Cell)):∀A:M, fits q A → check menu g ops A=true → result menu q g:=by
 induction ops with
 | nil=>intro A fit ok;exact finish menu q g A fit ok
 | cons z zs ih=>
   obtain ⟨i,s⟩:=z
   intro A fit ok
   obtain ⟨h,next⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (pinned q A fit i s (forced q A fit i s h)) next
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
theorem livesCrop (q:Board)(A:M)(fit:PackedOwnership.fits q A)(i:Cell)(z:Selection)(yes:meets z (q i)=true):PackedOwnership.fits q (cropped A i z):=by
 cases z with
 | pin s=>exact PackedOwnership.pinned q A fit i s (of_decide_eq_true yes)
 | window m b=>exact PackedOwnership.window q A fit i m b (of_decide_eq_true yes)
structure Exit where
 pick:Selection
 forced:List (Cell × Cell)
 toGoal:PackedOwnership.Goal
def goodEnd (known:Nat):PackedOwnership.Goal → Bool
 | .empty _|.emptyChair _=>true
 | .next n=>known.testBit n
def excluded (menu:Nat→M) (q:Board)(done:Nat):Prop:=∀n,done.testBit n=true → ¬ PackedOwnership.fits q (menu n)
theorem impossible (menu:Nat→M) (q:Board)(done:Nat)(ruled:excluded menu q done)(g:PackedOwnership.Goal)(good:goodEnd done g=true):¬PackedOwnership.result menu q g:=by
 cases g with
 | empty _|emptyChair _=>exact id
 | next n=>exact ruled n good
structure Fork where
 room:Nat
 tile:Cell
 exits:List Exit
def complete (menu:Nat→M) (f:Fork):Bool:=(List.finRange 64).all fun s=>
 !(menu f.room f.tile).testBit s.val || f.exits.any fun e=>meets e.pick s
def feeSteps (menu:Nat→M) (f:Fork):Bool:=f.exits.all fun e=>
 PackedOwnership.check menu e.toGoal e.forced (cropped (menu f.room) f.tile e.pick)
def allowedEnds (done:Nat)(f:Fork):Bool:=f.exits.all fun e=>goodEnd done e.toGoal
theorem soundFork (menu:Nat→M) (q:Board)(done:Nat)(ruled:excluded menu q done)(f:Fork)
 (covered:complete menu f=true)(reach:feeSteps menu f=true)(finish:allowedEnds done f=true):
 ¬PackedOwnership.fits q (menu f.room):=by
 intro fit
 have seat:=(List.all_eq_true.mp covered (q f.tile) (List.mem_finRange _))
 have lives:(menu f.room f.tile).testBit (q f.tile).val=true:=fit f.tile
 have side:f.exits.any (fun e=>meets e.pick (q f.tile))=true:=by simpa only [lives,Bool.not_true,Bool.false_or] using seat
 obtain ⟨exit,mem,selected⟩:=List.any_eq_true.mp side
 have toPlace:=PackedOwnership.replay menu q exit.toGoal exit.forced _ (livesCrop q (menu f.room) fit f.tile exit.pick selected) (List.all_eq_true.mp reach exit mem)
 exact impossible menu q done ruled exit.toGoal (List.all_eq_true.mp finish exit mem) toPlace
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
theorem accepts (menu:Nat→M) (q:Board)(done:Nat)(ruled:excluded menu q done)(sw:List (Nat × Nat))(refresh:usable menu q sw)(x:Step)
 (valid:gate menu done sw x=true):excluded menu q (done ||| 2^(parent x)):=by
 intro n hn
 by_cases e:n=parent x
 · subst n
   cases x with
   | fork f=>
     obtain ⟨both,c⟩:=Bool.and_eq_true_iff.mp valid
     obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp both
     exact soundFork menu q done ruled f a b c
   | sweep a b=>
     obtain ⟨pair,target⟩:=Bool.and_eq_true_iff.mp valid
     intro fit
     exact ruled b target (refresh a b (List.contains_iff_mem.mp pair) fit)
 · have tail:done.testBit n=true:=by simpa [Nat.testBit_or,Nat.testBit_two_pow,e,Ne.symm e] using hn
   exact ruled n tail
def verify (menu:Nat→M) (sw:List (Nat × Nat))(wanted:Nat):List Step→Nat→Bool
 | [],known=>known.testBit wanted
 | s::ss,known=>gate menu known sw s && verify menu sw wanted ss (known ||| 2^(parent s))
theorem soundProgram (menu:Nat→M) (q:Board)(sw:List (Nat × Nat))(refresh:usable menu q sw)(wanted:Nat)(ss:List Step):
 ∀known:Nat,excluded menu q known→verify menu sw wanted ss known=true→¬PackedOwnership.fits q (menu wanted):=by
 induction ss with
 | nil=>intro known ruled ok;exact ruled wanted ok
 | cons x xs ih=>
   intro known ruled ok
   obtain ⟨h,next⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (accepts menu q known ruled sw refresh x h) next
def roll:List Step → Nat → Nat
 | [],known=>known
 | x::xs,known=>roll xs (known ||| 2^(parent x))
def honest (menu:Nat→M) (sw:List (Nat × Nat)):List Step → Nat → Bool
 | [],_=>true
 | x::xs,known=>gate menu known sw x && honest menu sw xs (known ||| 2^(parent x))
theorem integrate (menu:Nat→M) (q:Board)(sw:List (Nat × Nat))(refresh:usable menu q sw)(xs:List Step):
 ∀known:Nat,excluded menu q known → honest menu sw xs known=true → excluded menu q (roll xs known):=by
 induction xs with
 | nil=>intro known ruled _;exact ruled
 | cons s ss ih=>
   intro known ruled valid
   obtain ⟨this,next⟩:=Bool.and_eq_true_iff.mp valid
   exact ih _ (accepts menu q known ruled sw refresh s this) next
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
namespace Grid.Sheet.FourCorner.Incidence.ActualSeats44
def limbP0:Array Nat:=#[0x7800a0c33330dedf,0x2cccce00000847b3,0xfe000000a0000001,0x80103d9bcffff,0xccce00103d9bc080,0x3ffffe00c004021c,0x1000006000100000,0x921060f06b078302,0x7e00202ffff058ce,0xfff02000080000c4,0x99fef1f2e8001080,0x4001601840000799,0xc60000100101fc08,0x4799b73ff8c330,8,0xfff02000080700c4,0xfff0200008070000,0xc88600103d9bc080,0x44800103d9bc080,0x3ffffe00c0040200]
def limbP1:Array Nat:=#[0x2cccce00004847b3,0x7800a0033330dedf,0x780000c33330dedf,0x928060f06b078302,1,0xc65039300101fc08,0xc60020300101fc08,0xf6000000a0000001,0x7f80e06ffff058ce,0xc651b9700101fc08,0x7f80000ffff058ce,0x121060f06b078302,0x7e00202fffe00000,4610185331442434,0x7e00202fffe05804,0x4799bf3ff8c330,0x4001201840000799,0xc651b97c0703fc08,0xc651b97c0000fc08,0x4799b63ff8c330]
def limbP2:Array Nat:=#[0x128060f06b078302,0x8060f06b078302,0xfff02c03480700e4,0xfff02c03480700c4,0xfff00c02000700c4,0x99fef1f2c8001080,0x2cccce00004867b3,0x4001601a40000799,0x2cccce00004007b3,0xfe000000a0000000,0x7e00202ffbf058ca,0xfff0200008070044,0x99fef1e2e8001080,0x4001600840000799,0x4799973ff8c330,0x7e00202effe04804,0x99fee1f2e8001080,0x4000400000000799,0x4719b73ff8c330,0x7e00202082005804]
def limbP3:Array Nat:=#[0x7e00202f7cc05804,0x3fffff00c004021c,0x2cccce00000027b3,0x901060f06b078302,0x7f80e04ffff058ce,0xc651b95c0702fc08,0x7e00202ffde00002,0xfff0200008000084,0x99fef1f0e8001080,0x4001601040000799,0x4799a73ff8c330,0x80101d99cffff,0x801020020ffff,0x7f80e02ffaf058ca,0xc651a9300101fc08,0x4000083ff8c330,0xcccce00004007b3,0xc00000500101fc08,0x7e00004ffaf058ca,0xc65029300101fc08]
def limbP4:Array Nat:=#[0x7e00202dffc01804,0xfff02000000000c0,0x99fed1f2c8001080,0x4000201800000799,0x4000013ff8c330,0x99fe000028001080,0x4699b63ff8c330,0x7e00202000201804,0x2088ce00000847b3,0x2c440000000847b3,0x3fffff00c006021c,0x7f81e06ffff05cce,0xc655b97c0f03fc08,0xfa000000a0000001,0x3fffff000004021c,0x7e00e06fffe058ce,0xc051b9700703fc08,0x7f80e06ffdf058cc,0xfff0000100070084,0xc651b17c0703fc08]
def limbP5:Array Nat:=#[0x4799af3ff8c330,0xc651a9300002fc08,0x4001201840000511,0x7ef1f2c8001080,0x4001201840000688,0x66000000a0000001,0x801020020a000,0x96000000a0000001,0x801020020dfff,0x908060f06b078302,0x1004006000100000,0x3ffffe00c006021c,0x1004000000100000,0x7e01e06fffe05cce,0xc055b9700f03fc08,0xfff02c0108070044,0x4000000200000799,0xc651a93c0701fc08,0xfff02c0108000020,0xfff0000040070044]
def limbP6:Array Nat:=#[0x2c44000000084091,838377463519,0x2c44000000084722,0x3fffff000002021c,0x1000004000100000,0x7e01206fffe05c0e,0xc05439700903fc08,0x7ef1f2c8001000,0xc60000100101fc00,0x7ef1f2c8000080,316763501758088,0x2ccc8000000847b3,0x801035024ffff,0xc4ce00103d9bc080,0x3ffffe012002021c,0x1000009000100000,0x902060f06b078302,0x7e00800ffff05c0e,0x907ef1f2e8002040,0x2001601840000799]
def limbP7:Array Nat:=#[0xc60000100001fc10,4,0x801015004ffff,0xc08600103d9bc080,0x3ffffe0120020200,0x7e00800fffe00002,9113784958812930,0x7e00800fffe0000c,0x7e00800fffe05800,0x904060f06b078302,2,0x4060f06b078302,0x1004006000100040,0x7f81e07ffff25cce,0xfff12c03482700e4,0x99fff1f2e8001080,0x4009601a40000799,0xc6d5b97c0f03fc08,0x4f99bf3ff8c330,0x2cccce00000867b3]
def limbP8:Array Nat:=#[0x1004006000000040,0x7f81e07ffbf25cca,0xfff12c0148270064,0x99fff1e2e8001080,0x4009600a40000799,0xc6d5a97c0f03fc08,0x4f999f3ff8c330,0xfff02c02480000c4,0xfff00c00000000c4,0x3ffffe0080040200,0x1000002000100000,0x3ffffe0040040200,0xfff02c02480700e4,0xfff02c0248060000,0x7e00202d7cc01804,0xfff02000000000c4,0x7ed1f2c8001000,0x4000201840000688,0x7ed1f2c8000080,35288525047432]
def limbP9:Array Nat:=#[0x2001601a40000799,0x7f81e07ffffa5cce,0x99fff1f2e8001081,0x4089601a40200799,0x99fff1f2e8000081,0x4089601a40200399,0xc6d5b97c0f03fc00,0xfff00000080000c0,0x4001201800000688,316762428016264,0x3fffff002002021c,0x1004001000110000,0x922060f06b078302,0x7f80a07ffff2588e,0xfff12c02482700e4,0x99fef1f2e8002041,0x2089601a40008799,0xc6d139700800fc10,0x7e00002ffff05c0e,0xc60420100400fc10]
def limbP10:Array Nat:=#[0xc60420100001fc10,0x924060f06b078302,0xfe068100a0000001,0x3fffff81c006021c,0x100400e000108040,0x7f81e05ffffa5cce,0x99fff1f2e8000002,0xc089601a40210799,0xc6d5b95c0f02fc0a,0xf8008000a0000001,0x7f81c07ffffa5cc6,0xc6d5997c0e03fc08,0xf8060000a0000001,0x2844000000084322,0x801020000cfff,0x44800101d9bc080,0x3bfffe0040040200,0x4000201840000608,0x801000020dffe,0x40800103d99c080]
def limbP11:Array Nat:=#[0x3fffbe0040040200,0xfe040000a0000001,0x3fffff012006021c,0x1004009000110000,0xc6d5b97c0f03fc10,0xfc040000a0000001,0x7f01e07ffff25cce,0xc4d5b9740000fc10,0xfa040000a0000001,0x3ffffe012006021c,0x1000009000110000,0x7e81e07fffe25cce,0xc2d5b9780000fc10,0xc6d5b9700701fc10,0xc655b9300701fc10,0x7e01001ffff2588e,0xc65139300501fc10,0x2ccc8000000867b3,0x1000001000100000,0x7e00c02fffe058c6]
def limbP12:Array Nat:=#[0xc05199300601fc10,0x7e00a02ffff05c8e,0xc60520300401fc10,0x7e00800dffe01800,0x907ed1f2e8002040,0x2000601840000799,0x4699b73ff8c330,0x3cccce00004867b3,0x3fffff81e007021c,0x100600f000118060,0x99fff1f2e8001587,0xc389601a40210799,0xc6d5b97c0f03fc0a,0x3fffff81e001021c,0x99fff1f2e8001507,0x8389601a40200799,0x3fffff81e006021c,0xfe060100a0000001,0x1000001000118060,0x99fff1f2e8001487]
def limbP13:Array Nat:=#[0x4389601a40210799,0xc6d5997c0e03fc0a,0x100600e000118060,0x309601a40210799,0xfc068100a0000001,0x3fffff01e006021c,0x1002000000118060,0xc4d5b9780f03fc0a,0x100400e000118060,0x100400e000010020,0x3ffffe002006021c,0x4089601a40210799,0x1cccce00004827b3,0xfe068000a0000001,0x7f81e03ffffa5cce,0x99fff1f2e8000004,0xc6d5b93c0f01fc0a,0x99fff1f2e8001581,0x99fff1f2e8001501,0x8089601a40010399]
def limbP14:Array Nat:=#[0xc089601a40200799,0x100400e000100040,0xfe028100a0000001,0x3fffff808002021c,0x1000008000100040,0x7f80a07ffffa588e,0xc6d1397c0503fc08,0x3ffffe810006021c,0x1cccce00004847b3,0xfe068100a0000000,0xc6d5b95c0f02fc08,0xcccce00004027b3,0xf8000100a0000001,0x7f81e03ffefa5cce,0xfff12c03082700c4,0x4089601840200799,0xc6d5b93c0f01fc08,0x4f99b73ff8c330,0x3fffbe0080040200,0x3bfffe0080040200]
def limbP15:Array Nat:=#[316762428016136,0xf8028100a0000001,0x122060f06b078302,0x7f81e03ffef25cce,0xfff12c02082700c4,0x2089601840008799,0xc6d5b9300002fc10,0xc00000500701fc10,0x7e80001ffff25cce,0xc455b9300701fc10,0x7f00001fffe25cce,0xc255b9300701fc10,0x7e00e03ffff25cce,0x1004009000100000,0x7e00e02ffff05cce,0x7e00e02fffe05cce,0x3fffff012002021c,0xc65539300501fc10,0x7e00a02fffe05c8e,0xc25539300501fc10]
def limbP16:Array Nat:=#[0xc60520300501fc10,0x7e00800ffbf05c0a,0xfff0000200000044,0x907ef1e2e8002040,0x2001600840000799,0x7e00800fffc05800,0x907ef1f2c8002040,0x2001601800000799,0x907ef1f2c8002000,0xc60000100001fc00,0x907ef1f2c8000040,387131172194201,0x3ffffe0020020200,0x1000008000100000,0x3ffffe0100020200,0x124060f06b078302,0xccce00103d9bc480,0x7f89e07ffffa5cce,0xc6d5b97c4f03fc0a,0xccce00103d9bc400]
def limbP17:Array Nat:=#[0x3fffff01e007021c,0x100400f000118060,0x7f09e07ffff25cce,0xc4d5b9784f03fc0a,0x92000000a0000001,0xc40000100101fc00,0x94000000a0000001,0xc20000100101fc00,0x99fef1f2e8002547,0xfe048100a0000001,0x3ffffe008006021c,0x7f81607ffffa5c4e,0x99fef1f2e8002147,0xc6d4b97c0b03fc10,0x3fffff816006021c,0x3ffffe804006021c,0xc6d5b95c0f02fc10,0x2cccce00004027b3,0xfe040000a0000000,0xc6d5b93c0f01fc10]
def limbP18:Array Nat:=#[0x1004009000010000,0x7f81e06efff04cce,0xfff02403480500e4,0x99fee1f2e8002041,0x2081201a40008799,0xc645b97c0f03fc10,0x4800003ff8c330,0x7f81e07ffdf25ccc,0xfff00001002700a4,0x99fef1f0e8002041,0x2089601240008799,0xc6d5b17c0f03fc10,0xfff02402480500e4,0xc08000100701fc10,0x7e00005ffef25cce,0x801008998ffff,0x3fffff81e00f021c,0x99fff1f2e8003587,0xc389601a40610799,0xc6d5b97c4f03fc1a]
def limbP19:Array Nat:=#[14,6,0x7e00200f7cc05804,0xc60000100001fc08,0x7e00002f7cc05804,0xc60000100100fc08,0x4800101d9bc080,0x3fffff81e00e021c,0x99fff1f2e8002547,0xa389601a40408799,0xc6d5b97c0f03fc12,0x99fff1f2e8000547,0xa389601a40400399,0xc6d5b97c0f03fc02,0xa389601a40008799,0x3fffff81e008021c,0x1000004000118060,0x99fff1f2e8002147,0x100600b000118060,0x1002002000118060]
def limbP20:Array Nat:=#[0x1004009000118060,0x1004009000008060,0x20004e00000867b3,0x2009601a40000799,0xf8000080a0000001,0xeefe00103d9bc480,0x3fffff81e00f021f,0x90f060f06b078302,0x7f89e05ffffa5cce,0xfff12c03483f44fc,0x99fff1f2e80035c5,0xe2e9733a40618799,0xc6f5bb5c4f02fc1a,15,0x92f060f06b078302,0x99fff1f2e80035c7,0xe389601a40618799,4504632215175938,0x99fff1f2e8003547,0xa389601a40608799]
def limbP21:Array Nat:=#[13,9,0xc6d5b97c4f03fc12,0x3fffff01e00e021c,0xc4d5b9784f03fc12,0x7e00e03ffbf25cca,0xfff12c0048270064,0x99fef1e2e8002041,0x2089600a40008799,0xc655a9300701fc10,0x9fef1f2e8002041,0x2089601a40008400,0x907ef1f2e8002041,0x907ef1f2e8002001,0x89601a40008399,0x99fff1f2e80025c7,0xe389601a40418799,11,0x99fff1f2e80015c7,0xe389601a40218799]
def limbP22:Array Nat:=#[7,0xfe278180a00002a9,0xe3e9733a48618799,0xc6f5bb7c4f03fc1a,0xcccce00004867b3,0xfe278180a00002a8,0xfe278180a0000001,0xf8010000a0000001,0x3fffff81a00d021f,0x100600d000118060,0x7f89a07ffffa5c8e,0xe3e9723a48618799,0xc6f53b7c4d03fc1a,0xf8200000a0000001,0xeefe00103d9bc400,0x3fffff01e00f021f,0xe3c9733a48618799,0xc4d5bb780f03fc1a,0x3cccce00004067b3,0x12f060f06b078302]
def limbP23:Array Nat:=#[0x7f89e07ffefa5cce,0xfff12c03083f44dc,0xe3e9733848618799,0xc000021c4f03fc1a,0xc02000180f03fc1a,0xfff12c0348184418,0xe3e0132008618799,0x223000103d9bc480,0x3fffff81e00f0203,0x7e00e03efff24cce,0xfff12402482500e4,0x907ee1f2e8002040,0x2009201a40000799,0xc645b9300701fc10,0x3800a0c33330dedf,0x801000020fffe,0x3fffbe0100020200,0x28cc8000000843b3,0x801020000efff,0x3bfffe0100020200]
def limbP24:Array Nat:=#[387131172194073,0x3cccce00004967b3,0xe6f5bb7c4f03fc1a,0x4f99bf3ff9f337,0x3cccce00000107b3,0x82f060f06b078302,0x7f89e07fffda5cce,0xfff12c03403f44f8,0x99fff1f2c80035c7,0xe3e9733a08618799,0xc6f5ba7c4f03fc1a,0x4f99be3ff9f337,0x26f5bb7c4f03fc1a,0x4f99bf3ff93007,0x2840000000084322,0x801020000cfef,0x40000101d9bc080,0x3bfbfe0080040200,4610047892423426,0x7e00002f6cc05804]
def limbP25:Array Nat:=#[0x7ef1b2c8000080,0x4798b63ff8c310,0x2044000000084322,0x33fffe0080040200,4538784167723778,0x7e00002b7cc05804,0x7eb1f2c8000080,0x4599b63ff88330,0x2804000000084322,0x8010200008eff,0x2bbffe0080040200,4573968522773250,0x7e0000273cc05804,0x7e70f2c8000080,316762428015624,0x4389b63ff84130,0x801020000ceff,0x3bbffe0080040200,4504082459099906,0x7e00002f3cc05804]
def limbP26:Array Nat:=#[0x7ef0f2c8000080,0x4789b63ff8c130,0x8010200008fff,0x2bfffe0080040200,4504632181621506,0x7e0000277cc05804,0x7e71f2c8000080,316762428016128,0x4399b63ff84330,563499556575,0x86000000a0000001,0x2bfff80080040200,4503600315727874,0x7e0000277c005804,0x7e71f208000080,0x60000100100fc08,0x4399b03ff84330,4504631644750594,4504630553739522,0x23fffe0080040200]
def limbP27:Array Nat:=#[4504631644258306,0x7e0000237cc05804,0x7e31f2c8000080,0x4199b63ff80330,4504631627973122,4504630554230786,0x460000100100fc08,0x4399b03ff80000,288621649631,0x860000100100fc08,0x4199b63ff84000,0x4399b63ff80330,4504630553739778,0x4399b03ff80330,4504631627972610,0x7e0000277cc04804,0x7e0000267cc01000,0x7e61f2c8000080,0x4319b63ff80330,0xfff0000008000040]
def limbP28:Array Nat:=#[0x7e61f0c8000080,316728068277760,0x4319a63ff80330,0x7e00002678c01000,0xfff0000008000080,0x7e61e2c8000080,316693708539392,0x4319963ff80330,0x8000f06b078302,0x92f0f9f97b078302,0x99fff3f2e80035c7,0xe6fdbb7c4f03fc1a,0x4fd9bf3ff9fb37,0x92f0f8f97b078302,0x92f098091b078302,0xfc078182a48802a9,0xeefe00103d9bc080,0x3fffff01e06f021f,0x92f0f9f97b37b302,0x99fff3f2e8020000]
def limbP29:Array Nat:=#[0xe4ddbb780f03fc1a,0xfe278182a48802a9,0xfe278182048802a9,0x2c44000000080722,0x400000080000000,0x8010000209200,0x2333300040040200,4610184794571266,0x7e00202d7c801004,0x7ec1e088001000,0x4000001840000688,0x820000100101fc00,0x4619843ff8c330,0x40000100100fc08,0x20000100100fc08,0x780020c33330dedf,0x2cc48000000847b3,0xfe00000020000001,0x801035024ffdf,0x3ff7fe012002021c]
def limbP30:Array Nat:=#[0x902060b06b058302,0x7e00800f5ff0540e,0xfff0280248010000,0x907ef172e8002040,0x2001401840000798,0x4791b73ff8c230,0x904060b06b058302,0x8060d06b068302,0x8020000a078302,0x80400009038302,0x8000706b038302,0x8000f069078302,0x80000029078002,0x8000f049078302,0x8000f008000102,0x8000f049000002,0x8000f048078202,0x8000f008078002,0x8000f008000202,0x8000f048078002]
def limbP31:Array Nat:=#[0x3fffff81e06f021f,0x99fff3f2e8067dc7,0x99fff3f2e8004800,0xfa278182a48802a9,0x3ffffe81e06f021f,0x100200f000118060,0x7e89e07fffea5cce,0x99fff3f2e8040000,0xe3a9733a48618799,0xe2fdbb744f03fc1a,0x3ffffe00006f021f,0x92f0f9f978303002,0xfe278382a48802a9,0x15e80103d9bcffff,0xeefe00103d9bc482,0x3fffff89e0ef1a1f,0x100610f016538060,0x9af0f9f97b37b302,0x7f89e0fffffa5cce,0x99fff3f2e8067dd7]
def limbP32:Array Nat:=#[0xebe9733a68618f99,0xe6fdbbfc4f07fe1a,0x2cccce00004947b3,0xfe278302a48802a9,0x3fffff89e0cf121f,0x100610f014538060,0x98f0f9f97b37b302,0x7f89e0dffffa5cce,0x99fff3f2e8067dd5,0xeae9733a60000b99,0xe6fdbbdc4f06fe1a,0xebe9733a68618799,0x3fffff89e0e01a1f,0x3fffff89e0ef021f,0x100610f016420000,0x100610f016118060,0x1000100014118060,0x100600f002118060,0x15e00103d9bcffff,0x3fffff89e06f021f]
def limbP33:Array Nat:=#[0x869733a48618799,0xe6fdbb7c4f03fc00,0xfa278382a48802a9,0x3ffffe89e0ef021f,0x100200f002118060,0x7e89e0ffffea5cce,0x99fff3f2e8027dd7,0x29733a68618799,0xe2fdbbf44f07fe00,0xe3e9733a68618799,0xe6fdbbfc4f07fc1a,0x3fffff89e0cf021f,0x1000000002118060,0xe2e9733a60618799,0xe6fdbbdc4f06fc1a,0x3ffffe08008f021f,9008315304312831,0x9ae0f9f97b37b302,0x99fff3f2e8067d97,0xc3e9733a68610799]
def limbP34:Array Nat:=#[0xc00103d9bcffff,0x15000103d9bcffff,0x780020433330dedf,0x2ccc8000000827b3,0x2200000080000000,0x8010350249201,0x233331012006021c,0x7e00e02f7fe05006,0xfff02802480600e4,0x907ec1e0c8002001,0x81401a40008399,0xc405a0300701fc10,0x4619863ff8c330,0x8060f04b078202,0x7840e0c33330dedf,0xbcccce00004967b3,0xeefe00103d9bc4c2,0xbfffff89e0ef1a1f,0x100610f016d38060,0x9af0f9f9fb37b302]
def limbP35:Array Nat:=#[0x7f89e0fffffa7cce,0x99fff3f3e8067dd7,0xebe9f33a6a619f99,0xe6fdbbfc4f07fe3a,0x4fd9bfbff9fb37,0xeefe00103d9bc042,0x9ab0f9f9fb37b302,0x99fff3f3e8066dd7,0xebe9f33a6a419f99,0xe6fdbbfc4f07fe32,0x3cc4ce00004867b3,0xfe06810020000001,0x80103d9bcffdf,0x3ff7ff81c006021c,0x100400e000008000,0x921060b06b058302,0x7f81e07f5ffa54ce,0xfff12803482600e4,0x99fff172e8001581,0xc089401a40200798]
def limbP36:Array Nat:=#[0x4f91bf3ff8c230,0x2844000000080322,0x8010200008201,0x2333300080040200,0x7e00002678801000,0x7e41e088000080,34359739904,0x4219843ff80330,0x7e00002200001000,0x2cc4ce00004867b3,0xfe04000080000001,0x80000103d9bc080,0x3ff7ff0120060200,0x922060b06b058302,0x7f81e07f5ff254ce,0xfff12802482600e4,0x99fef172e8002041,0x2089401a40008798,0x924060b06b058302,0x9bf0f9f9fb37b302]
def limbP37:Array Nat:=#[0x99fff3f3e80e7dd7,0x104fd9bfbff9fb37,31,0x99fff3f3e00e7dd7,0x100fd9bfbff9fb37,0x928060b06b058302,0xff278382a48802a9,0x55e80103d9bcffff,0xbfffffc9e0ef1a1f,0x140690f016d38060,0x7fc9e0fffffa7cce,0x99fff3f3e80efdd7,0xe7fdbbfe4f07fe3a,0x45e80103d9bcffff,0xbfffffc9e0e71a1f,0x40690f016d38060,0x9b70f9f9fb37b302,0x99fff3f3e80eddd7,0xebe9f33a6a219f99,0xe7fdbbfe4f07fe2a]
def limbP38:Array Nat:=#[23,0xfec1e0c7b378dedf,0xfffffe000449ffff,0xfe278382a48892fd,0x2fea010fffffffff,0xfffe0010fffff4c3,0xffffff89e8e71e1f,0x100610f016dffeff,0x9f70ffffffffff82,0xff89e0fffffa7cce,0xfffd3e674dfffffe,0xffffffffe4065fd7,0xebeffffbfe3fdfff,0xe6fdbbfdffdfff2f,0x7ffffffff9fb37,0xff278382a488b2fd,0x7fea010fffffffff,0xffffffc9e8ef1e1f,0x140698f016fffeff,0x9ff0ffffffffff82]
def limbP39:Array Nat:=#[0xffc9e0fffffe7cce,0xffffffffe096ffd7,0xebfffffbfeffdfff,0xe7fdbbffffdfff7f,0x7faa010fffffffff,0xffffffc9e8ee1e1f,0x9fd0ffffffffff82,0xffffffffe106ff57,0xabfffffbfefedfff,29,0x77ea010fffffffff,0xfffe0010fffff483,0x9fb0ffffffffff82,0xffffffffe206efd7,0xebfffffbfedfdfff,0xe7fdbbffffdfff77,27,0xfffe0010fffffce3,0xffffffffef9effd7,0x107ffffffff9fb37]
def limbP40:Array Nat:=#[0xfffe0010fffff823,0xffffffffe80effd7,0xff279382a488b2ff,0x7fea0b0fffffffff,0x1cfffffffff9fb37,0xffffffffe00effd7,0xcbffffffff9fb37,0x7fea0a0fffffffff,0xff279382a488b6ff,0xfffe0092fffffce3,0xffffffc9e8ef3e1f,0x9ff4ffffffffff82,0xffffffffefbeffdf,0xeffffffbfeffffff,0x5cfffffffff9fb37,0xfffe0002fffffce3,0xffffffc9e8ef3a1f,0xffffffffefaeffde,0xef7ffffbfefffbff,0x5c7ffffffff9fb37]
def limbP41:Array Nat:=#[0x7faa090fffffffff,0xfffe0080fffffce3,0xffffffc9e8ee3e1f,0x9fd4ffffffffff82,0xffffffffeebeff5f,0xaffffffbfefeffff,0x58fffffffff9fb37,0xffffffffffffffff,63]
def limbG0:Array (Array Nat):=#[limbP0,limbP1,limbP2,limbP3,limbP4,limbP5,limbP6,limbP7,limbP8,limbP9,limbP10,limbP11,limbP12,limbP13,limbP14,limbP15,limbP16,limbP17,limbP18,limbP19]
def limbG1:Array (Array Nat):=#[limbP20,limbP21,limbP22,limbP23,limbP24,limbP25,limbP26,limbP27,limbP28,limbP29,limbP30,limbP31,limbP32,limbP33,limbP34,limbP35,limbP36,limbP37,limbP38,limbP39]
def limbG2:Array (Array Nat):=#[limbP40,limbP41]
def limbAll:Array (Array (Array Nat)):=#[limbG0,limbG1,limbG2]
def limbRead (i:Nat):Nat:=(((limbAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev limb:Nat→Nat:=limbRead
def diagramP0:Array Nat:=#[0xe0340c02c0a0240801c060140400c0200400,0xe0340c02c0a03c0801c060140400c0200400,0xe0340c02c0a0400801c060140400c0200400,0xe0340c02c0a0240801c060141100c0200400,0xe0340c02c0a0240801c0604c1200c0200400,0xe0340c02c0a03c0801c060140400c0205000,0xe0340c02c0a0240801c0604c1200c0200415,0xe0340c02c0a0240801c0604c1200c0200416,0x180340c02c0a0240805c060140400c0200400,0xe0341902c0a03c0801c060140400c0205000,0xe0341a02c0a03c0801c060140400c0205000,0xe0340c02c0a0240801c0604c1200c1b00416,0x180340c02c0a03c0805c060140400c0200400,0x180340c02c0a0400805c060140400c0200400,0x180340c02c0a0240805c060141100c0200400,0x180340c02c0a0240805c0604c1200c0200400,0xe0341d02c0a03c1c01c060140400c0205000,0xe0341902c0a03c1c01c060140400c0205000,0xe0341902c0a03c1e01c060140400c0205000,0xe0340c02c0a0242007c0604c1200c1b00416]
def diagramP1:Array Nat:=#[0xe0340c02c0a024220840604c1200c1b00416,0x180340c02c0a03c0805c060140400c0205000,0x180340c02c0a0240805c0604c1200c0200415,0x180340c02c0a0240805c0604c1200c0200416,0xe08c1d02c0a03c1c01c060140400c0205000,0xe0340c0900a024220840604c1200c1b00416,0x180341902c0a03c0805c060140400c0205000,0x180341a02c0a03c0805c060140400c0205000,0x180340c02c0a0240805c0604c1200c1b00416,0xe08c2502c0a03c1c01c060140400c0205000,0xe08c2602c0a03c1c01c060140400c0205000,0xe09c0c0900a024220840604c1200c1b00416,0x180341d02c0a03c1c05c060140400c0205000,0x180341902c0a03c1c05c060140400c0205000,0x180341902c0a03c1e05c060140400c0205000,0x180340c02c0a024200a00604c1200c1b00416,0x180340c02c0a024220a40604c1200c1b00416,0xe08c2502c0a0a81c01c060140400c0205000,0xe08c2502c0a0ac1c01c060140400c0205000,0xe08c2502c0a0b01c01c060140400c0205000]
def diagramP2:Array Nat:=#[0xe09c0c0902d024220840604c1200c1b00416,0x1808c1d02c0a03c1c05c060140400c0205000,0x180340c0900a024220a40604c1200c1b00416,0xe08c250bc0a0a81c01c060140400c020b800,0xe08c250bc0a0a81c01c060140400c0205000,0xe0d80c0d4340cc3201c060140400c310c000,0xe0e80c0e438024370840604c1200c1b00416,0xe09c0c0902d0243b0840604c1200c1b00416,0xe09c0c0902d0243c0840604c1200c1b00416,0x1808c2502c0a03c1c05c060140400c0205000,0x1808c2602c0a03c1c05c060140400c0205000,0x1809c0c0900a024220a40604c1200c1b00416,0xe08c250bc0a0a81c01c060f40400c020b800,0xe08c410bc0a0a8400fc060140400c020f800,0xe1180c1144410c420840604c1200c1b00416,0xe09c0c0902d0243c0840604c1211c1b00416,0xe09c0c0902d0243c0840604c121201b00416,0x1808c2502c0a0a81c05c060140400c0205000,0x1808c2502c0a0ac1c05c060140400c0205000,0x1808c2502c0a0b01c05c060140400c0205000]
def diagramP3:Array Nat:=#[0x1809c0c0902d024220a40604c1200c1b00416,0xe12c4a0d4340cc4907c060140400c310c000,0xe0d84d0d4340cc4907c060140400c0213000,0xe0d84f0d4340cc4e07c060140400c0213000,0xe1500c14c52144500840604c1200c1b00416,0xe1580c14c55144500840604c1200c1b00416,0xe1580c14c52144570840604c1200c1b00416,0xe09c0c0902d0243c0840604c121201b16016,0xe09c0c0902d0243c0840604c121201b16416,0x1808c250bc0a0a81c05c060140400c020b800,0x1808c250bc0a0a81c05c060140400c0205000,0x180d80c0d4340cc3205c060140400c310c000,0x180e80c0e438024370a40604c1200c1b00416,0x1809c0c0902d0243b0a40604c1200c1b00416,0x1809c0c0902d0243c0a40604c1200c1b00416,0xe08c5c0bc0a0a85b01c061680400c020b800,0xe08c600bc0a0a85f01c061780400c5d0b800,0xe19063114441886101c060140400c0205000,0xe0d8650d4340cc4907c060140400c0213000,0xe09c0c1982d0243c0840604c121201b16416]
def diagramP4:Array Nat:=#[0xe09c0c1a0670243c0840604c121201b16416,0xe09c0c1a0670243c0840604c121a86916416,0xe09c0c1a0670243c0840604c121b06b16416,0x1808c250bc0a0a81c05c060f40400c020b800,0x1808c410bc0a0a8401b4060140400c020f800,0x181180c1144410c420a40604c1200c1b00416,0x1809c0c0902d0243c0a40604c1211c1b00416,0x1809c0c0902d0243c0a40604c121201b00416,0xe08c5c0bc0a0a85b01c6e1680400c020b800,0xe08c720bc0a0a87101c701bc0400c5d0b800,0xe0d8751d0341cc4907c060140400c310c000,0xe0d8750d4341d84907c060140400c310c000,0xe0d8750d4341dc4907c060140400c310c000,0xe09c0c1a0670243c0840604c121b06b1e016,0xe09c0c1a0670243c0840604c121b06b1e879,0x1812c4a0d4340cc490a0060140400c310c000,0x180d84d0d4340cc490a0060140400c0213000,0x180d84f0d4340cc4e0a0060140400c0213000,0x181500c14c52144500a40604c1200c1b00416,0x181580c14c55144500a40604c1200c1b00416]
def diagramP5:Array Nat:=#[0x181580c14c52144570a40604c1200c1b00416,0x1809c0c0902d0243c0a40604c121201b16016,0x1809c0c0902d0243c0a40604c121201b16416,0xe08c7e0bc0a0a87d01c7c1ec0400c5d0b800,0x1808c5c0bc0a0a85b05c061680400c020b800,0x1808c600bc0a0a85f05c061780400c5d0b800,0x1819063114441886105c060140400c0205000,0x180d8650d4340cc490a0060140400c0213000,0x1809c0c1982d0243c0a40604c121201b16416,0x1809c0c1a0670243c0a40604c121201b16416,0x1809c0c1a0670243c0a40604c121a86916416,0x1809c0c1a0670243c0a40604c121b06b16416,0xe09c801a07f0243c0840604c121b06b1e879,0xe09c0c208810243c0840604c121b06b1e879,0x8d0348c22c8a0248922087218852100220c00,0x8d0348c22c8a0248922087218852380220c00,0x8d0348c22c8a0248922087218851200220c00,0x8d0348c22c8a02489220872188f1200220c00,0x8d0348c22c8a0248922087240121200220c00,0x8d0348c22c8a0249122087240121200220c00]
def diagramP6:Array Nat:=#[0x8d0348c22c8a0249324887240121200220c00,0x8d0348c22c8a0249424887240121200220c00,0x960348c22c8a0248925487218852100220c00,0x960348c22c8a0248925487218852380220c00,0x960348c22c8a0248925487218851200220c00,0x960348c22c8a02489254872188f1200220c00,0x960348c22c8a0248925487240121200220c00,0x960348c22c8a0249125487240121200220c00,0x960348c22c8a0249325c87240121200220c00,0x960348c22c8a0249425c87240121200220c00,0x1808c5c0bc0a0a85b05c6e1680400c020b800,0x1808c720bc0a0a87105c701bc0400c5d0b800,0x180d8751d0341cc490a0060140400c310c000,0x180d8750d4341d8490a0060140400c310c000,0x180d8750d4341dc490a0060140400c310c000,0x1809c0c1a0670243c0a40604c121b06b1e016,0x1809c0c1a0670243c0a40604c121b06b1e879,0xe2789d2709b2689901c981680400c020b800,0xe298a5290a3288a101ca01680400c0227c00,0x8d0348c22c8a29c8922087218852100220c00]
def diagramP7:Array Nat:=#[0x8d0348c22c8a2a08922087218852100220c00,0x960348c22c8a29c8925487218852100220c00,0x960348c22c8a2a08925487218852100220c00,0x1808c7e0bc0a0a87d05c7c1ec0400c5d0b800,0xe09c801a07f0243c084aa2a4121b06b1e879,0xe09c801a07f0243c0847c2ac121b06b1e879,0xe09c0c208810243c0847c2ac121b06b1e879,0xe09c0c208810243c084aa2a4121b06b1e879,0x8d0348c22c8a2b08922087218852100220c00,0x8d0348c22c8a2b48922087218852100220c00,0x960348c22c8a2b08925487218852100220c00,0x960348c22c8a2b48925487218852100220c00,0x1809c801a07f0243c0a40604c121b06b1e879,0x1809c0c208810243c0a40604c121b06b1e879,0xe158802c4b02bcae0847c2ac121b06b1e879,0xe1580c2ccb22bcae084aa2a4121b06b1e879,0x8d0348c2d08a2b08922087218852100220c00,0x960348c2d08a2b08925487218852100220c00,0x182789d2709b2689905c981680400c020b800,0x18298a5290a3288a105ca01680400c0227c00]
def diagramP8:Array Nat:=#[0xe2789d2dcb6268b501c981680400c020b800,0xe2789d2dcb62689901c981680400c020b800,0xe278ba2e4b82689901c981680400c020b800,0xe09c802f07f2ec3c0847c2ac121b06b1e879,0xe09c0c2f4812ec3c084aa2a4121b06b1e879,0x8d034c5310c3308c1300bf2f80400c020b800,0x8d034c72d08a2b0c622087218852100220c00,0x8d034c82d08a2b08922087218852100220c00,0x96034c5310c3308c1324bf2f80400c020b800,0x96034c72d08a2b0c625487218852100220c00,0x96034c82d08a2b08925487218852100220c00,0x1809c801a07f0243c0a4aa2a4121b06b1e879,0x1809c801a07f0243c0a47c2ac121b06b1e879,0x1809c0c208810243c0a47c2ac121b06b1e879,0x1809c0c208810243c0a4aa2a4121b06b1e879,0xe278d033cce268cd0fccc32c0400cca05000,0xe2789d2dcb6268b501c981680400cca0b800,0xe278d32dcb6268d201c981680400cd10b800,0xe2789d2dcb6268b501c981680400cd40b800,0xe15880364b02bcae0847c360d73586b35479]
def diagramP9:Array Nat:=#[0xe158802c4b02bcae0847c370db3686b1e879,0x8d034e0310c326899300df3780400cdd0b800,0x8d034e0310c330899300df3780400cdd0b800,0x8d034e3310c3308e2300df3780400ce10b800,0x8d034e8310c3308e7300e63940400ce40b800,0x8d034e9310c330899300df3780400cdd0b800,0x8d034ea310c330899300df3780400cdd0b800,0x8d034ec310c3308eb300bf2f88500c020b800,0x8d034f02d08a2b0ef300ee178852105d3b400,0x8d034f22d08a2b0f13008721885210023b400,0x8d3d88c3d4f42bcf324887240121200220c00,0x96034e0310c326899324df3780400cdd0b800,0x96034e0310c330899324df3780400cdd0b800,0x96034e3310c3308e2324df3780400ce10b800,0x96034e8310c3308e7324e63940400ce40b800,0x96034e9310c330899324df3780400cdd0b800,0x96034ea310c330899324df3780400cdd0b800,0x96034ec310c3308eb324bf2f88500c020b800,0x96034f02d08a2b0ef324ee178852105d3b400,0x96034f22d08a2b0f13248721885210023b400]
def diagramP10:Array Nat:=#[0x963d88c3d4f42bcf325c87240121200220c00,0x18158802c4b02bcae0a47c2ac121b06b1e879,0x181580c2ccb22bcae0a4aa2a4121b06b1e879,0xe278fc3ecfa268b501cf93e00400cca3dc00,0xe278fc3fcfe268b501cf93f40400cca3dc00,0xe278fc3ecfa268b501cf94000400cca3dc00,0xe2790541103268d201d0232c0400d013dc00,0xe278fc3ecfa268b501d064000400cca3dc00,0xe278ba41cfa268b501d064000400cca3dc00,0xe278fc33cfa268b501d064000400cca3dc00,0xe2790b33cfa268e201d0a4240400d083dc00,0xe278fc33cfa268b501d0c4000400cca3dc00,0xe278fc33cfa268b501d0d4000400cca3dc00,0xe278fc33cfa268b501ccc4000400cca3dc00,0xe2790543d03268d201ccc4380400d013dc00,0xe278fc33cfa268b501ccc32c0400cca3dc00,0xe2791433d132691201ccc32c0400d1144000,0xe278fc33d15268b501ccc32c0400cca3dc00,0xe278fc45d16268b501ccc32c0400cca3dc00,0xe278fc46115268b501ccc32c0400cca3dc00]
def diagramP11:Array Nat:=#[0xe278fc46115268b501d1932c0400cca3dc00,0xe2789d2dd15268b501d1932c0400cca3dc00,0xe2791e2dd152691d01d1c46c0400d1a3dc00,0xe2789d2dd15268b501c9832c0400cca3dc00,0xe2789d2dcb6268b501c9832c0400cca3dc00,0xe2789d2dcb6268b501c9847c0400cca3dc00,0xe2789d2dcb6268b501c981680400cca3dc00,0xe279222dcb6268cd0fc981680400d2148000,0xe4a52849cb64992507c981680400d2448c00,0xe09c0c2f4812ec3c084aa4a8db3686b1e879,0xe09c0c4b0812ec3c084aa4acd73586b35479,0x8d278e0310c3268b5300df3780400cca0b800,0x8d278e0310c3268b5300df3780400d2d0b800,0x8d278e0310c3268b5300df3780400cdd0b800,0x8d278e0310c326899300df3780400cdd0b800,0x8d035324c4c34c12f4b8df3780400cdd48c00,0x8d035334c4c34c12f4b8df3780400cdd48c00,0x8d034ea310c330899300df3788500cdd0b800,0x8d03535310c330934300df3788500ce10b800,0x8d03537310c330936300e63948500ce40b800]
def diagramP12:Array Nat:=#[0x8d034ea310c330938300df3788500cdd0b800,0x8d034ea310c330938300df3788500cdd27c00,0x8d034ea2d08a2b13a3013937885210dd3b400,0x8d035372d08a2b13b3007039485210e43b400,0x8d034ea2d08a2b13a3008737885210dd3b400,0x8d0353d2d08a2b0f1300874f085210dd3b400,0x8d0353f2d08a2b13e300871ec85210e43b400,0x8d0353d2d08a2b0f13008721885210dd3b400,0x8d035402d08a2b0f13008721885210dd3b400,0x8d034f22d08a2b0f13008721885210dd3b400,0x8d0d88c511435094122087218852100220c00,0x8d09c8c51d462ed4524887240121200220c00,0x8d09d4951d482ed4524887240121200220c00,0x8d09c8c52d4a2ed4524887240121200220c00,0x8d09c8c52d4a2ed452494d530121200220c00,0x8d09c8c52d4a2ed45248ee538121200220c00,0x96278e0310c3268b5324df3780400cca0b800,0x96278e0310c3268b5324df3780400d2d0b800,0x96278e0310c3268b5324df3780400cdd0b800,0x96278e0310c326899324df3780400cdd0b800]
def diagramP13:Array Nat:=#[0x96035324c4c34c12f53cdf3780400cdd48c00,0x96035334c4c34c12f53cdf3780400cdd48c00,0x96034ea310c330899324df3788500cdd0b800,0x9603535310c330934324df3788500ce10b800,0x9603537310c330936324e63948500ce40b800,0x96034ea310c330938324df3788500cdd0b800,0x96034ea310c330938324df3788500cdd27c00,0x96034ea2d08a2b13a3253937885210dd3b400,0x96035372d08a2b13b3247039485210e43b400,0x96034ea2d08a2b13a3248737885210dd3b400,0x960353d2d08a2b0f1324874f085210dd3b400,0x960353f2d08a2b13e324871ec85210e43b400,0x960353d2d08a2b0f13248721885210dd3b400,0x96035402d08a2b0f13248721885210dd3b400,0x96034f22d08a2b0f13248721885210dd3b400,0x960d88c511435094125487218852100220c00,0x9609c8c51d462ed4525c87240121200220c00,0x9609d4951d482ed4525c87240121200220c00,0x9609c8c52d4a2ed4525c87240121200220c00,0x9609c8c52d4a2ed4525d4d530121200220c00]
def diagramP14:Array Nat:=#[0x9609c8c52d4a2ed4525cee538121200220c00,0x182789d2dcb6268b505c981680400c020b800,0x182789d2dcb62689905c981680400c020b800,0x18278ba2e4b82689905c981680400c020b800,0x1809c802f07f2ec3c0a47c2ac121b06b1e879,0x1809c0c2f4812ec3c0a4aa2a4121b06b1e879,0xe279523ecfa2695101cf93e15000cca3dc00,0xe279573ecfa2695601d555515300d083dc00,0xe159592c4b02bcae0847c370db369581e879,0xe1595b2c4b02bcae0847c370db3695a1e879,0x8d278e03115c268b5300df4000400cca3dc00,0x8d27961311602695f300df5780400d5d3dc00,0x8d278e03115c268b5300df5880400cca3dc00,0x8d278e0310c3268b5300df5880400cca3dc00,0x8d278e0310c3268b5300df58c0400cca3dc00,0x8d278e0310c3268b5300df3780400cca3dc00,0x8d27964310c3268cd220df3780400d2148000,0x8d12d674c4c34992f4b8df3780400d6659400,0x8d5b96d5b16b5a969301683780400cdd0b800,0x8d119735c9715c16f300df3780400cdd0b800]
def diagramP15:Array Nat:=#[0x8d0e9755b16b5d169301683780400cdd0b800,0x8d034ea4c4c34c1764b8df3788500cdd48c00,0x8d034ea310c330938300df378855dcdd27c00,0x8d034ea310c330938300df37885210dd27c00,0x96278e03115c268b5324df4000400cca3dc00,0x9627961311602695f324df5780400d5d3dc00,0x96278e03115c268b5324df5880400cca3dc00,0x96278e0310c3268b5324df5880400cca3dc00,0x96278e0310c3268b5324df58c0400cca3dc00,0x96278e0310c3268b5324df3780400cca3dc00,0x9627964310c3268cd254df3780400d2148000,0x9612d674c4c34992f53cdf3780400d6659400,0x965b96d5b16b5a969325683780400cdd0b800,0x96119735c9715c16f324df3780400cdd0b800,0x960e9755b16b5d169325683780400cdd0b800,0x96034ea4c4c34c17653cdf3788500cdd48c00,0x96034ea310c330938324df378855dcdd27c00,0x96034ea310c330938324df37885210dd27c00,0x18278d033cce268cd1b4cc32c0400cca05000,0x182789d2dcb6268b505c981680400cca0b800]
def diagramP16:Array Nat:=#[0x18278d32dcb6268d205c981680400cd10b800,0x182789d2dcb6268b505c981680400cd40b800,0x1815880364b02bcae0a47c360d73586b35479,0x18158802c4b02bcae0a47c370db3686b1e879,0x17c2797b5e9792695101cf95e15000cca3dc00,0x17d2797b5e9792695101cf95e15000cca3dc00,0xe09d7f4b0812ed7e084aa4acd73586b35479,0xe09d814b0812ed80084aa4acd73586b35479,0xe09d814b0812ed80084aa4ad823586b35479,0x8d2798661584268b5300f960c0400cca3dc00,0x8d2798962187268b5300f94000400cca3dc00,0x8d2798662984268b5300f960c0400cca3dc00,0x8d2798962987268b5300f962c0400cca3dc00,0x8d2798662984268b5300f94000400cca3dc00,0x8d279616298d2695f3018c5880400d5d3dc00,0x8d2798662984268b53018e4000400cca3dc00,0x8d278e031184268b53018e4000400cca3dc00,0x8d278e031184268b53018f4000400cca3dc00,0x8d278e031184268b5301904000400cca3dc00,0x8d278e031184268b5301914000400cca3dc00]
def diagramP17:Array Nat:=#[0x8d278e031184268b5300df4000400cca3dc00,0x8d034ea310c330938300df37885210dd64800,0x8d034ea310c330938300df37885210dd3b400,0x8d034ea64c8a30938300df37885210dd3b400,0x962798661584268b5324f960c0400cca3dc00,0x962798962187268b5324f94000400cca3dc00,0x962798662984268b5324f960c0400cca3dc00,0x962798962987268b5324f962c0400cca3dc00,0x962798662984268b5324f94000400cca3dc00,0x96279616298d2695f3258c5880400d5d3dc00,0x962798662984268b53258e4000400cca3dc00,0x96278e031184268b53258e4000400cca3dc00,0x96278e031184268b53258f4000400cca3dc00,0x96278e031184268b5325904000400cca3dc00,0x96278e031184268b5325914000400cca3dc00,0x96278e031184268b5324df4000400cca3dc00,0x96034ea310c330938324df37885210dd64800,0x96034ea310c330938324df37885210dd3b400,0x96034ea64c8a30938324df37885210dd3b400,0x18278fc3ecfa268b505cf93e00400cca3dc00]
def diagramP18:Array Nat:=#[0x18278fc3fcfe268b505cf93f40400cca3dc00,0x18278fc3ecfa268b505cf94000400cca3dc00,0x182790541103268d205d0232c0400d013dc00,0x18278fc3ecfa268b505d064000400cca3dc00,0x18278ba41cfa268b505d064000400cca3dc00,0x18278fc33cfa268b505d064000400cca3dc00,0x182790b33cfa268e205d0a4240400d083dc00,0x18278fc33cfa268b505d0c4000400cca3dc00,0x18278fc33cfa268b505d0d4000400cca3dc00,0x18278fc33cfa268b505ccc4000400cca3dc00,0x182790543d03268d205ccc4380400d013dc00,0x18278fc33cfa268b505ccc32c0400cca3dc00,0x182791433d132691205ccc32c0400d1144000,0x18278fc33d15268b505ccc32c0400cca3dc00,0x18278fc45d16268b505ccc32c0400cca3dc00,0x18278fc46115268b505ccc32c0400cca3dc00,0x18278fc46115268b505d1932c0400cca3dc00,0x182789d2dd15268b505d1932c0400cca3dc00,0x182791e2dd152691d05d1c46c0400d1a3dc00,0x182789d2dd15268b505c9832c0400cca3dc00]
def diagramP19:Array Nat:=#[0x182789d2dcb6268b505c9832c0400cca3dc00,0x182789d2dcb6268b505c9847c0400cca3dc00,0x182789d2dcb6268b505c981680400cca3dc00,0x18279222dcb6268cd1b4981680400d2148000,0x184a52849cb6499250a0981680400d2448c00,0x1809c0c2f4812ec3c0a4aa4a8db3686b1e879,0x1809c0c4b0812ec3c0a4aa4acd73586b35479,0x19d2799c66d9a6659865cf96599500d9405000,0x19d2797b6819f26951678f95e15000cca3dc00,0xe09d814b0812ed80684aa4ad823586b35479,0x1a42797b68da226951300f960d5000cca3dc00,0x1a52797b68da226951300f960d5000cca3dc00,0x8d279a66158426951300f960d5000cca3dc00,0x8d279a861584269563015569d5300d083dc00,0x8d0d9ad6b1ab6a9a9300df3788500d660c000,0x8d034ea6bdae30938300df37885210dd3b400,0x8d034ea311b030938300df37885210dd3b400,0x8d034ea6c9b130938300df37885210dd3b400,0x1b5279a66d1b326951324f95e15000cca3dc00,0x1a5279a66d1b326951324f95e15000cca3dc00]
def diagramP20:Array Nat:=#[0x96279a66158426951324f960d5000cca3dc00,0x96279a861584269563255569d5300d083dc00,0x960d9ad6b1ab6a9a9324df3788500d660c000,0x96034ea6bdae30938324df37885210dd3b400,0x96034ea311b030938324df37885210dd3b400,0x96034ea6c9b130938324df37885210dd3b400,0x1b8279526ddb62695105cf93e15000cca3dc00,0x17d279526ddb62695105cf93e15000cca3dc00,0x18279523ecfa2695105cf93e15000cca3dc00,0x18279573ecfa2695605d555515300d083dc00,0x18159592c4b02bcae0a47c370db369581e879,0x181595b2c4b02bcae0a47c370db3695a1e879,0x19d279bb6e99f66551678f96599500db93dc00,0x19d279bb6e99f66551678f96599500dbd6f000,0x19d279bb6e99f66551678f96599500dbe3dc00,0x19d279c470d9f665c2679c17019500dbf3dc00,0x19d279c97219f664e26795571dc600dc53dc00,0x19d279bb6e99f66551678f96599500cca3dc00,0x19d4a5cf7399f735cc72cf96599500d2172800,0x19d279d07219f664e26795571dc600d083dc00]
def diagramP21:Array Nat:=#[0x19d2797b6e99f66551678f96599500cca3dc00,0x19d2797b6e99f74551678f96599500cca3dc00,0x19d2797b6e99f26951678f96599500cca3dc00,0x19d2797b7499f26951678f96599500cca3dc00,0x19d2797b6819f26951678f96599500cca3dc00,0x19d2797b6819f26951678f9751d300cca3dc00,0x8d0e9d9761d7759d53016837885210dd3b400,0x8d09c8c52d4a2ed45248ee770db76c0220dda,0x8d09c8c7814a2ed45248ee77cd77780277400,0x960e9d9761d7759d53256837885210dd3b400,0x9609c8c52d4a2ed4525cee770db76c0220dda,0x9609c8c7814a2ed4525cee77cd77780277400,0x1809d7f4b0812ed7e0a4aa4acd73586b35479,0x1809d814b0812ed800a4aa4acd73586b35479,0x1809d814b0812ed800a4aa4ad823586b35479,0x19d78de26e99f66551678f96599500db978400,0x19d7adea7a5e879de6794f96599500db979000,0x19d78de26e99f66551678f96599500db93dc00,0x19d7b5ec6e99f66551678f96599500db93dc00,0xe7d5814b1f42edf37c8aa7c5f07bc6b7b879]
def diagramP22:Array Nat:=#[0xe7ed814b1fa2edf97e0aa7dd823586b7d879,0xe80d8180a012ee007fcaa7f9827f46b7f079,0xe8258180a082ee07818aa815828106b7f079,0xe8418183e0e2ee0d830aa82d828286b35479,0xe8621783e162ee15850aa84d8282a1235611,0xe8418183e0e2ee0d864aa82d828286b35479,0xe8621783e162ee15868aa84d8282a1235611,0xe87d8183e1e2ee1d870aa86d828286b7d879,0xe8418183e0e2ee0d880aa82d828286b35479,0xe88e2283e162ee15884aa84d8282a1235611,0xe88e2583e162ee15884aa84d8282a1235624,0xe89a1783e1e2ee1d880aa86d828286b7d879,0xe89e1783e0e2ee0d880aa82d828286b35479,0xe8a61783e162ee158a0aa84d8282a1235624,0xe89e1783e0e2ee0d8a8aa82d828286b35479,0xe89e1783e0e2ee2b8a8aa82d828286b35479,0xe8ba1783e2d2ee2c8a8aa82d828286b35479,0xe8ca178c6308be2c8a8aa82d828286b35479,0xe8de178da358d2338a8aa82d828286b35479,0x1809d814b0812ed808e0aa4ad823586b35479]
def diagramP23:Array Nat:=#[0x19d8f23b6ea3a665518e4f96599500db978400,0x19d78de26e99f665518f4f96599500db978400,0x19d78de26e99f665518f8f96599500db978400,0x19d8f24472243664e2909559064000e3f78400,0x19d8f23b6ea3a665518e4f96599500e4578400,0x19d8f23b6ea3a665518e4f96599500e4678400,0xe9424f93a4d2be4c92c7c928db9264891e24,0xe8de518da358d2338a8aa82d828295835479,0xe8de528da358d2338a8aa82d828295a35479,0x8d9748c9725b96a599608795c8595a5595253,0x969748c9725b96a599788795c8595a5595253,0x187d5814b1f42edf397caa7c5f07bc6b7b879,0x187ed814b1fa2edf9980aa7dd823586b7d879,0x1880d8180a012ee00984aa7f9827f46b7f079,0x188258180a082ee07988aa815828106b7f079,0x188418183e0e2ee0d98caa82d828286b35479,0x188621783e162ee15990aa84d8282a1235611,0x188418183e0e2ee0d994aa82d828286b35479,0x188621783e162ee15998aa84d8282a1235611,0x1887d8183e1e2ee1d99caa86d828286b7d879]
def diagramP24:Array Nat:=#[0x188418183e0e2ee0d9a0aa82d828286b35479,0x1888e2283e162ee159a4aa84d8282a1235611,0x1888e2583e162ee159a4aa84d8282a1235624,0x1889a1783e1e2ee1d9a0aa86d828286b7d879,0x1889e1783e0e2ee0d9a0aa82d828286b35479,0x188a61783e162ee159a8aa84d8282a1235624,0x1889e1783e0e2ee0d9acaa82d828286b35479,0x1889e1783e0e2ee2b9acaa82d828286b35479,0x188ba1783e2d2ee2c9acaa82d828286b35479,0x188ca178c6308be2c9acaa82d828286b35479,0x188de178da358d2339acaa82d828286b35479,0x19d8f23b6ea6d66551908f99b19500e4578400,0x19d8f23b6ea6e66551908f99b19500e4578400,0x19d8f2759d2736667290a719c19500e6f78400,0x19d8f23b6ea3a66551908f99b19500e4578400,0x19d8f23b6ea3a66551908f99d99500e4578400,0x19d8f23b6ea3a66551908f96599500e4578400,0x19d8f23b6ea3a665519dcf96599500e4578400,0x19d8f281a027f6667e9f67c9ee7a9e67878400,0x19d8f28aa268866687a1a85a127a9e683a0800]
def diagramP25:Array Nat:=#[0x19d8f281a2e7f6667e9f67c9ee7a9e67878400,0x19d8f281a2e7f6667e9f67ca327a9e67878400,0x19d8f281a2e7f6667e9f67ca367a9e67878400,0x19d8f281a2e7f6667e9f68ea367a9e67878400,0x19d8f281a2e7f6667e9f68fa367a9e67878400,0x19d8f281a2e7f6667e9f690a367a9e67878400,0x19d8f281a2e7f6667e9f691a367a9e67878400,0x19d8f295a526d6655190a91a4e7aa4a4578400,0x19d8f29ca6e9a666999f698a5d959e69678400,0x19d8f29ea767f6667e9f691a367a9e67878400,0x19d8f2a2a868866687a1aa0a7e7a9e683a0800,0x19d8f29ea767f6667e9f4f9a367a9e67878400,0x19d8f29ea767f6667e9f4f9a8e7a9e67878400,0x19d8f29ea767f6667e9f4f99b27a9e67878400,0x17c8f29ea9ea66667ea94f99b195a927878400,0x19d8f29ea767f6667e9f4f99b195aa27878400,0x19d8f29ea767f6667e9f4f99b27aaa67878400,0x8dad2b3acab1ac2af22139ab885ab6acaaeaa,0x96ad2b3acab1ac2af25539ab885ab6acaaeaa,0x189424f93a4d2be4cad47c928db9264891e24]
def diagramP26:Array Nat:=#[0x188de518da358d2339acaa82d828295835479,0x188de528da358d2339acaa82d828295a35479,0x19db02bfafabd666bcaeebaae6b89e678adeb6,0x1b5b02c5b12c3666bcb0abaae6c19e678adeb6,0x19db02bfafabd666bcaeebaae67a9e678adeb6,0xeb40fcb3eceb36ccb2ecab2485b22c7b1a53,0xeb5e52b5ad58d2d48a8aab4d82b4a48b4624,0xeb5e52b5ad58d2d88a8aab4d82b4a48b4624,0x8d974eab86e0b7edeb74dfb72dbb22dab6653,0x96974eab86e0b7edeb88dfb72dbb22dab6653,0x2e6b96bfafae4666bcb8ebaae6b89e678adeb6,0x19dba2bfafae7666bcaeebaae6b89e678adeb6,0x18b40fcb3eceb36ccba6cab2485b22c7b1a53,0x18b5e52b5ad58d2d49acaab4d82b4a48b4624,0x18b5e52b5ad58d2d89acaab4d82b4a48b4624,0x2e6b96f0afaef666eeb8eedbb2b8baeeaadeb6,0x2f8b96f7bdaf5666eebd2f3bcab8bc6eaadeb6,0x2f8c1b05c1303c0b01c02ffbfafdbf2fbbeaf9,0x2e6c1b0fc3b0dc0b0cc2f0ac26fdc2307beaf9,0x315c1b0fc5313c0b0cc4b0ac46fdc4307beaf9]
def diagramP27:Array Nat:=#[0x31cc1b1bc6b19c0b0cc630ac2717c5b07beaf9,0x2e6c7f0fc3b1ec0b0cc2f0ac271dc2307beaf9,0x2e6c7f0fc3b1ec0b0cc2f0ac2720c2307beaf9,0x2e6c7f0fc3b1ec0b0cc2f0ac26fdc2307beaf9,0x2e6c7f0fc3b21c0b0cc2f0ac26fdc2307beaf9,0x2e6c930fc3b1ec0b0cc2f0ac271dc8f22beaf9,0x2e6c9b0fc3b25c0b0cc2f0ac271dc8f22beaf9,0x2e6c7f0fc3b1ec0b0cc2f0ac271dc8f22beaf9,0x2e6c7f0fc3b1ec0b0cc2f0ac271dc9f22beaf9,0x2e6cbb0fcb72cc0b0ccaf0acab29c8f28beaf9,0x2e6cbb0fcb72cc0b0ccaf0acab29c8f22beaf9,0x2e6ccf0fccb31c0b0ccaf0acc32fc8f22beaf9,0x315ceb0fce738c0b0ccdf0acdb35cd322beaf9,0x33ccef3bcef3bcef3bcef3bcef3bcef3bcef3b]
def diagramG0:Array (Array Nat):=#[diagramP0,diagramP1,diagramP2,diagramP3,diagramP4,diagramP5,diagramP6,diagramP7,diagramP8,diagramP9,diagramP10,diagramP11,diagramP12,diagramP13,diagramP14,diagramP15,diagramP16,diagramP17,diagramP18,diagramP19]
def diagramG1:Array (Array Nat):=#[diagramP20,diagramP21,diagramP22,diagramP23,diagramP24,diagramP25,diagramP26,diagramP27]
def diagramAll:Array (Array (Array Nat)):=#[diagramG0,diagramG1]
def diagramRead (i:Nat):Nat:=(((diagramAll[i/400]?).getD #[])[(i/20)%20]?.getD #[])[i%20]?.getD 0
abbrev diagram:Nat→Nat:=diagramRead
def compact (n:Nat):Nat:=
 let code:=diagram n
 limb ((code >>> 0)%2^10) ||| ((limb ((code >>> 10)%2^10) ||| ((limb ((code >>> 20)%2^10) ||| ((limb ((code >>> 30)%2^10) ||| ((limb ((code >>> 40)%2^10) ||| ((limb ((code >>> 50)%2^10) ||| ((limb ((code >>> 60)%2^10) ||| ((limb ((code >>> 70)%2^10) ||| ((limb ((code >>> 80)%2^10) ||| ((limb ((code >>> 90)%2^10) ||| ((limb ((code >>> 100)%2^10) ||| ((limb ((code >>> 110)%2^10) ||| ((limb ((code >>> 120)%2^10) ||| ((limb ((code >>> 130)%2^10) ||| ((limb ((code >>> 140)%2^10) ||| ((0) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)) <<< 64)
def move (a mask n:Nat):Nat:=
 let changed:=a &&& mask
 (a ^^^ changed) ||| (changed <<< n)
def exactChairBoard (n:Nat):Nat:=move (move (move (move (move (move (move (move (move (move (move (move (compact n) 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2048) 0x3fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1024) 0xfffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000 512) 0xfffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffc000000000000000000000 256) 0xfffffe000000000000000000000000000000000000000000000000000000000000000000000001ffffffff00000000000000000000000000000000000000000000000000000000000000000003ffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000003ffffffe000000000000000000000000000000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000007fe0000000000000000000000000000000000000000000000000000000000000000000000000000001fffffff800000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000003fffffe000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffe000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffff800000 128) 0x3fe00000000000000000000000000000000000fffffe00000000000000000000000000000001f800000000000000000000000000000000000001fffff00000000000000000000000000000000000ff0000000000000000000000000000000003ffffffc0000000000000000000000000000000000000007fffff800000000000000000000000000000003ffe000000000000000000000000000000000001ffffff0000000000000000000000000000000004000000000000000000000000000000001ff80000000000000000000000000000000000000000007e000000000000000000000000000000001ffffff00000000000000000000000000000000000000001ffff000000000000000000000000000000000007ffff80000000000000000000000000000000003fffff80000000000000000000000000000000000000000020000000000000000000000000000000000000003fff00000000000000000000000000000000001fffffe0000000000000000000000000000000000000003ffc0000000000000000000000000000000000001ffffffc000000000000000000000000000000007ffffe0000000000000000000000000000000000000007fffffff000000000000000000000000000000000000000003ffffffe00000000000000000000000000000000000000007fffe0 64) 0x3c000000000000000018000000000000000000ffffc000000000000000000000000000000001000000000000000007f000000000000000000001ffff800000000000000000000000000000000000ff0000000000000000800000000000000003fc000000000000000000003fffff0000000000000000007fff00000000000000000000000000000000003e000000000000000001ffe00000000000000001ffe0000000000000000000f800000000000000040000000000000003e00000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000001fff8000000000000000000ffff000000000000000000001e0000000000000000000fff80000000000000000000000000000000000007800000000000000003e000000000000000000007ffffe0000000000000000000020000000000000001ffffe0000000000000000003ff00000000000000000ff80000000000000001fff8000000000000000001fff000000000000000000003fc00000000000000003ffc000000000000000001f800000000000000000000380000000000000007e00000000000000000001fffe00000000000000000007ffff8000000000000000000ffffe000000000000000000003fffe0000000000000000001ffffe00000000000000000007e00000000000000000000 32) 0x30000000030000000018000000040000000000ffe00000000000000000000000000000000000000000008000000000000000000ffe0000000001ffc00000000070000000000000000fe000000000ff0000000000000000800000007c00000003c000000003f000000000003ff00000000000f0000000007c0000000000ff80000000000000004000000000000000000000000001fe000000001c00000001e0000000001f80000000000000000000000000040000000000000000000000000000000000000000100000000007ff000000000003ff0000000000000000007c0000000000000000000000001fc0000000007e000000000fe0000000000ffe0000000001c00000001f0000000000ff00000000000000000000000007fe00000000006000000000000000003c00000001f000000000007f000000000001ffc00000000020000000000000001fe00000000001e0000000003f800000000c00000000fe00000000400000001800000000007e000000001f8000000000fc00000000003e000000003000000003f0000000003f8000000018000000007c00000000000300000000000000000000000001fff800000001fc0000000001fe0000000007ff000000000078000000000fe00000000001fe00000000003fe0000000001ffe00000001ffc0000000001800000000007e00000001fe00000000000000001f 16) 0x800000000000010000000040003c00000f000001f000000003e00000000000000000000000100000000780000000600000fe00001f80001f0000030000060000000000000000c0000180000f000000000000000008000000000000000000000300003c0000f8000003800000ff80000c0000c00007c0003000000ff00000000000000000000000000003e00000000000001c00001e000180002000180001f0000180000600000000000000000000004000000000000000000020000000000000000000010000c000007f00000ff000003c00000fe0000000000007c0000000000000000000000001e0000300000600001c0000e00001800000fe00001fe000180000000100000000000e00000f000000000000000000007e00001e000000000100000000400003000020001c0000f000000600000ff000001e000003f000000000000000000001800001f80000000001e000030000060000800020000fc0000000000000000000007e000007e0001c000180000400000000003f0000030000180002000080003c0000c000030000060001000060000700003f000000300008000000000000000000001fe0000000001f00003c00001800001c00007800000f00000600007c0000800001f800000000001e000003f80001800001f8000000001fe00003e0000000007e000007e00000001f00001e000000000001c0000 8) 0x20080400020000e000080000040003003000800f001000c000003000000000000000000000000000000080780000000001e00e001c01e00001e00e00000e006010000000000000000300180600800c000000000000000000000000780000000000200c030000080060002007800fe0000080000c030000000000f000f00080000000000000000000000000380000000001e001002001e00018040200010000180080180600001000000000c000000000040000000000000000000001e0000000000000000000000003f007000e00fc00c002003c0080018000000000780000020000000000000001801c0100000e0060000100200c01e00007e00e001c01f800010000000010000000f000801000f008000000000000000000001c01001800004000080000040300200c02000100200800fc00001c00f000c001001e002000c000000000000000000000001e00780001801c0100000e0060000804020100800000010000000000000000001e00780001c00018060000200000c003000fc03000010000001008040000200c030000080040000008060100700003c00f000000008000000000000000006001e001e0000001e00c03002001806001003007007c00c00e0000100700300000001e007800018001001e002000600000001e0078000001e001002001e0000000001e007800000001e00801e0000000000000000000 4) 0x1000400020000c0010000000000000c30f0870f0c00f000000030e00000000000000000000000000000007800000000600108000000000061810800030818600000000000000000000c000600840c3000000000000000000000007840000000380100030003087861f801878708000070800300030004000030f0c0c0f00000000000000000000000000038600000000001810801800000100002000100001870860006000400f000000000000000000400000000000000000000000000000000000000000100000000870f0c00fc3000000000008400000000000078400000000000000000000000180100030818600001080108000000000108000001f86001000400020000c000f0c08400c0f00000000000000000000078180108187800020100000004000c010802000100000870c000060000c0f0000108000000000000020000000000000000781818786000001801000308186001000002010084000001000000000000000078181878600000020006000400000000000c0c0030000108040200000400380100030003087840000100060108700000000c0c0030008000000000000000006001818000000061810803000180006001080087087c30000c000600840c300000781818786000000108000001f8600000781818786000000181080180000000007818187860000000000840000000000000000030000 2) 0x24000000000003200400000004000330c0021000021000c00000c000000000000000000000000000000001e00000000001e0061e1801e00000000600080000001000000000000000c3321000021330c00000000000000800000001e100000000e0040c0c0c0801e00000061e1800000002040c0c0c08100000c00333300080000000000000000400000000e18000000001e000000001e000000408000408000002100000000210000000000000000000000000000000000000000021e00000000000000000040000c3f210000213f0c0c00210000210000000000001e000000200000000000000000000040c0800000001e000000001e0000000061e1800000004000000000003300003321213300000000000000000000001e000000001e000000408000000033020040800040801200330000000033000c3e0061e1801f0c000080000000000000001e00001e000000000040c08000000000004000402100020040800040000000001e00001e0000000000000000001f000c003333000c000e000000800081000e0040c0c0c0801e002000400000001c000c003333000c00000000000000000000001e00001e000000000040c0800000001e000021801f0c0c3321000021330c00001e00001e000000000061e180000000001e00001e0000001e000000001e0000001e00001e000000001e12121e000000000000000c0000 1
end Grid.Sheet.FourCorner.Incidence.ActualSeats44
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
def certifiedSweeps2:List (Nat×Nat):=[(169,184),(56,57),(24,37),(28,80),(103,132),(160,180),(104,160),(134,218),(120,121),(86,113),(6,8),(1,0),(47,48),(219,208)]
def certifiedSweeps20:List (Nat×Nat):=[(57,87),(86,92),(180,75)]
def certifiedSweeps38:List (Nat×Nat):=[(219,370),(102,219),(7,72),(434,435),(418,434),(381,410),(395,437),(385,386),(409,438),(399,400),(329,332),(270,326),(201,228),(220,342),(20,57),(59,233),(301,423),(272,280),(146,241),(323,424),(274,302),(149,242),(152,425),(35,36),(47,427),(21,28),(430,440),(251,368),(128,243),(449,450),(448,449),(343,441),(238,275),(188,236),(166,188),(331,189)]
def certifiedSweeps44:List (Nat×Nat):=[(289,466),(468,526),(7,11),(9,10),(160,161),(247,248),(397,517),(233,234),(340,290),(272,273),(405,518),(258,259),(355,304),(411,519),(521,533),(23,28),(26,27),(281,282),(460,461),(524,498),(544,535),(549,550),(553,549)]
end Grid.Sheet.FourCorner.Incidence.CodedOriginal
end
section
namespace Grid.Sheet.FourCorner.Incidence.CausalPaidRoom44
open Grid Incidence.CodedOriginal
abbrev room:= ActualSeats44.exactChairBoard
abbrev receipts:= certifiedSweeps44
abbrev fullPage0:List BitProgram.Step:=segment 401 42
theorem group0:runPage room receipts fullPage0 0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c=true:=by decide +kernel
theorem settled0 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c):out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55e75fd27f4b98a891b25448d97a45555566599eab7c8cafd4f9a9ab5ebffe77f39fe9e5e18cc35f6eff:=by
 have p:=pageIsTrue room q receipts f fullPage0 _ h group0
 have k:BitProgram.roll fullPage0 0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c=0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55e75fd27f4b98a891b25448d97a45555566599eab7c8cafd4f9a9ab5ebffe77f39fe9e5e18cc35f6eff:=by decide +kernel
 rwa [k] at p
abbrev fullPage42:List BitProgram.Step:=segment 443 42
theorem group42:runPage room receipts fullPage42 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55e75fd27f4b98a891b25448d97a45555566599eab7c8cafd4f9a9ab5ebffe77f39fe9e5e18cc35f6eff=true:=by decide +kernel
theorem settled42 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55e75fd27f4b98a891b25448d97a45555566599eab7c8cafd4f9a9ab5ebffe77f39fe9e5e18cc35f6eff):out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55f75fd27f4bd8a891b2ff48d97ffffffd66799fabff9cbfdef9abff5ebfff77fb9fe9f5f9ece35f6eff:=by
 have p:=pageIsTrue room q receipts f fullPage42 _ h group42
 have k:BitProgram.roll fullPage42 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55e75fd27f4b98a891b25448d97a45555566599eab7c8cafd4f9a9ab5ebffe77f39fe9e5e18cc35f6eff=0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55f75fd27f4bd8a891b2ff48d97ffffffd66799fabff9cbfdef9abff5ebfff77fb9fe9f5f9ece35f6eff:=by decide +kernel
 rwa [k] at p
abbrev fullPage84:List BitProgram.Step:=segment 485 42
theorem group84:runPage room receipts fullPage84 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55f75fd27f4bd8a891b2ff48d97ffffffd66799fabff9cbfdef9abff5ebfff77fb9fe9f5f9ece35f6eff=true:=by decide +kernel
theorem settled84 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55f75fd27f4bd8a891b2ff48d97ffffffd66799fabff9cbfdef9abff5ebfff77fb9fe9f5f9ece35f6eff):out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68ebfeba45555152afffff75fd2ffffd9f891b2fffffffffffffd667fffabffbcfffefbffff5ebfff77fb9fe9f5f9ece35f6eff:=by
 have p:=pageIsTrue room q receipts f fullPage84 _ h group84
 have k:BitProgram.roll fullPage84 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68e8eaba45555152a2a55f75fd27f4bd8a891b2ff48d97ffffffd66799fabff9cbfdef9abff5ebfff77fb9fe9f5f9ece35f6eff=0x1945f5be9fd5aaab2aed7fec7ffffd1feada68ebfeba45555152afffff75fd2ffffd9f891b2fffffffffffffd667fffabffbcfffefbffff5ebfff77fb9fe9f5f9ece35f6eff:=by decide +kernel
 rwa [k] at p
abbrev fullPage126:List BitProgram.Step:=segment 527 42
theorem group126:runPage room receipts fullPage126 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68ebfeba45555152afffff75fd2ffffd9f891b2fffffffffffffd667fffabffbcfffefbffff5ebfff77fb9fe9f5f9ece35f6eff=true:=by decide +kernel
theorem settled126 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68ebfeba45555152afffff75fd2ffffd9f891b2fffffffffffffd667fffabffbcfffefbffff5ebfff77fb9fe9f5f9ece35f6eff):out room q 0x1945f7be9fd5aaab2aed7fec7ffffd1feadaebfffeba455557fffffffff7fffffffd9ffffffffffffffffffffffffffbfffbdfffefbffff5ebfff77fb9fe9f5f9ece35f6eff:=by
 have p:=pageIsTrue room q receipts f fullPage126 _ h group126
 have k:BitProgram.roll fullPage126 0x1945f5be9fd5aaab2aed7fec7ffffd1feada68ebfeba45555152afffff75fd2ffffd9f891b2fffffffffffffd667fffabffbcfffefbffff5ebfff77fb9fe9f5f9ece35f6eff=0x1945f7be9fd5aaab2aed7fec7ffffd1feadaebfffeba455557fffffffff7fffffffd9ffffffffffffffffffffffffffbfffbdfffefbffff5ebfff77fb9fe9f5f9ece35f6eff:=by decide +kernel
 rwa [k] at p
abbrev fullPage168:List BitProgram.Step:=segment 569 42
theorem group168:runPage room receipts fullPage168 0x1945f7be9fd5aaab2aed7fec7ffffd1feadaebfffeba455557fffffffff7fffffffd9ffffffffffffffffffffffffffbfffbdfffefbffff5ebfff77fb9fe9f5f9ece35f6eff=true:=by decide +kernel
theorem settled168 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f7be9fd5aaab2aed7fec7ffffd1feadaebfffeba455557fffffffff7fffffffd9ffffffffffffffffffffffffffbfffbdfffefbffff5ebfff77fb9fe9f5f9ece35f6eff):out room q 0x1945f7bebfd5aaab7fffffecfffffd7feadaebfffefa455557fffffffff7ffffffff9ffffffffffffffffffffffffffffffbffffffbfffffeffffffffffffffffffffffffff:=by
 have p:=pageIsTrue room q receipts f fullPage168 _ h group168
 have k:BitProgram.roll fullPage168 0x1945f7be9fd5aaab2aed7fec7ffffd1feadaebfffeba455557fffffffff7fffffffd9ffffffffffffffffffffffffffbfffbdfffefbffff5ebfff77fb9fe9f5f9ece35f6eff=0x1945f7bebfd5aaab7fffffecfffffd7feadaebfffefa455557fffffffff7ffffffff9ffffffffffffffffffffffffffffffbffffffbfffffeffffffffffffffffffffffffff:=by decide +kernel
 rwa [k] at p
abbrev fullPage210:List BitProgram.Step:=segment 611 42
theorem group210:runPage room receipts fullPage210 0x1945f7bebfd5aaab7fffffecfffffd7feadaebfffefa455557fffffffff7ffffffff9ffffffffffffffffffffffffffffffbffffffbfffffeffffffffffffffffffffffffff=true:=by decide +kernel
theorem settled210 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f7bebfd5aaab7fffffecfffffd7feadaebfffefa455557fffffffff7ffffffff9ffffffffffffffffffffffffffffffbffffffbfffffeffffffffffffffffffffffffff):out room q 0x1945f7bebffffabffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by
 have p:=pageIsTrue room q receipts f fullPage210 _ h group210
 have k:BitProgram.roll fullPage210 0x1945f7bebfd5aaab7fffffecfffffd7feadaebfffefa455557fffffffff7ffffffff9ffffffffffffffffffffffffffffffbffffffbfffffeffffffffffffffffffffffffff=0x1945f7bebffffabffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by decide +kernel
 rwa [k] at p
abbrev fullPage252:List BitProgram.Step:=segment 653 15
theorem group252:runPage room receipts fullPage252 0x1945f7bebffffabffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff=true:=by decide +kernel
theorem settled252 (q:Board)(f:balances room q receipts)(h:out room q 0x1945f7bebffffabffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff):out room q 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by
 have p:=pageIsTrue room q receipts f fullPage252 _ h group252
 have k:BitProgram.roll fullPage252 0x1945f7bebffffabffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff=0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff:=by decide +kernel
 rwa [k] at p
theorem realInitialRoomExcluded (q:Board)(f:balances room q receipts)(funded:out room q 0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c):¬supports q (room 553):=by
 have s0:=settled0 q f funded
 have s42:=settled42 q f s0
 have s84:=settled84 q f s42
 have s126:=settled126 q f s84
 have s168:=settled168 q f s126
 have s210:=settled210 q f s168
 have s252:=settled252 q f s210
 exact s252 553 (by decide)
end Grid.Sheet.FourCorner.Incidence.CausalPaidRoom44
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
def agrees (i s:Cell) : List Row → List Cell → Bool
  | [],[]=>true
  | r::rs,t::ts=>decide (r.1=i ↔ t=s) && agrees i s rs ts
  | _,_=>false
theorem true_mark (q:Board) (rs:List Row) (i s:Cell) (given:q i=s) :
    agrees i s rs (rs.map fun r=>q r.1)=true := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have h:r.1=i ↔ q r.1=s:=by rw [←given];exact ⟨congrArg q,fun h=>q.injective h⟩
    simp [agrees,h,ih]
def markedFloor (i s:Cell) (rs:List Row) (last:Int) : List PlacedBill → Int
  | []=>last
  | b::t=>if agrees i s rs b.seats then min b.value (markedFloor i s rs last t) else markedFloor i s rs last t
theorem marked_le_last (i s:Cell) (rs:List Row) (last:Int) (bs:List PlacedBill) :
    markedFloor i s rs last bs ≤ last := by
  induction bs with
  | nil=>rfl
  | cons b t ih=>
    simp only [markedFloor]
    split
    · exact le_trans (min_le_right ..) ih
    · exact ih
theorem marked_le_one (i s:Cell) (rs:List Row) (last:Int) (b:PlacedBill) {bs:List PlacedBill}
    (mem:b∈bs) (real:agrees i s rs b.seats=true) : markedFloor i s rs last bs ≤ b.value := by
  induction bs with
  | nil=>simp at mem
  | cons c t ih=>
    rcases List.mem_cons.mp mem with eq|inc
    · subst c;simp [markedFloor,real]
    · simp only [markedFloor];split
      · exact le_trans (min_le_right ..) (ih inc)
      · exact ih inc
theorem owner_income (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k cap:Int) (i s:Cell)
    (given:q i=s) (once:(rs.map Prod.fst).Nodup) (fit:fits q rs) :
    markedFloor i s rs (cap+1) (priced k cap [] 0 0 0 (rs.map (offered w))) ≤ realBill q w rs k := by
  by_cases cheap:realBill q w rs k ≤ cap
  · have member:=true_original_listed q rs w k cap once fit cheap
    exact marked_le_one i s rs (cap+1) _ member (true_mark q rs i s given)
  · apply le_trans (marked_le_last ..);omega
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
def buildPriceLine (k cap:Int) : List (PhysicalWindow × List Offer) → PriceLine
  | []=>⟨fun x y=>k*(x^2+y^2),fun _ x y p=>let v:=k*(x^2+y^2)+p
                                       if v ≤ cap then [⟨[],v⟩] else []⟩
  | (window,r)::t=>
    let rest:=buildPriceLine k cap t
    let low:=onWindow window fun x y=>leastOffer (fun o=>o.pay+rest.low (x+o.x) (y+o.y)) r
    ⟨low,fun us x y p=>if cap < p+low x y then [] else r.flatMap fun o=>
        if o.seat∈us then [] else (rest.scan (o.seat::us) (x+o.x) (y+o.y) (p+o.pay)).map (seated o.seat)⟩
theorem cached_catalogue_correct (k cap:Int) (parts:List (PhysicalWindow × List Offer)) :
    (buildPriceLine k cap parts).low=honestSuffix k (parts.map Prod.snd) ∧
    ∀u x y p,(buildPriceLine k cap parts).scan u x y p=priced k cap u x y p (parts.map Prod.snd) := by
  induction parts with
  | nil=>exact ⟨rfl,fun _ _ _ _=>rfl⟩
  | cons a t ih=>
    rcases a with ⟨wind,r⟩
    obtain ⟨al,sc⟩:=ih
    constructor
    · funext x y;simp only [buildPriceLine,window_exact,al,List.map_cons,honestSuffix]
    · intro u x y p;simp only [buildPriceLine,window_exact,al,sc,List.map_cons,priced,honestSuffix];rfl
def ownCatalog (rs:List Row) (w:Cell→Cell→Int) (k cap:Int) : List PlacedBill :=
  (buildPriceLine k cap (actualParts w rs)).scan [] 0 0 0
theorem conditionalIncome (q:Board) (rs:List Row) (w:Cell→Cell→Int) (k cap:Int) (i s:Cell)
    (given:q i=s) (once:(rs.map Prod.fst).Nodup) (fit:fits q rs) :
    markedFloor i s (orderedRows rs) (cap+1) (ownCatalog rs w k cap) ≤ realBill q w rs k := by
  let ss:=orderedRows rs
  have p:ss.Perm rs:=schedule_perm rs
  have eq:realBill q w ss k=realBill q w rs k:=by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←eq];unfold ownCatalog
  rw [(cached_catalogue_correct ..).2 [] 0 0 0]
  have lr:(actualParts w rs).map Prod.snd=ss.map (offered w):=window_rows _ _
  rw [lr]
  exact owner_income q ss w k cap i s given ((p.map Prod.fst).nodup_iff.mpr once) (fun j hj=>fit j (p.mem_iff.mp hj))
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
def paySlice (den:Int) (w:Del8.Wage) (A:Cell→List Cell) (r c:Cell→Int) (a:Nat) : Bool :=
  (List.range 8).all fun j=>
    let i:Cell:=⟨(a+j)%64,by omega⟩
    (A i).all fun s=>decide (quickPay den w i s≤r i+c s)
theorem originalBound (q:Board) (A:Cell→List Cell) (fit:∀i,q i∈ A i)
    (den:Int) (hp:0<den) (w:Del8.Wage) (r c:Cell→Int) (income:Nat→Int)
    (short:∀j:Fin 8,paySlice den w A r c (j.val*8)=true)
    (banks:∀d∈Icc 1 32,income d≤realBill q (w d) (rows A d) (den*weight d))
    (cash:(∑i,r i)+(∑s,c s)<(den*64)*550472+(∑d∈Icc 1 32,income d)) :
    Del8.original q ≤ 550468 := by
  apply original_funded q (den*64) (by omega) (numbered w) r c (fun _=>0) (fun _=>0) income
  · intro i
    let j:Fin 8:=⟨i.val/8,by omega⟩
    have rem : i.val%8<8:=by omega
    have a:=List.all_eq_true.mp (short j) (i.val%8) (List.mem_range.mpr rem)
    have ee:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext; dsimp [j]; omega
    simp only [ee] at a
    rw [add_zero,truePay]
    exact of_decide_eq_true (List.all_eq_true.mp a (q i) (fit i))
  · intro d hd; rw [add_zero,bank_is_measured A den w d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q];exact banks d hd
  · simp
  · simpa using cash
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
def realBanks (A:Cell→List Cell) (den:Int) (w:Del8.Wage) (income:Nat→Int) (a:Nat) : Bool :=
  (List.range 4).all fun j => let d:=a+j+1; SmallDonor.paidOriginal (rows A d) (w d) (den*weight d) (income d)
theorem wholeOriginal (q:Board) (A:Cell→List Cell) (fit:∀i,q i∈A i) (den:Int) (hp:0<den)
    (w:Del8.Wage) (r c:Cell→Int) (income:Nat→Int)
    (short:∀j:Fin 8,paySlice den w A r c (j.val*8)=true)
    (all:∀j:Fin 8,realBanks A den w income (j.val*4)=true)
    (cash:(∑i,r i)+(∑s,c s)<(den*64)*550472+(∑d∈Icc 1 32,income d)) :
    Del8.original q ≤ 550468 := by
  apply originalBound q A fit den hp w r c income short _ cash
  intro d hd
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  let j:Fin 8:=⟨(d-1)/4,by omega⟩
  have rem : (d-1)%4<4:=by omega
  have rc:=List.all_eq_true.mp (all j) ((d-1)%4) (List.mem_range.mpr rem)
  have he:j.val*4+(d-1)%4+1=d:=by dsimp [j];omega
  dsimp only at rc
  rw [he] at rc
  apply SmallDonor.fundedOriginal q _ _ _ _ _ (rowsFit q A fit d) rc
  rw [rowsList]
  let z:Fin 32:=⟨d-1,by omega⟩
  have hz:= (listCorrect z).1
  have same:z.val+1=d:=by dsimp [z];omega
  simpa only [same] using hz
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
def peak (f:Cell→Int) : List Cell→Int
  | []=> -1000000000000000
  | s::r=>max (f s) (peak f r)
theorem le_peak (f:Cell→Int) {r:List Cell} {s:Cell} (h:s∈r) : f s ≤ peak f r := by
  induction r with
  | nil=>simp at h
  | cons a r ih=>
    rcases List.mem_cons.mp h with eq|inc
    · subst s;exact le_max_left .. 
    · exact le_trans (ih inc) (le_max_right ..)
def ownRent (den:Int) (w:Del8.Wage) (A:Cell→List Cell) (c:Cell→Int) (i:Cell) : Int :=
  peak (fun s=>quickPay den w i s-c s) (A i)
theorem rentsPay (den:Int) (w:Del8.Wage) (A:Cell→List Cell) (c:Cell→Int) (j:Fin 8) :
    paySlice den w A (ownRent den w A c) c (j.val*8)=true := by
  apply List.all_eq_true.mpr
  intro t ht;apply List.all_eq_true.mpr
  intro s hs;apply decide_eq_true
  let i:Cell:=⟨(j.val*8+t)%64,by omega⟩
  have b:=le_peak (fun x=>quickPay den w i x-c x) hs
  change quickPay den w i s ≤ peak (fun x=>quickPay den w i x-c x) (A i)+c s
  linarith
def narrowOne (A:Cell→List Cell) (i s:Cell) (j:Cell) : List Cell :=
  if j=i then [s] else A j
theorem narrow_fit (q:Board) (A:Cell→List Cell) (fit:∀j,q j∈A j) (i s:Cell) (own:q i=s) :
    ∀j,q j∈narrowOne A i s j := by
  intro j;by_cases eq:j=i
  · subst j;simp [narrowOne,own]
  · simpa [narrowOne,eq] using fit j
theorem physical_owner_upper (q:Board) (A:Cell→List Cell) (fit:∀j,q j∈A j)
    (i s:Cell) (own:q i=s) (den:Int) (hp:0<den) (w:Del8.Wage) (c:Cell→Int) (income:Nat→Int)
    (banks:∀d∈Icc 1 32,income d ≤ realBill q (w d) (rows (narrowOne A i s) d) (den*weight d))
    (surplus:(∑j,ownRent den w (narrowOne A i s) c j)+(∑u,c u)<(den*64)*550472+(∑d∈Icc 1 32,income d)) :
    Del8.original q ≤ 550468 :=
  originalBound q _ (narrow_fit q A fit i s own) den hp w _ c income (rentsPay den w _ c) banks surplus
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
def physicalPin (A:Cell→List Cell) (i s j:Cell) : List Cell :=
  if j=i then [s] else (A j).filter (fun t=>decide (t≠s))
theorem physicalPin_fit (q:Board) (A:Cell→List Cell) (fit:∀j,q j∈A j) (i s:Cell) (own:q i=s) :
    ∀j,q j∈physicalPin A i s j := by
  intro j;by_cases eq:j=i
  · subst j;simp [physicalPin,own]
  · have ne:q j≠s:=fun h=>eq (q.injective (h.trans own.symm))
    simpa [physicalPin,eq,ne] using fit j
theorem bill_ignores_passbook (q:Board) (A B:Cell→List Cell) (den:Int) (w:Del8.Wage) (d:Nat)
    (hd:d∈Icc 1 32) :
    realBill q (w d) (rows A d) (den*weight d) = realBill q (w d) (rows B d) (den*weight d) := by
  obtain ⟨hl,hu⟩:=mem_Icc.mp hd
  exact (bank_is_measured A den w d hl hu q).symm.trans (bank_is_measured B den w d hl hu q)
def extraCash (A:Cell→List Cell) (den:Int) (w:Del8.Wage) (base:Nat→Int)
      (cap:Nat→Option Int) (i s:Cell) (d:Nat) : Int :=
  match cap d with
  | none=>base d
  | some h=>let rs:=rows A d
            max (base d) (SmallDonor.markedFloor i s (SmallDonor.orderedRows rs) (h+1) (SmallDonor.ownCatalog rs (w d) (den*weight d) h))
theorem extraCash_true (q:Board) (A B:Cell→List Cell) (fit:∀j,q j∈A j) (den:Int) (w:Del8.Wage)
      (base:Nat→Int) (raw:∀d∈Icc 1 32,base d≤realBill q (w d) (rows B d) (den*weight d))
      (cap:Nat→Option Int) (i s:Cell) (own:q i=s) (d:Nat) (hd:d∈Icc 1 32) :
    extraCash A den w base cap i s d ≤realBill q (w d) (rows A d) (den*weight d) := by
  have hb:=raw d hd
  rw [bill_ignores_passbook q B A den w d hd] at hb
  unfold extraCash
  split
  · exact hb
  · apply max_le hb
    apply SmallDonor.conditionalIncome q _ _ _ _ i s own _ (rowsFit q A fit d)
    rw [rowsList]
    obtain ⟨hl,hu⟩:=mem_Icc.mp hd
    let j:Fin 32:=⟨d-1,by omega⟩
    have e:j.val+1=d:=by dsimp [j];omega
    simpa only [e] using (listCorrect j).1
def forcedRentSum (den:Int) (w:Del8.Wage) (A:Cell→List Cell) (c:Cell→Int) (i s:Cell) : Int :=
  (∑j,ownRent den w (narrowOne A i s) c j)+(∑u,c u)
def safeSeats (A:Cell→List Cell) (den:Int) (w:Del8.Wage) (c:Cell→Int) (base:Nat→Int)
       (cap:Nat→Option Int) (i:Cell) : List Cell :=
  (A i).filter fun s=>decide ((den*64)*550472+(∑d∈Icc 1 32,extraCash A den w base cap i s d) ≤ forcedRentSum den w A c i s)
theorem survivors_cover_original (q:Board) (A B:Cell→List Cell) (fit:∀i,q i∈A i) (den:Int) (hp:0<den) (w:Del8.Wage)
      (c:Cell→Int) (base:Nat→Int) (raw:∀d∈Icc 1 32,base d≤realBill q (w d) (rows B d) (den*weight d))
      (cap:Nat→Option Int) (high:¬ Del8.original q ≤ 550468) :
      ∀i,q i∈safeSeats A den w c base cap i := by
  intro i
  apply List.mem_filter.mpr
  refine ⟨fit i,decide_eq_true ?_⟩
  by_contra! h
  apply high
  apply physical_owner_upper q A fit i (q i) rfl den hp w c (extraCash A den w base cap i (q i))
  · intro d hd
    rw [bill_ignores_passbook q _ A den w d hd]
    exact extraCash_true q A B fit den w base raw cap i (q i) rfl d hd
  · exact h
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
theorem trueMoney (b:Tariff)(honest:Grounded b)(q:Board)(fit:∀i,q i∈b.domain i)(k:Nat)(usingMenu:∀i,q i∈live b k i):
 ∀gs:List Earned,gs.all (dividend b k)=true → ∀d∈Icc 1 32,money b gs d≤realBill q (b.wage d) (rows b.domain d) (b.den*weight d):=by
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
     exact AffinePanel.paid q (b.wage g.donor) (b.den*weight g.donor) g.value g.witness (rows (live b k) g.donor) (rowsFit q (live b k) usingMenu g.donor) cash
   · simpa only [money,if_neg e] using ih later d hd
structure ActualTicket where
 site : Nat
 row : List (Cell × Int)
 col : List (Cell × Int)
 support : List Earned
def pay (v:List (Cell × Int))(i:Cell):Int:=(v.lookup i).getD 0
def checkedRow (b:Tariff)(t:ActualTicket)(i:Cell):Bool:=
 (decide (pay t.row i=0) && t.col.isEmpty) ||
 (live b t.site i).all fun s=>decide (pay t.row i+pay t.col s ≤ b.fare i s)
def good (b:Tariff)(t:ActualTicket):Bool:=t.support.all (dividend b t.site) && (List.finRange 64).all (checkedRow b t) &&
 decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
theorem paysOriginal (b:Tariff)(honest:Grounded b)(q:Board)(genuine:∀i,q i∈b.domain i)(t:ActualTicket)(sits:∀i,q i∈live b t.site i)(ok:good b t=true):
 Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨financial,fees⟩:=Bool.and_eq_true_iff.mp both
 have trueCash:=trueMoney b honest q genuine t.site sits t.support financial
 let posted:=fun s=>b.chair s-pay t.col s
 apply original_funded q (b.den*64) honest.positive (numbered b.wage) b.rent posted (pay t.row) (fun _=>0) (money b t.support)
 · intro i
   have e:=List.all_eq_true.mp fees i (List.mem_finRange _)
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
def numberedRoomRows : Array (List Cell) := #[[0],[1],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,57,58],[1,2,5,6,8,15,16,23,40,47,48,57,58,61],[1,2,5,6,8,15,16,23,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,23,40,47,55,58],[1,2,5,6,8,15,16,23,40,47,55,58,61],[1,2,5,6,8,15,16,23,40,47,55,58,61,62],[1,2,5,6,8,15,16,23,40,47,58,61],[1,2,5,6,8,15,16,23,40,47,58,61,62],[1,2,5,6,8,15,16,40,47,48,57,58,61],[1,2,5,6,8,15,16,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,40,47,55,58,61],[1,2,5,6,8,15,16,40,47,55,58,61,62],[1,2,5,6,8,15,16,40,47,58,61,62],[1,2,5,6,8,16,23,40,47,48,55,57,58],[1,2,5,6,8,16,23,40,47,48,55,57,58,61],[1,2,5,6,8,16,23,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,23,40,47,55,58,61],[1,2,5,6,8,16,23,40,47,55,58,61,62],[1,2,5,6,8,16,40,47,48,55,57,58,61],[1,2,5,6,8,16,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,40,47,55,58,61,62],[1,2,5,6,15,16,23,40,47,48,57,58],[1,2,5,6,15,16,23,40,47,48,57,58,61],[1,2,5,6,15,16,23,40,47,55,58],[1,2,5,6,15,16,23,40,47,55,58,61],[1,2,5,6,15,16,23,40,47,58,61],[1,2,5,6,15,16,23,40,47,58,61,62],[1,2,5,6,15,16,40,47,48,57,58,61],[1,2,5,6,15,16,40,47,55,58,61],[1,2,5,6,15,16,40,47,58,61,62],[1,2,5,6,15,23,47],[1,2,5,6,15,23,47,55],[1,2,5,6,16,23,40,47,48,57,58],[1,2,5,6,16,23,40,47,48,57,58,61],[1,2,5,6,16,23,40,47,55],[1,2,5,6,16,23,40,47,55,58],[1,2,5,6,16,23,40,47,55,58,61],[1,2,5,6,16,23,40,47,55,61],[1,2,5,6,16,23,40,47,58,61],[1,2,5,6,16,23,40,47,58,61,62],[1,2,5,6,16,23,40,55,58],[1,2,5,6,16,23,40,55,58,61],[1,2,5,6,16,23,47,55,58],[1,2,5,6,16,23,47,55,58,61],[1,2,5,6,16,40,47,48,57,58,61],[1,2,5,6,16,40,47,55,58],[1,2,5,6,16,40,47,55,58,61],[1,2,5,6,16,40,47,55,61],[1,2,5,6,16,40,47,58,61,62],[1,2,5,6,16,40,55,58,61],[1,2,5,6,16,47,55,58,61],[1,2,5,6,23,40,47,55,58],[1,2,5,6,23,40,47,55,58,61],[1,2,5,6,23,47],[1,2,5,6,23,47,55],[1,2,5,6,23,55],[1,2,5,6,40,47,55,58,61],[1,2,5,6,47,55],[1,2,5,8,15,16,23,40,47,48,55,57,58,61],[1,2,5,8,15,16,23,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,23,40,47,48,57,58],[1,2,5,8,15,16,23,40,47,48,57,58,61],[1,2,5,8,15,16,23,40,47,55,58],[1,2,5,8,15,16,23,40,47,55,58,61],[1,2,5,8,15,16,23,40,47,55,58,61,62],[1,2,5,8,15,16,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,40,47,48,57,58,61],[1,2,5,8,15,16,40,47,55,58,61],[1,2,5,8,15,16,40,47,55,58,61,62],[1,2,5,8,16,23,40,47,48,57,58],[1,2,5,8,16,23,40,47,48,57,58,61],[1,2,5,8,16,23,40,47,55,58],[1,2,5,8,16,23,40,47,55,58,61],[1,2,5,8,16,40,47,48,57,58,61],[1,2,5,8,16,40,47,55,58,61],[1,2,5,15,16,23,40,47,48,55,57,58],[1,2,5,15,16,23,40,47,48,55,57,58,61],[1,2,5,15,16,23,40,47,55,58,61],[1,2,5,15,16,23,40,47,55,58,61,62],[1,2,5,15,16,40,47,48,55,57,58,61],[1,2,5,15,16,40,47,55,58,61,62],[1,2,5,15,23,47],[1,2,5,15,23,47,55],[1,2,5,16,23,40,47,48,55,57,58],[1,2,5,16,23,40,47,48,55,57,58,61],[1,2,5,16,23,40,47,55,58,61],[1,2,5,16,23,40,47,55,58,61,62],[1,2,5,16,40,47,48,55,57,58,61],[1,2,5,16,40,47,55,58,61,62],[1,2,5,23,47],[1,2,5,23,47,55],[1,2,6,16,23,40,47,55,58],[1,2,6,16,23,40,47,55,58,61],[1,2,6,16,40,47,55,58,61],[1,2,6,23,47,55],[1,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,5,6,16,23,40,47,55,58],[1,5,6,16,23,40,47,55,58,61],[1,5,6,16,40,47,55,58,61],[1,5,6,23,47,55],[1,6,8,15,48,57],[1,6,8,15,48,57,62],[1,6,8,15,55],[1,6,8,15,55,62],[1,6,8,15,62],[1,6,8,48,55,57],[1,6,8,48,55,57,62],[1,6,8,55,62],[1,6,15,48,57],[1,6,15,55],[1,6,15,62],[1,8,15,48,55,57,62],[1,8,15,48,57],[1,8,15,55],[1,8,15,55,62],[1,15,48,55,57],[1,15,55,62],[2],[2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,31,39,47],[2,3,4,5,9,14,23,31,39,47,54],[2,3,4,5,9,14,23,31,39,54],[2,3,4,5,9,14,23,31,47,54],[2,3,4,5,9,14,23,39,47,54],[2,3,4,5,9,14,31,39,47,54],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,9,14,23,31,39,47,54],[2,3,4,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,5,6,8,15,16,23,40,47,48,55,57,58],[2,5,6,8,15,16,23,40,47,48,55,57,58,61],[2,5,6,8,15,16,23,40,47,48,57,58,61],[2,5,6,8,15,16,23,40,47,48,57,58,61,62],[2,5,6,8,15,16,23,40,47,55,58,61],[2,5,6,8,15,16,23,40,47,55,58,61,62],[2,5,6,8,15,16,23,40,47,58,61,62],[2,5,6,8,15,16,40,47,48,55,57,58,61],[2,5,6,8,15,16,40,47,55,58,61,62],[2,5,6,8,16,23,40,47,48,55,57,58,61],[2,5,6,8,16,23,40,47,48,55,57,58,61,62],[2,5,6,8,16,23,40,47,55,58,61,62],[2,5,6,15,16,23,40,47,48,57,58,61],[2,5,6,15,16,23,40,47,55,58,61],[2,5,6,15,16,23,40,47,58,61,62],[2,5,6,15,23,47,55],[2,5,6,16,23,40,47,48,55,57,58],[2,5,6,16,23,40,47,48,55,57,58,61],[2,5,6,16,23,40,47,48,57,58,61],[2,5,6,16,23,40,47,55,58],[2,5,6,16,23,40,47,55,58,61],[2,5,6,16,23,40,47,55,58,61,62],[2,5,6,16,23,40,47,55,61],[2,5,6,16,23,40,47,58,61,62],[2,5,6,16,23,40,55,58,61],[2,5,6,16,23,47,55,58,61],[2,5,6,16,40,47,48,55,57,58,61],[2,5,6,16,40,47,55,58,61],[2,5,6,16,40,47,55,58,61,62],[2,5,6,23,40,47,55,58,61],[2,5,6,23,47,55],[2,5,8,15,16,23,40,47,48,55,57,58,61,62],[2,5,8,15,16,23,40,47,48,57,58,61],[2,5,8,15,16,23,40,47,55,58,61],[2,5,8,15,16,23,40,47,55,58,61,62],[2,5,8,16,23,40,47,48,55,57,58],[2,5,8,16,23,40,47,48,55,57,58,61],[2,5,8,16,23,40,47,48,57,58,61],[2,5,8,16,23,40,47,55,58,61],[2,5,8,16,40,47,48,55,57,58,61],[2,5,9,14,16,23,40,47,49,54,58],[2,5,9,14,16,23,40,47,49,54,58,61],[2,5,9,14,16,23,40,47,49,54,61],[2,5,9,14,16,23,40,47,49,58,61],[2,5,9,14,16,23,40,47,54,58,61],[2,5,9,14,16,23,40,49,54,58,61],[2,5,9,14,16,23,47,49,54,58,61],[2,5,9,14,16,40,47,49,54,58,61],[2,5,9,14,23,40,47,49,54,58,61],[2,5,15,16,23,40,47,48,55,57,58,61],[2,5,15,16,23,40,47,55,58,61,62],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[2,5,16,23,40,47,48,55,57,58,61],[2,5,16,23,40,47,55,58,61,62],[2,5,23,47,55],[2,6,16,23,40,47,55,58,61],[2,9,14,16,23,40,47,49,54,58,61],[3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,23,24,31,39,54],[3,4,5,9,14,23,24,31,39,54,60],[3,4,5,9,14,23,24,31,39,60],[3,4,5,9,14,23,24,31,54,60],[3,4,5,9,14,23,24,39,54,60],[3,4,5,9,14,23,31,39,47,54],[3,4,5,9,14,24,31,39,54,60],[3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,60],[3,4,9,10,11,12,13,17,22,24,25,30,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[3,4,9,14,23,24,31,39,54,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[5],[5,6,8,15,16,23,40,47,48,55,57,58,61],[5,6,8,15,16,23,40,47,55,58,61,62],[5,6,16,23,40,47,48,55,57,58,61],[5,6,16,23,40,47,55,58,61],[5,6,16,23,40,47,55,58,61,62],[5,8,16,23,40,47,48,55,57,58,61],[5,9,14,16,23,40,47,49,54,58,61],[5,15,23,40,47,57,58,61],[5,15,23,40,47,58,61],[5,23,40,47,57,58,61],[5,23,40,47,58],[5,23,40,47,58,61],[5,23,40,47,61],[5,23,40,58,61],[5,23,47,58,61],[5,40,47,58,61],[6],[6,8,15,48,55,57],[6,8,15,55,62],[6,15,48,55,57],[6,15,48,57],[6,15,48,57,62],[6,15,55],[6,15,55,62],[6,15,62],[6,48,55,57],[6,48,55,57,62],[6,55,62],[7],[8],[9,16,24,32,40,49,54,58,59,60],[9,16,24,32,40,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,61],[9,16,24,32,40,49,54,58,60,61],[9,16,24,32,40,49,54,59,60,61],[9,16,24,32,40,49,58,59,60,61],[9,16,24,32,40,54,58,59,60,61],[9,16,24,32,49,54,58,59,60,61],[9,16,24,40,49,54,58,59,60,61],[9,24,32,40,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[15],[15,48,55,57,62],[15,55,62],[16],[18,19,20,21,26,29,34,37,42,43,44,45],[19,20,26,27,28],[20,26,27,28,29],[23],[23,40,47,58,61],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[31],[32],[34,35,36,37,43],[35,36,37,43,44],[39],[40],[47],[48],[48,57],[49],[54],[55],[56],[57],[58],[59],[60],[61],[62],[63]]
def readNumberedRows (slots:Array Nat) (i:Cell) : List Cell := numberedRoomRows[(slots[i.val]?.getD 0)]?.getD []
def pr (bits origin code:Nat) (vs:Array Int) (n:Nat) : Int := vs[((code >>> (bits*(n-origin))) % 2^bits)]?.getD 0
def slash (s:Cell):Nat:=s.val/8+s.val%8
def back (s:Cell):Nat:=s.val/8+7-s.val%8
def close (s:Cell):Nat:=min s.val (63-s.val)
def rad (s:Cell):Nat:=(Del8.x s^2+Del8.y s^2).toNat
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom44
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,376,344,246,149,331,344,3,344,311,164,286,344,366,262,135,226,61,341,378,341,50,254,342,286,377,352,265,254,346,355,371,356,149,51,341,357,329,345,169,254,149,358,330,286,372,278,295,361,0,362,295,70,205]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-219)*Del8.x s+(-219)*Del8.y s
  | 6 => (match i.val with | 5 => (pr 5 0 0x4E64A4624912C4956C4A1C97C2526AA2F #[-6143,-6911,-6656,-4864,-3840,-3839,-2559,-1890,-1492,0,3072,3584,4096,4608,5120,6144,6401,6528,8192] ((possible i).idxOf s)) | 17 => (pr 4 0 0x314295978699CBA9 #[-6955,-10514,-9935,-8035,-5645,-3669,-3352,-1621,-1024,0,512,2048,3072] ((possible i).idxOf s)) | _ => 0)
  | 8 => (match i.val with | 7 => (pr 5 0 0x19EB3924860DA28960E00549 #[0,-2780,-2693,-2599,-2252,-1830,-1294,-1233,-1137,128,1089,2048,2304,2424,2560,3072,3456,3584,4096] ((possible i).idxOf s)) | 15 => (pr 3 2 8413840064 #[0,-5751,-4413,-3628,-3345,-1898,1024,4096] (slash s)) | 31 => (pr 3 0 8826779 #[1120,-6108,-5502,0,1058,1666,2560,8192] ((possible i).idxOf s)) | 63 => (pr 3 0 9229677 #[-3792,-7772,-7168,-602,-516,0] ((possible i).idxOf s)) | _ => 0)
  | 9 => (-596)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 4 0 0x6599696462096896371 #[-512,-1389,-1126,-1052,-614,-201,0,293,1408,4096] ((possible i).idxOf s)) | 19 => (pr 2 0 384 #[0,-21560,-3560] ((possible i).idxOf s)) | 49 => (pr 4 0 0x8102560003400970 #[0,-12288,-6016,-3071,-1792,-1317,-620,2048,2304,2908] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 3 0 42193305 #[0,24576,32768,36864,38912,43776,45056,46080] ((possible i).idxOf s)) | 27 => (pr 3 0 9481571 #[-12980,-18628,-8192,-2647,0,2291,6899] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 4 0 0x4CB3870576AC090210 #[0,-4915,-1696,-1498,-702,-474,-35,1024,1724,2084,3041,3939,4096] ((possible i).idxOf s)) | 44 => (pr 4 0 10258483281 #[4096,-5049,-3192,-2103,-786,0,1049,1792,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 14504540 #[35328,0,2809,8192,12288,26318,33272,56776] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 3 0 14133387 #[58368,-2048,0,8192,23509,30460,32554,53968] ((possible i).idxOf s)) | _ => (pr 4 0 28243940385 #[-6656,-24576,-16384,-12288,-11322,-4169,-1764,-23,0,7907] ((possible i).idxOf s)))
  | 17 => (match i.val with | 50 => (pr 1 26 256 #[0,-2048] (rad s)) | _ => 0)
  | 18 => (match i.val with | 17 => (pr 4 0 0x8391B5B6B2ABBB74 #[-1690,-14031,-12056,-8320,-8192,-7253,-6741,-6652,-3282,-2786,-2048,0] ((possible i).idxOf s)) | _ => 0)
  | 19 => (match i.val with | 37 => (pr 2 3 0x1A4040108010801040101A4000 #[4096,0,2048] s.val) | 56 => (pr 2 3 0x30100000000000000000301008 #[0,-1025,128,1024] s.val) | _ => (pr 2 11 0xA00201020000A0000 #[0,-97,2048] s.val))
  | 20 => (match i.val with | 19 => (pr 3 0 2257 #[38683,-65536,-32768,-1779,0] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 34443710489 #[-15103,-16343,-5361,-1755,-658,0] (slash s)) | _ => (pr 4 0 242734946149 #[-7263,-8172,-7404,-5814,-5156,-4241,-620,-474,0] ((possible i).idxOf s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0xA912079613054863 #[4096,0,1,2,512,1536,2562,2688,2816,3072,6016] ((possible i).idxOf s)) | _ => (pr 4 0 0x589739907679A797142 #[-2,-1281,-1170,-1099,-829,-246,-1,0,1024,2048,4096] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,7168] (rad s)) | _ => (pr 1 10 257 #[6144,0] (rad s)))
  | 25 => (match i.val with | 49 => (pr 4 0 0x3A92180071251461 #[4096,0,1024,2688,2720,3072,3104,3968,4896,5120,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0xDC999939B96BB75A941982AEB #[3840,-3949,-3033,-614,-567,-402,-146,-119,-11,0,2048,3072,4096,4224,4352] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 4 0 0x99A612979713054873 #[5120,0,1,2,512,2048,3072,3328,3584,4096,6656] ((possible i).idxOf s)) | _ => (pr 4 0 0x5E9ED3EEEE0767EEEE8BA1E42C #[-5120,-6655,-6459,-6387,-6117,-5534,-5119,-5118,-4850,-3911,-3496,-2034,-1376,-432,0] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 579440786 #[65536,-7288,0,98304,142146] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 4 0 622036836 #[-89293,-85431,-61440,-58391,-42095,-40960,-25623,-3072,0] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x1F404010C030C03040101F4008 #[-2560,-5461,-2413,0] s.val) | _ => (pr 2 18 131073 #[8192,-342,0] (rad s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0xA0000008020802000000A0004 #[0,1152,6912] s.val) | _ => (pr 1 3 297 #[0,8192] (back s)))
  | 32 => (match i.val with | 63 => (pr 3 0 5041076 #[-45952,-46200,-33916,-29864,-16384,-16337,0] ((possible i).idxOf s)) | _ => (pr 3 0 4672475 #[-17152,-29472,-13136,0,392,16384,16728,17408] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8133,28613,35013,63719,38853,125894,45765,128003,100713,151493,41157,777330,38853,212933,211178,223857,38853,322066,45765,355202,241093,145093,36293,503446,106437,146375,340005,368495,49093,1743616,55749,369521,115141,89029,145093,1273112,8133,102085,110789,1211978,8133,1705984,8133,251808,364359,82373,8133,1818880,45765,286734,108741,259231,8133,1207116,132293,1240394,125893,102341,8133,2223354,8133,115909,400425,348317]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,713380,485362,386107,386400,485362,728122,0,0,386107,224315,150587,150587,224315,387643,0,485365,224315,90171,32827,32827,90171,224315,482295,386107,150587,32827,59,59,32827,150587,386107,386107,150587,32827,59,59,32827,150587,386107,484046,224315,90171,32827,32827,90171,224315,480979,718880,386107,224315,150587,150587,224315,387961,708085,0,0,492533,386107,386107,0,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,6913,768,-8366,172,-20536,1280,6656,0,53747,938,60849,0,9984,2304,56091,3625,2560,5632,2048,5120,-2046,146754,0,0,0,6912,-29476]:Array Int)[i]?.getD 0
end PhysicalRoom44
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom44
open Grid
theorem block0:realBanks possible den wage income 0=true:=by decide +kernel
theorem block1:realBanks possible den wage income 4=true:=by decide +kernel
theorem block2:realBanks possible den wage income 8=true:=by decide +kernel
theorem block3:realBanks possible den wage income 12=true:=by decide +kernel
end Grid.Sheet.Prices.PhysicalRoom44
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom44
open Grid
theorem block4:realBanks possible den wage income 16=true:=by decide +kernel
theorem block5:realBanks possible den wage income 20=true:=by decide +kernel
theorem block6:realBanks possible den wage income 24=true:=by decide +kernel
theorem block7:realBanks possible den wage income 28=true:=by decide +kernel
end Grid.Sheet.Prices.PhysicalRoom44
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom44
open Grid
theorem allRawBanks(q:Board)(fit:∀i,q i∈possible i)(d:Nat)(hd:d∈Icc 1 32) : income d≤realBill q (wage d) (rows possible d) (den*weight d) := by
  have nums:∀j:Fin 8,realBanks possible den wage income (j.val*4)=true:=by
    intro j
    fin_cases j
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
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
end Grid.Sheet.Prices.PhysicalRoom44
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.SectionedFare
open Grid
def fares:Array Int:=#[0,1,2,3,4,5,7,8,44,74,97,128,165,166,190,230,246,257,258,293,313,334,341,416,438,478,512,540,567,589,609,614,617,620,647,696,733,767,768,771,805,806,830,992,1000,1012,1024,1025,1052,1061,1099,1100,1122,1126,1160,1170,1192,1243,1268,1269,1281,1292,1341,1365,1366,1389,1533,1536,1537,1558,1597,1614,1754,1755,1793,1814,1854,1906,1920,1957,1970,1971,2015,2047,2048,2055,2085,2089,2120,2125,2190,2249,2266,2298,2304,2341,2343,2406,2551,2556,2557,2559,2564,2628,2698,2700,2726,2778,2787,2816,2817,2948,2965,2994,3033,3051,3072,3082,3125,3144,3145,3260,3273,3328,3329,3363,3395,3436,3583,3584,3621,3738,3768,3862,3902,3949,3975,4074,4096,4107,4119,4169,4215,4236,4242,4362,4389,4432,4498,4608,4672,4718,4754,4768,4857,5054,5120,5122,5134,5377,5554,5624,5632,5669,5829,5950,5960,6108,6144,6145,6401,6432,6434,6805,7000,7121,7156,7351,7748,7754,7800,7893,7929,8008,8121,8124,8172,8192,8193,8210,8390,8618,8663,8940,8960,9048,9068,9117,9183,9216,9451,9472,9473,9497,9641,9720,9944,10145,10240,10241,10443,10712,11258,11265,11267,11557,11765,12544,12624,13013,13057,13312,13569,13816,14109,14745,14763,15137,15292,16690,17323,17664,17950,19814,21294,22429,23530,34709,38864,39653,42240,44094,45160,51368,64493,73736,76292,82206,101964,110417,134332,136871,140571,144147,145478]
def table:Array Nat:=#[0,0xbb0000bb0000000000000000000000000000000000000000bb0000bb000000000000000000000000000000000000,0xc7c7000000000074000074000000c700000000c70000c700000000c7000000740000740000000000c7c70000000000000000000000,0xd4675ace000000d4b20000acc4000067000000001800005a00000000000000ceac00009cb3000000c41800b300000000000000000000,0x7474000000000000000000000000740000000074000074000000007400000000000000000000000074740000000000000000000000,0xd9dd00000000cfc2deded5dc0000aa00000000d100aaca00000000ded06eca00000000deb5003c00000000aa00004a009f9f4a7c000000000d11000000,0x747400000000007400007400000000740000740000000000747400000000000000000000000000000000000000,0x85970000000075850000a49100004b000000009a00450000000000007e2c00000000000073002d000000008f00000e360000616900000000000f000000,0xdfda000000000099a19338000000a600000000000000b70000000054c300b70000000054c300a6000000000000000099a19338d000000000e0da000000,0x1a000000000055a80000a8000000a800000000d0001f00000000000000350000000000001a00a800000000d000000ba80000d030000000000041000000,0x54540000000000002e2e00000000542e00002e540000542e00002e54000000002e2e00000000000054540000000000000000000000,0,0x7474000000000000000000000000740000000074000074000000007400000000000000000000000074740000000000000000000000,0xf00000000000f10000000000000000000000000000c9000000000000007b000000000000f07900000000000000000000000000f0000000b1a3e7000000,0x566cc600000000000000008000010000000000008456000000000000653100000000000058000000000000005200820000000001000000a789aea70000,0x6f1b00000000b400000000000000000000000000090000000000000053000000000000009e00000000000000d3000000000000e8000000000000000000,0x7474000000000000000000000000740000000074000074000000007400000000000000000000000074740000000000000000000000,0xe9eaeb00000000000000000000ab000000000000e5e1000000000000e6e1000000000000e216000000000000c8000000000000cc00000000beb666bd00,0x2e2e00000000002e0000740a0000002e00007400000000002e2e00000000000000000000000000000000000000,0xd2000000000000c000000000000000000000000000000000ef0000000000000000000000000000000000f50000000000,0xc50000000000001500000000000000000000000000000000000000000000002b0000000000000000c100000000ba000000772521770000,0x210000000002aa80000bb320000a800000000a8000200000000000000010000000000000000a8000000008a000043a80000bb3c000000003437000000,0x2e2e0000000000540000540000002e000000002e00002e000000002e0000005400005400000000002e2e0000000000000000000000,0,0x5e4e0000000086008a8a000000001f000000000000748a000000009074748e00000000948a0000000000001c000000878a8b728a000000005674000000,0x217e4000000229d0000a03b00839d000000009dad020000000000000001000000000000009b9d000000009db9003ab00000bf44000000b83d3ecb0000,0xf70000000000000000fa0002000000000000fb00000000000000000000000000000000f2000000000000fe00f600000000fa000000fd0000fc0000,0xf90000f300000000000000ee000000000000f80000000000000000000000000000000000000000000000f400000000000000000000020000eced00,0x8a00008a0000008a400000408a0000000000000000000000000000000000008a400000408a0000008a00008a00000000000000000000,0,0x540000540000005474000074540000000000000000000000000000000000005474000074540000005400005400000000000000000000,0x9000000000000000700000000000006000000000000000000000000000000000100000000000000000000000000000000d8620000dbaf00,0x5454000000008600a8a8005400000000000000000054a800000000a85454a800000000a8540000000000000000008100a8a80054000000005f54000000,0,0x4cbb0000bb000000bb00000000bb000000000000000000000000000000000000bb00000000bb000043bb0000bb00000000001300000000,0,0,0x8a8a0000000000002e2e00000000000000000000008a2e00000000748a8a2e00000000748a00000000000000000000002e2e008a00000000928a000000,0x8a8a00000000a5009c9c008a0000000000000000008a9c000000009c8a8a9c000000009c8a000000000000000000a2009c9c008a00000000928a000000,0,0,0,0,0x5142a90000006000000000390001000000000000015100000000000014640000000000000103000000000000050049000000001d000000291901020000,0x96000000000000000000005900000000000000000000000000000000000000000000006800000000000002000000000000000000d7760000460000,0x54000054000000548a00008a54000000000000000000000000000000000000548a00008a540000005400005400000000000000000000,0,0,0x747400000000007400007400000000740000740000000000747400000000000000000000000000000000000000,0x785bd6000000880000000000001e000000000000017000000000000078780000000000007a04000000000000270000000000008d000000004d57000000,0x54540000000086007474005400000000000000000054740000000074545474000000007454000000000000000000810074740054000000005f54000000,0x5063a80000006a000000005c00000000000000000071000000000000236300000000000012020000000000000400480000000033000000282412010000,0,0,0x4c8a00008a0000008a000000008a0000000000000000000000000000000000008a000000008a0000438a00008a00000000001300000000,0,0x4c2e0000542f00005400000000540000d000000000000000d0000000000000005400000000540000432e0000542f000000000c00000000,0x959500000000003f00003f0000003f000000003f0095000000000000959500000000000095003f000000003f0000003f00003f00000000009895000000,0,0,0,0x6d6d000000000026000026000000260000000026006d0000000000006d6d0000000000006d002600000000260000002600002600000000004f6d000000,0x20000000000000006b00000000000000000000000000000000000000000000007f00000000000000000000000000000000cd8c00005d0000,0x47000008000000000000000400000000000003000000000000000000000000000000000000000000000000000000000000000000e37d0000bc0000]
def fare (i s:Cell):Int:=fares[((table[i.val]?.getD 0) >>> (8*s.val))%256]?.getD 0
def incident (a:Nat):Bool:=(List.range 8).all fun j=>
 let i:Cell:=⟨(a+j)%64,by omega⟩
 (Prices.PhysicalRoom44.possible i).all fun s=>decide (fare i s=Prices.PhysicalRoom44.rent i+Prices.PhysicalRoom44.chair s-quickPay Prices.PhysicalRoom44.den Prices.PhysicalRoom44.wage i s)
theorem faresVerified:∀p:Fin 8,incident (p.val*8)=true:=by intro p;fin_cases p <;> decide +kernel
theorem concreteFares (i s:Cell)(hs:s∈Prices.PhysicalRoom44.possible i):fare i s=Prices.PhysicalRoom44.rent i+Prices.PhysicalRoom44.chair s-quickPay Prices.PhysicalRoom44.den Prices.PhysicalRoom44.wage i s:=by
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have h:=List.all_eq_true.mp (faresVerified j) (i.val%8) (List.mem_range.mpr (by omega))
 have e:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 dsimp only at h
 rw [e] at h
 exact of_decide_eq_true (List.all_eq_true.mp h s hs)
theorem noNegativeCost:∀i s:Cell,0≤fare i s:=by decide +kernel
end Grid.Sheet.FourCorner.Room44.SectionedFare
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSource
open Grid
open Room44.SectionedFare
abbrev fastBook:Tariff:=⟨Prices.PhysicalRoom44.den,Prices.PhysicalRoom44.wage,Prices.PhysicalRoom44.rent,Prices.PhysicalRoom44.chair,Prices.PhysicalRoom44.income,fare,Prices.PhysicalRoom44.possible,fun h i=>Incidence.rowAt (Incidence.ActualSeats44.exactChairBoard h) i⟩
theorem fastGrounded:Grounded fastBook:=
 financialConstructor Prices.PhysicalRoom44.den Prices.PhysicalRoom44.wage Prices.PhysicalRoom44.rent Prices.PhysicalRoom44.chair Prices.PhysicalRoom44.income fare Prices.PhysicalRoom44.possible (fun h i=>Incidence.rowAt (Incidence.ActualSeats44.exactChairBoard h) i) (by decide +kernel) noNegativeCost concreteFares Prices.PhysicalRoom44.allRawBanks
theorem originalAtRoot (q:Board)(orig:∀i,q i∈fastBook.domain i):PackedOwnership.fits q (fastBook.menu 553):=by
 have all:(List.finRange 64).all (fun i=>(fastBook.domain i).all fun s=>(fastBook.menu 553 i).testBit s.val)=true:=by decide +kernel
 intro i;exact List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange _)) (q i) (orig i)
theorem corresponds (q:Board)(n:Nat):Incidence.supports q (Incidence.ActualSeats44.exactChairBoard n) ↔ PackedOwnership.fits q (fastBook.menu n):=by
 constructor
 · intro h i;exact (Incidence.trueBit _ i (q i)).trans (h i)
 · intro h i;exact (Incidence.trueBit _ i (q i)).symm.trans (h i)
end Grid.Sheet.FourCorner.Room44.OneSource
end
section
namespace Grid.Sheet.FourCorner.Room44.OneSource
open Grid Incidence
abbrev allTerminals:Nat:=0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c
theorem financiallyComplete (q:Board)(orig:∀i,q i∈fastBook.domain i)
 (moves:550468 < Del8.original q → BitProgram.usable fastBook.menu q CodedOriginal.certifiedSweeps44)
 (bills:550468 < Del8.original q → BitProgram.excluded fastBook.menu q allTerminals):
 Del8.original q ≤ 550468:=by
 by_contra no
 have high:550468<Del8.original q:=lt_of_not_ge no
 have all:Incidence.balances Incidence.ActualSeats44.exactChairBoard q CodedOriginal.certifiedSweeps44:=by
   intro i j h x
   exact (corresponds q j).mpr (moves high i j h ((corresponds q i).mp x))
 have out:Incidence.out Incidence.ActualSeats44.exactChairBoard q allTerminals:=fun n hn x=>bills high n hn ((corresponds q n).mp x)
 exact CausalPaidRoom44.realInitialRoomExcluded q all out ((corresponds q 553).mpr (originalAtRoot q orig))
end Grid.Sheet.FourCorner.Room44.OneSource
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
def join (a b:Claim):Claim:=⟨a.cash+b.cash,a.loR+b.loR,a.hiR+b.hiR,a.loC+b.loC,a.hiC+b.hiC⟩
def count:List Claim→Claim
 | []=>⟨0,0,0,0,0⟩
 | a::as=>join a (count as)
def lived (g:Claim)(salary:Int)(r c:Nat):Prop:=g.cash ≤ salary ∧ g.loR ≤ r ∧ r ≤ g.hiR ∧ g.loC ≤ c ∧ c ≤ g.hiC
instance(g:Claim)(s:Int)(r c:Nat):Decidable (lived g s r c):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
theorem addTruth {a b:Claim}{p t:Int}{r s z u:Nat}(left:lived a p r s)(right:lived b t z u):lived (join a b) (p+t) (r+z) (s+u):=
 ⟨add_le_add left.1 right.1,Nat.add_le_add left.2.1 right.2.1,Nat.add_le_add left.2.2.1 right.2.2.1,Nat.add_le_add left.2.2.2.1 right.2.2.2.1,Nat.add_le_add left.2.2.2.2 right.2.2.2.2⟩
theorem entireBudget (C:Cell→Claim)(w:Cell→Cell→Int)(x y:Int)(q:Board):
 ∀rs:List Row,(∀r∈rs,lived (C r.1) (carry w x y r.1 (q r.1)) (row (q r.1)) (col (q r.1))) →
 lived (count (rs.map fun r=>C r.1)) (payRows q (carry w x y) rs) (RowSum q rs) (ColSum q rs):=by
 intro rs
 induction rs with
 | nil=>intro _;exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
 | cons r rs ih=>
   intro p
   exact addTruth (p r (List.mem_cons_self ..)) (ih (fun u hu=>p u (List.mem_cons_of_mem _ hu)))
def issued (t:Claim)(n:Nat)(k x y price:Int):Bool:=
 let a:=FastPhysicalAxis.vertex k x n t.loR t.hiR
 let b:=FastPhysicalAxis.vertex k y n t.loC t.hiC
 decide (FastPhysicalAxis.eligible k x n t.loR t.hiR a ∧ FastPhysicalAxis.eligible k y n t.loC t.hiC b ∧ price ≤ t.cash+FastPhysicalAxis.val k x n a+FastPhysicalAxis.val k y n b)
theorem cashesOriginalPanel (C:Cell→Claim)(w:Cell→Cell→Int)(x y k price:Int)(q:Board)(rs:List Row)
 (affords:∀r∈rs,lived (C r.1) (carry w x y r.1 (q r.1)) (row (q r.1)) (col (q r.1)))
 (receipt:issued (count (rs.map fun r=>C r.1)) rs.length k x y price=true):price  ≤  realBill q w rs k:=by
 let t:=count (rs.map fun r=>C r.1)
 have total:lived t (payRows q (carry w x y) rs) (RowSum q rs) (ColSum q rs):=entireBudget C w x y q rs affords
 obtain ⟨earned,rl,rh,cl,ch⟩:=total
 let a:=FastPhysicalAxis.vertex k x rs.length t.loR t.hiR
 let b:=FastPhysicalAxis.vertex k y rs.length t.loC t.hiC
 have ok:FastPhysicalAxis.eligible k x rs.length t.loR t.hiR a ∧ FastPhysicalAxis.eligible k y rs.length t.loC t.hiC b ∧ price ≤ t.cash+FastPhysicalAxis.val k x rs.length a+FastPhysicalAxis.val k y rs.length b:=of_decide_eq_true receipt
 have ri:(t.loR:Int) ≤ (RowSum q rs:Int) ∧ (RowSum q rs:Int) ≤ (t.hiR:Int):=by exact_mod_cast And.intro rl rh
 have ci:(t.loC:Int) ≤ (ColSum q rs:Int) ∧ (ColSum q rs:Int) ≤ (t.hiC:Int):=by exact_mod_cast And.intro cl ch
 have R:=FastPhysicalAxis.integerVertex k x rs.length t.loR t.hiR a (RowSum q rs) ok.1.1 ri ok.1.2.1 ok.1.2.2
 have Cc:=FastPhysicalAxis.integerVertex k y rs.length t.loC t.hiC b (ColSum q rs) ok.2.1.1 ci ok.2.1.2.1 ok.2.1.2.2
 have cost:=ok.2.2
 rw [tilt] at earned
 change FastPhysicalAxis.val k x rs.length a ≤ k*(moment (RowSum q rs) rs.length)^2-x*moment (RowSum q rs) rs.length at R
 change FastPhysicalAxis.val k y rs.length b ≤ k*(moment (ColSum q rs) rs.length)^2-y*moment (ColSum q rs) rs.length at Cc
 unfold realBill
 linarith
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
def totalClaim (d:Nat)(base:Cell→Claim)(cs:List Coupon):Claim:=count ((ids d).map (chosen base cs))
theorem settlesCouponPlane (origin:Cell→List Cell)(w:Cell→Cell→Int)(x y k price:Int)(d:Nat)(base:Cell→Claim)
 (M:Cell→Nat)(q:Board)(orig:∀i,q i∈origin i)(fit:PackedOwnership.fits q M)
 (starting:∀i∈ids d,lived (base i) (carry w x y i (q i)) (row (q i)) (col (q i)))
 (cs:List Coupon)(cert:∀c∈cs,certified origin w x y c=true)(encompass:cs.all (inside M)=true)
 (valid:issued (totalClaim d base cs) (ids d).length k x y price=true):
 price ≤ realBill q w (rows origin d) k:=by
 apply cashesOriginalPanel (chosen base cs) w x y k price q (rows origin d)
 · intro r hr
   obtain ⟨i,hi,e⟩:=List.mem_map.mp hr
   subst r;exact enough origin w x y d base M q orig fit starting cs cert encompass i hi
 · simpa only [rows,List.length_map,List.map_map,Function.comp_def,totalClaim] using valid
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
def grants (b:Catalog)(r:Page):List Coupon:=r.receipts.map b.coupon
def eligiblePage (origin:Cell → List Cell)(w:Cell → Cell → Int)(d:Nat)(b:Catalog)(q:Board)(r:Page):Prop:=
 (∀i∈ids d,lived (b.original r.slope i) (carry w (b.angles r.slope).1 (b.angles r.slope).2 i (q i)) (row (q i)) (col (q i))) ∧
 (∀c∈grants b r,certified origin w (b.angles r.slope).1 (b.angles r.slope).2 c=true)
inductive Tree where
 | fee (r:Page)
 | empty (i:Cell)
 | split (i:Cell)(mask:Nat)(yes no:Tree)
def checked (M:Cell → Nat)(b:Catalog)(d:Nat)(k price:Int):Tree → Bool
 | .fee r=>(grants b r).all (inside M) && issued (totalClaim d (b.original r.slope) (grants b r)) (ids d).length k (b.angles r.slope).1 (b.angles r.slope).2 price
 | .empty i=>decide (M i=0)
 | .split i m yes no=>checked (PackedOwnership.restrict M i m true) b d k price yes &&
                      checked (PackedOwnership.restrict M i m false) b d k price no
def registered (origin:Cell → List Cell)(w:Cell → Cell → Int)(d:Nat)(b:Catalog)(q:Board):Tree → Prop
 | .fee r=>eligiblePage origin w d b q r
 | .empty _=>True
 | .split _ _ x y=>registered origin w d b q x ∧ registered origin w d b q y
theorem paysTrueOriginalIncome (M:Cell → Nat)(origin:Cell → List Cell)(w:Cell → Cell → Int)(d:Nat)(b:Catalog)(q:Board)
 (orig:∀i,q i∈origin i)(fit:PackedOwnership.fits q M)(k price:Int)(t:Tree)(auth:registered origin w d b q t)(valid:checked M b d k price t=true):
 price ≤ realBill q w (rows origin d) k:=by
 induction t generalizing M with
 | fee r=>
   obtain ⟨inc,arc⟩:=auth
   obtain ⟨inRange,cash⟩:=Bool.and_eq_true_iff.mp valid
   exact settlesCouponPlane origin w (b.angles r.slope).1 (b.angles r.slope).2 k price d (b.original r.slope) M q orig fit inc (grants b r) arc inRange cash
 | empty i=>
   have impossible:M i=0:=of_decide_eq_true valid
   have available:=fit i
   simp only [impossible,Nat.zero_testBit,Bool.false_eq_true] at available
 | split i m left right a z=>
   obtain ⟨L,R⟩:=Bool.and_eq_true_iff.mp valid
   cases e:m.testBit (q i).val with
   | false=>exact z _ (PackedOwnership.window q M fit i m false e) auth.2 R
   | true=>exact a _ (PackedOwnership.window q M fit i m true e) auth.1 L
end Grid.Sheet.FourCorner.FiveClaims
end
section
namespace Grid.Sheet.FourCorner.FiveClaims
open Grid
def honestWages (origin:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog)(a:Nat):Bool:=
 (ids d).all fun i=>(origin i).all fun s=>decide (lived (b.original a i) (carry w (b.angles a).1 (b.angles a).2 i s) (row s) (col s))
def validPage (origin:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog)(r:Page):Bool:=
 honestWages origin w d b r.slope && (grants b r).all (certified origin w (b.angles r.slope).1 (b.angles r.slope).2)
theorem genuinePage (origin:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog)(r:Page)(ok:validPage origin w d b r=true)(q:Board)(orig:∀i,q i∈origin i):eligiblePage origin w d b q r:=by
 obtain ⟨rows,slips⟩:=Bool.and_eq_true_iff.mp ok
 constructor
 · intro i hi
   exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp rows i hi) (q i) (orig i))
 · exact List.all_eq_true.mp slips
def inspect (ori:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog):Tree→Bool
 | .fee p=>validPage ori w d b p
 | .empty _=>true
 | .split _ _ x y=>inspect ori w d b x && inspect ori w d b y
theorem inspectSound (ori:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog)(q:Board)(orig:∀i,q i∈ori i)(t:Tree)(ok:inspect ori w d b t=true):
 registered ori w d b q t:=by
 induction t with
 | fee p=>exact genuinePage ori w d b p ok q orig
 | empty _=>exact trivial
 | split _ _ l r a z=>
   obtain ⟨L,R⟩:=Bool.and_eq_true_iff.mp ok
   exact ⟨a L,z R⟩
theorem whole (ori:Cell→List Cell)(w:Cell→Cell→Int)(d:Nat)(b:Catalog)(t:Tree)(q:Board)(M:Cell→Nat)(k price:Int)
 (orig:∀i,q i∈ori i)(fit:PackedOwnership.fits q M)(receipt:inspect ori w d b t=true)(settled:checked M b d k price t=true):
 price ≤ realBill q w (rows ori d) k:=
 paysTrueOriginalIncome M ori w d b q orig fit k price t (inspectSound ori w d b q orig t receipt) settled
end Grid.Sheet.FourCorner.FiveClaims
end
section
open Finset
namespace Grid.Sheet.FourCorner
open Grid
def finiteBits (m:Nat):Finset Cell:=Finset.univ.filter fun i=>m.testBit i.val=true
def hallGate (M:Cell→Nat)(rows chairs:Nat):Bool:=
 decide ((finiteBits chairs).card < (finiteBits rows).card) &&
 (List.finRange 64).all fun i=> !(rows.testBit i.val) || decide ((M i &&& chairs)=M i)
theorem noPhysicalNumberedPermutation (M:Cell→Nat)(rows chairs:Nat)(ok:hallGate M rows chairs=true)(q:Board):
 ¬PackedOwnership.fits q M:=by
 intro fit
 obtain ⟨less,cover⟩:=Bool.and_eq_true_iff.mp ok
 have smaller:=of_decide_eq_true less
 have into:((finiteBits rows).image q) ⊆ finiteBits chairs:=by
   intro s hs
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hs
   have ri:rows.testBit i.val=true:=(Finset.mem_filter.mp hi).2
   have line:=List.all_eq_true.mp cover i (List.mem_finRange i)
   have cutoff:(M i &&& chairs)=M i:=of_decide_eq_true (by simpa [ri] using line)
   have hit:=congrArg (fun w:Nat=>w.testBit (q i).val) cutoff
   have yes:chairs.testBit (q i).val=true:=by simpa only [Nat.testBit_and,fit i,Bool.true_and] using hit
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
 have bound:=Finset.card_le_card into
 rw [Finset.card_image_of_injective _ q.injective] at bound
 exact (not_le_of_gt smaller) bound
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
theorem fromPayments (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q):
 ∀ts:List ActualTicket,ts.all (good b)=true → BitProgram.excluded b.menu q (seedTickets ts):=by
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
     exact (not_le_of_gt high) (paysOriginal b honest q orig t ((liveFromBits b q t.site).mp fit) yes)
   · exact ih next
theorem fromHall (b:Tariff)(q:Board)(h rows chairs:Nat)(ok:hallGate (b.menu h) rows chairs=true):
 BitProgram.excluded b.menu q (2^h):=by
 intro k hk
 have e:k=h:=by symm; simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hk
 subst k;exact noPhysicalNumberedPermutation (b.menu h) rows chairs ok q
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
def sparseGood (b:Tariff)(t:ActualTicket):Bool:=t.support.all (dividend b t.site) && (List.finRange 64).all (sparseRow b t) &&
 decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
theorem trueFullGood (b:Tariff)(honest:Grounded b)(t:ActualTicket)(ok:sparseGood b t=true):good b t=true:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨divs,fees⟩:=Bool.and_eq_true_iff.mp both
 exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨divs,List.all_eq_true.mpr (fun i hi=>genuineSparseRow b honest t i (List.all_eq_true.mp fees i hi))⟩,total⟩
theorem wholePageOfTickets (b:Tariff)(honest:Grounded b)(ts:List ActualTicket)(ok:ts.all (sparseGood b)=true):ts.all (good b)=true:=
 List.all_eq_true.mpr (fun t m=>trueFullGood b honest t (List.all_eq_true.mp ok t m))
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
def balanceWithIndependentIncome (b:Tariff)(t:ActualTicket):Bool:=(List.finRange 64).all (sparseRow b t) &&
 decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
theorem settlesUsingIndependentIncome (b:Tariff)(honest:Grounded b)(q:Board)(genuine:∀i,q i∈b.domain i)(t:ActualTicket)(sits:∀i,q i∈live b t.site i)(incomes:∀g∈t.support,paysDonor b q g)(ok:balanceWithIndependentIncome b t=true):
 Del8.original q ≤ 550468:=by
 obtain ⟨fees,total⟩:=Bool.and_eq_true_iff.mp ok
 have trueCash:=fromSeparatePayrolls b honest q genuine t.support incomes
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
def dr (a:PhysicalDual)(i:Cell):Int:=a.row[i.val]?.getD 0
def dc (a:PhysicalDual)(i:Cell):Int:=a.column[i.val]?.getD 0
def affordable (b:Tariff)(old:Nat)(a:PhysicalDual):Bool:=(List.finRange 64).all fun i=>
 (live b old i).all fun s=>decide (dr a i+dc a s≤b.fare i s)
def balance (b:Tariff)(extras:List Earned)(a:PhysicalDual):Bool:= decide
 ((∑i,b.rent i)+(∑s,b.chair s) = (b.den*64)*550472+(∑i,dr a i)+(∑s,dc a s)+(∑d∈Icc 1 32,money b extras d)+a.gap)
theorem impossibleWhenPaid (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old:Nat)(fit:∀i,q i∈live b old i)
 (extra:List Earned)(validIncome:extra.all (dividend b old)=true)(a:PhysicalDual)(canPay:affordable b old a=true)
 (total:balance b extra a=true)(i:Cell)(price:a.gap < b.fare i (q i)-dr a i-dc a (q i)):Del8.original q ≤ 550468:=by
 let newRow:=fun j:Cell=>dr a j + (if j=i then a.gap+1 else 0)
 let newChair:=fun s:Cell=>b.chair s-dc a s
 have payAt:∀j:Cell,newRow j+dc a (q j)≤b.fare j (q j):=by
   intro j
   have h:dr a j+dc a (q j)≤b.fare j (q j):=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp canPay j (List.mem_finRange _)) (q j) (fit j))
   by_cases e:j=i
   · rw [e]
     change dr a i+(if i=i then a.gap+1 else 0)+dc a (q i)≤b.fare i (q i)
     rw [if_pos rfl]
     omega
   · simpa only [newRow,if_neg e,add_zero] using h
 have genuine:=trueMoney b honest q orig old fit extra validIncome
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
   have raised:(∑j:Cell,newRow j)=(∑j:Cell,dr a j)+(a.gap+1):=by
    simp [newRow,Finset.sum_add_distrib]
   simp only [newChair,Finset.sum_sub_distrib,raised]
   linarith
def sweepBooks (b:Tariff)(old fresh:Nat)(extras:List Earned)(duals:List PhysicalDual):Bool:=
 extras.all (dividend b old) && duals.all (fun a=>affordable b old a && balance b extras a) &&
 (List.finRange 64).all fun i=>(live b old i).all fun s=>
   (b.menu fresh i).testBit s.val || duals.any fun a=>decide (a.gap < b.fare i s-dr a i-dc a s)
theorem ordinarySweep (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old fresh:Nat)(fit:∀i,q i∈live b old i)
 (high:550468 < Del8.original q)(extras:List Earned)(duals:List PhysicalDual)(ok:sweepBooks b old fresh extras duals=true):
 ∀i,q i∈live b fresh i:=by
 obtain ⟨hb,routes⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨income,rt⟩:=Bool.and_eq_true_iff.mp hb
 intro i
 have x:=List.all_eq_true.mp (List.all_eq_true.mp routes i (List.mem_finRange _)) (q i) (fit i)
 obtain yes|no:=Bool.or_eq_true_iff.mp x
 · exact List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
 · obtain ⟨a,ma,moneyEnough⟩:=List.any_eq_true.mp no
   obtain ⟨aff,total⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rt a ma)
   exact ((not_le_of_gt high) (impossibleWhenPaid b honest q orig old fit extras income a aff total i (of_decide_eq_true moneyEnough))).elim
end Grid.Sheet.FourCorner
end
section
namespace Grid.Sheet.FourCorner
open Grid
def coinPage0:Array Int:=#[-999999999996,-999999999995,-999999999994,-999999999990,-999999999988,-999999999987,-999999999986,-999999999821,-4418,-4275,-4181,-4173,-4110,-3974,-3650,-3592,-3507,-3419,-3393,-3350,-3264,-3220,-3195,-2869,-2866,-2816,-2797,-2662,-2562,-2561,-2560,-2559,-2558,-2555,-2554,-2488,-2487,-2486,-2482,-2481,-2441,-2435,-2405,-2292,-2238,-2236,-2165,-2150]
def coinPage1:Array Int:=#[-2139,-2135,-2131,-2126,-2124,-2123,-2119,-2117,-2113,-2082,-2079,-2070,-2068,-2062,-2058,-2054,-2048,-2047,-2013,-1973,-1971,-1935,-1883,-1875,-1874,-1868,-1836,-1835,-1796,-1794,-1772,-1716,-1681,-1650,-1648,-1640,-1639,-1638,-1636,-1635,-1634,-1632,-1629,-1607,-1605,-1604,-1603,-1602]
def coinPage2:Array Int:=#[-1601,-1600,-1599,-1598,-1597,-1596,-1595,-1594,-1593,-1592,-1591,-1552,-1536,-1517,-1472,-1461,-1459,-1452,-1421,-1420,-1419,-1412,-1395,-1356,-1325,-1324,-1307,-1306,-1305,-1281,-1259,-1254,-1221,-1192,-1181,-1178,-1173,-1171,-1156,-1145,-1144,-1143,-1142,-1129,-1110,-1086,-1068,-1042]
def coinPage3:Array Int:=#[-1026,-1025,-1024,-1023,-1022,-1021,-1017,-1016,-1015,-1014,-1013,-1012,-984,-965,-951,-929,-928,-915,-907,-902,-899,-887,-870,-869,-868,-867,-866,-861,-859,-858,-857,-856,-855,-854,-851,-848,-847,-845,-844,-843,-842,-841,-840,-832,-824,-822,-796,-795]
def coinPage4:Array Int:=#[-793,-786,-785,-784,-783,-782,-768,-760,-759,-758,-757,-756,-755,-754,-752,-747,-746,-745,-744,-743,-738,-737,-736,-735,-730,-705,-704,-702,-701,-700,-699,-698,-697,-696,-695,-694,-693,-690,-689,-688,-687,-686,-685,-684,-683,-682,-681,-679]
def coinPage5:Array Int:=#[-672,-665,-661,-656,-617,-616,-615,-614,-612,-611,-600,-590,-588,-583,-558,-557,-556,-555,-554,-552,-551,-533,-515,-514,-513,-512,-510,-507,-506,-505,-504,-501,-499,-498,-497,-496,-485,-470,-467,-466,-464,-462,-460,-459,-457,-456,-454,-453]
def coinPage6:Array Int:=#[-451,-450,-448,-438,-437,-436,-434,-431,-430,-429,-428,-427,-426,-425,-424,-423,-422,-420,-419,-417,-408,-401,-400,-399,-398,-397,-395,-393,-390,-389,-375,-368,-365,-359,-351,-350,-349,-348,-336,-332,-330,-318,-288,-284,-283,-277,-273,-269]
def coinPage7:Array Int:=#[-266,-262,-259,-256,-250,-248,-247,-246,-245,-244,-242,-238,-215,-205,-201,-200,-184,-183,-182,-180,-179,-176,-173,-165,-144,-125,-105,-104,-100,-99,-98,-97,-96,-95,-94,-92,-91,-90,-89,-88,-87,-86,-85,-84,-83,-70,-68,-59]
def coinPage8:Array Int:=#[-43,-40,-36,-34,-14,-13,-12,-11,-10,-9,-8,-7,-5,-4,-3,-2,-1,0,1,2,3,4,5,7,8,9,10,11,12,13,14,18,34,40,43,61,68,70,83,84,85,86,87,88,89,90,91,92]
def coinPage9:Array Int:=#[94,95,96,97,98,99,100,104,105,125,146,165,173,176,179,180,182,183,184,200,201,206,215,240,242,244,245,246,247,248,250,262,266,268,269,270,275,278,283,284,318,330,332,336,337,348,349,350]
def coinPage10:Array Int:=#[351,359,364,365,370,375,389,390,391,393,395,397,398,399,400,401,402,408,419,420,421,422,423,425,426,427,428,429,430,431,432,434,436,437,438,439,440,442,443,446,450,451,453,454,456,457,459,460]
def coinPage11:Array Int:=#[462,464,466,467,468,469,470,485,497,498,499,501,504,505,506,507,508,510,512,513,515,516,534,551,552,554,555,556,557,558,581,583,588,590,606,611,612,614,615,616,617,618,620,656,661,662,663,665]
def coinPage12:Array Int:=#[666,672,679,681,682,683,684,685,686,687,688,689,690,693,694,695,696,697,698,699,700,701,702,704,705,706,730,735,736,737,738,739,743,744,746,747,748,754,755,756,757,758,759,760,761,768,771,782]
def coinPage13:Array Int:=#[783,784,785,786,787,794,795,796,797,802,822,823,824,832,834,841,842,843,844,847,849,851,854,855,856,857,858,859,860,861,866,867,868,870,888,899,902,904,907,915,928,929,930,950,951,960,965,968]
def coinPage14:Array Int:=#[984,1012,1013,1014,1015,1016,1017,1021,1022,1023,1024,1025,1026,1042,1066,1068,1086,1088,1110,1112,1124,1129,1142,1143,1144,1146,1156,1173,1178,1182,1183,1192,1193,1194,1207,1221,1246,1254,1255,1259,1260,1261,1281,1299,1306,1307,1324,1325]
def coinPage15:Array Int:=#[1328,1356,1412,1413,1414,1419,1420,1421,1422,1423,1453,1459,1461,1467,1473,1484,1499,1517,1536,1552,1592,1593,1594,1595,1596,1597,1598,1599,1600,1601,1603,1605,1607,1608,1629,1632,1634,1636,1637,1638,1639,1640,1652,1681,1682,1716,1719,1772]
def coinPage16:Array Int:=#[1785,1794,1796,1835,1836,1837,1841,1868,1874,1875,1883,1884,1903,1937,1971,1973,2013,2015,2045,2048,2054,2055,2060,2062,2063,2065,2070,2079,2080,2081,2084,2113,2114,2115,2117,2125,2126,2131,2135,2139,2150,2165,2236,2238,2292,2293,2294,2375]
def coinPage17:Array Int:=#[2405,2435,2436,2441,2479,2481,2482,2483,2486,2487,2488,2489,2490,2494,2526,2554,2555,2558,2559,2560,2561,2562,2563,2565,2567,2595,2662,2663,2665,2669,2797,2798,2816,2817,2866,2869,3063,3195,3220,3221,3264,3350,3393,3419,3507,3592,3650,3974]
def coinPage18:Array Int:=#[3976,4110,4173,4181,4275,4418,999999999821,999999999987,999999999988,999999999990,999999999994,999999999995,999999999996,999999999999]
def coinPages:Array (Array Int):=#[coinPage0,coinPage1,coinPage2,coinPage3,coinPage4,coinPage5,coinPage6,coinPage7,coinPage8,coinPage9,coinPage10,coinPage11,coinPage12,coinPage13,coinPage14,coinPage15,coinPage16,coinPage17,coinPage18]
def earnedCoin (j:Nat):Int:=((coinPages[j/48]?).getD #[])[j%48]?.getD 0
def pairsOfWages:Array Nat:=#[411025,449937,413075,434577,432530,437651,492947,435627,436625,437648,432550,871827,443817,871826,434578,412050,871846,412049,445842,871825,432529,414128,435601,444817,443814,411046,434611,378903,389497,389500,23920,386417,409999,410002,376129,409980,408977,384400,407932,389483,411002,389520,409978,385424,386071,411024,378231,23575,389495,387452,23919,440721,234893,227720,225509,230797,70029,228577,229768,230788,225500,675217,235743,675206,227718,234725,675038,234897,237797,225681,401637,228744,236945,235742,398558,398737,227560,602276,611922,611923,168522,608843,422476,602526,599822,602709,411034,415121,606796,420435,611700,611740,602707,607820,608420,423500,601680,168100,611920,609875,168521,228581,233869,783757,231652,232840,233860,228575,783761,238818,783750,230790,783582,228753,401640,231816,784785,240862,398560,230632,80975,608847,608851,81482,605766,599119,602706,603724,420433,608628,608668,602704,604748,605263,598605,608845,606803,81481,742797,742801,742626,742790,742622,745873,118900,119370,605300,599156,119372,119373,119369,686477,225502,226696,228740,686481,686300,686470,225670,686302,686309,401544,225672,687505,224391,160925,611925,161465,611485,161356,602710,610892,161363,161464,810387,436653,810385,438672,432551,810775,810386,435602,810406,433553,414129,433554,812433,435992,62525,389496,388476,384061,409979,62864,388459,409977,385085,389494,386428,62833,828813,494984,227716,828817,223452,828806,224646,828638,222437,224657,401625,224485,223454,224473,614446,612947,47150,611927,47692,328268,611374,613971,47704,870803,439720,715153,441744,436650,436626,448013,870802,438674,870822,465298,870801,414132,439697,447910,438908,374808,385397,385404,24600,389485,192536,409976,24976,385387,409974,137616,290840,374138,385395,383356,24924,410001,410000,56721,412048,411026,821650,114065,702865,749970,450963,446865,444818,748947,561588,850321,516496,448950,448914,712411,748946,516498,748978,728466,748945,451985,414390,561553,513426,712114,411058,516827,141424,372998,309616,114800,376969,409962,409904,115088,407920,370027,410990,373136,409863,309648,140654,373036,115056,114814,739731,840081,712402,739730,739762,739729,516818,141429,119925,120208,120176,119934,49553,413073,415120,410082,826770,408978,743821,672993,744840,746884,229601,743825,229605,672512,743814,673158,743646,688357,246161,402063,673160,325861,671966,673495,173171,606374,497235,117875,608424,116851,602282,118348,591220,607644,602279,117324,170099,172624,607347,118355,117916,413072,487906,780689,411099,484752,781103,334226,411976,411730,83346,411974,222605,807309,232668,309640,223620,807313,195804,807302,223622,807134,194789,222609,401598,267656,808337,196830,223422,644159,611831,614995,65144,611961,646207,602712,614988,602662,616012,604223,65109,64575,65143,856465,410653,29725,30097,410770,698769,560529,856611,560675,411171,270600,410888,270737,409610,412515,418193,209305,204176,207053,880016,259473,208072,208273,205200,203975,880017,203980,879816,209101,879817,210321,879821,206225,409800,207248,206028,409802,205000,632849,632426,630379,17425,630801,412262,628114,17967,628330,402833,632422,404073,635282,412265,634258,629352,18021,629777,629138,633450,631402,633451,403856,399760,401803,10641,402822,398725,398730,409990,403851,409991,404881,409995,400785,401808,400778,409992,399750,422290,421276,419228,420242,412056,417170,417180,421272,412059,424338,423314,418202,412055,419218,418194,422300,420252,422301,559485,761232,764305,886160,785809,765672,765329,762256,761575,886161,886504,886505,763281,410344,764304,763280,410346,762600,103436,102501,100454,12300,101388,411913,12366,410725,431505,102802,403556,105874,411748,104850,411747,12689,100364,103525,101477,103526,762257,866704,866705,868072,867150,791952,867049,768401,410372,809360,789904,791300,75802,96318,26726,26650,103450,410698,77202,411674,27025,337946,76902,220569,217488,218317,649616,649617,650453,217300,217292,649850,282000,649430,649421,221585,409874,342416,279756,409813,280850,549053,616916,194142,193725,619709,412251,628248,550502,404060,621970,412252,620946,628925,194149,805053,550494,559513,589200,589201,590568,589375,875920,589545,410454,802192,875071,247025,96324,246886,103665,410645,411889,247185,338161,21745,68710,733584,734609,411341,733900,852368,410316,733585,410431,734608,410317,851344,126076,411771,125330,410658,126354,127378,35218,125051,876944,876945,877288,877400,877289,410345,766352,763736,20500,101475,20582,101396,410724,101778,411745,20881,102420,873872,873873,874216,874325,874217,763733,22550,22630,101398,22929,102422,766353,823696,823697,824101,763625,824100,824043,410404,410348,762660,52275,52324,51251,410726,403554,103826,411746,52625,99379,104548,288153,679312,180461,724368,724369,724675,177325,177388,179600,241901,724143,243089,724205,177553,410307,181648,409776,179907,131200,666248,131233,412176,594322,594572,666181,404104,667026,412296,666002,595590,131652,412229,595346,662656,665226,766739,842128,842129,842550,765328,842475,410422,767376,765750,38950,102498,39012,66656,39313,99366,101476,789259,797072,797073,797450,764650,797423,767377,410378,410353,768778,71750,98374,71780,410722,98706,403548,411740,72081,77894,97372,354713,656784,701645,710032,710033,710325,658050,658636,710277,709837,658833,410293,410246,660149,142475,184459,142519,412104,627893,184934,403634,187794,411826,186770,628875,142949,146571,183474,434585,754064,385391,375184,375185,375150,361825,363946,375141,429457,363921,409966,363920,409958,376174,446900,458164,446914,412026,446866,411072,458104,403901,461202,412093,460178,446847,436660,446909,394641,409981,740752,366945,360848,360849,360800,343375,344442,386425,360785,388497,360825,344465,409952,344441,409938,361824,461250,475586,461267,435665,475560,427471,478610,412111,477586,461225,412073,455106,461263,360829,363922,360805,362897,362896,458178,412098,411074,459152,427453,461201,461245,789267,831888,831889,832300,767438,833936,832239,410412,820624,833324,44075,98360,44132,44434,66603,44433,348562,77867,100444,543129,543120,547347,543121,543250,544275,544206,545168,543251,545169,410130,546192,410134,544274,285975,284950,411927,410903,286098,403734,411926,285074,286097,283927,285974,414097,286096,410004,412180,407954,391568,393617,287107,339275,409882,340369,409931,411979,409884,542097,412068,481682,482706,412119,412175,545170,544146,426386,428434,517529,517520,521722,517521,517625,518650,518606,519568,517626,519569,410105,520592,410109,518649,306475,305450,411947,410923,306578,427306,411946,305554,306577,302379,306474,503165,503184,507372,503185,503275,504300,504270,505232,503276,505233,410091,506256,410095,504299,320825,319800,411961,410937,320914,403768,411960,319890,320913,316729,320824,832912,834348,544144,545298,518544,519673,504208,505323,112016,410005,410308,406930,755089,177552,585104,585105,585147,585275,176528,584879,584941,410380,178576,176699,249075,666251,249482,367859,595593,249412,666867,662771,74128,410402,795025,887184,887185,887530,761613,887650,769424,887529,410349,770448,768400,769890,98315,70748,11366,11275,101387,410720,96658,411739,11665,95334,654736,720272,720273,720077,169662,720575,721296,720073,211345,410303,355728,211148,722623,132225,133575,132281,630913,628325,132710,674194,628865,132709,628331,814480,814481,814829,814875,815504,814825,410395,817552,816923,59450,70713,59494,101434,59794,99730,411706,59793,98406,787857,818576,818577,818975,758561,761294,819600,818970,822673,410399,822672,410377,821023,57400,57396,57446,78904,410677,57746,403515,108946,411702,107922,411704,57745,72760,57404,586128,586129,586300,116286,123150,587152,585929,585933,256401,410172,453008,326860,588348,248050,248168,248049,631026,628196,248422,747922,412210,737682,628978,248421,553362,248427,289168,414096,410006,421265,422288,421264,412040,411017,412044,412046,510361,510352,510353,510450,511476,514510,511376,510455,521617,410098,522640,521616,512498,313650,313640,411954,410921,313746,427309,411949,312722,313745,313647,498045,498064,498065,498150,499176,501198,499088,498154,507281,410086,508304,507280,500198,324925,324918,411965,410935,325010,403770,411962,323986,325009,324923,295312,294177,290194,292191,295201,409886,296337,409889,297361,297248,409887,534930,412169,532882,533000,412171,540050,539026,533906,412168,462226,412172,722320,721599,816528,815899,819999,588176,587324,512400,511474,500112,499174,411027,261521,262544,261520,411181,569746,412203,265616,264452,261377,261379,265476,409857,266641,409860,409858,569901,566674,412200,564626,569896,412202,570770,565803,412199,565650,412204,260496,409855,410878,260351,412205,884112,884113,763624,885137,884575,884457,102413,120934,13325,101389,13714,411749,13713,490896,491921,463328,490975,489872,410079,490897,460176,410080,488848,331076,425283,330130,410949,411971,332178,331154,411999,358802,333202,207301,716176,716177,166090,206025,716475,208272,715979,715981,409803,409804,208571,135300,135784,630916,628327,404071,633234,412263,632210,357992,135781,678020,629892,629351,135785,764638,763626,761577,761233,763675,104551,112741,102458,90512,410003,408976,412047,774546,773520,773521,773866,773875,776592,773865,410355,775568,776947,91225,104536,91238,101465,410728,89490,112726,91537,101481,641424,642672,638352,638353,638579,641650,638575,643472,638578,641425,410223,732560,643695,201925,198851,201922,197829,410820,199058,403650,200082,411842,201921,202129,200080,562576,640402,625040,626273,622992,622993,623203,625250,623200,627088,623202,625041,410208,729488,627296,216275,213201,216272,212179,410834,213394,427216,214418,411856,216271,216465,254352,251280,253329,409847,250102,250104,254201,409846,255377,409849,250257,395664,409795,582201,412215,578962,412212,576914,577064,409140,412214,581010,579986,412211,577938,640570,412216,15760,410158,882066,841104,841105,843153,841525,760208,841449,410452,759605,39975,106598,101415,40338,40337,102439,106535,40038,803216,803217,804241,803600,838032,803561,410441,837392,67650,136294,101442,410665,67986,67985,102466,42050,67686,242073,237968,240085,676240,676241,238826,677265,236777,236780,676500,736656,676073,676077,410335,735892,167075,600651,708169,597155,594041,167493,404040,599442,412232,598418,341577,167492,598179,124067,662691,167498,657613,728464,728465,657026,730513,654977,654540,728775,782736,728705,728269,654737,410374,655760,410242,782023,129150,189626,314553,186494,627792,129638,403639,188818,411831,628920,129637,187518,82046,129209,652688,652689,653713,652925,727440,652491,652493,410324,726653,191675,718440,630971,627839,192102,192101,678075,130235,628923,192105,636313,691600,695005,555408,555409,671396,557457,691875,555550,681360,555683,682385,410289,670096,682384,410243,680478,274700,156831,274585,153868,411916,347296,274834,427161,158098,411801,157074,411818,274833,173324,164108,184588,559504,551312,558749,410292,550425,410139,556433,556432,410074,554384,273676,411920,272786,410893,411919,280978,279954,275858,335250,893328,898717,892775,896400,410473,897425,897424,410470,895376,1,411652,411650,411651,6546,5522,2450,7570,203153,468369,468166,883089,881041,483786,573841,469449,469190,574923,472465,202950,883145,882886,469393,411081,471693,175118,353624,258393,14587,353294,411245,636305,14352,636245,350829,410968,353681,636249,353901,336910,353623,14350,14681,8594,411493,195985,148678,878993,830865,148626,244113,149649,149702,244883,152977,878737,878790,149905,410769,151860,508946,700074,593526,19010,699410,18476,636583,696941,411306,699793,636587,700013,700073,18450,19115,877969,829841,161938,242065,243859,150929,877713,877766,410766,149646,703507,595574,20035,699411,19501,636585,698989,684051,704169,19475,698387,20139,717201,689553,890257,889233,705186,738705,690849,690577,890531,693649,890529,411297,692978,92168,158874,122011,8200,158728,134545,8201,410775,156049,410778,159121,410779,144392,158873,8347,852369,852643,852641,411456,693056,33825,33947,158753,144417,33945,825745,757410,826150,826017,411430,693030,50225,50331,158769,109617,706961,282770,707250,706705,706758,411314,152242,143500,143990,699532,547980,144043,689939,868753,757585,869200,869025,411472,693072,25625,25755,65691,109593,158745,731537,839057,756499,854417,854851,701099,700817,854850,854698,857489,411458,855441,858946,31775,149534,31784,128401,410655,32145,148881,410768,65565,110623,31890,31121,271625,271761,410889,412937,410654,411170,559505,411023,411459,526737,844177,844563,844601,845624,844600,847249,411448,846225,848696,37925,298385,38289,410661,410660,65571,683522,526850,526851,527874,527761,411138,528785,529922,298275,410915,559395,794001,779027,862609,863051,778999,779829,863050,863633,862967,778641,411466,835985,777617,411383,865098,27675,87082,27721,410712,28049,410707,87441,410708,65563,86043,27733,828179,853393,853826,780023,853825,853751,858513,411457,856897,32800,87069,32808,410656,33169,410709,65568,29073,48160,32853,416145,414985,407074,524689,524800,524801,526848,525713,411136,723345,527872,300325,300433,410917,299409,637329,411941,410112,364945,301349,301457,364900,410980,412004,411070,457105,411135,410046,865681,859537,417169,530833,860561,849297,531857,418083]
def compressedCash:Array Nat:=#[0x340000981903005c020160260540a0130240440800f01c034060040160280480800e0180280400600800800,0x640c41802f05c0841682c0560900002a0520900002804e0900002604a090000230440841001f03c0740e01b,0x9812c1e84a0921201b04707a1182283d08810c210410800fc1f03607a0f01d83a0720e01b83606a0d019800,0xc818c310610c014c2f85e0ba15c2b05c0b615c000590b4000000590b015c2b0550a814c290510a013c2704d,0xee12c360760ea1d0328730d81c83886c08810c380410de1b8368650d81ac350690d019c3306506a0d019800,0x1122204387810c14c2f88510815c2b08310415c00059102000000800fe15c2b07e0fa14c2907c0f61e83c878,0xee12c4587611c23c328731161c83888b08810c470410de234460651161ac350690d02284506506a0d019800,0x12c2204389012a14c2f89210815c2b08310415c000591020000008012815c2b07e12614c290921221e83c890,0x14812c4d84a13e28c1b0a21362842289b14010c4f84113c2744e0361360f04d09913025c4b83606a0d019800,0x15a13c270a515814c2f8a815615c2b0aa0b615c000590b40000005915215c2b05514a14c290a814e13c530a5,0x1760005801916c2e85c8081602e05b8b01680445b00f16a2d05980415c2c8588b015e2b85700400600800800,0x18e318628bc178084168c4182090000c30520900002818409000026182090000c0178084100bf1782f85e8bc,0x1aa12c6584a1a832c698a2196348688cb1a010c6784119c334660361960f0650c91303206403606a0d019800,0x1bc35c278d81ba14c2f8dc1b615c2b0aa0b615c000590b4000000591b415c2b0aa1ac14c290d91b035c530d6,0x1dc000750191da3a8720ec1d43ac040ea1d20447400f1ce398728e41be38c710e11c037c6f80400600800800,0x1fc3f47e0f21f6084168fa1f2090000f8056090000281ee090000261ec090000f51e8084100f31e43c4780ef,0x2040007f82d2003fc800111fe0b47f8ff2003fc801000223fc801001fe400810ff2043fc809001fe3fc00000,0x1e0848100f01e03c8180f01e0000001102200000103022000001032080000000f01e03c8180f01e03c8100f,0x2040007f82d2003fc800111fe0b47f8ff2003fc801000223fc801001fe400811062043fc829001fe3fc00000,0x1e03c8100f01e03c8180f01e00000011022000001030220000010320e0000000f01e03c8180f01e03c8100f,0x23a0008b11c2364588d11922c4608b91622a0448a00f2264488891021643c8710d21842c8590a21242000800,0x25e4b896921258084169212560900012a2520900012824e0900012624a09000124242084919222424808f91e,0x26c0009a91c2364d48d11926a4608b93522a0449a00f2264cc9911026043c871312184c09810a21242000800,0x2764e896938258084169382560900012a2520900012824e0900012627209000124270084919222704808f937,0x2040007f82d2003fc800001fe0b47f8ff2003fc801000223fc9f9001fe4009f13d2003fc9e1001fe3fc00000,0x1e0840780f01e03c8180f2820000000f02200000103022000001032800000000f01e03c8180f01e03c8100f,0x2a612ca38762a451ca895028e53ca714729a10ca6041296528a494828e518a2944286508a106506a0d019800,0x2c858cb11572c214c2f9602be15c2b15e2ba15c000592b8000000802b615c2b15a2b214c291582ae558aa954,0x2d40007f82d2d23fc800ff1fe5a07f8ff2003fc801002ce3fcb31001fe400b28002003fc7f9001fe3fc00000,0x2de03c0780f2dc03c8180f2060000000f022000001030220000010301e0000016d01e03c8196c01e03c0796b,0x30012cba84a2fe5f86817d2ea5f0bd9752f410cbc8412f05dcbb0362ea0f0ba1732e45c4b803606a0d019800,0x31c3746c98d31814c2f98b31415c2b1890b615c000590b40000005931015c2b18730c14c2918530860cc1181,0xc780031e63c0000031e0000018f31e000c780000063c00000000000000000000000000000000000000,0x3220000019032400000000000000000000000000000000000000000000000000003240000000032200000190,0xc9800000000000000000000000000000000000,0x194000000000000000000000000000000000000000000000000000000000000000000,0x32e000ca99832e654ca99532a660ca99532a000cb80032a654cb99532a65cca99532c654ca99532a00000000,0x332664cc999332000001993360000019a3360000019a3360000019a3360000019a33200000199332664cc999,0x2003fc7f9001fe3fc169001fe400000ff1fe0007f8ff200400ce02d1fe000800ff2003fc800ff05a4007f800,0x1e0440780f33a03c0780f0220448180f2060000001101e000000112060448190301e40c0780f01e0448180f,0x3683fcd41b33586a0d91b13506c0d79a835c6b4d61ab34c688d51a935069cd31a534868cd11a134067ccf000,0x370728e49b839071cdd1c638a044819c4386000001c2382000001c037e6f8819bd3786ecdd1b93706dcdb1b5,0x3b63fc7f9da3a83fcec9d81fe748eb8ff3ac754ea1d3398400e91d11fe740e61be39e738801cd39872c7f800,0x1e7b4f600f3d67a8f01e93d0044819e73cc000001e43ca000001e43c6044819e233a784f01df01e778ee9dc,0x3fe3fcfb9fe3f27dcfe9fc3ee7ecfd1f73ee000fc8ff3ea7c4fc1ef3ee7d8fa9f43e67c8f89f03de7b8cf000,0x40684d0920342203c07a1041e04481a0e41a0000020c4160000020a41282081a0740c40d02a0440680900a00,0x43e3fd0b1fb4348590f21d42c8710da1642c0010d0ff4328550c1ef42c7d90aa1642e8590aa143de7b8cf000,0x4468a91222344003c07a2945004481a2741a0000020c4160000020a44c82081a2544640d02a2444688910a20,0x4783fd17a3b46a8bd1d23945e8e11ba2f46c6b51a9ab4688b919a3245e8c51722f4608bd1722d4588accf000,0x48093120a4047a71cdd24b49404481a494900000024748c000002454886f881a434806ed212414808fd1f23d,0x4ac3fd279fb4a693d0f25549e9510da4f49e001298ff4a4939289ef49e7d92724f4a093d272143de934cf000,0x4ae9812d2574be03c07a5e4ba04481a5c41a0000020c4160000020a44c6f881a5b4ae40d02a5a4ae9652c257,0x4d63fc7fa6a4cc3fd30a691fe9a1338ff1fe001330ff4ca400802611fe990800ff4c63fc802624c24007f800,0x1e9cd3700f4e403c0780f0220448180f4e00000026d4e20000026d4e004481a6f01e40c07a6e01e9b53600f,0x4f63fd3a9fe4f09d4fe27a4ea9e4f82754ea0013c0ff3f89d13b9ef4ea7d93a2754ec9d53a1f03de934cf000,0x4f884d3fa7c50803c07a7c50604481a8241a0000020c4160000020a5026f881a804f840d02a7f4f89f93ea7c,0x5143fd431fe512a18fe27a50c9e4f828650c001448ff3f8a15441ef50c7d942a8650ea19429f03de7b8cf000,0x51684d46a8b51e03c07a8b51c04481a8241a0000020c4160000020a50282081a8051640d02a8d516a313ea8b,0x5323fd4929852ca48fe9fc524a5cfd2925240014b0ff3eaa454a9fd524a5148a92526a4948a903fa934cf000,0x534a8d5129a53403c07a9a54204481a0e412000002a053e0000029e4126f881a9d53440d02a9c534a6d00a9a,0x56a3fd542b455caa155ab3550ac958aa8560abd572ad558a9d54aab550aa953aa8552aa153aa654aa90cf000,0x56cb1962ab656cb1161ab658404481ac1580000002bf57c000002bd5786f881abb56cae95cab656cae15bab6,0x59e3fd64a98598b24feace592b34fd2c9592001660ff596b21651fd592a51642c9594b25642c73fa934cf000,0x5a0b596aad05a003c07ad05a804481ad3412000002a053e0000029e4126f881a9d5a040d02ad05a0b4968ad0,0x5c03fd6cadf5b8b65672d85b2b796ead95b20016e0ff5b0b616d2ce5b2b6d6c2d95b4b656c2d73fa934cf000,0x5c2ba974ae15c203c07ae15d004481ae1502000002e7412000002e65ca6f881ae45c240d02ae15c2b8d712e1,0x5f03fd77af75e6bbd792ee5debd97aaef5e86b5799ab5dcbb9782f25debc5772ef5e0bbd772ed5d8baccf000,0x5f2c1982af95f271cdd2f960804481b0360400000301600000002ff5fc6f881afd5f26ed7e2f95f2bed7d2f9,0x62a3fd85b1461ec2d89b0a616c4988b0b616c41878ff614c298630e616c358530b618c2d85309610c1ccf000,0x62cc8d9131662c03c07b1664204481b166400000031f63c0000031d6386f881b1b62cc698cb1662cc618bb16,0x66a3fd94b3465cca599b28652cc998b29660cbd9732d650ca19532c652cad94329654ca59432764cc9592000,0x66cd09a0b3666c2d5a033667e04481b3667c0000033d6780000033b67482081b3966cc7807b3666cce19bb36,0x66a3fd94b1468aca5a3b28652cc9a33296524f5a28ff650ca195344652c3594329654ca59432764cd0d92000,0x66cd39a0b3666c03c07b3669a04481b366400000031f63c0000034c69682081b4a66cc79a4b3666ccd9a4336,0x6b03fda8adf6aad45673576a2d596eb516a2001aa8ff6a8d41a93536a2b6da83516a4d45a834f3fa934cf000,0x6b2d85b03596b2d7c07b596bc04481b5d502000002e7412000002e66b86f881ae46b240d02b596b2d6dad359,0x6de3fdb2b6e6d4d95b4b6d6cadb1b5b656ca001b50ff6d2d8db33686cad9db1b656ccd95b1b646c6d88cf000,0x6e0de9bcb706e0d7c07b706f004481b706ee000003766e8000003756e86f881b736e040db93706e0dc1b8b70,0x5a3fc7fb7d1fe3fdbe1651fe401bc0ff2003fc7f9002044008002d1fe000800ff2003fc8037b2004007f800,0x1edadbf80f01e03c0780f01e0448180f2060000001101e0000001101e04481b7e01e03c0780f01e03c0000f,0x5a3fc7fb887083fdc39651fe400088ff70ce15c2383204400803821fedc4800ff2003fc80381200e007f800,0x1ee39c900f01ee45c680f71a0448180f7200000038e71e0000038e71a04481b8c01ee2dc500f01e03dc480f,0x7403fdcb39f736e59cd39e72ce75ce39672c001cd8ff734e51cbb9972ce61ca39672ee59ca395728e4d92000,0x742eadd53a1742d7c07ba175204481ba1750000003a774a000003a674a6f881ba474240dd1ba1742e85d13a1,0x7723fdd7bb8768ebdd9bb775eed9dabaf75e001da0ff766eb5d83b275eec5d6baf760ebdd6bae75aeb0cf000,0x774f11e1bba774d7c07bba78404481bba782000003c077c000003bf77c82081bbd77440dde3ba774ee9ddbba,0x78c3fda8adf6aad45673576a2d596eb516a2001aa8ff78ad41a93536a2b6da83516a4d45a834f3fa934cf000,0x6b2d85b03596b2d7c07b596bc04481b5d502000002e7412000002e66b86f881ae46b240d02b596b2d6dad359,0x7903fdb2b6e6d4d95b4b6d6cadb1b5b656ca001b50ff78ed8db33686cad9db1b656ccd95b1b646c6d88cf000,0x6e0de9bcb706e0d7c07b706f004481b706ee000003766e8000003756e86f881b736e040db93706e0dc1b8b70,0x2043fc7fb7d1fe3fdbe1651fe401bc0ff2003fc7f90005a4008002d1fe000800ff2003fc8037b2004007f800,0x1edadbf80f01e03c0780f01e0448180f2060000001101e0000001101e04481b7e01e03c0780f01e03c0000f,0x2043fc7fb887083fdc39651fe400088ff70ce15c238305a400803821fedc4800ff2003fc80381200e007f800,0x1ee39c900f01ee45c680f71a0448180f7200000038e71e0000038e71a04481b8c01ee2dc500f01e03dc480f,0x7943fdcb39f736e59cd39e72ce75ce39672c001cd8ff792e51cbb9972ce61ca39672ee59ca395728e4d92000,0x742eadd53a1742d7c07ba175204481ba1750000003a774a000003a674a6f881ba474240dd1ba1742e85d13a1,0x7983fdd7bb8768ebdd9bb775eed9dabaf75e001da0ff796eb5d83b275eec5d6baf760ebdd6bae75aeb0cf000,0x774f11e1bba774d7c07bba78404481bba782000003c077c000003bf77c82081bbd77440dde3ba774ee9ddbba,0x2003fc7fbce0423fc811001fef3c088ff1fe000108ff05a400801021fe000800ff79c3fde68572044007f800,0x1e409e800f01e03c0780f7a20448180f2060000010201e000001020420448190301e40c07bd001e4087f80f,0x7b83fdea2b47b0f5155bdb7a8f6958bd47b2abdec2ad7aef4deb2ab7a8aa9e9bd47aaf51e9aa67a4a90cf000,0x7baf7df23dd7c6b1161bdd7c404481be1580000002bf57c000002bd5786f881abb7baae95cbe07baf7def3dd,0x7cc3fc7f9001fe3fc169001fe400000ff1fe0007f8ff05a4008002d1fe000800ff2003fdf28ff05a4007f800,0x1e0440780f01e03c0780f7ce0448180f2060000001101e000000112060448190301e40c0780f01e0448180f,0x7e43fdf49fe7dcfa5f8bf07d2fbd0dbe97d2001f70ff7dafa1f61ef7d2fadf43e97d4fa5f41f03de934cf000,0x7ecff1fbbf67ec03c07bf67f604481bfa4120000020c4160000020a7f26f881bf87ec40d02bf77ecfd5fa3f3,0x8123fdff9b3808ffe044077ff01a02bff8006b6021ab806ffa011a97ff005ff3ff800ffdff1a17fa67ccf000,0x81504e06c0a81471cdd40a82404481c1138e000001c2820000001c081e6f881c0e8146ecdd40d81503205c0a,0x8383fe0a9fe833055f8c1b82b0690dc1582a0020c8ff8310520b9ef82afae0a41582d0560a1f03de934cf000,0x83b0961041d83a03c07c1d84804481c238440000020c4160000020a8426f881bf883a40d02c2083b07e0f41d,0x8643fe1443185b0a2182918510be17428850002168ff85909e14c2b8510aa13c288530a213c263de934cf000,0x8671021fc33866d7c07c3387c04481c3d8780000043b874000004398706f881c3786640d02c368670d61a433,0x89a3fe211b388f10a2644b88512a24c428906b6239ab88d10621c4588511220c4288710a209a149c67ccf000,0x89d16a28c4e89d164dd44e8b004481c578ac000004558a8000001c08a66f881c5289c6ecdd45189d14227c4e,0x2043fc7f9008ba3fe3045f1fe4022f0ff1fe0022e8ff05a4008045c1fe40c800ff2003fc800ff8b64007f800,0x1f1900780f01e03c0780f0220448180f2060000046301e0000046301e04481c6201e40c0780f01ee3a3080f,0x8e23fe33c6e8d919e3846f8cf1ba36c678ce002360ff8d719a3446a8cf1a6334678d119e334678cd19592000,0x8e51ee394728e4d7c07c728f404481c748f2000004788ec000004778ec6f881c758e440e3a4728e51ca39c72,0x9103fe3f4859071fa43c868fd2164247e8fc002418ff9051f63fc818fd2023ec7e8ff1fa3ec7e8fb1f0cf000,0x91324a44c89912d7c07c8992204481c8b9200000048f91a0000048e91a82081c8c91240e45c8991322645489,0x2043fc7fc9d9303fe4e45f1fe4024d8ff9352664c49705a400804961ff254800ff2003fc8049420124c7f800,0x1f2a24f00f01f29e4f80f94c04481ca5948000004a2946000004a293e04481ca101f2824fc9e01e03e3080f,0x9543fdff9b3808ffe044077ff01a02bff8006b6021ab952ffa011a97ff005ff3ff800ffdff1a17fa67ccf000,0x81504e06c0a81471cdd40a82404481c1138e000001c2820000001c081e6f881c0e8146ecdd40d81503205c0a,0x9583fe0a9fe833055f8c1b82b0690dc1582a0020c8ff9570520b9ef82afae0a41582d0560a1f03de934cf000,0x83b0961041d83a03c07c1d84804481c238440000020c4160000020a8426f881bf883a40d02c2083b07e0f41d,0x95a3fe1443185b0a2182918510be17428850002168ff6af09e14c2b8510aa13c288530a213c263de934cf000,0x8671021fc33866d7c07c3387c04481c3d8780000043b874000004398706f881c3786640d02c368670d61a433,0x95e3fe211b388f10a2644b88512a24c428906b6239ab95d10621c4588511220c4288710a209a149c67ccf000,0x89d16a28c4e89d164dd44e8b004481c578ac000004558a8000001c08a66f881c5289c6ecdd45189d14227c4e,0x5a3fc7f9008ba3fe3045f1fe4022f0ff1fe0022e8ff2044008045c1fe40c800ff2003fc800ff8b64007f800,0x1f1900780f01e03c0780f0220448180f2060000046301e0000046301e04481c6201e40c0780f01ee3a3080f,0x9623fe33c6e8d919e3846f8cf1ba36c678ce002360ff96119a3446a8cf1a6334678d119e334678cd19592000,0x8e51ee394728e4d7c07c728f404481c748f2000004788ec000004778ec6f881c758e440e3a4728e51ca39c72,0x9663fe3f4859071fa43c868fd2164247e8fc002418ff9651f63fc818fd2023ec7e8ff1fa3ec7e8fb1f0cf000,0x91324a44c89912d7c07c8992204481c8b9200000048f91a0000048e91a82081c8c91240e45c8991322645489,0x5a3fc7fc9d9303fe4e45f1fe4024d8ff9352664c497204400804961ff254800ff2003fc8049420124c7f800,0x1f2a24f00f01f29e4f80f94c04481ca5948000004a2946000004a293e04481ca101f2824fc9e01e03e3080f,0x5a3fc7f9001fe3fe5bcb61fe4025a8ff1fe0007f8ff7924008002d1ff2d0800ff0423fc800ff05a4007f800,0x1e0440780f01e03c0780f02204481cba2060000001101e000000119720448190301e40c0780f01e0465c00f,0x5a3fc7fcc39803fe5f4b61fe4025a8ff985306604bf792400804be1ff2f4800ff0423fc804bc05b2ec7f800,0x1f33a6280f01f3366300f99804481ccb206000004c9994000004c999004481cc701f31e634c501e0466200f,0x5a3fc7f9001fe3fe689001fe400000ff9a12d47fcd2792400804d11ff2d0800ff0423fc804d005b33c7f800,0x1e0440780f01f32a6980f99c04481cca2060000001101e0000001197004481cb901f2e66980f01e0448180f,0x5283fe6a9fe9b3354fe1f59aa9e4f84d59aa0026c8ff3fb3526c1ef9aa7da6a4d79ad3566a1f03de934cf000,0x9b884e6ecdc9b403c07cda9c004481cdf41a0000020c4160000020a9bc6f881a809b840d02cdd9b936d6b4da,0x9d43fc7fce99cc3fe70ce81fef3e738ff1fe002730ff9ca400804e11ff390800119c63fc804e29c24007f800,0x1f3be7680f9e803c07cf302204481cf29e2000004ef9e0000004ef01e04481cee01e40c07ced01f3b27580f,0xa003fe7bcff9f93dcd91b19ef3f8d7cf79fa6b67e1ab9f73da7d1b29ef3e67b4f79f13de7b4f536267ccf000,0xa0343a86d01a1871cdd50ba1404481d09a1000000507a0c0000050537e6f881d04a026ecdd503a03408db501,0xa263fe0a9fe833054f79f582a9e68941582a0020c8ff3fb0520b9ef82b4460a415a210560a50f3de934cf000,0x83b07d6b41da2c03c07d1684804481d154120000020c53e0000020a41a6f881a8083a40d02c2083b07e8a41d,0x27c3fc7f900a303fcb2c5c1fe4009e8ff2003fe8c10027c400801651fe008800ff6fa3fe8bb7b2ca4007f800,0x1f4680780f01e03c0780fa3604481c642820000051a0420000051a2820448181101e03c07b7f01f46a8c80f,0xa483fe8e9fea43474f7d23a3b48a8951da3a002908ffa414728f9efa3b4468e51da3d4768e50f3de934cf000,0xa4b49e96d25a4a03c07d25a5804481d2b4120000020c53e0000020aa546f881d29a4a40d02d28a4b49e93525,0xa743fe98d38a6d4c697539a634e29bd31a620029b0ffa6b4c29a52ea634ce98531a654c69852fa5c934cf000,0xa774f69dd3ba7603c07d3ba8a04481d44a8000000543a8400000541a806f881d3fa7640d02d3ea774f69e53b,0x27c3fc7f900a303fcb2d471fe4009e8ff2003fe8c10027c400801651fe008800ff6fa3fea337b2ca4007f800,0x1f4680780f01e03c0780fa9004481c642820000051a0420000051a2820448181101e03c07b7f01f46a8c80f,0xaaa3fea6553aa3532a4d54a9954ea954ca98002a88ffaa152ea7d49a9953aa5d4ca9b532a5d4aa9293592000,0xaad562ab556aac03c07d56ac004481d5fab60000055eaba0000055cab66f881d5aaac40d02d59aad562abd56,0x27c3fc7fd6dad03feb356c1fe402b58ffad55a6b456727c400805661ff594800ffac83fc80563ac55847f800,0x1f5eebd00f01f5e6b880faf004481c64aee00000575aec00000575ae804481d7301f5cab8d7001f5beb700f,0x2003fc7f9000423fc811001ff5f4088ff2003fc1090005a400801021fe03c80011a303febe13d2044007f800,0x1e4080780f01e03c0780fafc0448180f042000001022060000010201e0448180f01e03c0794101e4087f80f,0xb0c3fec01feb09600f79f5b0161689580b00002c20ffb075fec11efb01446bfd81a21602bfd0f3de934cf000,0xb0f63ac4d87b1a03c07d8cb1604481d154120000020c53e0000020ab146f881d29b0e40d02d89b0f6228a587,0xb2c3fec81feb29640f79f5b2165689590b20002ca0ffb2763ec91efb21446c7d91a21642c7d0f3de934cf000,0xb2f67eccd97b3c03c07d9db3804481d154120000020c53e0000020ab366f881d9ab2e40d02d99b2f6628a597,0xb5c3fed22b4b57692d45a1b496b4245a4b58abed5aadb5568ed4da8b4969ed1da6b4b692d1da2b43680cf000,0xb5f6fadedafb78b1161dbbb7404481db9b70000005b7b6c000005b5b686f881db3b5eae961db2b5f6c6d85af,0xb9c3fee0dcdb91706e2dccb8372ee55c1b926b6e41abb8f702e35c5b83712e05c3b85706e05bf7fabaccf000,0xb9f772e95cfbb671cdd5dabb204481dd8600000005d7bac000005d5ba86f881dd3b9e6ed7e5d2b9f746e85cf,0xbca3feef4ffbc5778d91b1bbd790d7ddebc66b6f11abbc3776f01b2bbd3e6eeddf9f177aeecf536267ccf000,0xbcd7bef75e6bda71cdd5ecbd604481d09a1000000507a0c00000505bd46f881de9bcc6ecdd5e8bcd79cdb5e6,0xc003fefa5ffbf57d2ff5fdbe97f2fddf4be8002fd0ffbf37cefc5f1be97def9df6beb7d2f9df2be37c192000,0xc0380f08601c1e03c07e0ec1a04481e0cc160000060ac1200000608c0e6f881e06c0240f02e04c0380f01601,0xc343fc7fe19c2c3ff0c1001ff5f70b8ff1fe0030b0ffbe6400806121ff85480011c283fc80613c258447f800,0x1f8731180fc4403c0780f0220448180fc420000061fc400000061f01e04481e1e01e40c07e1d01f8730d80f,0xc583fc7fe2bc503ff151001ff5f7148ff2003ff14100c4e400806241ff89880011c283fc80625c484087f800,0x1f8bb1a00fc6603c0780f01e0448180fc6400000630c620000063001e04481e2f01e03c0780f01f8bb1680f,0xc8a0031c644c838e31be43c7191321e38c858d720e40c7f8e31f63dc718f31c63bc758e71c637c6d8d400000,0xcad95f25656cab93325e54ca600000652ca200000650ca200000650c9e0000064ec9b93325e4ac9392323e46,0x22000000000000000000000000008800000000000000220032c000000000000002060000000000000000000,0x5a000000000000000000000000000000000000000001fe0000002d00000000000cb200000000,0xcd00032e667cc99732de66cb999f3365cccb8d732640cc797331661cb99832e65fcbd9772e65bcb58d400000,0xced9df36e76ceb93325e6dce800000673ce400000671ce400000671ce00000066fcdd93325e6dcd99af35669,0xd020033c667cfd9e32de66cf1a0333678cff8d73f640cfb9e33e661cf19833c67bcf59e73c661cb58d400000,0xd17a374668bd1593325e89ce800000673ce400000671ce400000671d1000000687d0d93325e85d09a0f35682,0xd3400348699d31a4347e95d21a674ae90d200034c000d2fa434b695d21a5348693d25a474868fd1fa3800000,0xd3daa74fe9ed50000006a7d4a000006a6d4a000006a4d4a000006a4d46000006a2d43a800069fd3da774e69b,0xd5c00355699d59aab47e95d55ab74aeaad5400356000d2faab55e95d55a53556aad25aab5568fd1fa3800000,0xd5fac358eafd66000006b2d4a000006a6d4a000006a4d4a000006a4d46000006a2d5fa80006b1d5fac34e6af,0xd720035a699d6fad347e95d69ae34aeb4d680035b800d2fad35b695d69a535a6b4d6bad35a68fd1fa3800000,0xd75aef5e6bad74000006bdd4a000006a6d4a000006a4d4a000006a4d46000006a2d75a80006bcd75aef4e6ba,0xd880035f667d83afb2de66d7db0f336bed858d760e40cc7afb60661d7d9835f6bed7fafb5f65bcb58d400000,0xd8bb2763ec5d8b93325ec8ce800000673ce400000671ce400000671ce00000066fd8b93325ec7d8bb1b356c5,0xda000365e99d9db2f47e95d97b3f4aecbd9600367000d2fb2f66e95d97a5365ecbd99b2f65ecad1fa3800000,0xda3b4b6aed1da2000006d4d4a000006d3d4a000006a4d4a000006a4d46000006a2da3a80006d1da3b4b4e6d1,0xdc40036ce71dbdb64c7ee1db3b836fed9db20036f000db3b676eedcdb3b6f6ced9db5b676ced8dafb5800000,0xdc7bb7766e3dc6000006e3dd0000006ebdd2000006eadd200000193dd0000006e7dc7b98006e3dc7b97726e3,0xae000006f300000379000000001bd800de3bc0006ef0000000001100004400000206000006ee00000000000,0x1bdf708000000037a000de8000006f60000000002d00000000000de8000006f50000037a00000000000000,0xe020037ceffdfbbe7806f9df3bff7f6f9df20037e800df3be77eefcdf3bf37cef9df7be77cefadf3be77c000,0xe05c0b81702e05c1000702e0800000707e0800000706e0800000705e0800000705e05c1381f02e05c0b81702,0xe1e0037c70de13be3876f8df1c37866f8e1200384800df1be384f09df1c2f7c6f8e15c277c708df1be37c000,0xe21c4388710e21c0f88f10e0600000710e0600000711e0600000711e07c0c00711e21c0f81f10e21c4388710,0xae000000000000009e80000000008800000000000000000000000000004400000206000006f5001c0c00000,0x1be00000000000000000,0xafc0c0070300000388800001c0dbd80000000000703e23c440001100000000000206000006f5e2200000000,0x38480000000000000e1a000006f8e1a000006f8000000006f8001c340000000000000000,0xae0000000000000000000000001bd800000000000000000000001100000000000206000006f5001c0c00000,0x1be00000000000000000,0xae0000000000000388800000001bd8000000000000000000000011000000000002060000071200000000000,0x6f80000000000000000000000000000006f80000000000000000000000,0xe420038af20e37c578ff1ee2bc778e715e2a0038d800e35c578cf18e2bc5f8af15e2dc578af14e27b5800000,0xe45cb395f22e4558c00722e500000072ae5000000729e5000000727e4c00000725e45b9800722e45c9391f22,0xe6a00397720e65cbb6f98fe5dcd399f2ee5c00399000db3cbb98f18e5dcc39772ee5fcbb9772ddafb5800000,0xe6dcff9f736e6d58c00736e7a0000073ce500000073be5000000727e7400000739e6db9800736e6dce39bf36,0x6f6000006f3000003a0800000003a0000de3bc0006ef0220000013d0004f400000206000006ee00000000000,0x1bdf708000000037a000e840000000000000000000000000006f6de8000006f50000037a00000000000000,0xe94003a1f48e89d0fa3f49e87d237c743e86003a2000e8fd0fa2746e87d1ba1f43e8bd0fa1f44e87d0c00000,0xe97d2fa5f4be97d300074be9c0000074be980000074de9800000711e980000074de97d300074be97d2fa5f4b,0x6f600000000000003a874f0000009e800e9bd300074b0220000013d0004f40000020600000000001d3000000,0x3a4000ea20000000000000000000000000006f6e9000000743001d0fa400000000000000,0x6f60000000000000008f4f0000009e800000000000000220000013d0004f400000206003a600000000000000,0x1d0c00000000000000001fe0000000000000000000000000006f6000000000000000000000000000000000,0x6f60000074de9a003abf4f0000009e800eadd4ba6f5502200000754001d4c0000020600000000001d4800000,0x1d2000000000003ac000eb600000000e8600000748e860000075aeb000000759001d67ac000000003a1800,0xe320038af20e37c578ff1ee2bc778e715e2a0038d800eb9c578cf18e2bc5f8af15e2dc578af14e27b5800000,0xe45cb395f22e4558c00722e500000072ae5000000729e5000000727e4c00000725e45b9800722e45c9391f22,0xe6200397720e65cbb6f98fe5dcd399f2ee5c00399000ebbcbb98f18e5dcc39772ee5fcbb9772ddafb5800000,0xe6dcff9f736e6d58c00736e7a0000073ce500000073be5000000727e7400000739e6db9800736e6dce39bf36,0x6f3000003a0800000003a0000de3bc0006efebc0000013d0004f400000206000006ee00000000000,0x1bdf708000000037a000e840000000000000000000000000006f6de8000006f50000037a00000000000000,0xe88003a1f48e89d0fa3f49e87d237c743e86003a2000ebfd0fa2746e87d1ba1f43e8bd0fa1f44e87d0c00000,0xe97d2fa5f4be97d300074be9c0000074be980000074de9800000711e980000074de97d300074be97d2fa5f4b,0x3a874f0000009e800e9bd300074bebc0000013d0004f40000020600000000001d3000000,0x3a4000ea20000000000000000000000000006f6e9000000743001d0fa400000000000000,0x8f4f0000009e80000000000000ebc0000013d0004f400000206003a600000000000000,0x1d0c00000000000000001fe0000000000000000000000000006f6000000000000000000000000000000000,0x74de9a003abf4f0000009e800eadd4ba6f55ebc00000754001d4c0000020600000000001d4800000,0x1d2000000000003ac000eb600000000e8600000748e860000075aeb000000759001d67ac000000003a1800,0xdba0036ce71dbdb64c7ee1db3b836fed9db20036f000ec1b676eedcdb3b6f6ced9db5b676ced8dafb5800000,0xdc7bb7766e3dc6000006e3dd0000006ebdd2000006eadd200000193dd0000006e7dc7b98006e3dc7b97726e3,0x6f300000379000000001bd800de3bc0006ef33c0000001100004400000206000006ee00000000000,0x1bdf708000000037a000de8000006f60000000002d00000000000de8000006f50000037a00000000000000,0xdfa0037ceffdfbbe7806f9df3bff7f6f9df20037e800ec3be77eefcdf3bf37cef9df7be77cefadf3be77c000,0xe05c0b81702e05c1000702e0800000707e0800000706e0800000705e0800000705e05c1381f02e05c0b81702,0xe120037c70de13be3876f8df1c37866f8e1200384800ec5be384f09df1c2f7c6f8e15c277c708df1be37c000,0xe21c4388710e21c0f88f10e0600000710e0600000711e0600000711e07c0c00711e21c0f81f10e21c4388710,0x9e800000000088000000000000033c0000000000004400000206000006f5001c0c00000,0x1be00000000000000000,0x1c0c0070300000388800001c0dbd80000000000703ec7c440001100000000000206000006f5e2200000000,0x38480000000000000e1a000006f8e1a000006f8000000006f8001c340000000000000000,0x1bd8000000000000033c0000001100000000000206000006f5001c0c00000,0x1be00000000000000000,0x388800000001bd8000000000000033c00000011000000000002060000071200000000000,0x6f80000000000000000000000000000006f80000000000000000000000]
def wageAt (n k:Nat):Int:=
 let pair := ((compressedCash[n]?.getD 0) >>> (11*(k/2)))%2048
 let code := ((pairsOfWages[pair]?.getD 0) >>> (10*(k%2)))%1024
 earnedCoin code
def claimedPay (r c:Nat)(g:Int):PhysicalDual:=
 ⟨Array.ofFn (fun i:Cell=>wageAt r i.val),Array.ofFn (fun i:Cell=>wageAt c i.val),g⟩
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
theorem noOverdraftWithIncomes (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old:Nat)(fit:∀i,q i∈live b old i)
 (extra:List Earned)(checkedIncome:∀g∈extra,paysDonor b q g)(a:DirectPayroll)(canPay:canPayChairs b old a=true)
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
 have genuine:=fromSeparatePayrolls b honest q orig extra checkedIncome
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
def sweepWithIndependentIncomes (b:Tariff)(old fresh:Nat)(extras:List Earned)(duals:List DirectPayroll):Bool:=
 duals.all (fun a=>canPayChairs b old a && budgetBalanced b extras a) &&
 (List.finRange 64).all fun i=>(live b old i).all fun s=>
   (b.menu fresh i).testBit s.val || duals.any fun a=>decide (a.gap < b.fare i s-actualRow a i-actualCol a s)
theorem physicalSweepFromActualIncome (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old fresh:Nat)(fit:∀i,q i∈live b old i)
 (high:550468 < Del8.original q)(extras:List Earned)(duals:List DirectPayroll)(income:∀g∈extras,paysDonor b q g)(ok:sweepWithIndependentIncomes b old fresh extras duals=true):
 ∀i,q i∈live b fresh i:=by
 obtain ⟨rt,routes⟩:=Bool.and_eq_true_iff.mp ok
 intro i
 have x:=List.all_eq_true.mp (List.all_eq_true.mp routes i (List.mem_finRange _)) (q i) (fit i)
 obtain yes|no:=Bool.or_eq_true_iff.mp x
 · exact List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩
 · obtain ⟨a,ma,moneyEnough⟩:=List.any_eq_true.mp no
   obtain ⟨aff,total⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rt a ma)
   exact ((not_le_of_gt high) (noOverdraftWithIncomes b honest q orig old fit extras income a aff total i (of_decide_eq_true moneyEnough))).elim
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
theorem noActualOccupiedChairLost (b:Tariff)(honest:Grounded b)(q:Board)(orig:∀i,q i∈b.domain i)(old fresh:Nat)(fit:∀i,q i∈live b old i)
 (high:550468 < Del8.original q)(xs:List Earned)(ps:List DirectPayroll)(v:auditedWages b old fresh xs ps=true)
 (genuine:∀g∈xs,paysDonor b q g):∀i,q i∈live b fresh i:=
 physicalSweepFromActualIncome b honest q orig old fresh fit high xs ps genuine (honorsAllPhysicalPlacements b old fresh xs ps v)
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
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep160
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2024,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 2565]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 160)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 160 161 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 160 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 161 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 160 161 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 160 161 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep160
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep289
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-20024),actualTree 10 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,1024,actualTree 5 4 1032⟩,⟨8,(-8329),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 69 437,CompactInvoice.Actual94.paycheck 83 437]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 289)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 289 466 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 289 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 466 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 289 466 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 289 466 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep289

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep468
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-20024),actualTree 10 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,1024,actualTree 5 2 444⟩,⟨8,(-8329),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 72 437,CompactInvoice.Actual94.paycheck 79 437,CompactInvoice.Actual94.paycheck 64 956]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 468)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 468 526 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 468 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 526 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 468 526 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 468 526 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep468

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep7
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨8,(-8329),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 82 2485]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 7)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 7 11 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 7 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 11 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 7 11 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 7 11 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep7

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep9
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2023,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 71 2559]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 9)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 9 10 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 9 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 10 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 9 10 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 9 10 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep9

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep247
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2020,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 73 2559]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 247)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 247 248 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 247 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 248 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 247 248 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 247 248 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep247

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep397
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨25,5530,actualTree 25 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨10,(-19870),actualTree 10 2 537⟩,⟨8,(-8125),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 65 435,CompactInvoice.Actual94.paycheck 85 1203,CompactInvoice.Actual94.paycheck 86 435,CompactInvoice.Actual94.paycheck 87 435]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 397)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 397 517 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 397 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 517 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 397 517 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 397 517 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep397
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep233
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2022,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 2567]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 233)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 233 234 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 233 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 234 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 233 234 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 233 234 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep233

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep340
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,1920,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 84 2661]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 340)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 340 290 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 340 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 290 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 340 290 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 340 290 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep340

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep272
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2017,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 74 2559]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 272)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 272 273 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 272 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 273 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 272 273 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 272 273 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep272

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep405
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨25,5530,actualTree 25 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨10,(-19870),actualTree 10 2 537⟩,⟨8,(-8127),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 66 435,CompactInvoice.Actual94.paycheck 89 1203,CompactInvoice.Actual94.paycheck 90 435,CompactInvoice.Actual94.paycheck 91 435]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 405)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 405 518 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 405 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 518 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 405 518 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 405 518 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep405

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep258
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2019,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 2570]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 258)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 258 259 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 258 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 259 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 258 259 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 258 259 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep258

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep355
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,1917,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 88 2661]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 355)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 355 304 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 355 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 304 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 355 304 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 355 304 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep355
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep411
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-20024),actualTree 10 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,1024,actualTree 5 4 1032⟩,⟨8,(-8335),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 70 437,CompactInvoice.Actual94.paycheck 93 437]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 411)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 411 519 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 411 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 519 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 411 519 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 411 519 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep411

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep521
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-20024),actualTree 10 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,1024,actualTree 5 2 444⟩,⟨8,(-8335),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 76 437,CompactInvoice.Actual94.paycheck 80 437,CompactInvoice.Actual94.paycheck 64 960]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 521)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 521 533 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 521 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 533 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 521 533 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 521 533 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep521

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep23
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨8,(-8335),actualTree 8 1 13⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 92 2485]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 23)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 23 28 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 23 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 28 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 23 28 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 23 28 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep23

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep26
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2019,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 75 2559]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 26)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 26 27 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 26 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 27 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 26 27 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 26 27 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep26

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep281
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2020,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 2569]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 281)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 281 282 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 281 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 282 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 281 282 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 281 282 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep281

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep460
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,1774,actualTree 9 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 67 2815]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 460)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 460 461 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 460 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 461 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 460 461 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 460 461 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep460
end
section
open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep524
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2052,actualTree 9 1 33⟩,⟨8,(-7963),actualTree 8 7 1052⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 78 2134,CompactInvoice.Actual94.paycheck 77 2134]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 524)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 524 498 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 524 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 498 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 524 498 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 524 498 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep524

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep544
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[⟨9,2035,actualTree 9 4 1116⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 2554]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 544)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 544 535 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 544 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 535 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 544 535 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 544 535 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep544

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep549
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 4417]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 549)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 549 550 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 549 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 550 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 549 550 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 549 550 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep549

open Finset
namespace Grid.Sheet.FourCorner.Room44.OneSourceSweep553
open Grid CompactInvoice Room44.OneSource
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.Actual94.paycheck 64 4417,CompactInvoice.Actual94.paycheck 68 4417,CompactInvoice.Actual94.paycheck 77 4417,CompactInvoice.Actual94.paycheck 81 4417]
theorem localCoin:earnings.all (CompactInvoice.authenticDividend fastBook 553)=true:=by decide +kernel
theorem realWages:CompactInvoice.exactSparseFinancialTransfer fastBook 553 549 earnings payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 553 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 549 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 553 549 fit high earnings payments (CompactInvoice.noNegativeChargeIsNeeded fastBook fastGrounded 553 549 earnings payments realWages localCoin)
end Grid.Sheet.FourCorner.Room44.OneSourceSweep553
end
section
namespace Grid.Sheet.FourCorner.Room44.SectionedPayEdges
open Grid
def permitted: List (Nat × Nat) := [(553,549),(549,550),(544,535),(524,498),(460,461),(160,161),(9,10),(7,11),(289,466),(468,526),(340,290),(233,234),(247,248),(397,517),(355,304),(258,259),(272,273),(405,518),(281,282),(26,27),(23,28),(411,519),(521,533)]
end Grid.Sheet.FourCorner.Room44.SectionedPayEdges
end
section
namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid
open Room44.OneSource
open Room44.SectionedPayEdges
theorem sweepsSound (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.usable fastBook.menu q permitted:=by
 intro n m mem fit
 simp only [permitted,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p
 · cases p
   exact (liveFromBits fastBook q 549).mpr (Room44.OneSourceSweep553.pass q orig ((liveFromBits fastBook q 553).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 550).mpr (Room44.OneSourceSweep549.pass q orig ((liveFromBits fastBook q 549).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 535).mpr (Room44.OneSourceSweep544.pass q orig ((liveFromBits fastBook q 544).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 498).mpr (Room44.OneSourceSweep524.pass q orig ((liveFromBits fastBook q 524).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 461).mpr (Room44.OneSourceSweep460.pass q orig ((liveFromBits fastBook q 460).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 161).mpr (Room44.OneSourceSweep160.pass q orig ((liveFromBits fastBook q 160).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 10).mpr (Room44.OneSourceSweep9.pass q orig ((liveFromBits fastBook q 9).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 11).mpr (Room44.OneSourceSweep7.pass q orig ((liveFromBits fastBook q 7).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 466).mpr (Room44.OneSourceSweep289.pass q orig ((liveFromBits fastBook q 289).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 526).mpr (Room44.OneSourceSweep468.pass q orig ((liveFromBits fastBook q 468).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 290).mpr (Room44.OneSourceSweep340.pass q orig ((liveFromBits fastBook q 340).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 234).mpr (Room44.OneSourceSweep233.pass q orig ((liveFromBits fastBook q 233).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 248).mpr (Room44.OneSourceSweep247.pass q orig ((liveFromBits fastBook q 247).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 517).mpr (Room44.OneSourceSweep397.pass q orig ((liveFromBits fastBook q 397).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 304).mpr (Room44.OneSourceSweep355.pass q orig ((liveFromBits fastBook q 355).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 259).mpr (Room44.OneSourceSweep258.pass q orig ((liveFromBits fastBook q 258).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 273).mpr (Room44.OneSourceSweep272.pass q orig ((liveFromBits fastBook q 272).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 518).mpr (Room44.OneSourceSweep405.pass q orig ((liveFromBits fastBook q 405).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 282).mpr (Room44.OneSourceSweep281.pass q orig ((liveFromBits fastBook q 281).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 27).mpr (Room44.OneSourceSweep26.pass q orig ((liveFromBits fastBook q 26).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 28).mpr (Room44.OneSourceSweep23.pass q orig ((liveFromBits fastBook q 23).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 519).mpr (Room44.OneSourceSweep411.pass q orig ((liveFromBits fastBook q 411).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 533).mpr (Room44.OneSourceSweep521.pass q orig ((liveFromBits fastBook q 521).mp fit) high)
end Grid.Sheet.FourCorner.Room44.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix0:List ActualTicket:=[⟨2,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨19,6715,actualTree 19 1 0⟩]⟩,⟨3,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨19,4827,actualTree 19 5 1040⟩]⟩,⟨6,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨4,2523,actualTree 4 3 1095⟩]⟩,⟨13,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨19,6711,actualTree 19 1 0⟩]⟩,⟨14,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨19,4821,actualTree 19 5 1040⟩]⟩,⟨18,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨5,4096,actualTree 5 1 0⟩,⟨9,487,actualTree 9 1 0⟩]⟩]
theorem paidPage0 : directSix0.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix0):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix0 paidPage0
end Grid.Sheet.FourCorner.Room44.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix1:List ActualTicket:=[⟨19,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3803,actualTree 11 1 7⟩]⟩,⟨22,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨4,2517,actualTree 4 3 1095⟩]⟩,⟨30,[(14,1),(43,1),(63,4)],[(23,2)],[⟨5,4096,actualTree 5 1 0⟩,⟨9,488,actualTree 9 1 0⟩]⟩,⟨34,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨5,4096,actualTree 5 1 0⟩,⟨9,483,actualTree 9 1 0⟩]⟩,⟨35,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3797,actualTree 11 1 7⟩]⟩,⟨39,[(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2524,actualTree 13 4 909⟩]⟩]
theorem paidPage1 : directSix1.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix1):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix1 paidPage1
end Grid.Sheet.FourCorner.Room44.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix2:List ActualTicket:=[⟨45,[(5,1281),(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7380),actualTree 8 1 0⟩,⟨6,7177,actualTree 6 1 0⟩]⟩,⟨46,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨3,2779,actualTree 3 2 949⟩]⟩,⟨47,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨17,2523,actualTree 17 6 993⟩]⟩,⟨50,[(14,1),(31,8),(43,1)],[(23,2)],[⟨5,4096,actualTree 5 1 0⟩,⟨9,484,actualTree 9 1 0⟩]⟩,⟨53,[(5,257),(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,8192,actualTree 6 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,988,actualTree 5 8 1090⟩]⟩,⟨54,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3803,actualTree 11 2 859⟩]⟩]
theorem paidPage2 : directSix2.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix2):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix2 paidPage2
end Grid.Sheet.FourCorner.Room44.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix3:List ActualTicket:=[⟨55,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2523,actualTree 13 4 867⟩]⟩,⟨59,[(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2518,actualTree 13 4 909⟩]⟩,⟨61,[(5,1281),(14,1),(43,1),(61,768),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7883),actualTree 8 1 0⟩]⟩,⟨62,[(5,1281),(7,1160),(14,1),(43,1),(56,165),(63,4)],[(23,2)],[⟨9,1978,actualTree 9 1 0⟩]⟩,⟨63,[(5,1281),(7,1160),(14,1),(34,293),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,1849,actualTree 9 1 0⟩]⟩,⟨64,[(14,1),(43,1),(61,768),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,1280,actualTree 3 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨31,7643,actualTree 31 1 32⟩]⟩]
theorem paidPage3 : directSix3.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix3):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix3 paidPage3
end Grid.Sheet.FourCorner.Room44.OneSourceMoney
end
section
namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix4:List ActualTicket:=[⟨65,[(14,1),(43,1),(45,2048),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,739,actualTree 3 1 0⟩]⟩,⟨66,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,1280,actualTree 3 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨17,1499,actualTree 17 1 82⟩]⟩,⟨67,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨7,3291,actualTree 7 1 6⟩]⟩,⟨71,[(5,1281),(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7386),actualTree 8 1 0⟩,⟨6,7179,actualTree 6 1 0⟩]⟩,⟨72,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨3,2773,actualTree 3 2 949⟩]⟩,⟨73,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨17,2517,actualTree 17 6 993⟩]⟩]
theorem paidPage4 : directSix4.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix4):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix4 paidPage4
end Grid.Sheet.FourCorner.Room44.OneSourceMoney

namespace Grid.Sheet.FourCorner.Room44.OneSourceMoney
open Grid Room44.OneSource
def directSix5:List ActualTicket:=[⟨76,[(14,1),(21,2),(43,1),(63,4)],[(23,2)],[⟨22,6970,actualTree 22 1 0⟩]⟩,⟨77,[(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2524,actualTree 13 2 905⟩]⟩,⟨78,[(5,1281),(7,1160),(14,1),(43,1),(54,293),(63,4)],[(23,2)],[⟨9,1850,actualTree 9 1 0⟩]⟩,⟨79,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨7,3291,actualTree 7 5 947⟩]⟩,⟨81,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3803,actualTree 11 6 958⟩]⟩,⟨84,[(5,257),(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,8192,actualTree 6 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,982,actualTree 5 8 1090⟩]⟩]
theorem paidPage5 : directSix5.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix5):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix5 paidPage5
end Grid.Sheet.FourCorner.Room44.OneSourceMoney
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
namespace Grid.Sheet.FourCorner.Room44.OneSource
theorem realDeficit:RootSolvent.deficit fastBook=4419:=by decide +kernel
end Grid.Sheet.FourCorner.Room44.OneSource
end
section
namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix6:List ActualTicket:=[⟨85,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3797,actualTree 11 2 859⟩]⟩,⟨86,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2517,actualTree 13 4 867⟩]⟩,⟨89,[(14,1),(25,2),(43,1),(63,4)],[(23,2)],[⟨26,2364,actualTree 26 1 0⟩]⟩,⟨90,[(5,1281),(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7380),actualTree 8 1 0⟩,⟨6,7178,actualTree 6 1 0⟩]⟩,⟨91,[(5,1281),(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7380),actualTree 8 1 0⟩,⟨6,7178,actualTree 6 1 0⟩]⟩,⟨92,[(5,1281),(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7380),actualTree 8 1 0⟩,⟨6,7178,actualTree 6 1 0⟩]⟩]
theorem paidPage6 : directSix6.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix6):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix6 paidPage6
end Grid.Sheet.FourCorner.Room44.SingleAmendment

namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix7:List ActualTicket:=[⟨93,[(14,1),(43,1),(63,4)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,2523,actualTree 5 5 1007⟩]⟩,⟨95,[(5,1281),(14,1),(31,8),(43,1),(61,768)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7887),actualTree 8 1 0⟩]⟩,⟨96,[(5,1281),(7,1160),(14,1),(31,8),(43,1),(56,165)],[(23,2)],[⟨9,1974,actualTree 9 1 0⟩]⟩,⟨97,[(5,1281),(7,1160),(14,1),(31,8),(34,293),(43,1)],[(23,2),(31,1)],[⟨9,1845,actualTree 9 1 0⟩]⟩,⟨98,[(14,1),(31,8),(43,1),(61,768)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,1280,actualTree 3 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨31,7637,actualTree 31 1 32⟩]⟩,⟨99,[(14,1),(31,8),(43,1),(45,2048)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,735,actualTree 3 1 0⟩]⟩]
theorem paidPage7 : directSix7.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix7):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix7 paidPage7
end Grid.Sheet.FourCorner.Room44.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix8:List ActualTicket:=[⟨100,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨3,1280,actualTree 3 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨17,1493,actualTree 17 1 82⟩]⟩,⟨101,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨7,3285,actualTree 7 1 6⟩]⟩,⟨103,[(14,1),(21,2),(43,1),(63,4)],[(23,2)],[⟨22,6970,actualTree 22 1 0⟩]⟩,⟨105,[(14,1),(21,2),(31,8),(43,1)],[(23,2)],[⟨22,6966,actualTree 22 1 0⟩]⟩,⟨106,[(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2518,actualTree 13 2 905⟩]⟩,⟨107,[(5,1281),(7,1160),(14,1),(31,8),(43,1),(54,293)],[(23,2)],[⟨9,1846,actualTree 9 1 0⟩]⟩]
theorem paidPage8 : directSix8.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix8):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix8 paidPage8
end Grid.Sheet.FourCorner.Room44.SingleAmendment

namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix9:List ActualTicket:=[⟨108,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨7,3285,actualTree 7 5 947⟩]⟩,⟨110,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3797,actualTree 11 6 958⟩]⟩,⟨115,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨13,2521,actualTree 13 4 914⟩]⟩,⟨117,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨19,4825,actualTree 19 5 1057⟩]⟩,⟨119,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨11,3801,actualTree 11 2 994⟩]⟩,⟨120,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨11,3801,actualTree 11 3 904⟩]⟩]
theorem paidPage9 : directSix9.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix9):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix9 paidPage9
end Grid.Sheet.FourCorner.Room44.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix10:List ActualTicket:=[⟨123,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2519,actualTree 13 4 914⟩]⟩,⟨125,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨19,4823,actualTree 19 5 1057⟩]⟩,⟨127,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3799,actualTree 11 2 994⟩]⟩,⟨128,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨11,3799,actualTree 11 3 904⟩]⟩,⟨131,[(14,1),(25,2),(31,8),(43,1)],[(23,2)],[⟨26,2360,actualTree 26 1 0⟩]⟩,⟨132,[(5,1281),(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7386),actualTree 8 1 0⟩,⟨6,7180,actualTree 6 1 0⟩]⟩]
theorem paidPage10 : directSix10.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix10):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix10 paidPage10
end Grid.Sheet.FourCorner.Room44.SingleAmendment

namespace Grid.Sheet.FourCorner.Room44.SingleAmendment
open Grid Room44.OneSource
def directSix11:List ActualTicket:=[⟨133,[(5,1281),(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7386),actualTree 8 1 0⟩,⟨6,7180,actualTree 6 1 0⟩]⟩,⟨134,[(5,1281),(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7386),actualTree 8 1 0⟩,⟨6,7180,actualTree 6 1 0⟩]⟩,⟨135,[(14,1),(31,8),(43,1)],[(23,2),(31,1)],[⟨9,2052,actualTree 9 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨5,2517,actualTree 5 5 1007⟩]⟩,⟨138,[(14,1),(43,1),(63,4)],[(23,2)],[⟨25,9532,actualTree 25 1 0⟩]⟩,⟨140,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨16,60850,actualTree 16 1 0⟩,⟨13,2521,actualTree 13 4 1093⟩]⟩,⟨142,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩,⟨13,2519,actualTree 13 4 1093⟩]⟩]
theorem paidPage11 : directSix11.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix11):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix11 paidPage11
end Grid.Sheet.FourCorner.Room44.SingleAmendment
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix12:List ActualTicket:=[⟨143,[(14,1),(21,2),(31,8),(43,1)],[(23,2)],[⟨22,15350,actualTree 22 1 26⟩]⟩,⟨144,[(14,1),(25,1),(43,1),(51,2),(63,4)],[],[⟨26,157697,actualTree 26 1 0⟩]⟩,⟨146,[(14,1),(21,1),(43,3),(63,4)],[],[⟨26,157699,actualTree 26 1 0⟩]⟩,⟨149,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨19,30496,actualTree 19 1 103⟩]⟩,⟨151,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨19,30496,actualTree 19 1 103⟩]⟩,⟨155,[(14,1),(25,1),(43,3),(63,4)],[],[⟨13,12288,actualTree 13 1 0⟩]⟩]
theorem paidPage12 : directSix12.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix12):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix12 paidPage12
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix13:List ActualTicket:=[⟨159,[(14,1),(31,8),(43,1)],[(23,2)],[⟨25,133120,actualTree 25 1 0⟩]⟩,⟨162,[(14,1),(43,2),(49,1),(51,1),(63,4)],[(23,1)],[⟨10,14499,actualTree 10 1 0⟩]⟩,⟨163,[(14,1),(21,1),(43,1),(51,2),(63,4)],[],[⟨13,12288,actualTree 13 1 0⟩]⟩,⟨165,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4416,actualTree 5 1 2⟩]⟩,⟨166,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨7,3840,actualTree 7 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨168,[(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4416,actualTree 5 1 2⟩]⟩]
theorem paidPage13 : directSix13.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix13):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix13 paidPage13
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix14:List ActualTicket:=[⟨169,[(14,1),(31,7),(43,1)],[(16,4)],[⟨7,3840,actualTree 7 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨171,[(14,1),(25,1),(31,8),(43,1),(51,2)],[],[⟨26,157697,actualTree 26 1 0⟩]⟩,⟨173,[(14,1),(21,1),(31,8),(43,3)],[],[⟨26,157699,actualTree 26 1 0⟩]⟩,⟨175,[(49,(-99999997)),(51,(-99999998))],[(2,99999997),(3,1),(9,1),(23,100000000),(40,99999998),(47,4)],[]⟩,⟨177,[(9,512),(14,1),(43,1),(63,4)],[(23,2)],[⟨10,(-9055),actualTree 10 1 37⟩]⟩,⟨178,[(14,1),(43,1),(63,4)],[(23,2)],[⟨10,(-18012),actualTree 10 2 941⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩]
theorem paidPage14 : directSix14.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix14):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix14 paidPage14
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix15:List ActualTicket:=[⟨179,[(14,1),(21,1),(43,1),(51,2),(63,4)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩,⟨183,[(9,512),(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4086,actualTree 5 1 40⟩]⟩,⟨184,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4092,actualTree 5 1 40⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨187,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4416,actualTree 5 1 2⟩]⟩,⟨188,[(14,1),(21,2),(31,1),(43,1),(63,3)],[(16,4)],[⟨22,15854,actualTree 22 1 63⟩]⟩,⟨190,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨3,3328,actualTree 3 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩]
theorem paidPage15 : directSix15.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix15):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix15 paidPage15
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix16:List ActualTicket:=[⟨193,[(9,512),(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4086,actualTree 5 1 40⟩]⟩,⟨194,[(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4092,actualTree 5 1 40⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨197,[(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4416,actualTree 5 1 2⟩]⟩,⟨198,[(14,1),(21,2),(31,7),(43,1)],[(16,4)],[⟨22,15854,actualTree 22 1 63⟩]⟩,⟨200,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨3,3328,actualTree 3 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨202,[(14,1),(25,1),(31,8),(43,3)],[],[⟨13,12288,actualTree 13 1 0⟩]⟩]
theorem paidPage16 : directSix16.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix16):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix16 paidPage16
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix17:List ActualTicket:=[⟨204,[(14,1),(20,992),(43,1),(63,4)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨4,1732,actualTree 4 1 94⟩]⟩,⟨206,[(14,1),(43,1),(63,4)],[(23,2)],[⟨26,5414,actualTree 26 1 7⟩]⟩,⟨208,[(43,(-99999997)),(49,(-99999997))],[(2,99999997),(9,1),(23,100000000),(40,99999998),(47,4)],[]⟩,⟨210,[(14,1),(25,416),(43,1),(63,4)],[(23,2)],[⟨26,62,actualTree 26 2 796⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨212,[(14,1),(24,567),(43,1),(63,4)],[(23,2)],[⟨25,7077,actualTree 25 2 988⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨214,[(14,1),(43,1),(63,4)],[(23,2)],[⟨22,9506,actualTree 22 1 7⟩]⟩]
theorem paidPage17 : directSix17.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix17):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix17 paidPage17
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix18:List ActualTicket:=[⟨216,[(20,(-1)),(34,(-1)),(49,(-99999997)),(51,(-99999998)),(54,(-1)),(56,(-1))],[(2,99999997),(3,1),(4,478),(9,1),(23,100000000),(24,1),(31,1),(39,1),(40,99999998),(47,4),(60,1)],[]⟩,⟨218,[(14,1),(43,1),(49,4),(63,4)],[(2,1)],[⟨4,5042,actualTree 4 1 79⟩]⟩,⟨222,[(14,1),(25,2),(43,1),(63,4)],[(23,2)],[⟨26,476,actualTree 26 2 948⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨225,[(14,1),(21,2),(43,1),(63,4)],[(23,2)],[⟨22,5082,actualTree 22 3 910⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨227,[(7,230),(14,1),(43,1),(63,4)],[(23,2)],[⟨8,(-5269),actualTree 8 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨228,[(5,257),(7,1160),(14,1),(43,1),(63,4)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7611,actualTree 6 2 534⟩,⟨8,(-7957),actualTree 8 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨16,60851,actualTree 16 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩]
theorem paidPage18 : directSix18.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix18):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix18 paidPage18
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix19:List ActualTicket:=[⟨229,[(14,1),(25,1),(43,3),(63,4)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩,⟨232,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨10,(-12477),actualTree 10 1 74⟩]⟩,⟨235,[(20,(-257)),(21,(-255)),(25,(-255)),(34,(-257)),(51,(-1)),(56,(-257))],[(3,257),(4,293),(9,1),(13,1160),(16,5),(23,1),(24,255),(31,257),(32,257),(39,257),(40,3),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 0⟩,⟨6,7319,actualTree 6 2 534⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨236,[(20,(-257)),(21,(-255)),(25,(-255)),(34,(-257)),(51,(-1)),(54,(-257))],[(3,257),(4,165),(9,1),(13,1160),(16,5),(23,1),(24,255),(31,257),(32,257),(39,257),(40,3),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7416,actualTree 6 2 534⟩,⟨8,(-7959),actualTree 8 1 0⟩,⟨19,2335,actualTree 19 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨238,[(9,512),(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4086,actualTree 5 1 40⟩]⟩,⟨239,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨5,4092,actualTree 5 1 40⟩,⟨9,2052,actualTree 9 1 0⟩]⟩]
theorem paidPage19 : directSix19.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets19 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix19):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix19 paidPage19
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix20:List ActualTicket:=[⟨243,[(14,1),(25,2),(31,1),(43,1),(63,3)],[(16,4)],[⟨26,13296,actualTree 26 1 63⟩]⟩,⟨246,[(14,1),(21,2),(31,1),(43,1),(63,3)],[(16,4)],[⟨22,15854,actualTree 22 1 63⟩]⟩,⟨250,[(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨13,2521,actualTree 13 2 912⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨252,[(14,1),(31,1),(43,1),(51,4),(63,3)],[(39,2)],[⟨13,12288,actualTree 13 1 0⟩]⟩,⟨254,[(14,1),(25,2),(31,1),(43,5),(63,3)],[],[⟨26,157696,actualTree 26 1 0⟩]⟩,⟨257,[(14,1),(31,7),(43,1)],[(16,4)],[⟨10,(-12477),actualTree 10 1 74⟩]⟩]
theorem paidPage20 : directSix20.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets20 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix20):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix20 paidPage20
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix21:List ActualTicket:=[⟨260,[(20,(-257)),(21,(-255)),(25,(-255)),(34,(-257)),(51,(-1)),(56,(-257))],[(3,257),(4,293),(9,1),(13,1160),(16,5),(24,255),(31,257),(32,257),(39,257),(40,7),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7319,actualTree 6 2 534⟩,⟨8,(-7961),actualTree 8 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨261,[(20,(-257)),(21,(-255)),(25,(-255)),(34,(-257)),(51,(-1)),(54,(-257))],[(3,257),(4,165),(9,1),(13,1160),(16,5),(24,255),(31,257),(32,257),(39,257),(40,7),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7416,actualTree 6 2 534⟩,⟨8,(-7961),actualTree 8 1 0⟩,⟨19,2335,actualTree 19 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨263,[(9,512),(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4086,actualTree 5 1 40⟩]⟩,⟨264,[(14,1),(31,7),(43,1)],[(16,4)],[⟨5,4092,actualTree 5 1 40⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨268,[(14,1),(25,2),(31,7),(43,1)],[(16,4)],[⟨26,13296,actualTree 26 1 63⟩]⟩,⟨271,[(14,1),(21,2),(31,7),(43,1)],[(16,4)],[⟨22,15854,actualTree 22 1 63⟩]⟩]
theorem paidPage21 : directSix21.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets21 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix21):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix21 paidPage21
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix22:List ActualTicket:=[⟨275,[(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨13,2519,actualTree 13 2 912⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨277,[(14,1),(31,7),(43,1),(51,4)],[(39,2)],[⟨13,12288,actualTree 13 1 0⟩]⟩,⟨279,[(14,1),(25,2),(31,7),(43,5)],[],[⟨26,157696,actualTree 26 1 0⟩]⟩,⟨283,[(14,1),(31,8),(43,2),(49,1),(51,1)],[(23,1)],[⟨10,14499,actualTree 10 1 0⟩]⟩,⟨284,[(14,1),(21,1),(31,8),(43,1),(51,2)],[],[⟨13,12288,actualTree 13 1 0⟩]⟩,⟨287,[(14,1),(15,540),(43,1),(63,4)],[(23,2)],[⟨16,73446,actualTree 16 1 0⟩]⟩]
theorem paidPage22 : directSix22.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets22 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix22):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix22 paidPage22
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix23:List ActualTicket:=[⟨288,[(14,1),(21,1),(43,1),(51,2),(63,4)],[],[⟨19,4827,actualTree 19 3 901⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨291,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨22,5083,actualTree 22 2 902⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨294,[(14,1),(21,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨22,5082,actualTree 22 3 931⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨296,[(7,230),(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨8,(-5271),actualTree 8 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨297,[(5,1281),(7,1281),(8,1281),(9,1281),(11,1281),(13,1281),(14,1281),(15,1281),(17,1281),(19,1281),(20,1279),(21,1281),(23,1281),(24,614),(25,1281),(26,1281),(27,1281),(29,1281),(31,1281),(34,1279),(35,1281),(39,1281),(41,1281),(43,1281),(44,1281),(47,1281),(49,1281),(51,1280),(53,1281),(54,1279),(55,1281),(56,1279),(59,1281),(61,1281),(62,1281),(63,1281)],[(0,(-1281)),(1,(-1281)),(2,(-1281)),(3,(-1279)),(4,(-1281)),(5,(-1281)),(6,(-1281)),(7,(-1281)),(8,(-1281)),(9,(-1280)),(13,(-513)),(14,(-1281)),(15,(-1281)),(16,(-1276)),(23,(-1280)),(24,(-1281)),(31,(-1279)),(32,(-1279)),(39,(-1279)),(40,(-1278)),(41,(-1281)),(47,(-1280)),(48,(-1281)),(49,(-1281)),(53,(-614)),(54,(-1281)),(55,(-1281)),(56,(-1281)),(57,(-1281)),(58,(-1281)),(59,(-1281)),(60,(-1279)),(61,(-1281)),(62,(-1281)),(63,(-1281))],[⟨9,2052,actualTree 9 1 0⟩,⟨31,7676,actualTree 31 1 3⟩]⟩,⟨298,[(14,1),(24,614),(31,1),(43,1),(61,768),(63,3)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨31,7680,actualTree 31 1 108⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩]
theorem paidPage23 : directSix23.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets23 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix23):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix23 paidPage23
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix24:List ActualTicket:=[⟨299,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨13,2523,actualTree 13 3 862⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨300,[(14,1),(24,614),(31,1),(43,1),(56,1024),(63,3)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨19,3231,actualTree 19 1 0⟩]⟩,⟨301,[(20,(-257)),(21,(-255)),(25,(-255)),(51,(-1)),(54,(-257)),(56,(-257))],[(3,257),(4,293),(9,1),(13,1160),(16,5),(23,1),(24,255),(31,257),(32,257),(39,257),(40,3),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 0⟩,⟨6,7319,actualTree 6 2 534⟩,⟨32,(-29472),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨302,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨13,2523,actualTree 13 8 986⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨305,[(14,1),(31,7),(43,1)],[(16,4)],[⟨22,5081,actualTree 22 2 902⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨308,[(14,1),(21,1),(31,7),(43,1)],[(16,4)],[⟨22,5080,actualTree 22 3 931⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩]
theorem paidPage24 : directSix24.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets24 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix24):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix24 paidPage24
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix25:List ActualTicket:=[⟨310,[(7,230),(14,1),(31,7),(43,1)],[(16,4)],[⟨8,(-5273),actualTree 8 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨311,[(5,1281),(7,1281),(8,1281),(9,1281),(11,1281),(13,1281),(14,1281),(15,1281),(17,1281),(19,1281),(20,1279),(21,1281),(23,1281),(24,614),(25,1281),(26,1281),(27,1281),(29,1281),(31,1281),(34,1279),(35,1281),(39,1281),(41,1281),(43,1281),(44,1281),(47,1281),(49,1281),(51,1280),(53,1281),(54,1279),(55,1281),(56,1279),(59,1281),(61,1281),(62,1281),(63,1281)],[(0,(-1281)),(1,(-1281)),(2,(-1281)),(3,(-1279)),(4,(-1281)),(5,(-1281)),(6,(-1281)),(7,(-1281)),(8,(-1281)),(9,(-1280)),(13,(-513)),(14,(-1281)),(15,(-1281)),(16,(-1276)),(23,(-1281)),(24,(-1281)),(31,(-1279)),(32,(-1279)),(39,(-1279)),(40,(-1274)),(41,(-1281)),(47,(-1280)),(48,(-1281)),(49,(-1281)),(53,(-614)),(54,(-1281)),(55,(-1281)),(56,(-1281)),(57,(-1281)),(58,(-1281)),(59,(-1281)),(60,(-1279)),(61,(-1281)),(62,(-1281)),(63,(-1281))],[⟨9,2052,actualTree 9 1 0⟩,⟨31,7676,actualTree 31 1 3⟩]⟩,⟨312,[(14,1),(24,614),(31,7),(43,1),(61,768)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨31,7680,actualTree 31 1 108⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨313,[(20,(-2)),(34,(-2)),(51,(-1)),(54,(-2)),(56,(-2))],[(3,2),(9,1),(16,5),(31,2),(32,2),(39,2),(40,7),(47,1),(60,2)],[⟨13,2521,actualTree 13 3 862⟩,⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨314,[(14,1),(24,614),(31,7),(43,1),(56,1024)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨19,3231,actualTree 19 1 0⟩]⟩,⟨315,[(20,(-257)),(21,(-255)),(25,(-255)),(51,(-1)),(54,(-257)),(56,(-257))],[(3,257),(4,293),(9,1),(13,1160),(16,5),(24,255),(31,257),(32,257),(39,257),(40,7),(47,1),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7319,actualTree 6 2 534⟩,⟨8,(-7961),actualTree 8 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩]
theorem paidPage25 : directSix25.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets25 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix25):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix25 paidPage25
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix26:List ActualTicket:=[⟨316,[(20,(-2)),(34,(-2)),(51,(-1)),(54,(-2)),(56,(-2))],[(3,2),(9,1),(16,5),(31,2),(32,2),(39,2),(40,7),(47,1),(60,2)],[⟨13,2521,actualTree 13 8 986⟩,⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨318,[(49,(-99999997)),(51,(-99999998))],[(2,99999997),(3,1),(9,1),(23,100000000),(40,99999998),(47,8)],[]⟩,⟨320,[(9,512),(14,1),(31,8),(43,1)],[(23,2)],[⟨10,(-9055),actualTree 10 1 37⟩]⟩,⟨321,[(14,1),(31,8),(43,1)],[(23,2)],[⟨10,(-18018),actualTree 10 2 941⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨322,[(14,1),(21,1),(31,8),(43,1),(51,2)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩,⟨325,[(14,1),(43,1)],[],[⟨32,794,actualTree 32 1 32⟩]⟩]
theorem paidPage26 : directSix26.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets26 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix26):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix26 paidPage26
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix27:List ActualTicket:=[⟨326,[(14,1),(25,1),(43,3),(63,4)],[],[⟨11,3803,actualTree 11 4 1011⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨330,[(14,1),(31,1),(43,1),(49,609),(51,1),(63,3)],[(16,3)],[⟨4,2844,actualTree 4 1 6⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨332,[(14,1),(20,334),(31,1),(43,1),(51,1),(63,3)],[(16,3)],[⟨4,2844,actualTree 4 1 6⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨334,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨26,477,actualTree 26 2 902⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨337,[(14,1),(25,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨26,476,actualTree 26 2 1008⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨339,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨25,27450,actualTree 25 1 82⟩]⟩]
theorem paidPage27 : directSix27.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets27 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix27):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix27 paidPage27
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix28:List ActualTicket:=[⟨341,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨7,3291,actualTree 7 2 995⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨345,[(14,1),(31,7),(43,1),(49,609),(51,1)],[(16,3)],[⟨4,2844,actualTree 4 1 6⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨347,[(14,1),(20,334),(31,7),(43,1),(51,1)],[(16,3)],[⟨4,2844,actualTree 4 1 6⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨349,[(14,1),(31,7),(43,1)],[(16,4)],[⟨26,475,actualTree 26 2 902⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨352,[(14,1),(25,1),(31,7),(43,1)],[(16,4)],[⟨26,474,actualTree 26 2 1008⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨354,[(14,1),(31,7),(43,1)],[(16,4)],[⟨25,27450,actualTree 25 1 82⟩]⟩]
theorem paidPage28 : directSix28.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets28 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix28):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix28 paidPage28
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix29:List ActualTicket:=[⟨356,[(20,(-2)),(34,(-2)),(51,(-1)),(54,(-2)),(56,(-2))],[(3,2),(9,1),(16,5),(31,2),(32,2),(39,2),(40,7),(47,1),(60,2)],[⟨7,3289,actualTree 7 2 995⟩,⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨360,[(14,1),(20,992),(31,8),(43,1)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨4,1732,actualTree 4 1 94⟩]⟩,⟨362,[(14,1),(31,8),(43,1)],[(23,2)],[⟨26,5414,actualTree 26 1 7⟩]⟩,⟨364,[(43,(-99999997)),(49,(-99999997))],[(2,99999997),(9,1),(23,100000000),(40,99999998),(47,8)],[]⟩,⟨366,[(14,1),(25,416),(31,8),(43,1)],[(23,2)],[⟨26,56,actualTree 26 2 796⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨368,[(14,1),(24,567),(31,8),(43,1)],[(23,2)],[⟨25,7071,actualTree 25 2 988⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩]
theorem paidPage29 : directSix29.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets29 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix29):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix29 paidPage29
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix30:List ActualTicket:=[⟨370,[(14,1),(31,8),(43,1)],[(23,2)],[⟨22,9506,actualTree 22 1 7⟩]⟩,⟨372,[(20,(-1)),(34,(-1)),(49,(-99999997)),(51,(-99999998)),(54,(-1)),(56,(-1))],[(2,99999997),(3,1),(4,478),(9,1),(23,100000000),(24,1),(31,1),(39,1),(40,99999998),(47,8),(60,1)],[]⟩,⟨374,[(14,1),(31,8),(43,1),(49,4)],[(2,1)],[⟨4,5042,actualTree 4 1 79⟩]⟩,⟨378,[(14,1),(25,2),(31,8),(43,1)],[(23,2)],[⟨26,470,actualTree 26 2 948⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨381,[(14,1),(21,2),(31,8),(43,1)],[(23,2)],[⟨22,5076,actualTree 22 3 910⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨383,[(7,230),(14,1),(31,8),(43,1)],[(23,2)],[⟨8,(-5275),actualTree 8 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩]
theorem paidPage30 : directSix30.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets30 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix30):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix30 paidPage30
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix31:List ActualTicket:=[⟨384,[(5,257),(7,1160),(14,1),(31,8),(43,1)],[(23,2)],[⟨9,2052,actualTree 9 1 0⟩,⟨6,7611,actualTree 6 2 534⟩,⟨8,(-7963),actualTree 8 1 0⟩,⟨16,60854,actualTree 16 1 0⟩,⟨32,(-29473),actualTree 32 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨385,[(14,1),(25,1),(31,8),(43,3)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩,⟨387,[(9,1389),(14,1),(43,1)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-19389),actualTree 10 2 1113⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨391,[(14,1),(31,1),(43,1)],[],[⟨32,20921,actualTree 32 1 96⟩]⟩,⟨393,[(14,1),(15,540),(31,1),(43,1),(63,3)],[(16,4)],[⟨16,73445,actualTree 16 1 0⟩]⟩,⟨394,[(5,1281),(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7382),actualTree 8 1 0⟩,⟨6,7680,actualTree 6 1 0⟩]⟩]
theorem paidPage31 : directSix31.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets31 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix31):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix31 paidPage31
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix32:List ActualTicket:=[⟨395,[(14,1),(31,1),(43,1),(63,3)],[(16,4)],[⟨7,3291,actualTree 7 2 995⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨399,[(14,1),(31,7),(43,1)],[(23,2)],[⟨16,85697,actualTree 16 1 63⟩]⟩,⟨401,[(14,1),(15,540),(31,7),(43,1)],[(16,4)],[⟨16,73444,actualTree 16 1 0⟩]⟩,⟨402,[(5,1281),(14,1),(31,7),(43,1)],[(16,4)],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7384),actualTree 8 1 0⟩,⟨6,7680,actualTree 6 1 0⟩]⟩,⟨403,[(20,(-2)),(34,(-2)),(51,(-1)),(54,(-2)),(56,(-2))],[(3,2),(9,1),(16,5),(31,2),(32,2),(39,2),(40,7),(47,1),(60,2)],[⟨7,3289,actualTree 7 2 995⟩,⟨9,2052,actualTree 9 1 0⟩,⟨32,(-29472),actualTree 32 1 0⟩]⟩,⟨407,[(14,1),(31,8),(43,1)],[(16,4)],[⟨16,86191,actualTree 16 1 27⟩]⟩]
theorem paidPage32 : directSix32.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets32 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix32):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix32 paidPage32
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix33:List ActualTicket:=[⟨409,[(14,1),(15,540),(31,8),(43,1)],[(23,2)],[⟨16,73449,actualTree 16 1 0⟩]⟩,⟨410,[(14,1),(21,1),(31,8),(43,1),(51,2)],[],[⟨19,4821,actualTree 19 3 901⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨413,[(7,1000),(14,1),(43,1)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨8,(-6830),actualTree 8 4 1018⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨415,[(9,1126),(14,1),(43,1)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨10,(-19358),actualTree 10 2 1058⟩,⟨8,(-8134),actualTree 8 7 1066⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨416,[(14,1),(15,540),(43,1)],[],[⟨10,(-18540),actualTree 10 2 987⟩,⟨9,2052,actualTree 9 1 0⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨418,[(7,(-27)),(9,(-256)),(20,(-257)),(21,(-256)),(25,(-256)),(31,(-253)),(34,(-257)),(43,(-256)),(49,(-256)),(51,(-257)),(54,(-257)),(63,(-254))],[(2,256),(3,257),(4,27),(9,1),(13,1024),(16,253),(23,254),(24,256),(31,257),(32,256),(39,257),(40,257),(47,257),(59,256),(60,257)],[⟨9,2052,actualTree 9 1 0⟩,⟨19,3231,actualTree 19 1 0⟩,⟨8,(-7947),actualTree 8 6 1112⟩]⟩]
theorem paidPage33 : directSix33.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets33 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix33):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix33 paidPage33
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix34:List ActualTicket:=[⟨419,[(14,1),(15,540),(43,1),(56,1025)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨19,3275,actualTree 19 6 1105⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨421,[(14,1),(37,1024),(43,1)],[],[⟨19,4255,actualTree 19 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨423,[(5,513),(7,486),(8,2048),(9,257),(11,2304),(13,2304),(14,2304),(15,797),(17,2304),(19,2304),(20,256),(21,257),(23,2304),(24,(-768)),(25,257),(26,2304),(27,2304),(29,2304),(31,260),(32,(-768)),(33,(-768)),(34,256),(35,2304),(37,(-768)),(38,(-768)),(39,2304),(41,2304),(43,257),(44,2304),(47,2304),(49,257),(50,2304),(51,256),(53,2304),(54,256),(55,2304),(56,256),(59,2304),(62,2304),(63,259)],[(0,(-2304)),(1,(-2304)),(2,(-257)),(3,(-256)),(4,(-486)),(5,(-2304)),(6,(-2304)),(7,(-2304)),(8,(-2304)),(9,(-2303)),(10,768),(13,(-513)),(14,(-2304)),(15,(-2304)),(16,(-260)),(17,768),(22,768),(23,(-259)),(24,(-257)),(31,(-256)),(32,(-257)),(39,(-256)),(40,(-256)),(41,(-2048)),(46,768),(47,(-256)),(48,(-2304)),(49,(-797)),(50,768),(53,768),(54,(-2304)),(55,(-2304)),(56,(-2304)),(57,(-2304)),(58,(-2304)),(59,(-257)),(60,(-256)),(61,(-2304)),(62,(-2304)),(63,(-2304))],[⟨17,2048,actualTree 17 1 0⟩]⟩,⟨425,[(14,1),(18,1024),(43,1)],[],[⟨19,4352,actualTree 19 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨426,[(14,1),(24,614),(31,1),(43,1),(63,3)],[(16,4)],[⟨25,24986,actualTree 25 1 0⟩]⟩,⟨427,[(14,1),(21,2),(31,1),(43,5),(63,3)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩]
theorem paidPage34 : directSix34.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets34 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix34):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix34 paidPage34
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix35:List ActualTicket:=[⟨428,[(14,1),(21,2),(31,1),(43,5),(63,3)],[],[⟨11,3801,actualTree 11 4 998⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7959),actualTree 8 1 13⟩]⟩,⟨429,[(14,1),(24,614),(31,7),(43,1)],[(16,4)],[⟨25,24986,actualTree 25 1 0⟩]⟩,⟨430,[(14,1),(21,2),(31,7),(43,5)],[],[⟨13,27648,actualTree 13 1 0⟩]⟩,⟨431,[(14,1),(21,2),(31,7),(43,5)],[],[⟨11,3799,actualTree 11 4 998⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7961),actualTree 8 1 13⟩]⟩,⟨432,[(14,1),(25,1),(31,8),(43,3)],[],[⟨11,3797,actualTree 11 4 1011⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨436,[(5,1793),(14,1),(43,1)],[],[⟨6,9728,actualTree 6 1 0⟩]⟩]
theorem paidPage35 : directSix35.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets35 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix35):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix35 paidPage35
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix36:List ActualTicket:=[⟨438,[(14,1),(43,1),(57,1365)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨29,1171,actualTree 29 4 776⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨439,[(14,1),(25,1),(43,3),(63,4)],[],[⟨19,11520,actualTree 19 1 0⟩]⟩,⟨440,[(14,1),(25,1),(43,3),(63,4)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨441,[(14,1),(25,1),(43,3),(63,4)],[],[⟨7,13056,actualTree 7 1 0⟩]⟩,⟨442,[(14,1),(25,1),(43,3),(63,4)],[],[⟨7,13056,actualTree 7 1 0⟩]⟩,⟨444,[(3,438),(14,1),(25,1),(43,3),(63,4)],[],[⟨31,8997,actualTree 31 2 1012⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩]
theorem paidPage36 : directSix36.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets36 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix36):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix36 paidPage36
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix37:List ActualTicket:=[⟨446,[(3,438),(14,1),(25,1),(43,3),(63,4)],[],[⟨29,3892,actualTree 29 1 82⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨447,[(14,1),(25,1),(43,3),(63,4)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨449,[(3,438),(14,1),(25,1),(43,3),(63,4)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩,⟨450,[(14,1),(25,1),(43,3),(63,4)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩,⟨451,[(14,1),(25,1),(43,3),(63,4)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨453,[(14,1),(25,1),(43,3),(63,4)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩]
theorem paidPage37 : directSix37.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets37 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix37):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix37 paidPage37
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix38:List ActualTicket:=[⟨455,[(14,1),(25,1),(43,3),(63,4)],[],[⟨11,3803,actualTree 11 2 863⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨457,[(14,1),(25,1),(43,3),(63,4)],[],[⟨3,2779,actualTree 3 2 940⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7957),actualTree 8 1 13⟩]⟩,⟨462,[(14,1),(30,2048),(43,1)],[],[⟨9,2052,actualTree 9 1 0⟩,⟨31,8192,actualTree 31 1 0⟩]⟩,⟨463,[(20,(-1)),(31,(-331)),(34,(-1)),(49,(-334)),(51,(-335)),(54,(-1)),(56,(-1)),(63,(-332))],[(2,334),(3,1),(9,1),(16,331),(23,332),(31,1),(39,1),(40,335),(47,335),(59,1533),(60,1)],[⟨9,2052,actualTree 9 1 33⟩,⟨22,3267,actualTree 22 1 22⟩]⟩,⟨465,[(14,1),(43,1)],[],[⟨9,4588,actualTree 9 2 1117⟩,⟨15,940,actualTree 15 1 0⟩]⟩,⟨466,[(9,512),(14,1),(21,1),(43,1),(51,2),(63,4)],[],[⟨3,3328,actualTree 3 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩]
theorem paidPage38 : directSix38.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets38 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix38):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix38 paidPage38
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix39:List ActualTicket:=[⟨467,[(14,1),(25,1),(43,3),(63,4)],[],[⟨19,11520,actualTree 19 1 0⟩]⟩,⟨469,[(8,2048),(14,1),(31,1),(43,1),(63,3)],[(16,4),(39,2)],[⟨19,38928,actualTree 19 1 12⟩]⟩,⟨470,[(8,2048),(14,1),(31,7),(43,1)],[(16,4),(39,2)],[⟨19,38928,actualTree 19 1 12⟩]⟩,⟨471,[(14,1),(25,1),(31,8),(43,3)],[],[⟨19,11520,actualTree 19 1 0⟩]⟩,⟨472,[(14,1),(25,1),(31,8),(43,3)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨473,[(14,1),(25,1),(31,8),(43,3)],[],[⟨7,13056,actualTree 7 1 0⟩]⟩]
theorem paidPage39 : directSix39.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets39 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix39):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix39 paidPage39
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix40:List ActualTicket:=[⟨474,[(14,1),(25,1),(31,8),(43,3)],[],[⟨7,13056,actualTree 7 1 0⟩]⟩,⟨476,[(3,438),(14,1),(25,1),(31,8),(43,3)],[],[⟨31,8991,actualTree 31 2 1012⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨478,[(3,438),(14,1),(25,1),(31,8),(43,3)],[],[⟨29,3892,actualTree 29 1 82⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨479,[(14,1),(25,1),(31,8),(43,3)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨481,[(3,438),(14,1),(25,1),(31,8),(43,3)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩,⟨482,[(14,1),(25,1),(31,8),(43,3)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩]
theorem paidPage40 : directSix40.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets40 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix40):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix40 paidPage40
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix41:List ActualTicket:=[⟨483,[(14,1),(25,1),(31,8),(43,3)],[],[⟨7,19200,actualTree 7 1 0⟩]⟩,⟨485,[(14,1),(25,1),(31,8),(43,3)],[],[⟨29,28672,actualTree 29 1 0⟩]⟩,⟨487,[(14,1),(25,1),(31,8),(43,3)],[],[⟨11,3797,actualTree 11 2 863⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨489,[(14,1),(25,1),(31,8),(43,3)],[],[⟨3,2773,actualTree 3 2 940⟩,⟨9,2052,actualTree 9 1 0⟩,⟨8,(-7963),actualTree 8 1 13⟩]⟩,⟨492,[(14,1),(43,1243)],[],[⟨9,2052,actualTree 9 1 33⟩,⟨22,4096,actualTree 22 2 911⟩]⟩,⟨493,[(31,(-330)),(49,(-333)),(51,(-334)),(63,(-331))],[(2,333),(9,1),(16,330),(23,331),(40,334),(47,334),(60,1971)],[⟨9,2052,actualTree 9 1 33⟩,⟨22,2926,actualTree 22 1 0⟩]⟩]
theorem paidPage41 : directSix41.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets41 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix41):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix41 paidPage41
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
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
open Finset
namespace Grid.Sheet.FourCorner.RootSolvent
open Grid CompactInvoice
theorem positiveSlot (xs:List (Cell×Int))(i:Cell)(h:0<pay xs i):(i,pay xs i)∈xs:=by
 induction xs with
 | nil=>simp [pay] at h
 | cons a xs ih=>
   obtain ⟨j,w⟩:=a
   by_cases e:i=j
   · subst j
     simp [pay,List.lookup_cons]
   · have e':(i==j)=false:=by simpa using e
     have z:pay ((j,w)::xs) i=pay xs i:=by simp [pay,List.lookup_cons,e,e']
     rw [z] at h ⊢
     exact List.mem_cons_of_mem _ (ih h)
def onlyPositive (xs:List (Cell×Int)):=xs.filter (fun a=>decide (0<a.2))
def positiveRow (b:Tariff)(t:ActualTicket)(pos:List (Cell×Int))(i:Cell):Bool:=
 if pay t.row i≤0 then pos.all fun p=>
    !(b.menu t.site i).testBit p.1.val || decide (pay t.row i+p.2≤b.fare i p.1)
 else (chairs b t.site i).all fun s=>decide (pay t.row i+pay t.col s≤b.fare i s)
theorem correctPositiveRow (b:Tariff)(h:Grounded b)(q:Board)(t:ActualTicket)(orig:∀i,q i∈b.domain i)
 (fit:PackedOwnership.fits q (b.menu t.site))(i:Cell)(v:positiveRow b t (onlyPositive t.col) i=true):
 pay t.row i+pay t.col (q i)≤b.fare i (q i):=by
 by_cases r:pay t.row i≤0
 · simp only [positiveRow,if_pos r] at v
   by_cases p:0<pay t.col (q i)
   · have mem:(q i,pay t.col (q i))∈onlyPositive t.col:=List.mem_filter.mpr ⟨positiveSlot _ _ p,by simpa using p⟩
     have yes:=List.all_eq_true.mp v _ mem
     simpa only [fit i,Bool.not_true,Bool.false_or,decide_eq_true_eq] using yes
   · have nonneg:=h.fareNonneg i (q i)
     omega
 · simp only [positiveRow,if_neg r] at v
   exact of_decide_eq_true (List.all_eq_true.mp v (q i) (sits b t.site q orig fit i))
end Grid.Sheet.FourCorner.RootSolvent
end
section
open Finset
namespace Grid.Sheet.FourCorner.RootSolvent
open Grid CompactInvoice
def sparseMixedTicket (b:Tariff)(base:Int)(t:ActualTicket):Bool:=t.support.all (mixedClaim b t.site) && (List.finRange 64).all (positiveRow b t (onlyPositive t.col)) && decide (base<amendments t.row+amendments t.col+coupons b t.support)
theorem lightlySettles (b:Tariff)(h:Grounded b)(base:Int)(real:deficit b=base)(q:Board)(orig:∀i,q i∈b.domain i)(t:ActualTicket)(fit:PackedOwnership.fits q (b.menu t.site))(ok:sparseMixedTicket b base t=true):Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨divs,fees⟩:=Bool.and_eq_true_iff.mp both
 have trueCash:=fromSeparatePayrolls b h q orig t.support (fun g hg=>trueMixedClaim b t.site q orig fit g (List.all_eq_true.mp divs g hg))
 let posted:=fun s=>b.chair s-pay t.col s
 apply original_funded q (b.den*64) h.positive (numbered b.wage) b.rent posted (pay t.row) (fun _=>0) (money b t.support)
 · intro i
   have cost:=correctPositiveRow b h q t orig fit i (List.all_eq_true.mp fees i (List.mem_finRange _))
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
theorem fromSparseSignedBoardTickets (b:Tariff)(h:Grounded b)(base:Int)(real:deficit b=base)(q:Board)(orig:∀i,q i∈b.domain i)(high:550468 < Del8.original q):
 ∀ts:List ActualTicket,ts.all (sparseMixedTicket b base)=true → BitProgram.excluded b.menu q (seedTickets ts):=by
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
     exact (not_le_of_gt high) (lightlySettles b h base real q orig t fit yes)
   · exact ih next
end Grid.Sheet.FourCorner.RootSolvent
end
section
namespace Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
open Grid Room44.OneSource
def directSix42:List ActualTicket:=[⟨495,[(14,1),(21,1122),(43,1)],[],[⟨22,9070,actualTree 22 1 0⟩]⟩,⟨497,[(28,1366),(43,1)],[(9,1)],[⟨9,2052,actualTree 9 1 33⟩,⟨29,1365,actualTree 29 4 929⟩]⟩,⟨499,[(43,1),(49,2089)],[(2,1)],[⟨25,7368,actualTree 25 1 104⟩,⟨10,(-19902),actualTree 10 1 93⟩]⟩,⟨501,[(14,1),(20,620),(31,1),(43,1),(63,1)],[(16,(-1)),(23,(-1))],[⟨21,113743,.empty⟩]⟩,⟨503,[(43,1)],[],[⟨25,8851,actualTree 25 2 950⟩,⟨9,2052,actualTree 9 1 33⟩]⟩,⟨505,[(25,1269),(43,1)],[],[⟨9,2052,actualTree 9 1 33⟩,⟨26,(-511),actualTree 26 5 1111⟩]⟩]
theorem paidPage42 : directSix42.all (RootSolvent.sparseMixedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets42 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix42):=RootSolvent.fromSparseSignedBoardTickets fastBook fastGrounded 4419 realDeficit q orig high directSix42 paidPage42
end Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance

namespace Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
open Grid Room44.OneSource
def directSix43:List ActualTicket:=[⟨507,[(43,1),(51,1100)],[],[⟨9,2052,actualTree 9 1 33⟩,⟨26,(-510),actualTree 26 1 6⟩]⟩,⟨508,[(43,1),(51,1970)],[],[⟨9,2052,actualTree 9 1 33⟩,⟨26,(-1339),actualTree 26 1 0⟩]⟩,⟨510,[(25,1341),(43,1)],[],[⟨26,5829,actualTree 26 1 0⟩]⟩,⟨512,[(14,1),(15,182),(21,1281),(31,1),(43,1),(63,1)],[(16,(-1)),(23,(-1)),(49,(-182))],[⟨9,2052,actualTree 9 1 33⟩,⟨22,3839,actualTree 22 3 916⟩]⟩,⟨514,[(14,2015),(31,1),(43,1)],[],[⟨15,2952,actualTree 15 1 0⟩,⟨9,2052,actualTree 9 1 33⟩]⟩,⟨515,[(43,1)],[],[⟨15,4957,actualTree 15 1 109⟩,⟨9,2052,actualTree 9 1 33⟩]⟩]
theorem paidPage43 : directSix43.all (RootSolvent.sparseMixedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets43 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix43):=RootSolvent.fromSparseSignedBoardTickets fastBook fastGrounded 4419 realDeficit q orig high directSix43 paidPage43
end Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
end
section
namespace Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
open Grid Room44.OneSource
def directSix44:List ActualTicket:=[⟨516,[(14,1),(43,1)],[],[⟨15,103304,.empty⟩]⟩,⟨517,[(14,1),(21,2),(25,2),(31,1),(43,1)],[(2,1),(16,771),(24,(-2)),(40,3)],[⟨25,26624,.empty⟩]⟩,⟨518,[(14,1),(21,2),(25,2),(31,7),(43,1)],[(2,1),(16,771),(24,(-2))],[⟨25,26624,.empty⟩]⟩,⟨519,[(9,512),(14,1),(21,1),(31,8),(43,1),(51,2)],[],[⟨3,3328,actualTree 3 1 0⟩,⟨9,2052,actualTree 9 1 0⟩]⟩,⟨520,[],[(9,1),(23,3),(31,1),(47,8)],[⟨19,11520,.empty⟩]⟩,⟨523,[(15,74),(43,1)],[],[⟨16,64506,actualTree 16 4 1107⟩,⟨9,2052,actualTree 9 1 33⟩]⟩]
theorem paidPage44 : directSix44.all (RootSolvent.sparseMixedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets44 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix44):=RootSolvent.fromSparseSignedBoardTickets fastBook fastGrounded 4419 realDeficit q orig high directSix44 paidPage44
end Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance

namespace Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
open Grid Room44.OneSource
def directSix45:List ActualTicket:=[⟨525,[(8,2048),(21,1),(25,1),(32,(-768)),(33,(-768)),(37,(-768)),(38,(-768)),(43,1),(50,(-768)),(63,4)],[(9,1),(10,768),(17,768),(22,768),(23,2),(32,(-1)),(46,768),(50,768),(53,768)],[⟨25,102400,.empty⟩]⟩,⟨527,[(9,512),(14,1),(25,1),(43,3),(63,4)],[],[⟨17,24576,actualTree 17 1 0⟩]⟩,⟨528,[(21,2),(25,2),(43,1)],[(9,1),(16,4),(23,1),(24,(-2)),(33,97),(40,3)],[⟨19,11423,.empty⟩]⟩,⟨529,[(21,2),(25,2),(43,1)],[(9,1),(16,4),(24,(-2)),(33,97),(40,7)],[⟨19,11423,.empty⟩]⟩,⟨531,[(43,1),(62,617)],[],[⟨15,3143,actualTree 15 2 1013⟩,⟨9,2052,actualTree 9 1 33⟩]⟩,⟨532,[(8,2048),(21,1),(25,1),(32,(-768)),(33,(-768)),(37,(-768)),(38,(-768)),(43,1),(50,(-768))],[(9,1),(10,768),(17,768),(22,768),(23,2),(32,(-1)),(46,768),(47,8),(50,768),(53,768)],[⟨25,102400,.empty⟩]⟩]
theorem paidPage45 : directSix45.all (RootSolvent.sparseMixedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets45 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix45):=RootSolvent.fromSparseSignedBoardTickets fastBook fastGrounded 4419 realDeficit q orig high directSix45 paidPage45
end Grid.Sheet.FourCorner.Room44.LeanPhysicalBalance
end
section
namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix46:List ActualTicket:=[⟨534,[(9,512),(14,1),(25,1),(31,8),(43,3)],[],[⟨17,24576,actualTree 17 1 0⟩]⟩,⟨536,[(26,2),(43,1)],[],[⟨9,4704,actualTree 9 1 106⟩]⟩,⟨537,[(43,1),(44,2125)],[(55,44)],[⟨15,3060,actualTree 15 1 40⟩,⟨9,2052,actualTree 9 1 33⟩]⟩,⟨538,[(43,1),(44,2)],[(55,44)],[⟨9,36352,actualTree 9 1 32⟩]⟩,⟨539,[(43,1),(44,2698)],[(55,44)],[⟨9,16220,actualTree 9 1 3⟩]⟩,⟨540,[(43,1)],[(55,44)],[⟨9,23372,actualTree 9 1 0⟩]⟩]
theorem paidPage46 : directSix46.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets46 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix46):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix46 paidPage46
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices

namespace Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
open Grid Room44.OneSource
def directSix47:List ActualTicket:=[⟨542,[(15,2047),(43,1)],[],[⟨8,(-6290),actualTree 8 9 899⟩,⟨16,61145,actualTree 16 4 872⟩]⟩,⟨546,[(43,1),(62,2298)],[(55,44)],[⟨21,5702,actualTree 21 5 966⟩]⟩,⟨548,[(13,3260),(43,1)],[(14,128)],[⟨14,59123,actualTree 14 1 35⟩]⟩,⟨551,[(17,2564),(43,1)],[],[⟨18,12548,actualTree 18 1 0⟩]⟩,⟨552,[(17,341),(43,1)],[],[⟨9,4250,actualTree 9 6 939⟩]⟩]
theorem paidPage47 : directSix47.all (RootSolvent.signedTicket fastBook 4419)=true:=by decide +kernel
theorem sixPhysicalTickets47 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix47):=RootSolvent.paidShortList fastBook fastGrounded 4419 realDeficit q orig high directSix47 paidPage47
end Grid.Sheet.FourCorner.Room44.SmallHonestInvoices
end
section
namespace Grid.Sheet.FourCorner.Room44.SettledPorts
open Grid Room44.OneSource
theorem boughtLiteral0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x4604c:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets0 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix0=0x4604c:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x8c40480000:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets1 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix1=0x8c40480000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x64e00000000000:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets2 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix2=0x64e00000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1e880000000000000:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets3 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix3=0x1e880000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x38e0000000000000000:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets4 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix4=0x38e0000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x12f0000000000000000000:=by
 have all:=Room44.OneSourceMoney.sixPhysicalTickets5 q orig high
 have e:seedTickets Room44.OneSourceMoney.directSix5=0x12f0000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1e6000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets6 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix6=0x1e6000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xfa00000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets7 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix7=0xfa00000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xeb0000000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets8 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix8=0xeb0000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1a85000000000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets9 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix9=0x1a85000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x19a8000000000000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets10 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix10=0x19a8000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x54e000000000000000000000000000000000:=by
 have all:=Room44.SingleAmendment.sixPhysicalTickets11 q orig high
 have e:seedTickets Room44.SingleAmendment.directSix11=0x54e000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x8a5800000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets12 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix12=0x8a5800000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x16c8000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets13 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix13=0x16c8000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x6aa000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets14 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix14=0x6aa000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x598800000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets15 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix15=0x598800000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x566000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets16 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix16=0x566000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x555000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets17 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix17=0x555000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1a45000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets18 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix18=0x1a45000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral19 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xd92000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets19 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix19=0xd92000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral20 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x25448000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets20 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix20=0x25448000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral21 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x91b00000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets21 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix21=0x91b00000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral22 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x98a800000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets22 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix22=0x98a800000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral23 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x749000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets23 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix23=0x749000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral24 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x127800000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets24 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix24=0x127800000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral25 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xfc00000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets25 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix25=0xfc00000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral26 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2750000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets26 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix26=0x2750000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral27 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xa544000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets27 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix27=0xa544000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral28 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x52a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets28 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix28=0x52a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral29 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x155100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets29 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix29=0x155100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral30 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xa45400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets30 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix30=0xa45400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral31 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x68b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets31 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix31=0x68b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral32 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x8e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets32 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix32=0x8e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral33 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x5a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets33 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix33=0x5a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral34 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xea800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets34 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix34=0xea800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral35 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x11f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets35 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix35=0x11f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral36 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x17c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets36 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix36=0x17c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral37 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets37 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix37=0x2ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral38 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x6c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets38 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix38=0x6c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral39 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x3e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets39 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix39=0x3e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral40 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x6d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets40 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix40=0x6d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral41 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x32a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets41 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix41=0x32a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral42 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x2aa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.LeanPhysicalBalance.sixPhysicalTickets42 q orig high
 have e:seedTickets Room44.LeanPhysicalBalance.directSix42=0x2aa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral43 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0xd58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.LeanPhysicalBalance.sixPhysicalTickets43 q orig high
 have e:seedTickets Room44.LeanPhysicalBalance.directSix43=0xd58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral44 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x9f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.LeanPhysicalBalance.sixPhysicalTickets44 q orig high
 have e:seedTickets Room44.LeanPhysicalBalance.directSix44=0x9f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral45 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.LeanPhysicalBalance.sixPhysicalTickets45 q orig high
 have e:seedTickets Room44.LeanPhysicalBalance.directSix45=0x1ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral46 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets46 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix46=0x1f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem boughtLiteral47 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by
 have all:=Room44.SmallHonestInvoices.sixPhysicalTickets47 q orig high
 have e:seedTickets Room44.SmallHonestInvoices.directSix47=0x1944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:=by decide +kernel
 rwa [e] at all
theorem fullTerminalIncome (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 0x1945f5ba9fd5aaab2aed7eec2aed7d1feada68e8e8ba45555152a2a54675fd27f4998a891b25448d93a45555566598eab6c88a5d4f9a9a85ebfbe72f38fe8e4e08c404c604c:=by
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
 have p39:=combinePaid fastBook q _ _ p38 (boughtLiteral39 q orig high)
 have p40:=combinePaid fastBook q _ _ p39 (boughtLiteral40 q orig high)
 have p41:=combinePaid fastBook q _ _ p40 (boughtLiteral41 q orig high)
 have p42:=combinePaid fastBook q _ _ p41 (boughtLiteral42 q orig high)
 have p43:=combinePaid fastBook q _ _ p42 (boughtLiteral43 q orig high)
 have p44:=combinePaid fastBook q _ _ p43 (boughtLiteral44 q orig high)
 have p45:=combinePaid fastBook q _ _ p44 (boughtLiteral45 q orig high)
 have p46:=combinePaid fastBook q _ _ p45 (boughtLiteral46 q orig high)
 have p47:=combinePaid fastBook q _ _ p46 (boughtLiteral47 q orig high)
 exact p47
end Grid.Sheet.FourCorner.Room44.SettledPorts
end
section
namespace Grid.Sheet.FourCorner.Room44.FullEntrance
open Grid Room44.OneSource
theorem entirePhysicalTransfer (q:Board)(fit:∀i,q i∈fastBook.domain i)(high:550468<Del8.original q):
 BitProgram.usable fastBook.menu q Incidence.CodedOriginal.certifiedSweeps44:=by
 have edges:Incidence.CodedOriginal.certifiedSweeps44.all (fun p=>decide (p∈Room44.SectionedPayEdges.permitted))=true:=by decide +kernel
 intro i j h x
 exact Room44.OneSourceMoney.sweepsSound q fit high i j (of_decide_eq_true (List.all_eq_true.mp edges (i,j) h)) x
theorem entireRoom (q:Board)(fit:∀i,q i∈fastBook.domain i):Del8.original q≤550468:=
 financiallyComplete q fit (entirePhysicalTransfer q fit) (Room44.SettledPorts.fullTerminalIncome q fit)
end Grid.Sheet.FourCorner.Room44.FullEntrance
end
open Grid Grid.Sheet.FourCorner.Room44.OneSource
def arena : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x2000800000000000,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181023e,0x183c66663c1800,0x2400810000800020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x1000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x2480810000010066,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x480810000810066,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4000000000000000,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x2480810000810066,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x100,0x1866428181426618,0x200000000000000,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000800066,0x2480810000810064]
def permittedChair (i s:Fin 64):Bool:=((arena[i.val]?).getD 0).testBit s.val
theorem physicalEntry (i s:Fin 64)(ok:permittedChair i s=true)(pin:i=11 ↔ s=61) (last:i=31 → s≠58) : s∈fastBook.domain i:=by
 have verified : ∀j:Fin 64,(List.finRange 64).all (fun k=>decide ((permittedChair j k=true ∧ (j=11 ↔ k=61) ∧ (j=31 → k≠58)) → k∈fastBook.domain j))=true:=by intro j; fin_cases j <;> decide +kernel
 exact (of_decide_eq_true (List.all_eq_true.mp (verified i) s (List.mem_finRange _))) ⟨ok,pin,last⟩
theorem upper (q:Equiv.Perm (Fin 64))(ok:∀i,permittedChair i (q i)=true)(pin:q 11=61) (last:q 31≠58) : Del8.original q ≤ 550468:=by
 apply Grid.Sheet.FourCorner.Room44.FullEntrance.entireRoom
 intro i
 apply physicalEntry i _ (ok i) ⟨fun h=>h ▸ pin,fun h=>q.injective (h.trans pin.symm)⟩
 intro h; exact h ▸ last
end ExactPhysicalTileTwelveAt61

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
 intro q fits pin last
 exact ExactPhysicalTileTwelveAt61.upper q fits pin last
