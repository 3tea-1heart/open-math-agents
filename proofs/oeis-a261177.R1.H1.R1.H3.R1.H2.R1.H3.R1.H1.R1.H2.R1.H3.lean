import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! The three whole physical fourth-corner families 40, 54 and 56, for every numbered board satisfying the original pins. There are nine exact physical wage certificates: one each for the 40 and 54 corners; seven successive domain/centroid certificates close 56. This proof assumes no local optimality, no presorted board and no numerical optimizer. Registered fourth-corner problem: @sbkoth; centered divisor expansion: @thehalvo; numerical maximum previously reported by Pavlovsky. -/
namespace ThreeClosedDelacorteCornerFamilies
section
namespace DelacortePhysicalChannels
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
end DelacortePhysicalChannels
end
section
namespace DelacortePhysicalChannels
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
end DelacortePhysicalChannels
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
namespace DelacortePhysicalChannels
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
end DelacortePhysicalChannels
end
section
namespace DelacortePhysicalChannels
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
end DelacortePhysicalChannels
end
section
namespace DelacortePhysicalChannels.SmallDonor
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SmallDonor
end
section
namespace DelacortePhysicalChannels.SmallDonor
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SmallDonor
end
section
namespace DelacortePhysicalChannels.SmallDonor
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
end DelacortePhysicalChannels.SmallDonor
end
section
namespace DelacortePhysicalChannels.SmallDonor
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SmallDonor
end
section
namespace DelacortePhysicalChannels.SmallDonor
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SmallDonor
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SingleSheet
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet
open DelacortePhysicalChannels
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
end DelacortePhysicalChannels.SingleSheet
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.DirectBooks
open DelacortePhysicalChannels
def numberedRoomRows : Array (List Cell) := #[[0],[1],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,57,58],[1,2,5,6,8,15,16,23,40,47,48,57,58,61],[1,2,5,6,8,15,16,23,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,23,40,47,55,58],[1,2,5,6,8,15,16,23,40,47,55,58,61],[1,2,5,6,8,15,16,23,40,47,55,58,61,62],[1,2,5,6,8,15,16,23,40,47,58,61],[1,2,5,6,8,15,16,23,40,47,58,61,62],[1,2,5,6,8,15,16,40,47,48,57,58,61],[1,2,5,6,8,15,16,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,40,47,55,58,61],[1,2,5,6,8,15,16,40,47,55,58,61,62],[1,2,5,6,8,15,16,40,47,58,61,62],[1,2,5,6,8,16,23,40,47,48,55,57,58],[1,2,5,6,8,16,23,40,47,48,55,57,58,61],[1,2,5,6,8,16,23,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,23,40,47,55,58,61],[1,2,5,6,8,16,23,40,47,55,58,61,62],[1,2,5,6,8,16,40,47,48,55,57,58,61],[1,2,5,6,8,16,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,40,47,55,58,61,62],[1,2,5,6,15,16,23,40,47,48,57,58],[1,2,5,6,15,16,23,40,47,48,57,58,61],[1,2,5,6,15,16,23,40,47,55,58],[1,2,5,6,15,16,23,40,47,55,58,61],[1,2,5,6,15,16,23,40,47,58,61],[1,2,5,6,15,16,23,40,47,58,61,62],[1,2,5,6,15,16,40,47,48,57,58,61],[1,2,5,6,15,16,40,47,55,58,61],[1,2,5,6,15,16,40,47,58,61,62],[1,2,5,6,15,23,47],[1,2,5,6,15,23,47,55],[1,2,5,6,16,23,40,47,48,57,58],[1,2,5,6,16,23,40,47,48,57,58,61],[1,2,5,6,16,23,40,47,55],[1,2,5,6,16,23,40,47,55,58],[1,2,5,6,16,23,40,47,55,58,61],[1,2,5,6,16,23,40,47,55,61],[1,2,5,6,16,23,40,47,58,61],[1,2,5,6,16,23,40,47,58,61,62],[1,2,5,6,16,23,40,55,58],[1,2,5,6,16,23,40,55,58,61],[1,2,5,6,16,23,47,55,58],[1,2,5,6,16,23,47,55,58,61],[1,2,5,6,16,40,47,48,57,58,61],[1,2,5,6,16,40,47,55,58],[1,2,5,6,16,40,47,55,58,61],[1,2,5,6,16,40,47,55,61],[1,2,5,6,16,40,47,58,61,62],[1,2,5,6,16,40,55,58,61],[1,2,5,6,16,47,55,58,61],[1,2,5,6,23,40,47,55,58],[1,2,5,6,23,40,47,55,58,61],[1,2,5,6,23,47],[1,2,5,6,23,47,55],[1,2,5,6,23,55],[1,2,5,6,40,47,55,58,61],[1,2,5,6,47,55],[1,2,5,8,15,16,23,40,47,48,55,57,58,61],[1,2,5,8,15,16,23,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,23,40,47,48,57,58],[1,2,5,8,15,16,23,40,47,48,57,58,61],[1,2,5,8,15,16,23,40,47,55,58],[1,2,5,8,15,16,23,40,47,55,58,61],[1,2,5,8,15,16,23,40,47,55,58,61,62],[1,2,5,8,15,16,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,40,47,48,57,58,61],[1,2,5,8,15,16,40,47,55,58,61],[1,2,5,8,15,16,40,47,55,58,61,62],[1,2,5,8,16,23,40,47,48,57,58],[1,2,5,8,16,23,40,47,48,57,58,61],[1,2,5,8,16,23,40,47,55,58],[1,2,5,8,16,23,40,47,55,58,61],[1,2,5,8,16,40,47,48,57,58,61],[1,2,5,8,16,40,47,55,58,61],[1,2,5,15,16,23,40,47,48,55,57,58],[1,2,5,15,16,23,40,47,48,55,57,58,61],[1,2,5,15,16,23,40,47,55,58,61],[1,2,5,15,16,23,40,47,55,58,61,62],[1,2,5,15,16,40,47,48,55,57,58,61],[1,2,5,15,16,40,47,55,58,61,62],[1,2,5,15,23,47],[1,2,5,15,23,47,55],[1,2,5,16,23,40,47,48,55,57,58],[1,2,5,16,23,40,47,48,55,57,58,61],[1,2,5,16,23,40,47,55,58,61],[1,2,5,16,23,40,47,55,58,61,62],[1,2,5,16,40,47,48,55,57,58,61],[1,2,5,16,40,47,55,58,61,62],[1,2,5,23,47],[1,2,5,23,47,55],[1,2,6,16,23,40,47,55,58],[1,2,6,16,23,40,47,55,58,61],[1,2,6,16,40,47,55,58,61],[1,2,6,23,47,55],[1,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,5,6,16,23,40,47,55,58],[1,5,6,16,23,40,47,55,58,61],[1,5,6,16,40,47,55,58,61],[1,5,6,23,47,55],[1,6,8,15,48,57],[1,6,8,15,48,57,62],[1,6,8,15,55],[1,6,8,15,55,62],[1,6,8,15,62],[1,6,8,48,55,57],[1,6,8,48,55,57,62],[1,6,8,55,62],[1,6,15,48,57],[1,6,15,55],[1,6,15,62],[1,8,15,48,55,57,62],[1,8,15,48,57],[1,8,15,55],[1,8,15,55,62],[1,15,48,55,57],[1,15,55,62],[2],[2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,31,39,47],[2,3,4,5,9,14,23,31,39,47,54],[2,3,4,5,9,14,23,31,39,54],[2,3,4,5,9,14,23,31,47,54],[2,3,4,5,9,14,23,39,47,54],[2,3,4,5,9,14,31,39,47,54],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,40,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,39,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,32,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,31,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,23,24,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,16,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,5,9,23,24,31,32,39,40,47,54,58,59,60,61],[2,3,4,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,9,14,23,31,39,47,54],[2,3,4,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,5,6,8,15,16,23,40,47,48,55,57,58],[2,5,6,8,15,16,23,40,47,48,55,57,58,61],[2,5,6,8,15,16,23,40,47,48,57,58,61],[2,5,6,8,15,16,23,40,47,48,57,58,61,62],[2,5,6,8,15,16,23,40,47,55,58,61],[2,5,6,8,15,16,23,40,47,55,58,61,62],[2,5,6,8,15,16,23,40,47,58,61,62],[2,5,6,8,15,16,40,47,48,55,57,58,61],[2,5,6,8,15,16,40,47,55,58,61,62],[2,5,6,8,16,23,40,47,48,55,57,58,61],[2,5,6,8,16,23,40,47,48,55,57,58,61,62],[2,5,6,8,16,23,40,47,55,58,61,62],[2,5,6,15,16,23,40,47,48,57,58,61],[2,5,6,15,16,23,40,47,55,58,61],[2,5,6,15,16,23,40,47,58,61,62],[2,5,6,15,23,47,55],[2,5,6,16,23,40,47,48,55,57,58],[2,5,6,16,23,40,47,48,55,57,58,61],[2,5,6,16,23,40,47,48,57,58,61],[2,5,6,16,23,40,47,55,58],[2,5,6,16,23,40,47,55,58,61],[2,5,6,16,23,40,47,55,58,61,62],[2,5,6,16,23,40,47,55,61],[2,5,6,16,23,40,47,58,61,62],[2,5,6,16,23,40,55,58,61],[2,5,6,16,23,47,55,58,61],[2,5,6,16,40,47,48,55,57,58,61],[2,5,6,16,40,47,55,58,61],[2,5,6,16,40,47,55,58,61,62],[2,5,6,23,40,47,55,58,61],[2,5,6,23,47,55],[2,5,8,15,16,23,40,47,48,55,57,58,61,62],[2,5,8,15,16,23,40,47,48,57,58,61],[2,5,8,15,16,23,40,47,55,58,61],[2,5,8,15,16,23,40,47,55,58,61,62],[2,5,8,16,23,40,47,48,55,57,58],[2,5,8,16,23,40,47,48,55,57,58,61],[2,5,8,16,23,40,47,48,57,58,61],[2,5,8,16,23,40,47,55,58,61],[2,5,8,16,40,47,48,55,57,58,61],[2,5,9,14,16,23,40,47,49,54,58],[2,5,9,14,16,23,40,47,49,54,58,61],[2,5,9,14,16,23,40,47,49,54,61],[2,5,9,14,16,23,40,47,49,58,61],[2,5,9,14,16,23,40,47,54,58,61],[2,5,9,14,16,23,40,49,54,58,61],[2,5,9,14,16,23,47,49,54,58,61],[2,5,9,14,16,40,47,49,54,58,61],[2,5,9,14,23,40,47,49,54,58,61],[2,5,15,16,23,40,47,48,55,57,58,61],[2,5,15,16,23,40,47,55,58,61,62],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[2,5,16,23,40,47,48,55,57,58,61],[2,5,16,23,40,47,55,58,61,62],[2,5,23,47,55],[2,6,16,23,40,47,55,58,61],[2,9,14,16,23,40,47,49,54,58,61],[3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,23,24,31,39,54],[3,4,5,9,14,23,24,31,39,54,60],[3,4,5,9,14,23,24,31,39,60],[3,4,5,9,14,23,24,31,54,60],[3,4,5,9,14,23,24,39,54,60],[3,4,5,9,14,23,31,39,47,54],[3,4,5,9,14,24,31,39,54,60],[3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,60],[3,4,9,10,11,12,13,17,22,24,25,30,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,31,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,30,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[3,4,9,14,23,24,31,39,54,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[5],[5,6,8,15,16,23,40,47,48,55,57,58,61],[5,6,8,15,16,23,40,47,55,58,61,62],[5,6,16,23,40,47,48,55,57,58,61],[5,6,16,23,40,47,55,58,61],[5,6,16,23,40,47,55,58,61,62],[5,8,16,23,40,47,48,55,57,58,61],[5,9,14,16,23,40,47,49,54,58,61],[5,15,23,40,47,57,58,61],[5,15,23,40,47,58,61],[5,23,40,47,57,58,61],[5,23,40,47,58],[5,23,40,47,58,61],[5,23,40,47,61],[5,23,40,58,61],[5,23,47,58,61],[5,40,47,58,61],[6],[6,8,15,48,55,57],[6,8,15,55,62],[6,15,48,55,57],[6,15,48,57],[6,15,48,57,62],[6,15,55],[6,15,55,62],[6,15,62],[6,48,55,57],[6,48,55,57,62],[6,55,62],[7],[8],[9,16,24,32,40,49,54,58,59,60],[9,16,24,32,40,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,61],[9,16,24,32,40,49,54,58,60,61],[9,16,24,32,40,49,54,59,60,61],[9,16,24,32,40,49,58,59,60,61],[9,16,24,32,40,54,58,59,60,61],[9,16,24,32,49,54,58,59,60,61],[9,16,24,40,49,54,58,59,60,61],[9,24,32,40,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[15],[15,48,55,57,62],[15,55,62],[16],[18,19,20,21,26,29,34,37,42,43,44,45],[19,20,26,27,28],[20,26,27,28,29],[23],[23,40,47,58,61],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[31],[32],[34,35,36,37,43],[35,36,37,43,44],[39],[40],[47],[48],[48,57],[49],[54],[55],[56],[57],[58],[59],[60],[61],[62],[63]]
def readNumberedRows (slots:Array Nat) (i:Cell) : List Cell := numberedRoomRows[(slots[i.val]?.getD 0)]?.getD []
end DelacortePhysicalChannels.SingleSheet.DirectBooks
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.ActualLocalDual
open DelacortePhysicalChannels
inductive ActualInvoice where
 | zero
 | box (a b:Int)
 | small
def inspect (hint:ActualInvoice)(rs:List Row)(w:Cell→Cell→Int)(k floor:Int):Bool :=
 match hint with
 | .zero=>decide (0≤k ∧ floor ≤ salaries w rs)
 | .box a b=>decide (floor ≤ paidBox rs w k a b)
 | .small=>SmallDonor.exact k floor [] 0 0 0 (rs.map (SmallDonor.offered w))
theorem inspectedReal (hint:ActualInvoice)(q:Board)(rs:List Row)(w:Cell→Cell→Int)(k floor:Int)
 (nd:(rs.map Prod.fst).Nodup)(fit:fits q rs)(ok:inspect hint rs w k floor=true):floor≤realBill q w rs k:=by
 cases hint with
 | zero=>
   change decide (0 ≤ k ∧ floor ≤ salaries w rs)=true at ok
   obtain ⟨hk,hh⟩:=of_decide_eq_true ok
   have h:=salary_under q w rs fit
   have p:0≤k*(moment (RowSum q rs) rs.length^2+moment (ColSum q rs) rs.length^2):=by positivity
   unfold realBill
   linarith
 | box a b=>exact (of_decide_eq_true ok).trans (original_box_paid rs q fit w k a b)
 | small=>exact SmallDonor.approved q rs w k floor nd fit ok
def blockFees (hint:Nat→ActualInvoice)(A:Cell→List Cell)(w:Del8.Wage)(income:Nat→Int)(n:Nat):Bool :=
 (List.range 4).all fun j=>let d:=n+j+1; inspect (hint d) (rows A d) (w d) (4*weight d) (income d)
theorem genuine (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(w:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→ActualInvoice)
 (s:∀j:Fin 8,paySlice 4 w A r c (j.val*8)=true)
 (g:∀j:Fin 8,blockFees hint A w income (j.val*4)=true)
 (cash:(∑i,r i)+(∑s,c s)<(4*64)*550472+(∑d∈Icc 1 32,income d)):Del8.original q≤550468:=by
 apply originalBound q A fit 4 (by decide) w r c income s _ cash
 intro d hd
 obtain ⟨h1,h2⟩:=mem_Icc.mp hd
 let j:Fin 8:=⟨(d-1)/4,by omega⟩
 have rem:(d-1)%4<4:=by omega
 have h:=List.all_eq_true.mp (g j) ((d-1)%4) (List.mem_range.mpr rem)
 have e:j.val*4+(d-1)%4+1=d:=by dsimp [j];omega
 dsimp only at h
 rw [e] at h
 apply inspectedReal (hint d) q _ _ _ _ _ (rowsFit q A fit d) h
 rw [rowsList]
 let z:Fin 32:=⟨d-1,by omega⟩
 have p:=(listCorrect z).1
 have f:z.val+1=d:=by dsimp [z];omega
 simpa only [f] using p
end DelacortePhysicalChannels.SingleSheet.ActualLocalDual
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels
def read (a : Array Int) (z : Nat) : Int := a[z]?.getD 0
def tabulate (N : Nat) (f : Nat → Int) : Array Int := Array.ofFn (fun z : Fin (N+1) => f z.val)
theorem tabulate_at (N z : Nat) (hz : z ≤ N) (f : Nat → Int) : read (tabulate N f) z = f z := by
 have hit : z < N+1 := by omega
 simp [read, tabulate, hit]
def book (b : Bool) (w : Cell → Cell → Int) (k : Int) (n : Nat) : List Row → Array Int
 | [] => tabulate (7*n) (fun z => k * (moment z n)^2)
 | r :: rs =>
   let following := book b w k n rs
   tabulate (7*n) (fun z => low r.2 (fun s => w r.1 s + read following (z + axis b s)))
theorem axis_small (b : Bool) (s : Cell) : axis b s ≤ 7 := by
 have h := s.isLt
 cases b <;> simp only [axis, Bool.false_eq_true, if_false, if_true, row, col] <;> omega
theorem sound (q : Board) (b : Bool) (w : Cell → Cell → Int) (k : Int) (n : Nat)
 (rs : List Row) (fit : fits q rs) (z : Nat) (live : z + 7 * rs.length ≤ 7 * n) :
 read (book b w k n rs) z ≤ payRows q w rs + k*(moment (z + (rs.map (fun r => axis b (q r.1))).sum) n)^2 := by
 induction rs generalizing z with
 | nil =>
   have hz : z ≤ 7*n := by simpa using live
   simp [book, tabulate_at _ _ hz, payRows]
 | cons r rest ih =>
   have mem : q r.1 ∈ r.2 := fit r (List.mem_cons_self ..)
   have tail : fits q rest := fun u hu => fit u (List.mem_cons_of_mem _ hu)
   have count : z + 7*(rest.length+1) ≤ 7*n := by simpa only [List.length_cons] using live
   have hsmall := axis_small b (q r.1)
   have hz : z ≤ 7*n := by omega
   have hnext : z + axis b (q r.1) + 7*rest.length ≤ 7*n := by omega
   have nxt := ih tail (z + axis b (q r.1)) hnext
   have arc := low_le r.2 (fun s => w r.1 s + read (book b w k n rest) (z+axis b s)) (q r.1) mem
   rw [book, tabulate_at _ _ hz]
   simp only [payRows, List.map_cons, List.sum_cons] at nxt ⊢
   rw [Nat.add_assoc] at nxt
   exact arc.trans (by linarith only [nxt])
theorem fromCoordinateBills (q : Board) (rs : List Row) (fit : fits q rs)
 (u v : Cell → Cell → Int) (k f : Int)
 (fund : f ≤ read (book false u k rs.length rs) 0 + read (book true v k rs.length rs) 0) :
 f ≤ realBill q (fun i s => u i s + v i s) rs k := by
 have hx := sound q false u k rs.length rs fit 0 (by omega)
 have hy := sound q true v k rs.length rs fit 0 (by omega)
 have sumW : payRows q (fun i s => u i s + v i s) rs = payRows q u rs + payRows q v rs := by
  clear fit fund hx hy
  induction rs with
  | nil => simp [payRows]
  | cons r t ih =>
    simp only [payRows, List.map_cons, List.sum_cons] at ih ⊢
    linarith only [ih]
 simp only [axis, Bool.false_eq_true, if_false, if_true, Nat.zero_add] at hx hy
 change f ≤ k*((moment (RowSum q rs) rs.length)^2 + (moment (ColSum q rs) rs.length)^2) + payRows q (fun i s => u i s+v i s) rs
 rw [sumW]
 unfold RowSum ColSum
 linarith only [fund,hx,hy]
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels
def realOptions (b:Bool)(w:Cell→Cell→Int)(r:Row):List (Nat×Int) :=
 (r.2.map (fun s=>(axis b s,w r.1 s))).eraseDups
theorem realOption (b:Bool)(w:Cell→Cell→Int)(r:Row)(s:Cell)(mem:s∈r.2):
 (axis b s,w r.1 s) ∈ realOptions b w r := by
 unfold realOptions
 exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,mem,rfl⟩)
def minimumMove (op:List (Nat×Int))(rest:Array Int)(z:Nat):Int :=
 op.foldr (fun e a=>min (e.2+read rest (z+e.1)) a) 1000000000000000
theorem move_le (op:List (Nat×Int))(rest:Array Int)(z:Nat)(p:Nat×Int)(mem:p∈op):
 minimumMove op rest z≤p.2+read rest (z+p.1) := by
 induction op with
 | nil => simp at mem
 | cons h t ih =>
   rcases List.mem_cons.mp mem with e|e
   · subst p;exact min_le_left _ _
   · exact (min_le_right _ _).trans (ih e)
def affordable (b:Bool)(w:Cell→Cell→Int)(k:Int)(n:Nat):(j:Nat)→List Row→Array Int
 | j,[]=>tabulate (7*j) (fun z=>k*(moment z n)^2)
 | j,r::rs=>
   let next:=affordable b w k n (j+1) rs
   let options:=realOptions b w r
   tabulate (7*j) (fun z=>minimumMove options next z)
theorem affordableSound (q:Board)(b:Bool)(w:Cell→Cell→Int)(k:Int)(n:Nat)(rs:List Row)(fit:fits q rs)(j z:Nat)(hz:z≤7*j):
 read (affordable b w k n j rs) z ≤ payRows q w rs + k*(moment (z+(rs.map (fun r=>axis b (q r.1))).sum) n)^2 := by
 induction rs generalizing j z with
 | nil => simp [affordable,tabulate_at _ _ hz,payRows]
 | cons r rs ih =>
   have m:q r.1 ∈ r.2:=fit r (List.mem_cons_self ..)
   have ft:fits q rs:=fun t ht=>fit t (List.mem_cons_of_mem _ ht)
   have hsmall:=axis_small b (q r.1)
   have nz: z+axis b (q r.1)≤7*(j+1):=by omega
   have nxt:=ih ft (j+1) (z+axis b (q r.1)) nz
   have h:=move_le _ (affordable b w k n (j+1) rs) z _ (realOption b w r (q r.1) m)
   rw [affordable,tabulate_at _ _ hz]
   simp only [payRows,List.map_cons,List.sum_cons] at nxt ⊢
   rw [Nat.add_assoc] at nxt
   exact h.trans (by linarith only [nxt])
theorem fromAffordableCoordinates (q : Board) (rs : List Row) (fit : fits q rs)
 (u v : Cell → Cell → Int) (k f : Int)
 (fund : f ≤ read (affordable false u k rs.length 0 rs) 0 + read (affordable true v k rs.length 0 rs) 0) :
 f ≤ realBill q (fun i s => u i s + v i s) rs k := by
 have hx := affordableSound q false u k rs.length rs fit 0 0 (by omega)
 have hy := affordableSound q true v k rs.length rs fit 0 0 (by omega)
 have sumW : payRows q (fun i s => u i s + v i s) rs = payRows q u rs + payRows q v rs := by
  clear fit fund hx hy
  induction rs with
  | nil => simp [payRows]
  | cons r t ih =>
    simp only [payRows, List.map_cons, List.sum_cons] at ih ⊢
    linarith only [ih]
 simp only [axis, Bool.false_eq_true, if_false, if_true, Nat.zero_add] at hx hy
 change f ≤ k*((moment (RowSum q rs) rs.length)^2 + (moment (ColSum q rs) rs.length)^2) + payRows q (fun i s => u i s+v i s) rs
 rw [sumW]
 unfold RowSum ColSum
 linarith only [fund,hx,hy]
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels ActualLocalDual
def checkFourNarrow (hint:Nat→Option ActualInvoice)(A:Cell→List Cell)(u v:Del8.Wage)(income:Nat→Int)(n:Nat):Bool :=
 (List.range 4).all fun j=>let d:=n+j+1
   let rs:=rows A d
   match hint d with
   | some t=>inspect t rs (fun i s=>u d i s+v d i s) (4*weight d) (income d)
   | none=>decide (income d ≤ read (affordable false (u d) (4*weight d) rs.length 0 rs) 0 +
                                 read (affordable true (v d) (4*weight d) rs.length 0 rs) 0)
theorem financeNarrow (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (s:∀j:Fin 8,paySlice 4 (fun d i s=>u d i s+v d i s) A r c (j.val*8)=true)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true)
 (cash:(∑i,r i)+(∑s,c s)<(4*64)*550472+(∑d∈Icc 1 32,income d)):Del8.original q≤550468:=by
 apply originalBound q A fit 4 (by decide) (fun d i s=>u d i s+v d i s) r c income s _ cash
 intro d hd
 obtain ⟨h1,h2⟩:=mem_Icc.mp hd
 let j:Fin 8:=⟨(d-1)/4,by omega⟩
 have rem:(d-1)%4<4:=by omega
 have h:=List.all_eq_true.mp (g j) ((d-1)%4) (List.mem_range.mpr rem)
 have e:j.val*4+(d-1)%4+1=d:=by dsimp [j];omega
 dsimp only at h
 rw [e] at h
 cases ht : hint d with
 | none =>
   apply fromAffordableCoordinates q (rows A d) (rowsFit q A fit d)
   simpa [ht] using h
 | some t =>
   have nd : ((rows A d).map Prod.fst).Nodup := by
    rw [rowsList]
    let z : Fin 32 := ⟨d-1,by omega⟩
    have result := (listCorrect z).1
    have f : z.val+1=d := by dsimp [z];omega
    simpa only [f] using result
   exact inspectedReal t q (rows A d) (fun i s=>u d i s+v d i s) (4*weight d) (income d) nd (rowsFit q A fit d) (by simpa [ht] using h)
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels ActualLocalDual
theorem realIncomeLower (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true):
 ∀d∈Icc 1 32,income d≤realBill q (fun i s=>u d i s+v d i s) (rows A d) (4*weight d) := by
 intro d hd
 obtain ⟨h1,h2⟩:=mem_Icc.mp hd
 let j:Fin 8:=⟨(d-1)/4,by omega⟩
 have rem:(d-1)%4<4:=by omega
 have h:=List.all_eq_true.mp (g j) ((d-1)%4) (List.mem_range.mpr rem)
 have e:j.val*4+(d-1)%4+1=d:=by dsimp [j];omega
 dsimp only at h
 rw [e] at h
 cases ht : hint d with
 | none =>
   apply fromAffordableCoordinates q (rows A d) (rowsFit q A fit d)
   simpa [ht] using h
 | some t =>
   have nd : ((rows A d).map Prod.fst).Nodup := by
    rw [rowsList]
    let z : Fin 32 := ⟨d-1,by omega⟩
    have result := (listCorrect z).1
    have f : z.val+1=d := by dsimp [z];omega
    simpa only [f] using result
   exact inspectedReal t q (rows A d) (fun i s=>u d i s+v d i s) (4*weight d) (income d) nd (rowsFit q A fit d) (by simpa [ht] using h)

def slack (u v:Del8.Wage)(r c:Cell→Int)(i s:Cell):Int:=r i+c s-quickPay 4 (fun d i s=>u d i s+v d i s) i s
def excess (r c:Cell→Int)(inc:Nat→Int):Int:=(∑i,r i)+(∑i,c i)-(∑d∈Icc 1 32,inc d)-(4*64)*550472
theorem realEdgeBudget (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (s:∀j:Fin 8,paySlice 4 (fun d i s=>u d i s+v d i s) A r c (j.val*8)=true)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true)
 (high:550468<Del8.original q)(i:Cell):slack u v r c i (q i)≤excess r c income:=by
 let w:Del8.Wage:=fun d i s=>u d i s+v d i s
 have ge:∀t:Cell,0 ≤ slack u v r c t (q t):=by
  intro t
  let j:Fin 8:=⟨t.val/8,by omega⟩
  have rem:t.val%8<8:=by omega
  have a:=List.all_eq_true.mp (s j) (t.val%8) (List.mem_range.mpr rem)
  have e:(⟨(j.val*8+t.val%8)%64,by omega⟩:Cell)=t:=by apply Fin.ext;dsimp [j];omega
  simp only [e] at a
  exact sub_nonneg.mpr (of_decide_eq_true (List.all_eq_true.mp a (q t) (fit t)))
 have single: slack u v r c i (q i) ≤ ∑ t:Cell,slack u v r c t (q t):=single_le_sum (f:=fun t=>slack u v r c t (q t)) (fun t _=>ge t) (mem_univ i)
 have bound:=realIncomeLower q A fit u v income hint g
 have bill: ∀ d ∈ Icc 1 32, income d ≤ Del8.bank (4*64) (numbered w) q d:=by
  intro d h
  rw [bank_is_measured A 4 w d (mem_Icc.mp h).1 (mem_Icc.mp h).2 q]
  exact bound d h
 have paid:=Finset.sum_le_sum bill
 have real: (4*64)*Del8.original q = (∑t:Cell,quickPay 4 w t (q t))-∑ d ∈ Icc 1 32,Del8.bank (4*64) (numbered w) q d:=by
  simpa only [truePay] using Del8.exactPayroll q (4*64) (numbered w)
 have large:550472≤Del8.original q:=OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q high
 have switched:(∑t,c (q t))=∑t,c t:=Equiv.sum_comp q c
 have same:(∑t,slack u v r c t (q t))=(∑t,r t)+(∑t,c t)-(∑t,quickPay 4 w t (q t)):=by
  simp only [slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,switched,w]
 unfold excess
 linarith only [single,same,paid,real,large]
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels ActualLocalDual
def oneChairPage (u v:Del8.Wage)(r c:Cell→Int)(inc:Nat→Int)(A B:Cell→List Cell)(k:Nat):Bool:=
 (List.range 8).all fun n=>
   let i:Cell:=⟨(k+n)%64,by omega⟩
   (A i).all fun s=>decide (slack u v r c i s ≤ excess r c inc → s∈B i)
theorem enterExactNextRows (q:Board)(A B:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (s:∀j:Fin 8,paySlice 4 (fun d i s=>u d i s+v d i s) A r c (j.val*8)=true)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true)
 (b:∀j:Fin 8,oneChairPage u v r c income A B (j.val*8)=true)
 (high:550468<Del8.original q):∀i,q i∈B i:=by
 intro i
 have h:=realEdgeBudget q A fit u v r c income hint s g high i
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have rem:i.val%8<8:=by omega
 have chk:=List.all_eq_true.mp (b j) (i.val%8) (List.mem_range.mpr rem)
 have e:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 simp only [e] at chk
 exact (of_decide_eq_true (List.all_eq_true.mp chk (q i) (fit i))) h
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels ActualLocalDual
def entireCash (A:Cell→List Cell)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice):Bool:=
 (List.range 8).all (fun j=>paySlice 4 (fun d i s=>u d i s+v d i s) A r c (j*8) &&
    checkFourNarrow hint A u v income (j*4)) &&
 decide ((∑i,r i)+(∑i,c i)<(4*64)*550472+(∑d∈Icc 1 32,income d))
theorem settleEntire (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (ok:entireCash A u v r c income hint=true):Del8.original q ≤ 550468:=by
 obtain ⟨pages,total⟩:=Bool.and_eq_true_iff.mp ok
 apply financeNarrow q A fit u v r c income hint
 · intro j
   exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pages _ (List.mem_range.mpr j.isLt))).1
 · intro j
   exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pages _ (List.mem_range.mpr j.isLt))).2
 · exact of_decide_eq_true total
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
open DelacortePhysicalChannels ActualLocalDual
def jointPage (u v:Del8.Wage)(r c:Cell→Int)(A B:Cell→List Cell)(k:Nat)(cap:Int) : Bool :=
 (List.range 8).all fun n =>
   let i:Cell := ⟨(k+n)%64,by omega⟩
   (A i).all fun s =>
    let z := slack u v r c i s
    decide (0 ≤ z ∧ (z ≤ cap → s∈B i))
theorem jointPayroll (u v:Del8.Wage)(r c:Cell→Int)(A B:Cell→List Cell)(k:Nat)(cap:Int)
 (h:jointPage u v r c A B k cap=true):
 paySlice 4 (fun d i s=>u d i s+v d i s) A r c k=true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro s hs
  have ep:=List.all_eq_true.mp (List.all_eq_true.mp h n hn) s hs
  have m: 0 ≤ slack u v r c ⟨(k+n)%64,by omega⟩ s := (of_decide_eq_true ep).1
  exact decide_eq_true (sub_nonneg.mp m)
theorem jointEdge (u v:Del8.Wage)(r c:Cell→Int)(inc:Nat→Int)(A B:Cell→List Cell)(k:Nat)(cap:Int)
 (e:excess r c inc=cap)(h:jointPage u v r c A B k cap=true):
 oneChairPage u v r c inc A B k=true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro s hs
  have ep:=List.all_eq_true.mp (List.all_eq_true.mp h n hn) s hs
  apply decide_eq_true
  intro low
  exact (of_decide_eq_true ep).2 (e ▸ low)
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
def literalRows : Array (List Cell) := #[[],[0],[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,14,16,23,24,31,32,39,40,47,49,54,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,24,31,32,39,40,47,48,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,40,47,48,55,57,58,59,60,61,62],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,49,57,58,59,60,61],[1,2,4,5,6,8,15,16,23,24,31,32,39,40,47,48,55,57,58,60,61,62],[1,2,4,5,6,8,16,23,24,31,40,47,48,55,57,58,60,61,62],[1,2,4,5,6,8,16,23,40,47,48,55,57,58,60,61,62],[1,2,5,6,8,9,14,15,16,23,40,47,54,55,57,58,61,62],[1,2,5,6,8,15,16,23,24,31,40,47,48,55,57,58,61,62],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,23,40,47,48,55,57,58,61,62],[1,2,5,8,16,23,40,47,54,57,58,61,62],[1,2,5,8,16,23,40,47,55,57,58,61,62],[1,2,5,8,16,23,40,47,55,58,61],[1,2,5,8,16,23,40,47,57,58,61,62],[1,2,5,9,16,23,40,47,49,57,58,61],[1,2,8,16,23,47,57,58,61,62],[1,2,8,23,47,57,58,61,62],[1,3,4,5,6,8,15,24,31,48,55,57,59,60,61,62],[1,3,4,5,6,8,15,40,47,48,55,57,59,60,61,62],[1,3,5,6,8,15,16,23,24,31,32,39,40,47,48,55,57,59,61,62],[1,3,5,6,8,15,40,47,48,55,57,59,61,62],[1,6,8,15,48,55,57,62],[1,6,8,15,55,57,62],[1,6,8,16,23,32,40,47,48,55,57,59,62],[1,6,8,23,47,48,55,57,58,61,62],[1,6,8,48,55,57,58,62],[1,6,8,48,55,57,62],[1,6,8,48,57,58,62],[1,6,8,55,62],[1,6,15,48,55,57,62],[1,6,15,55,57,62],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,14,16,23,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,24,31,32,39,49,54,58,59,60,61],[2,3,4,9,16,23,24,31,32,39,40,47,49,59,60],[2,4,5,9,14,16,23,24,31,32,39,40,47,58,60,61],[2,4,5,9,16,23,24,39,40,47,58,59,60,61],[2,4,5,14,16,23,24,32,39,40,47,58,61],[2,4,5,16,23,39,40,47,58,59,60,61],[2,5,8,16,23,40,47,55,57,58,61,62],[2,5,9,14,16,23,39,40,47,49,54,58,60,61],[2,5,16,23,39,40,58,61],[2,5,16,23,40],[2,5,16,23,40,47,49,58,61],[2,5,16,23,40,58],[2,9,14,16,23,39,40,49,54,58,60],[2,9,14,39,49,54,60],[3,4,5,9,13,14,24,31,32,39,49,53,54,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,13,17,22,24,31,32,39,41,46,50,51,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[3,4,9,10,13,17,22,24,31,32,39,41,46,50,53,59,60],[3,4,9,13,14,22,31,39],[3,4,9,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,59,60],[3,4,9,14,24,31,32,39,41,46,49,53,54,59,60],[3,4,9,14,24,31,32,39,49,54,59,60],[3,4,9,14,24,31,32,39,49,59,60],[3,4,9,14,24,31,32,39,54,59,60],[3,4,9,24,31,32,39,41,46,59,60],[3,4,9,24,31,32,39,47,54,59,60],[3,4,9,24,31,32,39,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53,59,60],[3,4,10,11,12,13,17,22,25,30,33,38,41,50,51,52,53,59,60],[3,4,10,13,17,22,24,31,32,39,41,46,50,53,59,60],[3,4,10,13,17,22,24,31,41,46,50,53,59,60],[3,4,11,12,18,19,20,21,24,25,26,29,30,31,32,33,34,37,38,39,42,43,44,45,51,52],[3,4,13,14,22,31],[3,4,13,14,22,31,39],[3,4,24,31,32,39,47,49,59,60],[3,4,24,31,32,39,59,60],[3,5,9,31,32,39,40,47,49,58,59,61],[3,9,14,31,39,49,54,59,60],[3,9,14,31,39,49,54,60],[3,9,31,40,47,49,58,61],[3,9,40,47,58,61],[3,10,11,13,17,22,41,46,50,51,53,59],[4,14,31],[5,6,15,23],[6,15],[6,15,23],[6,15,48,55,57,62],[6,15,55,62],[7],[9,10,13,14,17,22,31,39,41,46,49,50,53,54,59,60],[9,10,13,14,17,22,31,41,46,50,53,60],[9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[10,13,17,22],[10,13,17,22,25,30,41,46,50,53],[10,13,17,22,41,46,50,53],[11,12,13,25,30,33,38,41,46,50,51,52,53],[11,12,17,18,21,22,25,30,33,38,42,45,51,52],[11,12,17,25,30,33,38,41,50,51,52,53],[11,12,18,19,20,21,24,25,26,29,30,32,33,34,37,38,42,43,44,45,51,52],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[11,12,18,21,25,30,33,38,42,45,51,52],[11,12,25,30,33,38,42,45,51,52],[11,12,25,30,33,38,45,51,52],[11,12,25,30,33,38,51,52],[15,62],[18,19,20,21,26,29,34,37,42,43,44,45],[18,19,20,21,26,29,34,37,43,44],[18,21,42,45,51,52],[19,20,26,27,28,29,34,35,36,37,43,44],[19,20,26,29,34,37,43,44],[24,32,40,49,58,59,60,61],[24,32,40,49,58,60],[40,47,58,61],[40,49,58,60],[48,57],[56],[63]]
def rowDomain (book:Array Nat)(i:Cell):List Cell:=(literalRows[book[i.val]?.getD 0]?).getD []
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
def vectorWage (books:Array (Array Nat))(vectors:Array (Array Int))(d i x seat:Nat):Int :=
 if (i+1)%d=0 then
  let row:=(books[d]?.getD #[])[(i+1)/d-1]?.getD 0
  let v:=vectors[row]?.getD #[]
  v[if v.size==64 then seat else x]?.getD 0
 else 0
namespace Corner40Step1
def dom : Cell→List Cell := rowDomain #[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,125,2,2,2,2,2,2,2,2,2,124,2,2,2,2,2,2,2,94,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2],#[3,4,5,6],#[7,0,8],#[9,10,0,11],#[12,13,14],#[15,16,17],#[18],#[],#[19,20,21],#[22,23],#[24,25],#[],#[26,27],#[28,29],#[30,31],#[32,33],#[34,35],#[],#[36,37],#[38,39]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[0,-247808,-260096,-260096,-260096,-260096,-260096,-260096]
def uRate2 : Array Int := #[260096,260096,260096,260096,260096,260096,260096,260096]
def uRate3 : Array Int := #[14228,13716,13204,9108,9108,15252,14740,14228]
def uRate4 : Array Int := #[0,-4096,2048,2048,1536,1024,-3072,-3584]
def uRate5 : Array Int := #[0,-512,140135,5632,5120,140135,512,0]
def uRate6 : Array Int := #[-10644,-11156,-5012,-5012,-5524,-6036,-4096,0]
def uRate7 : Array Int := #[0,-8192,-15719,-23911,-21504,-12953,-4761,3431]
def uRate8 : Array Int := #[-3431,4761,15719,21504,23911,15719,8192,0]
def uRate9 : Array Int := #[26624,49763,59392,61440,65536,71680,94819,104448]
def uRate10 : Array Int := #[-103011,-79872,-70243,-47104,34205,-32768,-9629,0]
def uRate11 : Array Int := #[-103011,-79872,-70243,-47104,-38912,-32768,-9629,0]
def uRate12 : Array Int := #[0,8192,-4096,-4096,-4096,-4096,8192,-4096]
def uRate13 : Array Int := #[4096,0,0,0,6144,0,0,0]
def uRate14 : Array Int := #[0,0,0,16384,16384,0,0,0]
def uRate15 : Array Int := #[-56540,-32216,-19676,-7388,-1284,-19676,-38068,-56540]
def uRate16 : Array Int := #[5852,24324,42716,55004,55256,200264,18392,0]
def uRate17 : Array Int := #[5852,18392,42968,55256,55256,71276,24324,0]
def uRate18 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate19 : Array Int := #[-119098,-73117,-24477,99,99,-24477,-69946,-119098]
def uRate20 : Array Int := #[-3171,45981,94621,119197,119197,94621,45469,0]
def uRate21 : Array Int := #[-3171,45469,94621,119197,187652,95492,45981,0]
def uRate22 : Array Int := #[0,-10240,18432,-24576,-24576,-14336,-10240,0]
def uRate23 : Array Int := #[0,18432,14336,24576,24576,14336,21863,0]
def uRate24 : Array Int := #[0,-22528,-51200,-59392,-59392,-51200,-28672,-51200]
def uRate25 : Array Int := #[51200,28672,61440,59392,59392,51200,28672,0]
def uRate26 : Array Int := #[0,-20480,-40960,-61440,-36864,-40960,-20480,0]
def uRate27 : Array Int := #[0,20480,40960,71680,61440,40960,20480,0]
def uRate28 : Array Int := #[0,-12288,-10792,-23080,-23080,23552,-3265,0]
def uRate29 : Array Int := #[0,17960,10792,25128,23080,10792,26983,0]
def uRate30 : Array Int := #[4854784,4836352,4817920,4762624,4771647,4826943,4845375,4863807]
def uRate31 : Array Int := #[-4863807,-4845375,-4752748,-4640108,-4640108,-4781056,-4836352,-4854784]
def uRate32 : Array Int := #[0,-5021,-17309,-54173,-40241,-3377,8911,21199]
def uRate33 : Array Int := #[-21199,-8911,27953,41885,54173,41885,5021,0]
def uRate34 : Array Int := #[0,2048,-26624,-55296,-55296,-22528,2048,0]
def uRate35 : Array Int := #[0,-2048,26624,55296,55296,26624,-2048,0]
def uRate36 : Array Int := #[0,-30720,-49152,-79872,-79872,-49152,-30720,-8192]
def uRate37 : Array Int := #[8192,30720,49152,79872,79872,49152,30720,0]
def uRate38 : Array Int := #[0,-16384,-27594,-43978,-60362,-52781,-63991,-73997]
def uRate39 : Array Int := #[73997,63991,52781,60362,43978,27594,16384,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 8 => (-2048)*Del8.x s+2048*Del8.y s
 | 12 => 644*Del8.x s+559*Del8.y s
 | 20 => if i.val=19 then -(2048*((Del8.x s+0)^2+(Del8.y s+(-14))^2)) else 0
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,0,2,3],#[4,5,6,7],#[8,0,9],#[10,11,0,12],#[13,14,15],#[16,17,18],#[19,20],#[],#[21,22,23],#[24,25],#[26,27],#[],#[28,29],#[30,31],#[32,33],#[34,35],#[36,37],#[],#[38,39],#[40,41]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[-2754452,-2742164,-2754452,-2754452,-2754452,-2754452,-2742164,-2754452]
def vRate2 : Array Int := #[-16384,-16384,-16384,-16384,-16384,-16384,-16384,0]
def vRate3 : Array Int := #[0,0,0,0,2048,0,0,0]
def vRate4 : Array Int := #[-3557160,-3556648,-3523368,-3562280,-3564328,-3558184,-3557672,-3557160]
def vRate5 : Array Int := #[-4350410,-4349898,-4336074,-4343242,-4342730,-4323445,-4350922,-4342838]
def vRate6 : Array Int := #[-8908126,-8907614,-8890718,-8630775,-8630775,-8890206,-8908638,-8908126]
def vRate7 : Array Int := #[6656,6548,24980,31124,24980,17920,-512,0]
def vRate8 : Array Int := #[-3680148,-3688340,-3696532,-3705084,-3705084,-3696892,-3689364,-3681172]
def vRate9 : Array Int := #[1024,9216,16743,24935,24935,16743,8192,0]
def vRate10 : Array Int := #[4148363,4137319,4115595,4104551,4093507,4071783,4060739,4039015]
def vRate11 : Array Int := #[-4145511,-4156555,-4178279,-4102503,-4138465,-4222091,-4233135,-4254859]
def vRate12 : Array Int := #[109348,98304,76580,65536,57344,32768,21724,0]
def vRate13 : Array Int := #[-2750356,-2998164,-3010452,-3010452,-3010452,-3010452,-3010452,-3010452]
def vRate14 : Array Int := #[3006356,3006356,3006356,3006356,3006356,3006356,3006356,3006356]
def vRate15 : Array Int := #[0,0,0,16384,0,0,0,0]
def vRate16 : Array Int := #[-4142776,-4118200,-4105912,-4054712,-4081336,-4105912,-4124304,-4142776]
def vRate17 : Array Int := #[4092088,4110480,4128952,4165816,4147344,4128952,4104376,4085904]
def vRate18 : Array Int := #[6184,18472,43048,55336,55336,43048,24576,0]
def vRate19 : Array Int := #[-2826644,-3037588,-3037588,-3037588,-3037588,-3037588,-3037588,-2826644]
def vRate20 : Array Int := #[3032980,3032980,3032980,3032980,3032980,3032980,3032980,3032980]
def vRate21 : Array Int := #[-3829751,-3751415,-3735130,-3710554,-3710554,-3716698,-3752439,-3829751]
def vRate22 : Array Int := #[3707482,3755358,3803747,3828323,3828323,3803747,3755870,3709126]
def vRate23 : Array Int := #[-1644,46745,95492,119961,119961,95385,46233,0]
def vRate24 : Array Int := #[-3421076,-3431316,-3435412,-3445652,-3445652,-3402644,-3431316,-3421076]
def vRate25 : Array Int := #[0,10240,14336,24576,24576,14336,10240,0]
def vRate26 : Array Int := #[-2944916,-2916244,-2944916,-2953108,-2953108,-2944916,-2916244,-2893716]
def vRate27 : Array Int := #[-51200,-22528,0,8192,8192,0,-22528,0]
def vRate28 : Array Int := #[-3229588,-3250068,-3270548,-3291028,-3266452,-3270548,-3250068,-3229588]
def vRate29 : Array Int := #[0,56320,40960,40960,61440,40960,20480,0]
def vRate30 : Array Int := #[0,-5672,-10792,-23080,-23080,21145,-12288,0]
def vRate31 : Array Int := #[0,12288,10792,23080,23080,10792,5672,0]
def vRate32 : Array Int := #[-8488852,-8507284,-8525716,-8581012,-8587628,-8532332,-8513900,-8484563]
def vRate33 : Array Int := #[6616,25048,114755,98776,92160,73728,18432,0]
def vRate34 : Array Int := #[0,-9881,-22169,-34457,60263,-34457,-23812,-20372]
def vRate35 : Array Int := #[20372,23812,34457,22169,281456,22169,9881,0]
def vRate36 : Array Int := #[-3002260,-3000212,-3028884,-3057556,-3057556,-3028884,-3000212,-2801556]
def vRate37 : Array Int := #[-30720,-2048,32768,55296,55296,32768,-2048,0]
def vRate38 : Array Int := #[-2971540,-3002260,-3020692,-3051412,-3051412,-3020692,-3002260,-2828180]
def vRate39 : Array Int := #[0,30720,49152,79872,79872,49152,30720,0]
def vRate40 : Array Int := #[0,9355,21217,4833,36698,53082,64943,80676]
def vRate41 : Array Int := #[-80676,-64943,-53082,-21217,-4833,-21217,-9355,0]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23,vRate24,vRate25,vRate26,vRate27,vRate28,vRate29,vRate30,vRate31,vRate32,vRate33,vRate34,vRate35,vRate36,vRate37,vRate38,vRate39,vRate40,vRate41]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 0 0)
 | 7=>some (.box 0 0)
 | 8=>some (.box 2048 (-2048))
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 12=>some (.box (-644) (-559))
 | 13=>none
 | 14=>none
 | 15=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 21=>none
 | 22=>none
 | 23=>none
 | 25=>none
 | 26=>none
 | 27=>none
 | 28=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,484352,183296,526336,397312,612352,164864,1190613,(-2858900),(-2858900),(-2858900),5117067,(-2858900),(-2858900),(-2858900),1273856,(-2858900),(-2858900),(-2858900),1982643,(-2858900),849368,(-2858900),(-2858898),(-2858900),6974464,(-2858900),(-2858899),466944,3368852,586752,6367667,32768,3447700,433152,6393856,32768,(-2858899),32768,1020928,1468775,366592,32768,7303597,183296,1196032,449536,1047080,32768,(-2858900),535552,2109701,509952,462848,32768,8872731,32768,546816,1696005,1395658]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2856242,1933312,1538048,1538048,1933312,2855729,0,2856493,1543168,890880,602112,602112,890880,1542144,2858136,1933312,890880,360448,131072,131072,360448,890880,1933312,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1933312,890880,360448,131072,131072,360448,890880,1933312,2871448,1552191,890880,602112,602112,890880,1545575,2858649,0,2873854,1933312,1538048,1538048,1933653,2858900,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,5120,845,(-2770836),(-16815696),(-3680149),0,0,0,0,0,0,(-3421076),(-2944916),0,(-3229588),0,(-8488852),0,(-3002260),0,(-2971540),0]:Array Int)[i]?.getD 0
theorem finalSalary0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=by decide +kernel
theorem finalBank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem finalSalary1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=by decide +kernel
theorem finalBank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem finalSalary2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=by decide +kernel
theorem finalBank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem finalSalary3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=by decide +kernel
theorem finalBank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem finalSalary4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=by decide +kernel
theorem finalBank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem finalSalary5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=by decide +kernel
theorem finalBank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem finalSalary6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=by decide +kernel
theorem finalBank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem finalSalary7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=by decide +kernel
theorem finalBank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
theorem finalCash : (∑i,rent i)+(∑s,chair s)<(4*64)*550472+(∑d∈Icc 1 32,income d):=by decide +kernel
theorem close(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply financeNarrow q dom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact finalSalary0
   · exact finalSalary1
   · exact finalSalary2
   · exact finalSalary3
   · exact finalSalary4
   · exact finalSalary5
   · exact finalSalary6
   · exact finalSalary7
 · intro t;fin_cases t
   · exact finalBank0
   · exact finalBank1
   · exact finalBank2
   · exact finalBank3
   · exact finalBank4
   · exact finalBank5
   · exact finalBank6
   · exact finalBank7
 · exact finalCash
end Corner40Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner54Step1
def dom : Cell→List Cell := rowDomain #[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,125,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,94,2,2,2,2,2,124,2,2,2,2,2,1,2,2,2,2]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,0,0,2],#[3,4,5,6],#[7,0,8],#[9,10,0,10],#[11,12,13],#[14,15],#[16,17],#[18,19],#[20,21,22],#[23,24],#[25,26],#[],#[27,28],#[29,30],#[],#[31,32],#[33,34],#[],#[35,36],#[37,38]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[-3010287,-3010287,-3010287,-3010287,-3010287,-3010287,-2997999,-3010287]
def uRate2 : Array Int := #[0,0,0,9239,0,0,0,0]
def uRate3 : Array Int := #[0,-6144,-5916,-6144,-6144,-455,-228,0]
def uRate4 : Array Int := #[-6372,-6144,-455,-228,0,0,-228,0]
def uRate5 : Array Int := #[6372,6599,145545,12516,12743,12743,12516,12743]
def uRate6 : Array Int := #[-6372,-6144,12288,18432,12288,5916,-228,0]
def uRate7 : Array Int := #[0,-8192,-14473,-22665,-19342,-11150,-2958,5234]
def uRate8 : Array Int := #[-5234,2958,11150,19342,22665,14473,8192,0]
def uRate9 : Array Int := #[59802,80373,41142,49334,69905,65718,86289,94481]
def uRate10 : Array Int := #[-94481,-73910,-65718,-45147,-36955,-28763,-8192,0]
def uRate11 : Array Int := #[256910,-4096,-4096,-4096,-4096,-4096,-4096,-4096]
def uRate12 : Array Int := #[58254,0,0,0,0,0,0,0]
def uRate13 : Array Int := #[17294,0,0,17294,17294,0,0,0]
def uRate14 : Array Int := #[-75264,-53419,-28843,-16555,31369,-28843,-53419,-90283]
def uRate15 : Array Int := #[15019,39595,61440,381429,73728,215177,36864,0]
def uRate16 : Array Int := #[0,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate17 : Array Int := #[4608,0,0,18432,18432,0,0,0]
def uRate18 : Array Int := #[-100352,-8329,-18432,0,-2048,-18432,-51200,-94436]
def uRate19 : Array Int := #[-5916,43236,76004,92388,92388,76004,43918,0]
def uRate20 : Array Int := #[5090759,5133995,5158571,5183147,5183147,5164487,5139911,5090759]
def uRate21 : Array Int := #[-5186219,-5161643,-5113173,-4810251,-5088597,-4977641,-5162325,-5180985]
def uRate22 : Array Int := #[-5234,43236,90476,93070,93070,68494,43918,0]
def uRate23 : Array Int := #[0,-10240,28809,-10240,-10240,28809,-10240,0]
def uRate24 : Array Int := #[0,10240,0,10240,10240,0,10240,0]
def uRate25 : Array Int := #[0,0,-22528,-30720,-30720,-22528,0,-22528]
def uRate26 : Array Int := #[22528,0,32768,30720,30720,22528,0,0]
def uRate27 : Array Int := #[0,-20480,-40960,-35954,-35954,-40960,-20480,0]
def uRate28 : Array Int := #[0,58391,40960,35954,35954,40960,64307,0]
def uRate29 : Array Int := #[0,-12288,-12288,-24576,-24576,-12288,-12288,0]
def uRate30 : Array Int := #[0,12288,12288,24576,24576,12288,12288,0]
def uRate31 : Array Int := #[0,-11833,-24121,-11833,-24121,-24804,-12516,-1138]
def uRate32 : Array Int := #[1138,12516,24804,24121,11833,24121,11833,0]
def uRate33 : Array Int := #[0,2958,-21618,-44146,-44146,-21618,2958,202524]
def uRate34 : Array Int := #[-31630,-2958,21618,44146,44146,21618,-2958,0]
def uRate35 : Array Int := #[0,-30720,-53248,-88064,-88064,-53248,-30720,-9102]
def uRate36 : Array Int := #[9102,30720,57344,88064,88064,57344,30720,0]
def uRate37 : Array Int := #[0,-16384,-28763,21345,-82102,-65718,-78097,-94481]
def uRate38 : Array Int := #[94481,78097,65718,82102,107634,28763,16384,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-455)*Del8.x s+0*Del8.y s
 | 12 => 796*Del8.x s+0*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 27 => if i.val=26 then -(4608*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,0,0,2],#[3,4,5,6],#[7,0,8],#[9,10,0,11],#[12,13,14],#[15,16],#[17,18,19],#[20,21],#[22,23,24],#[25,26],#[27,28],#[],#[29,30],#[31,32],#[],#[33,34],#[35,36],#[],#[37,38],#[39,40]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,12288,0,0,0,0,0,0]
def vRate2 : Array Int := #[0,12288,0,9239,0,0,0,0]
def vRate3 : Array Int := #[4345060,4345060,4345060,4338916,4338916,4370637,4345060,4345060]
def vRate4 : Array Int := #[-4345060,-4345060,-4338916,-4338916,-4338916,-4338916,-4345060,-4345060]
def vRate5 : Array Int := #[0,0,6144,281759,6144,132028,0,0]
def vRate6 : Array Int := #[0,0,12288,18432,12288,6144,0,0]
def vRate7 : Array Int := #[-3680097,-3688289,-3694569,-3701714,-3702761,-3694569,-3687606,-3679414]
def vRate8 : Array Int := #[-683,7509,14473,22665,93343,14473,8192,0]
def vRate9 : Array Int := #[-3844142,-3853653,-3872905,-3867762,-3867762,-3872905,-3853653,-3844142]
def vRate10 : Array Int := #[-4159078,-4168590,-4187841,-4100779,-4123079,-4210142,-4219654,-4238905]
def vRate11 : Array Int := #[8084366,8074854,8055603,8060746,8052554,8033303,8023791,8004540]
def vRate12 : Array Int := #[-2745185,-3006191,-3006191,-3006191,-3006191,-3006191,-2993903,-2745185]
def vRate13 : Array Int := #[58254,0,0,0,0,0,0,0]
def vRate14 : Array Int := #[3002095,3002095,3002095,3002095,3002095,3002095,3002095,3002095]
def vRate15 : Array Int := #[-4153833,-4116969,-4092393,-4080105,-4034002,-4092393,-4062948,-4136994]
def vRate16 : Array Int := #[-16839,20025,203571,56889,368458,44601,20025,0]
def vRate17 : Array Int := #[-2821473,-3033327,-3033327,-3033327,-3033327,-3033327,-3033327,-2821473]
def vRate18 : Array Int := #[3043965,3028719,3028719,3028719,3028719,3028719,3028719,3028719]
def vRate19 : Array Int := #[0,0,7282,0,0,0,0,0]
def vRate20 : Array Int := #[-4241044,-4191892,-4159124,-4088445,-4142740,-4159124,-4191892,-4235127]
def vRate21 : Array Int := #[-5916,43236,76004,92388,92388,76004,43236,0]
def vRate22 : Array Int := #[-9007627,-8958475,-8928575,-8915240,-8915240,-8928575,-8958475,-9007627]
def vRate23 : Array Int := #[-5916,18660,199020,92388,368003,73136,18660,0]
def vRate24 : Array Int := #[8912168,8961320,8985896,9010472,9010472,8985896,8961320,8918084]
def vRate25 : Array Int := #[-3430241,-3437431,-3398383,-3440481,-3440481,-3398383,-3437431,-3430241]
def vRate26 : Array Int := #[0,7191,0,17431,10240,0,7191,0]
def vRate27 : Array Int := #[-2918127,-2940655,-2969327,-2977519,-2977519,-2969327,-2940655,-2667361]
def vRate28 : Array Int := #[0,28672,51200,59392,59392,51200,28672,0]
def vRate29 : Array Int := #[-3225327,-3245807,-3266287,-3286767,-3286767,-3266287,-3245807,-3225327]
def vRate30 : Array Int := #[0,20480,40960,78871,61440,40960,20480,0]
def vRate31 : Array Int := #[0,-12288,-12288,-24576,-24576,19433,-9239,0]
def vRate32 : Array Int := #[0,9239,12288,24576,33815,12288,12288,0]
def vRate33 : Array Int := #[0,-10923,-2594,9694,9694,-2594,-10923,1365]
def vRate34 : Array Int := #[-1365,10923,2594,-9694,-9694,2594,10923,0]
def vRate35 : Array Int := #[-2978429,-3007101,-3025533,-3054205,-3054205,-3025533,-3007101,-2978429]
def vRate36 : Array Int := #[0,28672,47104,75776,75776,47104,28672,0]
def vRate37 : Array Int := #[-2959087,-2989807,-3012335,-3047151,-3047151,-3012335,-2989807,-2968189]
def vRate38 : Array Int := #[9102,30720,57344,88064,88064,57344,30720,0]
def vRate39 : Array Int := #[0,14382,28763,12379,34679,51063,65445,79826]
def vRate40 : Array Int := #[-79826,-65445,-51063,14473,-12379,-28763,-14382,0]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23,vRate24,vRate25,vRate26,vRate27,vRate28,vRate29,vRate30,vRate31,vRate32,vRate33,vRate34,vRate35,vRate36,vRate37,vRate38,vRate39,vRate40]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 455 0)
 | 7=>some (.box 0 0)
 | 8=>some (.box 0 0)
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 12=>some (.box (-796) 0)
 | 13=>none
 | 14=>none
 | 15=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 20=>none
 | 21=>none
 | 22=>none
 | 23=>none
 | 25=>none
 | 26=>none
 | 28=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,486627,183296,509042,397312,611442,164864,1193436,(-2854639),5027158,(-2854638),(-2854638),(-2854639),(-2854638),(-2854639),(-2854638),(-2854638),(-2854638),(-2854639),2027110,(-2854639),586866,776329,(-2854639),(-2854639),6971279,(-2854639),(-2854637),466944,362496,585842,2298133,32768,3443439,449536,2038262,32768,(-2854636),32768,1012873,1472786,389120,32768,7273133,183296,1202313,3451631,1054857,32768,6369167,534642,2119613,509042,482418,32768,8878765,32768,555008,10615354,9403461]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2849404,1927031,1538958,1538958,1927031,2849404,0,2848722,1538958,890880,602112,602112,890880,1542007,2854638,1927031,890880,360448,131072,131072,360448,890880,1927031,1538958,602112,131072,0,0,131072,602112,1538958,1538958,602112,131072,0,0,131072,602112,1538958,1927031,890880,360448,131072,131072,360448,890880,1927031,2853955,1544874,890880,602112,602112,890880,1544874,2855320,0,2854638,1927031,1538958,1538958,1927031,2854638,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,5120,1252,(-3010287),(-1),(-3680097),(-1),0,(-4078569),0,(-4140692),0,(-3430241),(-2918127),0,(-3225327),0,0,0,(-2978429),0,(-2959087),0]:Array Int)[i]?.getD 0
theorem finalSalary0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=by decide +kernel
theorem finalBank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem finalSalary1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=by decide +kernel
theorem finalBank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem finalSalary2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=by decide +kernel
theorem finalBank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem finalSalary3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=by decide +kernel
theorem finalBank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem finalSalary4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=by decide +kernel
theorem finalBank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem finalSalary5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=by decide +kernel
theorem finalBank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem finalSalary6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=by decide +kernel
theorem finalBank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem finalSalary7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=by decide +kernel
theorem finalBank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
theorem finalCash : (∑i,rent i)+(∑s,chair s)<(4*64)*550472+(∑d∈Icc 1 32,income d):=by decide +kernel
theorem close(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply financeNarrow q dom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact finalSalary0
   · exact finalSalary1
   · exact finalSalary2
   · exact finalSalary3
   · exact finalSalary4
   · exact finalSalary5
   · exact finalSalary6
   · exact finalSalary7
 · intro t;fin_cases t
   · exact finalBank0
   · exact finalBank1
   · exact finalBank2
   · exact finalBank3
   · exact finalBank4
   · exact finalBank5
   · exact finalBank6
   · exact finalBank7
 · exact finalCash
end Corner54Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
def dom : Cell→List Cell := rowDomain #[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,125,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,94,2,2,2,2,2,2,2,124,2,2,2,1,2,2,2,2]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,0,3],#[4,5,6],#[7,0,8],#[9,10,0,11],#[12,13,14],#[15,16,17],#[18,19,20],#[21,22],#[23,24,25],#[26,27],#[28,29],#[],#[30,31],#[32,33],#[34,35],#[],#[36,37],#[],#[38,39],#[40,41]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[-6455346,-6455346,-6455346,-6455346,-6455346,-6455346,-6455346,-6455346]
def uRate2 : Array Int := #[0,0,34804,0,0,0,0,0]
def uRate3 : Array Int := #[0,12288,0,6156,6156,0,0,0]
def uRate4 : Array Int := #[5705,-439,-6583,-13968,-13968,0,5693,11409]
def uRate5 : Array Int := #[-5705,7812,13956,19673,19673,13529,6144,0]
def uRate6 : Array Int := #[-5705,12,13529,19673,19673,155486,6144,0]
def uRate7 : Array Int := #[0,-8192,-15875,-24067,-20480,-10252,-2060,0]
def uRate8 : Array Int := #[0,2060,12288,91663,24067,15875,8192,0]
def uRate9 : Array Int := #[5114,21498,55284,61440,59380,67572,83956,97262]
def uRate10 : Array Int := #[-92148,-75764,-62458,-46074,-37882,-29690,-13306,0]
def uRate11 : Array Int := #[-92148,-75764,-62458,-46074,13330,-29690,-13306,0]
def uRate12 : Array Int := #[257104,-4096,-4096,-4096,-4096,-4096,-4096,-4096]
def uRate13 : Array Int := #[58448,0,0,6144,6144,0,0,0]
def uRate14 : Array Int := #[17488,0,0,17488,17488,0,0,0]
def uRate15 : Array Int := #[-55247,-30671,-14953,-2665,-2665,-14953,-34009,-47518]
def uRate16 : Array Int := #[1129,16847,41423,354951,53711,41423,19055,0]
def uRate17 : Array Int := #[1129,16847,41423,53711,53711,41423,22368,0]
def uRate18 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate19 : Array Int := #[33872,0,0,0,0,0,0,0]
def uRate20 : Array Int := #[0,0,7088,0,0,0,0,0]
def uRate21 : Array Int := #[-74834,-11843,-18432,-2048,0,-18432,-42066,-74834]
def uRate22 : Array Int := #[-25518,23634,56402,72786,72786,56402,23634,0]
def uRate23 : Array Int := #[-100048,-53353,-14453,-4201,-4201,-28777,-60615,-100048]
def uRate24 : Array Int := #[1129,46694,72400,96976,96976,72400,40562,0]
def uRate25 : Array Int := #[1129,25705,74857,99433,99433,74857,31837,0]
def uRate26 : Array Int := #[0,-10240,-10240,-20480,-20480,-10240,-10240,0]
def uRate27 : Array Int := #[0,14348,10240,24588,20480,10240,10240,0]
def uRate28 : Array Int := #[0,0,-22528,-30720,-30720,-22528,0,-22528]
def uRate29 : Array Int := #[22528,0,32768,30720,30720,22528,0,0]
def uRate30 : Array Int := #[0,-20480,-40960,-61440,-61440,-40960,-20480,0]
def uRate31 : Array Int := #[0,55308,40960,61440,61440,40960,20480,0]
def uRate32 : Array Int := #[0,-12288,-12288,-24576,-24576,-12288,-6156,0]
def uRate33 : Array Int := #[0,6156,12288,24576,24576,12288,24576,0]
def uRate34 : Array Int := #[8951809,8934974,8916542,8861246,8867378,8922674,8941106,8959538]
def uRate35 : Array Int := #[-8959538,-8941106,-8849890,-8732038,-8730934,-8846578,-8934974,-8951809]
def uRate36 : Array Int := #[0,-28672,-57344,-90112,-90112,-57344,-28672,-31824]
def uRate37 : Array Int := #[31824,28672,67584,90112,90112,61440,28672,0]
def uRate38 : Array Int := #[0,-30720,-49152,-79872,-79872,-49152,-30720,-9296]
def uRate39 : Array Int := #[9296,30720,49152,79872,79872,49152,30720,0]
def uRate40 : Array Int := #[0,-16384,-24067,-40451,-60931,-44547,-52230,-63476]
def uRate41 : Array Int := #[63476,52230,44547,99855,44547,24067,16384,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40,uRate41]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-552)*Del8.x s+(-573)*Del8.y s
 | 8 => (-2048)*Del8.x s+2048*Del8.y s
 | 12 => 552*Del8.x s+573*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,0,3],#[4,5,6],#[7,0,8],#[9,10,0,11],#[12,0,13],#[14,15,16],#[17,18,19],#[20,21],#[22,23,24],#[25,26],#[27,28],#[],#[29,30],#[31,32],#[33,34],#[],#[35,36],#[],#[37,38],#[39,40]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[3443185,3443185,3443185,3443185,3443185,3443185,3443185,3443185]
def vRate2 : Array Int := #[-3443185,-3443185,-3409461,-3443185,-3443185,-3409461,-3443185,-3443185]
def vRate3 : Array Int := #[0,4096,0,0,6156,0,4096,0]
def vRate4 : Array Int := #[-3530593,-3544122,-3544122,-3555971,-3555971,-3549459,-3540026,-3530593]
def vRate5 : Array Int := #[3544122,3544122,3549827,3555971,3555971,3555971,3544122,3553555]
def vRate6 : Array Int := #[-19673,-10240,8192,292411,30281,153379,5705,0]
def vRate7 : Array Int := #[-3681777,-3689969,-3697652,-3705844,-3698161,-3687933,-3685873,-3677681]
def vRate8 : Array Int := #[-4096,4096,8192,16384,24067,15875,8192,0]
def vRate9 : Array Int := #[-3824113,-3832305,-3853803,-3855839,-3859935,-3866091,-3848689,-3852785]
def vRate10 : Array Int := #[-4157440,-4165632,-4187130,-4107246,-4216820,-4241396,-4249588,-4271086]
def vRate11 : Array Int := #[8095199,8087007,8065509,8087031,8032741,8011243,8003051,7981553]
def vRate12 : Array Int := #[-2746865,-2995777,-3008065,-3008065,-3008065,-3008065,-2995777,-2746865]
def vRate13 : Array Int := #[3003969,3003969,3003969,3003969,3003969,3003969,3003969,3003969]
def vRate14 : Array Int := #[-4153782,-4085370,-4113405,-4078785,-4055806,-4109968,-4075545,-4145762]
def vRate15 : Array Int := #[-13643,9336,43956,353822,353822,192018,13432,0]
def vRate16 : Array Int := #[4099581,4122602,4145581,4157869,4157869,4145581,4126526,4113224]
def vRate17 : Array Int := #[-2823153,-3035201,-3035201,-3035201,-3035201,-3035201,-3035201,-3035201]
def vRate18 : Array Int := #[33872,0,0,0,0,0,0,0]
def vRate19 : Array Int := #[3030593,3030593,3030593,3030593,3030593,3030593,3030593,3030593]
def vRate20 : Array Int := #[-4259243,-4210091,-4177323,-4158891,-4158891,-4177323,-4168622,-4233725]
def vRate21 : Array Int := #[-25518,23634,56402,72786,72786,56402,26203,0]
def vRate22 : Array Int := #[-3821960,-3782527,-3750689,-3726113,-3726113,-3750689,-3768712,-3821960]
def vRate23 : Array Int := #[3723041,3772193,3804031,3828607,4091883,3804031,3768097,3732760]
def vRate24 : Array Int := #[-9719,22118,71270,95846,95846,71270,26214,0]
def vRate25 : Array Int := #[-3421681,-3431921,-3400257,-3442161,-3442161,-3431921,-3431921,-3421681]
def vRate26 : Array Int := #[0,10240,10240,20480,20480,10240,10240,0]
def vRate27 : Array Int := #[-2971201,-2942529,-2971201,-2979393,-2979393,-2971201,-2948673,-2971201]
def vRate28 : Array Int := #[0,-22528,0,8192,8192,0,-22528,0]
def vRate29 : Array Int := #[-3227201,-3247681,-3268161,-3288641,-3262961,-3268161,-3247681,-3227201]
def vRate30 : Array Int := #[0,20480,40960,40960,61440,40960,20480,0]
def vRate31 : Array Int := #[0,-12288,-12288,-24576,-24576,-12288,-8192,0]
def vRate32 : Array Int := #[0,8192,12288,30732,24576,12288,12288,0]
def vRate33 : Array Int := #[-12589103,-12607535,-12625967,-12632100,-12650532,-12617775,-12603439,-12585007]
def vRate34 : Array Int := #[-4096,14336,42996,227542,42996,113085,18432,0]
def vRate35 : Array Int := #[-2934337,-2963009,-2991681,-3024449,-3024449,-2991681,-2963009,-2966161]
def vRate36 : Array Int := #[31824,28672,61440,90112,90112,67584,28672,0]
def vRate37 : Array Int := #[-2978449,-2999873,-3018305,-3049025,-3049025,-3018305,-2999873,-2978449]
def vRate38 : Array Int := #[0,21424,39856,70576,70576,39856,21424,0]
def vRate39 : Array Int := #[0,6132,18929,2545,108023,60907,73704,84974]
def vRate40 : Array Int := #[-84974,-73704,-60907,-18929,31265,-18929,-6132,0]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23,vRate24,vRate25,vRate26,vRate27,vRate28,vRate29,vRate30,vRate31,vRate32,vRate33,vRate34,vRate35,vRate36,vRate37,vRate38,vRate39,vRate40]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 552 573)
 | 7=>some (.box 0 0)
 | 8=>some (.box 2048 (-2048))
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 12=>some (.box (-552) (-573))
 | 13=>none
 | 14=>none
 | 15=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 20=>none
 | 21=>none
 | 22=>none
 | 23=>none
 | 25=>none
 | 26=>none
 | 27=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,488873,183296,525232,397312,611248,164864,1187772,(-2856513),(-2856513),(-2856513),(-2856513),(-2856513),(-2856512),(-2856513),(-2856513),(-2856513),(-2856513),(-2856513),2002367,(-2856513),(-2856513),(-2856513),5023585,(-2856513),6966589,(-2856513),(-2856513),466944,362496,585648,2271799,32768,414720,449536,2015260,32768,6063328,32768,1019836,1470911,337920,32768,7304192,183296,1199036,3453505,1051580,32768,(-2856511),534448,6544384,3539441,528384,32768,8881152,32768,537520,1678373,9379766]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2853546,1930308,1539152,1539152,1930308,2859665,0,2846285,1539152,890880,602112,602112,890880,1543248,2882614,1930308,890880,360448,131072,131072,360448,890880,1930308,1539152,602112,131072,0,0,131072,602112,1539152,1539152,602112,131072,0,0,131072,602112,1539152,1930308,890880,360448,131072,131072,360448,890880,1930308,2852417,1545284,890880,602112,602112,890880,1549380,2862136,0,2852417,1930308,1539152,1539152,1930308,2856513,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,5120,923,(-6455346),(-1),(-3681777),0,0,(-1),0,(-4158891),(-2),(-3421681),(-2971201),0,(-3227201),0,(-12589104),0,(-2934337),0,(-2978449),0]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,114,108,98,108,55,108,58,56,58,108,37,108,36,36,97,77,3,107,10,36,35,108,123,55,35,39,89,98,125,98,5,55,72,58,21,117,55,55,25,117,22,117,36,11,98,117,94,108,36,55,36,117,23,58,124,55,70,117,1,117,55,12,4]
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
theorem actualGap : excess rent chair income=46595 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (46595)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (46595)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
theorem joint2 : jointPage u v rent chair dom nextDom 16 (46595)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (46595)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
theorem joint4 : jointPage u v rent chair dom nextDom 32 (46595)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (46595)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
theorem joint6 : jointPage u v rent chair dom nextDom 48 (46595)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (46595)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step1
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step1
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
def dom : Cell→List Cell := rowDomain #[117,114,108,98,108,55,108,58,56,58,108,37,108,36,36,97,77,3,107,10,36,35,108,123,55,35,39,89,98,125,98,5,55,72,58,21,117,55,55,25,117,22,117,36,11,98,117,94,108,36,55,36,117,23,58,124,55,70,117,1,117,55,12,4]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,1,0,2],#[3,4,5],#[6,0,7],#[8,9,0,10],#[11,0,12],#[13,14,15],#[0,16,17],#[18,19],#[20,21,22],#[23,24],#[25,26],#[],#[27,28],#[29,30],#[31,32],#[],#[33,34],#[],#[35,36],#[37,38]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[0,3799,0,0,0,0,3799,0]
def uRate2 : Array Int := #[0,5200,0,0,0,0,0,0]
def uRate3 : Array Int := #[0,-6144,7373,-25817,-19673,-6156,-12,5705]
def uRate4 : Array Int := #[0,13517,19661,0,0,0,0,0]
def uRate5 : Array Int := #[-5705,12,0,0,0,24576,6144,0]
def uRate6 : Array Int := #[-5224,-13416,-18640,-26832,-26832,-15476,-7284,0]
def uRate7 : Array Int := #[4167,7284,18640,26832,0,18640,13416,5224]
def uRate8 : Array Int := #[0,2675881,2693518,2734478,2759054,2776690,2798102,2815739]
def uRate9 : Array Int := #[-161270,-139858,-122221,0,0,-39049,-17637,0]
def uRate10 : Array Int := #[-2806294,-2784882,-2767246,-2680422,-2627174,-2684073,-2658441,-2645025]
def uRate11 : Array Int := #[-12288,-12288,-12288,-12288,-12288,-12288,0,0]
def uRate12 : Array Int := #[8192,8192,8192,8192,8192,8192,8192,25680]
def uRate13 : Array Int := #[-7729,16847,29135,46944,85399,32447,20159,0]
def uRate14 : Array Int := #[-2208,10080,0,46944,0,0,12288,0]
def uRate15 : Array Int := #[-42959,-23904,-6095,6193,6193,-6095,-18383,-40751]
def uRate16 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate17 : Array Int := #[0,0,7088,0,0,6132,6132,0]
def uRate18 : Array Int := #[0,-63625,-69632,0,0,-69632,-123539,0,-68700,-151552,0,0,0,0,-74387,-102400,-69632,0,0,0,0,0,0,-69632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-69632,0,0,0,0,0,0,-69632,0,0,0,0,0,0,6939,-102400,0,-62568,-69632,0,0,-69632,-86016,0]
def uRate19 : Array Int := #[0,-114688,0,0,0,0,-32768,0,-98304,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4755,0]
def uRate20 : Array Int := #[-54741,-16090,-11015,-2015,-2015,-11015,-9958,-54741]
def uRate21 : Array Int := #[-1057,19150,0,0,0,175493,13018,0]
def uRate22 : Array Int := #[-1057,7943,32519,0,0,38651,14075,0]
def uRate23 : Array Int := #[0,-10240,-10240,-20480,-20480,-10240,-10240,0]
def uRate24 : Array Int := #[0,10240,10240,23335,20480,10240,10240,0]
def uRate25 : Array Int := #[0,0,-22528,-30720,-30720,-22528,0,0]
def uRate26 : Array Int := #[0,0,32768,30720,30720,32768,0,0]
def uRate27 : Array Int := #[0,-20480,-46160,-66640,-66640,-46160,-20480,0]
def uRate28 : Array Int := #[0,25680,46160,79735,79735,46160,25680,0]
def uRate29 : Array Int := #[0,-12288,0,-12288,-12288,0,-12288,0]
def uRate30 : Array Int := #[0,12288,0,12288,17191,0,12288,0]
def uRate31 : Array Int := #[0,0,3441431,3386135,3392036,3447332,0,0,0,3443681,0,0,0,0,3447777,0,3443681,0,0,0,0,0,0,3447777,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3398613,3423201,0,0,0,0,0,0,3453909,0,3445984,0,0,0,0,3453909,0,0,0,3445984,3390688,3398613,3453909,0,0]
def uRate32 : Array Int := #[0,-3472341,0,-3253894,0,-3367098,-3464416,0,-3472341,0,0,0,0,0,0,-3441633,-3367098,0,0,0,0,0,0,-3370535,-3250498,0,0,0,0,0,0,-3253935,-3249394,0,0,0,0,0,0,-3252831,-3363785,0,0,0,0,0,0,-3367222,-3466209,0,0,0,0,0,0,-3462113,0,-3465764,0,-3248373,0,-3404567,-3459863,0]
def uRate33 : Array Int := #[0,-1674320,-1702992,-1735760,-1735760,-1702992,-1674320,0]
def uRate34 : Array Int := #[1645648,1674320,1713232,1735760,1735760,1713232,1674320,1677472]
def uRate35 : Array Int := #[0,-1709136,-1731664,-1762384,-1762384,-1731664,-1709136,0]
def uRate36 : Array Int := #[1678416,1709136,1731664,1762384,1762384,1731664,1709136,1678416]
def uRate37 : Array Int := #[0,-16384,-30857,0,0,-101741,-111993,-132598]
def uRate38 : Array Int := #[0,-16384,-30857,-47241,-96393,-101741,-116214,-132598]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-552)*Del8.x s+(-573)*Del8.y s
 | 8 => (-2048)*Del8.x s+2048*Del8.y s
 | 12 => 552*Del8.x s+573*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3],#[4,0,5],#[6,7,0,8],#[9,10],#[11,12,13],#[0,14,15],#[],#[16,17,18],#[19,20],#[21,22],#[],#[23,24],#[25,26],#[],#[],#[27,28],#[],#[29,30],#[31,32]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[-2207527,-2221056,-2196848,-2232905,-2232905,-2223472,-2216960,-2207527]
def vRate2 : Array Int := #[0,0,0,0,0,2204239,2198095,2207527]
def vRate3 : Array Int := #[3289,12721,0,28666,34810,34810,28666,22961]
def vRate4 : Array Int := #[-2353968,-2367384,-2369319,-2380800,-2380800,-2369319,-2363288,-2353968]
def vRate5 : Array Int := #[2355096,2363288,2372608,0,0,2372608,2367384,2359192]
def vRate6 : Array Int := #[-5214618,-5229090,-5253666,-5268139,-5292715,-5307187,-5348147,-5348147]
def vRate7 : Array Int := #[-2642840,-2657313,-2681889,-2696361,-2675074,-2761897,-2776370,-2800946]
def vRate8 : Array Int := #[-127249,-141722,-166298,-180770,-159483,-246306,-255626,-285355]
def vRate9 : Array Int := #[-1682512,-1682512,-1682512,-1682512,-1682512,-1682512,-1670224,-1682512]
def vRate10 : Array Int := #[0,1678416,1678416,1678416,1678416,1678416,1678416,0]
def vRate11 : Array Int := #[-2879256,-2812872,-2842309,-2787108,-2818796,-2838872,-2851160,-2871237]
def vRate12 : Array Int := #[2828485,2844697,0,2901234,2881158,2868870,2848793,2839942]
def vRate13 : Array Int := #[-11457,12715,0,41215,0,28927,16639,0]
def vRate14 : Array Int := #[-1949264,-1949264,-1949264,-1930832,-1930832,-1949264,-1949264,-1949264]
def vRate15 : Array Int := #[1944656,1944656,1944656,1944656,1944656,1944656,1944656,1944656]
def vRate16 : Array Int := #[3815347,3829422,3853998,3868072,3868072,3858094,3833518,3815347]
def vRate17 : Array Int := #[-3871144,-3849537,0,-3507942,-3810886,-3676442,-3853633,-3863611]
def vRate18 : Array Int := #[-7533,6542,31118,0,0,35214,10638,0]
def vRate19 : Array Int := #[-2104320,-2114560,-2082896,-2124800,-2124800,-2082896,-2114560,-2104320]
def vRate20 : Array Int := #[2104320,2114560,2114560,2124800,2124800,2114560,2114560,2104320]
def vRate21 : Array Int := #[0,-1631312,-1653840,-1662032,-1662032,-1653840,-1625168,0]
def vRate22 : Array Int := #[0,1631312,1653840,1662032,1662032,1653840,1631312,0]
def vRate23 : Array Int := #[-1878960,-1925120,-1950800,-1945600,-1966080,-1950800,-1925120,-1904640]
def vRate24 : Array Int := #[1904640,1930320,1950800,1966080,1945600,1950800,1930320,1904640]
def vRate25 : Array Int := #[-2138112,-2141911,-2138112,-2150400,-2150400,-2102055,-2137815,-2138112]
def vRate26 : Array Int := #[2138112,2137815,2138112,2150400,2150400,2138112,2141911,2138112]
def vRate27 : Array Int := #[0,0,-28672,-61440,-61440,-28672,0,0]
def vRate28 : Array Int := #[3152,0,32768,61440,61440,32768,0,3152]
def vRate29 : Array Int := #[0,0,-18432,-53248,-53248,-18432,0,0]
def vRate30 : Array Int := #[-21424,0,22528,53248,53248,22528,0,-30720]
def vRate31 : Array Int := #[-129434,-114961,-98577,-21857,-47241,-30857,-16384,0]
def vRate32 : Array Int := #[0,16384,30857,47241,82193,98577,114961,129434]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23,vRate24,vRate25,vRate26,vRate27,vRate28,vRate29,vRate30,vRate31,vRate32]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 552 573)
 | 7=>some (.box 0 0)
 | 8=>some (.box 2048 (-2048))
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 12=>some (.box (-552) (-573))
 | 13=>none
 | 14=>none
 | 15=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 21=>none
 | 22=>none
 | 23=>none
 | 25=>none
 | 26=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,488873,183296,525232,397312,611248,164864,1186519,155648,(-1539152),(-1539152),(-1539152),(-1539152),(-1539150),183296,1324759,4782980,(-1539152),(-1539152),1998655,(-1539152),(-1539152),4259729,3681737,(-1539152),6966589,(-1539152),(-1539152),466944,2040912,585648,5103448,32768,(-1539152),449536,1990101,32768,(-1539151),32768,3122903,3831615,1991760,32768,7304192,183296,3107623,457728,3176151,32768,(-1539151),534448,6544384,2453504,2145360,32768,8881152,32768,2198608,1659085,(-1539152)]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2855072,1931561,1539152,1539152,1931561,2861190,0,2849997,1539152,890880,602112,602112,890880,1543248,2884139,1931561,890880,360448,131072,131072,360448,890880,1931561,1539152,602112,131072,0,0,131072,602112,1539152,1539152,602112,131072,0,0,131072,602112,1539152,1931561,890880,360448,131072,131072,360448,890880,1931561,2856129,1545284,890880,602112,602112,890880,1549380,2863662,0,2856129,1931561,1539152,1539152,1931561,2860225,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,5120,923,0,0,0,(-8149095),0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,(-132598)]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,114,108,98,108,55,108,58,56,58,108,37,108,36,36,119,108,6,108,14,36,35,108,123,55,35,47,89,98,125,98,5,55,100,58,25,117,55,55,92,117,24,117,36,12,98,117,94,108,36,55,36,117,23,58,124,55,70,117,1,117,55,12,7]
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
theorem actualGap : excess rent chair income=46597 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (46597)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (46597)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
theorem joint2 : jointPage u v rent chair dom nextDom 16 (46597)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (46597)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
theorem joint4 : jointPage u v rent chair dom nextDom 32 (46597)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (46597)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
theorem joint6 : jointPage u v rent chair dom nextDom 48 (46597)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (46597)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step2
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step2
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
def dom : Cell→List Cell := rowDomain #[117,114,108,98,108,55,108,58,56,58,108,37,108,36,36,119,108,6,108,14,36,35,108,123,55,35,47,89,98,125,98,5,55,100,58,25,117,55,55,92,117,24,117,36,12,98,117,94,108,36,55,36,117,23,58,124,55,70,117,1,117,55,12,7]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3],#[4,5,6,7],#[8,9,10],#[11,0,12],#[13,14,0,15],#[16,0,17],#[18,19,20],#[0,21],#[22,23],#[24,25,26],#[27,28],#[29,30],#[],#[31,32],#[33,34],#[35,36],#[],#[37,38],#[],#[39,40],#[41,42]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[0,0,-59392,0,-51200,-34160,0,0,0,-656,0,0,0,0,-51200,0,-59392,0,0,0,0,0,0,-57922,-43993,0,0,0,0,0,0,1313,-985,0,0,0,0,0,0,1313,-35801,0,0,0,0,0,0,-33346,0,9741,0,0,0,0,0,0,0,0,-35144,0,-26952,-34160,0,0]
def uRate2 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7536,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate3 : Array Int := #[0,-25062,0,0,0,0,-24248,0,-74384,0,0,0,0,0,0,20848,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6722,0,0,0,0,0,0,9177,0,-814,0,0,0,0,0,0]
def uRate4 : Array Int := #[0,-1681736,-1694024,-1694024,-1694024,-1694024,-1681736,0]
def uRate5 : Array Int := #[0,12130,0,0,0,0,0,0]
def uRate6 : Array Int := #[1694024,1694024,1694024,1694024,1694024,1694024,1694024,1694024]
def uRate7 : Array Int := #[0,12288,0,2048,0,0,0,0]
def uRate8 : Array Int := #[24261,18117,11973,4254,4254,22370,28514,24261]
def uRate9 : Array Int := #[-24261,-6144,0,0,0,0,0,0]
def uRate10 : Array Int := #[0,-4254,0,0,0,13863,6144,0]
def uRate11 : Array Int := #[0,0,0,-8192,-9833,-1641,0,0,0,-8192,0,0,0,0,-4713,0,-158,0,0,0,0,0,0,6144,-8350,0,0,0,0,0,0,-8192,-8192,0,0,0,0,0,0,-10489,0,0,0,0,0,0,0,6302,0,-1273,0,0,0,0,6302,0,0,0,0,-8192,-8192,6144,0,0]
def uRate12 : Array Int := #[0,-14336,0,0,0,0,-6919,0,-14494,0,0,0,0,0,0,-6919,2297,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,158,-3479,0,0,0,0,0,0,0,0,-3479,1641,0,0,0,0,0]
def uRate13 : Array Int := #[0,0,0,-49152,-30878,-28344,-8192,0]
def uRate14 : Array Int := #[-97648,-77496,-69304,0,0,-28344,-8192,0]
def uRate15 : Array Int := #[0,20152,28344,52920,61112,69304,89456,97648]
def uRate16 : Array Int := #[0,12288,0,0,0,0,0,0]
def uRate17 : Array Int := #[12616,-4096,-4096,-4096,-4096,-4096,-4096,12616]
def uRate18 : Array Int := #[0,24576,36864,49152,49152,36864,21097,0]
def uRate19 : Array Int := #[17329,24576,0,0,0,0,15767,0]
def uRate20 : Array Int := #[-3497984,-3485696,-3377231,-3448832,-3252303,-3377231,-3476887,-3501463]
def uRate21 : Array Int := #[-4608,-4608,-4608,-4608,13824,-4608,-4608,-4608]
def uRate22 : Array Int := #[0,-2926671,-2930688,0,0,-2930688,0,0,-2931095,0,0,0,0,0,0,0,-2930688,0,0,0,0,0,0,-2930688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2930688,0,0,0,0,0,0,-2930530,0,0,0,0,0,0,-2852706,0,0,-2919752,-2930688,0,0,-2930688,-2914632,0]
def uRate23 : Array Int := #[0,0,0,0,0,0,2828288,0,0,0,0,0,0,0,0,2861056,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2828130,0,0,0,0,0,0,2861056,0,2861056,0,0,0,0,2861056,0]
def uRate24 : Array Int := #[-85950,-48627,-2297,3847,3847,-2297,-38229,-85950]
def uRate25 : Array Int := #[-6919,30405,0,0,0,65221,17500,0]
def uRate26 : Array Int := #[-6919,27897,65221,0,0,65378,40802,0]
def uRate27 : Array Int := #[0,-10240,-10240,-20480,-20480,-10240,-10240,0]
def uRate28 : Array Int := #[0,10240,10240,20480,20480,10240,10240,0]
def uRate29 : Array Int := #[0,0,-22528,-30720,-30720,-22528,0,0]
def uRate30 : Array Int := #[0,0,32768,30720,30720,22528,0,0]
def uRate31 : Array Int := #[0,-20480,-45384,-65864,-65864,-45384,-20480,24904]
def uRate32 : Array Int := #[0,24904,45384,76104,65864,45384,24904,0]
def uRate33 : Array Int := #[-2138112,-2150400,-2101734,-2150400,-2150400,-2101734,-2127872,-2138112]
def uRate34 : Array Int := #[2138112,2127872,2138112,2150400,2150400,2138112,2150400,2138112]
def uRate35 : Array Int := #[0,0,5251,0,0,-10398,0,0,0,-12853,0,0,0,0,-10398,0,5908,0,0,0,0,0,0,3610,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14822,5908,0,0,0,0,0,0,3768,0,-9426,0,0,0,0,0,0,0,0,5251,0,-13837,0,0,0]
def uRate36 : Array Int := #[0,-18432,0,13837,0,-5251,-9006,0,-18432,0,0,0,0,0,0,-9006,-3610,0,0,0,0,0,0,-5908,14822,0,0,0,0,0,0,-24340,-3610,0,0,0,0,0,0,-24340,-3610,0,0,0,0,0,0,-5908,-8034,0,0,0,0,0,0,-5579,0,-8034,0,196398,0,-5251,-5579,0]
def uRate37 : Array Int := #[0,-1673544,-1702216,-1734984,-1734984,-1702216,-1673544,0]
def uRate38 : Array Int := #[1644872,1673544,1706312,1734984,1734984,1706312,1673544,1644872]
def uRate39 : Array Int := #[0,-1696072,-1726792,-1761608,-1761608,-1726792,-1696072,0]
def uRate40 : Array Int := #[1665352,1696072,1730888,1761608,1761608,1730888,1696072,1665352]
def uRate41 : Array Int := #[0,-16384,-20231,0,0,-48745,-52592,-68976]
def uRate42 : Array Int := #[0,-16384,-20231,22777,-65129,-48745,-52592,-68976]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40,uRate41,uRate42]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => 0*Del8.x s+(-164)*Del8.y s
 | 8 => (-2048)*Del8.x s+2048*Del8.y s
 | 9 => 0*Del8.x s+164*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,1,2,3],#[4,5,6],#[],#[7,8,0,9],#[10,11,12],#[13,14,15],#[16,17],#[],#[18,19,20],#[21,22],#[23,24],#[],#[25,26],#[27,28],#[],#[],#[29,30],#[],#[31,32],#[33,34]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,0,0,0,0,0,4254,0]
def vRate2 : Array Int := #[0,0,0,16712,0,0,0,16712]
def vRate3 : Array Int := #[0,0,0,2048,2048,0,0,0]
def vRate4 : Array Int := #[-2231454,-2245317,-2212549,-2251461,-2251461,-2212549,-2241221,-2231454]
def vRate5 : Array Int := #[0,0,0,0,0,2251461,2245317,2255084]
def vRate6 : Array Int := #[-20007,-10240,0,6144,0,6144,0,0]
def vRate7 : Array Int := #[-80345,-88537,-105078,-111222,-115318,-117366,0,0]
def vRate8 : Array Int := #[80345,72153,55611,49467,41275,24734,16542,0]
def vRate9 : Array Int := #[80345,72153,55611,0,41275,24734,16542,0]
def vRate10 : Array Int := #[0,-1681736,-1694024,-1694024,-1694024,-1694024,-1694024,0]
def vRate11 : Array Int := #[0,1694024,1694024,1694024,1694024,1694024,1694024,0]
def vRate12 : Array Int := #[12616,-4096,-4096,-4096,-4096,-4096,-4096,-4096]
def vRate13 : Array Int := #[-2878464,-2814976,-2841600,-2829312,-2817142,-2841600,0,-2878464]
def vRate14 : Array Int := #[4713,20152,0,0,0,0,24458,0]
def vRate15 : Array Int := #[4713,21425,0,53865,0,41577,17119,0]
def vRate16 : Array Int := #[0,1943880,1943880,1943880,1943880,1943880,1943880,0]
def vRate17 : Array Int := #[-1933824,-1948488,-1948488,-1930056,-1930056,-1948488,-1948488,-1948488]
def vRate18 : Array Int := #[-2512647,-2460173,-2428994,-2422850,-2422850,-2428994,-2456077,-2512647]
def vRate19 : Array Int := #[-1746,26309,0,89797,0,81907,22830,0]
def vRate20 : Array Int := #[2419778,2458690,2486745,0,0,2486745,2462169,2421524]
def vRate21 : Array Int := #[-2104320,-2114560,-2114560,-2124800,-2124800,-2082120,-2110464,-2104320]
def vRate22 : Array Int := #[2104320,2110464,2114560,2124800,2124800,2114560,2114560,2104320]
def vRate23 : Array Int := #[0,-1624392,-1653064,-1661256,-1661256,-1653064,-1624392,0]
def vRate24 : Array Int := #[0,1630536,1653064,1661256,1661256,1653064,1630536,0]
def vRate25 : Array Int := #[-1904640,-1925120,-1950024,-1970504,-1970504,-1950024,-1925120,-1879736]
def vRate26 : Array Int := #[1904640,1955840,1950024,1970504,1970504,1950024,1959936,1904640]
def vRate27 : Array Int := #[0,-12288,0,-12288,-12288,0,-12288,0]
def vRate28 : Array Int := #[0,12288,0,12288,12288,0,12288,0]
def vRate29 : Array Int := #[0,0,-28672,-61440,-61440,-28672,0,0]
def vRate30 : Array Int := #[2376,0,32768,61440,61440,32768,0,-28672]
def vRate31 : Array Int := #[0,0,-30720,-65536,-65536,-30720,0,0]
def vRate32 : Array Int := #[-30720,0,34816,65536,65536,34816,0,-30720]
def vRate33 : Array Int := #[2959281,2967473,2975902,2959518,3045534,2994491,3002919,3011111]
def vRate34 : Array Int := #[-3011111,-3002919,-2994491,0,-2924859,-2975902,-2967473,-2959281]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23,vRate24,vRate25,vRate26,vRate27,vRate28,vRate29,vRate30,vRate31,vRate32,vRate33,vRate34]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 0 164)
 | 7=>some (.box 0 0)
 | 8=>some (.box 2048 (-2048))
 | 9=>some (.box 0 (-164))
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 13=>none
 | 14=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 21=>none
 | 22=>none
 | 23=>none
 | 25=>none
 | 26=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,485172,183296,526008,398132,612024,164864,1149789,(-1538376),(-1538376),834232,791618,(-1538376),(-1538376),2127176,(-1538376),(-1538375),(-1538376),(-1538376),1993524,(-1538376),(-1538376),803152,3705607,(-1538376),6973316,(-1538376),4334369,466944,2056520,586424,2272138,32768,(-1538376),2143560,4847130,32768,2307578,32768,3120824,1452853,1990984,32768,7303044,183296,3104768,441344,3174072,32768,(-1538376),535224,6544384,509624,2144584,32768,8882300,32768,2197832,4104462,(-1538375)]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2855161,1933640,1538376,1538376,1933640,2860281,0,2850737,1538376,890880,602112,602112,890880,1542472,2888166,1933640,890880,360448,131072,131072,360448,890880,1933640,1538376,602112,131072,0,0,131072,602112,1538376,1538376,602112,131072,0,0,131072,602112,1538376,1933640,890880,360448,131072,131072,360448,890880,1933798,2869944,1548773,890880,602112,602112,890880,1552870,2867686,0,2862080,1933640,1538376,1538376,1933640,2867200,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,2908,0,5120,0,0,(-1),0,0,0,(-6270359),0,0,0,0,0,0,0,0,0,0,0,0,0,(-68976)]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,118,114,112,108,58,108,61,100,64,108,82,108,40,36,119,108,18,108,14,36,54,108,123,95,62,47,91,98,125,98,9,59,100,64,33,117,71,57,93,117,26,117,36,13,100,117,94,108,36,60,36,117,27,58,124,58,99,117,1,117,70,28,8]
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
theorem actualGap : excess rent chair income=19870 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (19870)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (19870)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
theorem joint2 : jointPage u v rent chair dom nextDom 16 (19870)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (19870)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
theorem joint4 : jointPage u v rent chair dom nextDom 32 (19870)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (19870)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
theorem joint6 : jointPage u v rent chair dom nextDom 48 (19870)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (19870)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step3
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step3
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
def dom : Cell→List Cell := rowDomain #[117,118,114,112,108,58,108,61,100,64,108,82,108,40,36,119,108,18,108,14,36,54,108,123,95,62,47,91,98,125,98,9,59,100,64,33,117,71,57,93,117,26,117,36,13,100,117,94,108,36,60,36,117,27,58,124,58,99,117,1,117,70,28,8]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3],#[0,4,5,6],#[7,8,9],#[10,0,11],#[12,13,0,14],#[0,0,15],#[16,17,18],#[0,19],#[20,21],#[22,23,24],#[25,26],#[27,28],#[],#[29,30],#[31,32],#[33,34],#[],#[35,36],#[],#[37,38],#[39,40]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[0,0,0,0,0,-59392,0,0,0,3197,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-34816,0,0,0,0,0,0,-34167,-34816,0,0,0,0,0,0,-34167,0,6019,0,0,0,0,0,0,0,0,-34816,-26624,0,-34816,0,0]
def uRate2 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate3 : Array Int := #[0,-28809,0,0,0,0,-16646,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7917,0,0,0,0,0,0,8192,0,-649,0,0,0,0,0,0]
def uRate4 : Array Int := #[-79997,-79997,-79997,-79997,-79997,-79997,-79997,-79997]
def uRate5 : Array Int := #[79997,79997,79997,79997,79997,79997,79997,79997]
def uRate6 : Array Int := #[0,8716,0,0,0,0,0,0]
def uRate7 : Array Int := #[0,0,30720,24576,6144,15760,0,0,0,27773,0,0,0,0,28048,0,0,0,0,0,0,0,0,0,-2947,0,0,0,0,0,0,18432,-500,0,0,0,0,0,0,24576,0,0,0,0,0,0,0,0,0,17932,0,0,0,0,39561,0,0,0,5644,24576,24576,27273,0,0]
def uRate8 : Array Int := #[0,0,0,0,0,0,-30720,0,0,0,0,0,0,0,0,-6144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate9 : Array Int := #[0,-21129,0,0,0,0,-11788,0,-24576,0,0,0,0,0,0,12788,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2947,0,-9616,0,0,0,0,0,0]
def uRate10 : Array Int := #[0,0,-3197,-11389,-11389,-3197,0,0,0,-8192,0,0,0,0,-7917,0,-3197,0,0,0,0,0,0,-3197,-11389,0,0,0,0,0,0,-11389,-11389,0,0,0,0,0,0,-11389,-3197,0,0,0,0,0,0,3596,0,-5370,0,0,0,0,3596,0,0,0,-3197,-11389,-11389,2947,0,0]
def uRate11 : Array Int := #[0,-11139,3197,0,0,3197,-2822,0,-11788,0,0,0,0,0,0,0,3197,0,0,0,0,0,0,3197,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3197,0,0,0,0,0,0,3197,-275,0,0,0,0,0,0,0,0,-275,3197,0,0,3197,0,0]
def uRate12 : Array Int := #[0,0,0,-37364,-29172,-20980,-8192,0]
def uRate13 : Array Int := #[-71131,-47953,-50151,0,0,-20980,-8192,0]
def uRate14 : Array Int := #[0,12788,20980,33767,0,50151,62939,71131]
def uRate15 : Array Int := #[-4096,-4096,-4096,-4096,-4096,-4096,-4096,-4096]
def uRate16 : Array Int := #[-754176,-731598,-719310,0,0,-719310,-684669,-754176]
def uRate17 : Array Int := #[719310,739378,0,0,0,0,715776,703238]
def uRate18 : Array Int := #[2248,14536,37114,0,49402,37114,24576,0]
def uRate19 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate20 : Array Int := #[0,-67584,-69632,0,0,-69632,0,0,-68233,0,0,0,0,0,0,0,-69632,0,0,0,0,0,0,-69632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-69632,0,0,0,0,0,0,-69632,0,0,0,0,0,0,-69632,0,0,-55496,-69632,0,0,-69632,-56445,0]
def uRate21 : Array Int := #[0,0,0,0,0,0,-32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate22 : Array Int := #[-53123,-32643,-8642,-2498,-2498,-8642,-22628,-53123]
def uRate23 : Array Int := #[-574,19906,0,0,0,0,6144,0]
def uRate24 : Array Int := #[-574,5570,30146,0,0,43907,19331,0]
def uRate25 : Array Int := #[0,0,0,460800,460800,471040,0,0,0,450560,0,0,0,460800,454781,0,0,0,0,0,0,0,0,0,460800,0,0,0,0,0,0,460800,460800,0,0,0,0,0,0,460800,0,0,0,0,0,0,0,0,0,457328,0,0,0,460800,457603,0,0,0,0,460800,460800,471040,0,0]
def uRate26 : Array Int := #[0,0,-471040,-460800,-460800,-471040,0,0,0,-457603,0,0,0,0,-457328,0,-471040,0,0,0,0,0,0,-471040,-460800,0,0,0,0,0,0,-460800,-460800,0,0,0,0,0,0,-460800,-471040,0,0,0,0,0,0,-471040,0,-454781,0,0,0,0,-445815,0,0,0,-471040,-460800,-460800,-471040,0,0]
def uRate27 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,8192,8192,0,0,0,0,0,-6144,-14336,-14336,-6144,0,0,0,8192,-14336,0,0,-14336,8192,0,0,8192,-14336,0,0,-14336,8192,0,0,0,-6144,-14336,-14336,-6144,0,0,0,0,0,8192,8192,0,0,0,0,0,0,0,0,0,0,0]
def uRate28 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-8192,-8192,0,0,0,0,0,0,0,0,0,0,0,0,-8192,0,0,0,0,-8192,0,0,-8192,0,0,0,0,-8192,0,0,0,0,0,0,0,0,0,0,0,0,-8192,-8192,0,0,0,0,0,0,0,0,0,0,0]
def uRate29 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-20480,0,0,-20480,0,0,0,-20480,0,0,0,0,-20480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20480,0,-20480,0,0,0,0,-20480,0,0,0,-20480,0,0,-20480,0,0,0,0,0,-20480,0,0,0,0]
def uRate30 : Array Int := #[0,0,0,0,20480,0,0,0,0,33917,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30720,0,0,0,0,0,0,-20480,0,0,0,0,0,0,0,30720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30720,30720,0,0,0]
def uRate31 : Array Int := #[0,3197,15485,3197,3197,32493,3197,0]
def uRate32 : Array Int := #[0,-3197,-15485,-3197,-1149,-15485,8342,0]
def uRate33 : Array Int := #[0,0,-3197,0,0,-18157,0,0,0,-18432,0,0,0,0,-18157,0,-3197,0,0,0,0,0,0,-3197,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21629,-3197,0,0,0,0,0,0,-3197,0,-15610,0,0,0,0,-6644,0,0,0,-3197,0,-21629,-6644,0,0]
def uRate34 : Array Int := #[0,-11788,0,0,0,0,-2822,0,-11788,0,0,0,0,0,0,0,3197,0,0,0,0,0,0,3197,0,0,0,0,0,0,0,0,3197,0,0,0,0,0,0,0,3197,0,0,0,0,0,0,3197,-275,0,0,0,0,0,0,0,0,-275,0,-275,0,0,0,0]
def uRate35 : Array Int := #[0,0,-12288,-45056,-45056,-16384,0,0]
def uRate36 : Array Int := #[0,0,16384,45056,45056,28672,0,0]
def uRate37 : Array Int := #[0,0,-30720,-55296,-55296,-30720,0,0]
def uRate38 : Array Int := #[-8192,0,30720,55296,55296,30720,0,-8192]
def uRate39 : Array Int := #[0,921188,937572,0,936823,953207,946513,0,908975,0,0,0,0,0,0,0,913845,0,0,0,0,0,0,953207,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,899484,0,0,0,0,0,0,938196,883100,0,0,0,0,0,0,933326,0,883100,899484,0,898735,915119,920514,0]
def uRate40 : Array Int := #[0,-920514,-915119,0,-843439,-899484,-883100,0,-933326,0,0,0,0,0,0,0,-938196,0,0,0,0,0,0,-899484,-882775,0,0,0,0,0,0,-844063,0,0,0,0,0,0,0,0,-953207,0,0,0,0,0,0,-913845,-938321,0,0,0,0,0,0,-908975,0,-946513,-953207,0,-881527,-937572,-920289,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 8 => (-2360)*Del8.x s+2048*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[1,0,2,3],#[],#[],#[4,5,0,6],#[7,8,9],#[10,11,12],#[13,14],#[],#[15,16,17],#[],#[],#[],#[],#[18,19],#[],#[],#[20,21],#[],#[22,23]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,487424,487424,487424,487424,487424,487424,0]
def vRate2 : Array Int := #[-2173,-2173,-2173,18307,-2173,-2173,-2173,-2173]
def vRate3 : Array Int := #[-485251,-485251,-485251,-485251,-483203,-485251,-485251,-485251]
def vRate4 : Array Int := #[0,-8192,-19731,-27923,-36115,-47653,0,0]
def vRate5 : Array Int := #[0,2797,-19731,0,-36115,-47653,-55845,-67384]
def vRate6 : Array Int := #[67384,59192,47653,0,31269,19731,11539,0]
def vRate7 : Array Int := #[0,365568,365568,365568,365568,365568,365568,0]
def vRate8 : Array Int := #[0,-365568,-365568,-365568,-365568,-365568,-365568,0]
def vRate9 : Array Int := #[0,-4096,-4096,0,0,-4096,-4096,0]
def vRate10 : Array Int := #[-48690,-26112,-13824,0,0,-13824,0,-48690]
def vRate11 : Array Int := #[0,12288,0,0,0,0,10690,-9641]
def vRate12 : Array Int := #[9641,22578,0,56795,0,0,24176,0]
def vRate13 : Array Int := #[0,-121856,-121856,-121856,-121856,-121856,-121856,0]
def vRate14 : Array Int := #[117248,117248,117248,117248,117248,117248,117248,117248]
def vRate15 : Array Int := #[-432702,-406553,-388870,-382077,-382077,-388221,-399085,-432702]
def vRate16 : Array Int := #[1573,19256,0,0,0,0,8692,0]
def vRate17 : Array Int := #[1573,8367,63088,0,0,43508,18932,0]
def vRate18 : Array Int := #[0,3197,15485,3197,3197,32768,3472,0]
def vRate19 : Array Int := #[0,-3472,-15485,-3197,-3197,-15485,-3197,0]
def vRate20 : Array Int := #[0,0,-28672,-45056,-45056,-28672,0,0]
def vRate21 : Array Int := #[0,0,28672,45056,45056,28672,0,0]
def vRate22 : Array Int := #[0,-29696,-60416,-84992,-84992,-60416,-29696,0]
def vRate23 : Array Int := #[0,29696,60416,84992,84992,60416,29696,0]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16,vRate17,vRate18,vRate19,vRate20,vRate21,vRate22,vRate23]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 0 0)
 | 7=>some (.box 0 0)
 | 8=>some (.box 2360 (-2048))
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 13=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | 21=>none
 | 26=>none
 | 29=>none
 | 31=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,478208,183296,514184,391168,598016,164864,1135616,643072,699392,817027,860773,521216,521216,61440,1308672,521216,1033216,131072,1973312,405504,521216,781187,1436347,151552,6974464,138240,2235394,460800,(-9216),572416,2950469,32768,521216,521216,1973462,32768,2283121,32768,521216,1440893,321536,32768,7306376,183296,1140736,435200,521216,32768,1957614,521216,6542200,495616,454656,32768,8881152,32768,521216,1649265,521218]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2867200,1947648,1552384,1552384,1947648,2877765,0,2866551,1555581,897024,602112,602112,897024,1555856,2902341,1947648,897024,360448,131072,131072,360448,897024,1947648,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1947648,897024,360448,131072,131072,360448,897024,1948297,2888104,1558403,897024,602112,602112,897024,1567369,2878738,0,2879288,1947648,1552384,1552384,1947648,2878339,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-624),3072,0,5120,0,0,0,0,(-2),0,0,0,0,(-377432),0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,118,114,112,108,59,108,79,100,64,108,85,108,83,36,119,108,50,108,17,36,65,108,123,96,63,47,90,105,125,100,15,75,100,64,33,117,100,87,93,117,26,117,36,13,100,117,94,108,43,103,36,117,30,58,124,58,99,117,1,117,73,29,8]
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
theorem actualGap : excess rent chair income=16444 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (16444)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (16444)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
theorem joint2 : jointPage u v rent chair dom nextDom 16 (16444)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (16444)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
theorem joint4 : jointPage u v rent chair dom nextDom 32 (16444)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (16444)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
theorem joint6 : jointPage u v rent chair dom nextDom 48 (16444)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (16444)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step4
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step4
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
def dom : Cell→List Cell := rowDomain #[117,118,114,112,108,59,108,79,100,64,108,85,108,83,36,119,108,50,108,17,36,65,108,123,96,63,47,90,105,125,100,15,75,100,64,33,117,100,87,93,117,26,117,36,13,100,117,94,108,43,103,36,117,30,58,124,58,99,117,1,117,73,29,8]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[7,8,0,9,10],#[11,12,13,14,15],#[16,17,18],#[0,0,0,19],#[20,21,22],#[23,0,24],#[25,26,0,27],#[28],#[29,30,31],#[0,32,33],#[34,35],#[36,37,38],#[39,40],#[41,42],#[],#[43,44],#[45,46],#[47,48],#[],#[49,50],#[],#[51,52],#[53,54]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[17237,11776,7680,2219,-1877,0,0,0]
def uRate2 : Array Int := #[0,0,0,8021,0,-6144,-11776,-15872]
def uRate3 : Array Int := #[0,0,0,0,0,0,0,-4096]
def uRate4 : Array Int := #[-1159851,-1163947,-1169408,0,0,-1184597,-1188693,-1194155]
def uRate5 : Array Int := #[1165483,1159851,0,0,0,0,1136640,1131008]
def uRate6 : Array Int := #[34304,30208,24747,20651,0,9557,5461,0]
def uRate7 : Array Int := #[1123840,1123840,0,1123840,1124011,0,1127936,1123840]
def uRate8 : Array Int := #[-1123840,-992768,-1119915,0,0,-1119744,0,-1123840]
def uRate9 : Array Int := #[0,-4096,0,0,0,0,0,0]
def uRate10 : Array Int := #[0,0,3925,8021,4096,4096,0,0]
def uRate11 : Array Int := #[0,2560,0,0,0,0,8192,0]
def uRate12 : Array Int := #[0,10581,0,0,0,0,0,0]
def uRate13 : Array Int := #[-258560,-274944,-274944,-258560,-274944,-274944,-274944,-258560]
def uRate14 : Array Int := #[272384,272384,272384,272384,272384,272384,272384,272384]
def uRate15 : Array Int := #[0,0,0,0,0,8192,0,0]
def uRate16 : Array Int := #[0,0,0,27648,0,0,0,0,0,29013,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10240,0,0,0,0,0,0,0,0,-1877,0,0,0,0,0,0,-2048,0,6315,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate17 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6315,0,0,0,0,0,0]
def uRate18 : Array Int := #[0,-94037,0,0,0,0,-28672,0,0,0,0,0,0,0,0,-20309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18261,0,0,0,0,0,0,-18432,0,-24576,0,0,0,0,-24576,0]
def uRate19 : Array Int := #[0,0,0,2048,2048,0,0,0]
def uRate20 : Array Int := #[0,0,0,0,0,0,0,0,0,341,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17067,0,0,0,0,14336,0,0,0,0,0,0,0,0,0]
def uRate21 : Array Int := #[0,0,0,0,0,0,-9216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate22 : Array Int := #[0,-14336,0,0,0,0,-17067,0,-6144,0,0,0,0,0,0,-7851,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8875,0,-7168,0,0,0,0,3072,0]
def uRate23 : Array Int := #[0,0,-636928,-645120,-645291,-637099,0,0,0,-644779,0,0,0,0,-653312,0,-637099,0,0,0,0,0,0,-636928,-645291,0,0,0,0,0,0,-645120,-644949,0,0,0,0,0,0,-645120,-636757,0,0,0,0,0,0,-630784,0,-652459,0,0,0,0,-630784,0,0,0,-636928,-645120,-645291,-633685,0,0]
def uRate24 : Array Int := #[0,625493,637099,0,0,636928,644267,0,622592,0,0,0,0,0,0,0,636928,0,0,0,0,0,0,636757,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,636928,0,0,0,0,0,0,637099,651093,0,0,0,0,0,0,636587,0,645120,637099,0,0,636928,636587,0]
def uRate25 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57344,0,0,0,0,0,0,0,65536,0,0,0,0,0,0,0,73728,0,0,0,0,0,0,0,0,90112,0,0,0,0,0,0,0,0,73728,65536,62123,0,0,0]
def uRate26 : Array Int := #[0,32768,8192,0,0,-65536,0,0,32768,0,0,0,0,0,0,0,40960,0,0,0,0,0,0,-65536,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,81920,0,0,0,0,0,0,-24576,0,0,0,0,0,0,0,0,0,106496,81920,0,0,8192,0,0]
def uRate27 : Array Int := #[0,-90112,-114688,0,-147456,-188416,-196608,0,-90112,0,0,0,0,0,0,0,-81920,0,0,0,0,0,0,-188416,-57344,0,0,0,0,0,0,-180224,0,0,0,0,0,0,0,0,-40960,0,0,0,0,0,0,-147456,-16384,0,0,0,0,0,0,-122880,0,-16384,-40960,0,-73728,-114688,-122880,0]
def uRate28 : Array Int := #[0,-4096,-4096,-4096,-4096,-4096,-4096,0]
def uRate29 : Array Int := #[0,0,-32768,0,0,-32768,0,0,0,0,0,0,0,0,0,0,-30720,0,0,0,0,0,0,-30891,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-27477,0,0,0,0,0,0,-30891,0,-15189,0,0,0,0,0,0,0,0,-25600,0,0,-26965,0,0]
def uRate30 : Array Int := #[0,51200,0,0,0,0,4608,0,0,0,0,0,0,0,0,6485,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7168,0,0,0,0,0,0,-7168,0,8533,0,0,0,0,0,0]
def uRate31 : Array Int := #[0,-5291,0,0,0,0,3072,0,-7168,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,-2048,0,0,0,0,0,0,-1536,0]
def uRate32 : Array Int := #[0,0,0,12288,0,0,0,0]
def uRate33 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def uRate34 : Array Int := #[0,-66731,-67413,0,0,-108203,0,0,-200704,0,0,0,0,0,0,0,-75435,0,0,0,0,0,0,-75435,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-102400,0,0,0,0,0,0,-75435,0,0,0,0,0,0,0,0,0,-47104,-67413,0,0,-67413,-55125,0]
def uRate35 : Array Int := #[0,0,0,0,0,0,-20992,0,0,0,0,0,0,0,0,-2219,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5803,0]
def uRate36 : Array Int := #[0,0,-779264,-773120,-773120,-797696,0,0,0,-772779,0,0,0,0,-776021,0,-779264,0,0,0,0,0,0,-779435,-773120,0,0,0,0,0,0,-773120,-772949,0,0,0,0,0,0,-773120,-779093,0,0,0,0,0,0,-779264,0,-756053,0,0,0,0,-825173,0,0,0,-780629,-773120,-773120,-797696,0,0]
def uRate37 : Array Int := #[0,-853,0,0,0,0,20651,0,-13995,0,0,0,0,0,0,21675,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6827,0,18773,0,0,0,0,0,0]
def uRate38 : Array Int := #[0,723627,0,0,0,0,742400,0,720725,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,749227,0,0,0,0,0,0,701611,0,743253,776192,0,0,0,734720,0]
def uRate39 : Array Int := #[0,0,0,0,0,0,0,0,0,-10240,0,0,0,0,-10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate40 : Array Int := #[0,0,-10240,0,0,-10240,0,0,0,341,0,0,0,0,4096,0,-10240,0,0,0,0,0,0,-10411,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10240,0,0,0,0,0,0,-10240,0,10240,0,0,0,0,10240,0,0,0,-10240,0,0,-10240,0,0]
def uRate41 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,146432,146432,0,0,0,0,0,132096,123904,123904,132096,0,0,0,146432,123904,0,0,123904,146432,0,0,146432,123904,0,0,123904,146432,0,0,0,115712,123904,123904,115712,0,0,0,0,0,146432,146432,0,0,0,0,0,0,0,0,0,0,0]
def uRate42 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-138240,-146432,-146432,-138240,0,0,0,-138240,0,0,0,0,-138240,0,0,-146432,0,0,0,0,-146432,0,0,-146432,0,0,0,0,-146432,0,0,-138240,0,0,0,0,-138240,0,0,0,-138240,-146432,-146432,-138240,0,0,0,0,0,0,0,0,0,0]
def uRate43 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-20480,0,0,-20480,0,0,0,-20480,0,0,0,0,-20480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20480,0,0,0,0,-20480,0,0,0,-20480,0,0,-20480,0,0,0,0,0,0,0,0,0,0]
def uRate44 : Array Int := #[0,0,0,0,30549,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34645,30549,0,0,0]
def uRate45 : Array Int := #[0,0,0,0,0,0,0,0,0,341,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,17067,0,0,0,0,-2048,0,0,0,0,0,0,0,0,0]
def uRate46 : Array Int := #[0,0,-12288,0,2048,-12288,0,0,0,2048,0,0,0,0,6144,0,-12288,0,0,0,0,0,0,-12459,0,0,0,0,0,0,0,-171,0,0,0,0,0,0,0,0,-12288,0,0,0,0,0,0,-12288,0,12288,0,0,0,0,-341,0,0,0,-12288,0,2048,-12288,0,0]
def uRate47 : Array Int := #[0,0,171,0,0,-14165,0,0,0,-17920,0,0,0,0,-14165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18261,341,0,0,0,0,0,0,-3925,0,-1195,0,0,0,0,-3925,0,0,0,171,0,-18261,-3925,0,0]
def uRate48 : Array Int := #[0,-14507,0,0,0,0,-4096,0,-14507,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4267,0,0,0,0,0,0,-512,0,-4267,0,0,0,0,0,0]
def uRate49 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16384,-12288,0,0,-12288,16384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate50 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-28672,0,0,-16384,0,0,0,-28672,0,0,0,0,-28672,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-16384,0,0,0,0,-16384,0,0,0,-16384,0,0,-16384,0,0,0,0,0,0,0,0,0,0]
def uRate51 : Array Int := #[0,0,0,0,0,0,0,0,0,0,1024,-39936,-39936,1024,0,0,0,1024,0,0,0,0,1024,0,0,-39936,0,0,0,0,-39936,0,0,-39936,0,0,0,0,-39936,0,0,1024,0,0,0,0,1024,0,0,0,1024,-39936,-39936,1024,0,0,0,0,0,0,0,0,0,0]
def uRate52 : Array Int := #[0,0,0,31744,31744,0,0,0,0,0,15360,39936,39936,15360,0,0,0,15360,0,0,0,0,15360,0,0,39936,0,0,0,0,39936,0,0,39936,0,0,0,0,39936,0,0,15360,0,0,0,0,9216,0,0,0,15360,39936,39936,15360,0,0,0,0,0,31744,31744,0,0,0]
def uRate53 : Array Int := #[0,-55637,-39253,0,0,20821,0,0,-48299,0,0,0,0,0,0,0,-52907,0,0,0,0,0,0,20651,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-78507,0,0,0,0,0,0,-4949,0,0,0,0,0,0,0,-9557,0,-75435,-78677,0,0,-18603,0,0]
def uRate54 : Array Int := #[0,2219,18603,0,62293,78677,75435,0,9557,0,0,0,0,0,0,0,4949,0,0,0,0,0,0,78507,-11435,0,0,0,0,0,0,62123,0,0,0,0,0,0,0,0,-20651,0,0,0,0,0,0,52907,-37035,0,0,0,0,0,0,48299,0,-37205,-20821,0,22869,39253,55637,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40,uRate41,uRate42,uRate43,uRate44,uRate45,uRate46,uRate47,uRate48,uRate49,uRate50,uRate51,uRate52,uRate53,uRate54]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-512)*Del8.x s+0*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[7,8,0,9,10],#[0,0,11],#[],#[12,13],#[],#[],#[],#[14,0,15],#[],#[0,0,16]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,0,0,1365,1365,6827,10923,16384]
def vRate2 : Array Int := #[0,4096,9557,13653,19115,23211,0,0]
def vRate3 : Array Int := #[-5461,0,0,0,0,0,0,0]
def vRate4 : Array Int := #[-13653,-7509,-4096,0,0,9557,15019,19115]
def vRate5 : Array Int := #[0,0,0,0,0,0,0,4096]
def vRate6 : Array Int := #[-32768,-26624,-23211,0,-13653,-9557,-4096,0]
def vRate7 : Array Int := #[-341,0,0,-341,-341,0,-341,-512]
def vRate8 : Array Int := #[341,341,-3755,0,0,-3755,-171,171]
def vRate9 : Array Int := #[0,0,0,0,0,0,3925,0]
def vRate10 : Array Int := #[171,4096,4096,171,4267,4096,0,0]
def vRate11 : Array Int := #[-2560,-2560,-2560,-2560,-2560,-2560,-2560,-2560]
def vRate12 : Array Int := #[0,414720,414720,414720,414720,414720,414720,0]
def vRate13 : Array Int := #[-414720,-414720,0,-414720,-414720,-414720,-398336,-414720]
def vRate14 : Array Int := #[0,31744,31744,31744,31744,31744,31744,0]
def vRate15 : Array Int := #[0,-35840,-35840,0,0,-35840,-35840,0]
def vRate16 : Array Int := #[-4608,-4608,-4608,-4608,-4608,-4608,-4608,-4608]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12,vRate13,vRate14,vRate15,vRate16]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 512 0)
 | 7=>some (.box 0 0)
 | 8=>none
 | 9=>some (.box 0 0)
 | 10=>none
 | 11=>none
 | 13=>none
 | 17=>none
 | 19=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,480768,183296,514219,391168,1721515,164864,1166848,570368,674816,183296,970582,183296,1260032,183296,183296,183296,572416,269312,1975808,405504,183296,784555,1446912,196608,6970880,183296,183297,183296,356352,572416,2205696,32768,408576,443392,3109376,32768,2271232,32768,1254400,2074795,183296,32768,7279104,183296,1144832,407552,1009664,32768,1925632,521216,6573056,486400,409600,32768,8884736,32768,476160,2362368,1293313]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2869931,1947648,1552384,1552384,1947648,2888704,0,2867029,1552725,897024,602112,602112,897024,1556480,2897920,1947648,897024,360448,131072,131072,360448,897024,1947477,1552384,602112,131072,0,0,131072,602112,1552384,1552555,602112,131072,0,0,131072,602112,1552384,1947819,897024,360448,131072,131072,360448,897024,1947648,2895531,1569451,897024,602112,602112,897024,1566720,2881024,0,2889557,1947648,1552384,1552384,1947648,2881024,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-1),3072,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,118,118,112,114,101,109,78,103,69,116,86,114,83,68,120,114,51,109,19,41,69,115,123,103,64,52,90,110,125,100,15,76,100,69,33,117,102,103,93,117,34,117,38,13,100,117,94,109,45,103,42,117,32,67,124,60,104,117,1,117,74,31,16]
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
theorem actualGap : excess rent chair income=1201 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (1201)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (1201)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
theorem joint2 : jointPage u v rent chair dom nextDom 16 (1201)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (1201)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
theorem joint4 : jointPage u v rent chair dom nextDom 32 (1201)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (1201)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
theorem joint6 : jointPage u v rent chair dom nextDom 48 (1201)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (1201)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step5
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step5
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
def dom : Cell→List Cell := rowDomain #[117,118,118,112,114,101,109,78,103,69,116,86,114,83,68,120,114,51,109,19,41,69,115,123,103,64,52,90,110,125,100,15,76,100,69,33,117,102,103,93,117,34,117,38,13,100,117,94,109,45,103,42,117,32,67,124,60,104,117,1,117,74,31,16]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[7,8,0,9,10],#[11,12],#[13,14,15],#[0,0,0,16],#[17,18,19],#[20,0,21],#[22,23,0,24],#[0,0,25],#[26,27,28],#[29],#[30,31],#[32,33,34],#[35,36],#[0,37],#[],#[0,38],#[39,40],#[41,42],#[],#[43,44],#[],#[45,46],#[47,48]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[5461,0,-4096,-9557,0,0,0,0]
def uRate2 : Array Int := #[0,0,0,16384,12288,6827,-5461,-9557]
def uRate3 : Array Int := #[0,0,0,0,0,0,1243989,1239893]
def uRate4 : Array Int := #[-1226240,-1229995,-1235797,0,0,-1257643,-1261397,-1267200]
def uRate5 : Array Int := #[0,-12288,0,0,0,0,-42325,-47787]
def uRate6 : Array Int := #[40960,36864,31403,0,0,9557,5461,0]
def uRate7 : Array Int := #[0,0,0,0,171,0,0,0]
def uRate8 : Array Int := #[-1181867,-1181696,-1267883,0,0,-1267712,0,-1271808]
def uRate9 : Array Int := #[1271808,1267712,0,0,0,0,1271808,1271808]
def uRate10 : Array Int := #[0,0,3925,0,3925,4096,0,0]
def uRate11 : Array Int := #[0,0,0,0,0,0,8192,0]
def uRate12 : Array Int := #[-2560,-2560,0,-2560,-2560,0,0,-2560]
def uRate13 : Array Int := #[0,0,0,-20309,0,0,0,0,0,-20309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1877,0,0,0,0,0,0,-2048,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate14 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6315,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate15 : Array Int := #[0,-32085,0,0,0,0,-41131,0,0,0,0,0,0,0,0,-20480,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-24576,0,0,0,0,0,0,-24747,0,-30891,0,0,0,0,-30891,0]
def uRate16 : Array Int := #[0,0,0,0,2048,0,0,0]
def uRate17 : Array Int := #[0,0,0,0,0,0,0,0,0,6997,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10411,0,0,0,0,14336,0,0,0,0,-20309,0,0,0,0]
def uRate18 : Array Int := #[0,0,0,0,0,0,-9216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate19 : Array Int := #[0,-14336,0,0,0,0,-10411,0,0,0,0,0,0,0,0,-1195,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2219,0,-7168,0,0,0,0,3072,0]
def uRate20 : Array Int := #[0,0,0,0,0,0,0,0,0,6997,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14336,0,0,0,0,0,0,14336,0,0,0,0,0,0,0,0,0]
def uRate21 : Array Int := #[0,-22528,-8192,0,0,-8192,-32768,0,-22528,0,0,0,0,0,0,0,-8192,0,0,0,0,0,0,-8363,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8192,0,0,0,0,0,0,-8192,-32768,0,0,0,0,0,0,-15189,0,-6656,-8192,0,0,-8192,-15189,0]
def uRate22 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-34475,0,0,0,0,0,0,0,-9899,0,0,0,0,0,0,0,4949,0,0,0,0,0,0,0,0,21333,0,0,0,0,0,0,0,0,11605,0,0,0,0,0]
def uRate23 : Array Int := #[0,-106837,-124757,0,0,-154283,0,0,-67413,0,0,0,0,0,0,0,-52565,0,0,0,0,0,0,-147627,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27819,0,0,0,0,0,0,-67243,0,0,0,0,0,0,0,-42667,0,72875,34475,0,0,4949,0,0]
def uRate24 : Array Int := #[0,-24747,-42667,0,0,-72192,0,0,14677,0,0,0,0,0,0,0,29525,0,0,0,0,0,0,-65536,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,109909,0,0,0,0,0,0,14848,0,0,0,0,0,0,0,39424,0,0,116565,0,0,87040,0,0]
def uRate25 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-8192,0,0,-8192,0,0,0,-8192,0,0,0,0,-8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8192,0,0,0,0,-8192,0,0,0,-8192,0,0,-8192,0,0,0,0,0,0,0,0,0,0]
def uRate26 : Array Int := #[0,0,-5291,0,0,-5291,0,0,0,0,0,0,0,0,0,0,-3243,0,0,0,0,0,0,-3413,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate27 : Array Int := #[0,-39936,0,0,0,0,-12117,0,0,0,0,0,0,0,0,-22528,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22357,0,0,0,0,0,0,-36693,0,-20992,0,0,0,0,-29525,0]
def uRate28 : Array Int := #[0,-3243,0,0,0,0,5120,0,-5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12288,0]
def uRate29 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-9216,-9216,0,0,0,0,0,-9216,0,0,-9216,0,0,0,-9216,0,0,0,0,-9216,0,0,-9216,0,0,0,0,-9216,0,0,0,-9216,0,0,-9216,0,0,0,0,0,-9216,-9216,0,0,0,0,0,0,0,0,0,0,0]
def uRate30 : Array Int := #[0,-158720,-159573,0,0,0,0,0,-165717,0,0,0,0,0,0,0,-151552,0,0,0,0,0,0,-77653,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-77653,0,0,0,0,0,0,0,0,0,-55808,-69632,0,0,-69632,-60245,0]
def uRate31 : Array Int := #[0,0,0,0,0,0,-32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8021,0]
def uRate32 : Array Int := #[0,0,-21675,2901,2901,0,0,0,0,0,0,0,0,0,0,0,-21675,0,0,0,0,0,0,-21675,2901,0,0,0,0,0,0,2901,2901,0,0,0,0,0,0,2901,-21675,0,0,0,0,0,0,-3243,0,13312,0,0,0,0,0,0,0,0,0,2901,2901,0,0,0]
def uRate33 : Array Int := #[0,5803,0,0,0,0,20651,0,0,0,0,0,0,0,0,21675,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-171,0,18773,0,0,0,0,0,0]
def uRate34 : Array Int := #[0,-52395,0,0,0,0,-33621,0,-55296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33451,0,0,0,0,0,0,0,0,-39424,0,0,0,0,-47957,0]
def uRate35 : Array Int := #[0,0,0,0,0,0,0,0,0,6997,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate36 : Array Int := #[0,0,-10240,0,0,-10240,0,0,0,6997,0,0,0,0,4096,0,-10240,0,0,0,0,0,0,-10411,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10240,0,0,0,0,0,0,-10240,0,0,0,0,0,0,0,0,0,0,-10240,0,0,-10240,0,0]
def uRate37 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-14336,-22528,-22528,-14336,0,0,0,-14336,0,0,0,0,-14336,0,0,-22528,0,0,0,0,-22528,0,0,-22528,0,0,0,0,-22528,0,0,-14336,0,0,0,0,-14336,0,0,0,-14336,-22528,-22528,-14336,0,0,0,0,0,0,0,0,0,0]
def uRate38 : Array Int := #[0,0,-20480,0,-40960,-20480,0,0,0,0,0,0,0,0,0,0,-20480,0,0,0,0,0,0,-16555,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14336,-20480,0,0,0,0,0,0,-20480,0,0,0,0,0,0,0,0,0,0,-20480,-40960,-40960,-20480,0,0]
def uRate39 : Array Int := #[0,0,0,0,0,0,0,0,0,6997,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6144,0,0,0,0,14336,0,0,0,0,0,0,0,0,0]
def uRate40 : Array Int := #[0,0,-12288,0,2048,-12288,0,0,0,-14336,0,0,0,0,6144,0,-12288,0,0,0,0,0,0,-12459,2048,0,0,0,0,0,0,-171,0,0,0,0,0,0,0,0,-12288,0,0,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,-12288,0,0,-12288,0,0]
def uRate41 : Array Int := #[0,0,6315,0,0,0,0,0,0,-5120,0,0,0,0,-8021,0,-5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12117,0,0,0,0,0,0,0,0,0,-1707,0,0,0,0,2219,0,0,0,0,0,-12117,0,0,0]
def uRate42 : Array Int := #[0,-20651,0,0,0,0,-10240,0,-20651,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13312,0,0,0,0,0,0,0,0]
def uRate43 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12288,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate44 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,-16384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-16384,0,0,0,0,-16384,0,0,0,-16384,0,0,-16384,0,0,0,0,0,0,0,0,0,0]
def uRate45 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-40960,-40960,0,0,0,0,0,0,0,0,0,0,0,0,-40960,0,0,0,0,-40960,0,0,-40960,0,0,0,0,-40960,0,0,0,0,0,0,0,0,0,0,0,0,-40960,-40960,0,0,0,0,0,0,0,0,0,0,0]
def uRate46 : Array Int := #[0,0,0,10240,10240,0,0,0,0,0,10240,40960,40960,10240,0,0,0,16384,0,0,0,0,10240,0,0,40960,0,0,0,0,40960,0,0,40960,0,0,0,0,40960,0,0,16384,0,0,0,0,0,0,0,0,16384,40960,40960,16384,0,0,0,0,0,10240,10240,0,0,0]
def uRate47 : Array Int := #[0,-8875,0,0,0,15872,0,0,-41984,0,0,0,0,0,0,0,-53077,0,0,0,0,0,0,9045,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-111445,0,0,0,0,0,0,-49323,0,0,0,0,0,0,0,-60757,0,-134656,-118272,0,0,-102400,-93525,0]
def uRate48 : Array Int := #[0,93525,102400,0,0,118272,0,0,60757,0,0,0,0,0,0,0,49323,0,0,0,0,0,0,111445,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-9045,0,0,0,0,0,0,53077,0,0,0,0,0,0,0,41984,0,0,-15872,0,0,0,0,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40,uRate41,uRate42,uRate43,uRate44,uRate45,uRate46,uRate47,uRate48]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-512)*Del8.x s+0*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[7,8,0,9,10],#[0,11,0,12]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,0,0,-472405,-468309,-462848,-458752,-453291]
def vRate2 : Array Int := #[-9557,-5461,0,0,9557,0,0,0]
def vRate3 : Array Int := #[468309,473771,0,0,0,0,0,0]
def vRate4 : Array Int := #[-4096,1365,5461,0,0,19115,24576,28672]
def vRate5 : Array Int := #[0,0,0,0,0,0,-4096,0]
def vRate6 : Array Int := #[-32768,-27307,-23211,0,0,-9557,0,0]
def vRate7 : Array Int := #[0,6997,0,0,0,0,0,-171]
def vRate8 : Array Int := #[3925,0,-4096,0,0,-4096,-4096,-171]
def vRate9 : Array Int := #[0,0,0,0,0,0,0,-3925]
def vRate10 : Array Int := #[4096,0,8021,4096,3925,8021,0,0]
def vRate11 : Array Int := #[-537088,-537088,0,-537088,-537088,0,0,-537088]
def vRate12 : Array Int := #[534528,534528,534528,534528,534528,534528,534528,534528]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11,vRate12]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 512 0)
 | 7=>some (.box 0 0)
 | 8=>none
 | 9=>some (.box 0 0)
 | 10=>none
 | 11=>none
 | 13=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,480768,183296,47950,391168,613198,164864,1182030,155648,689998,843598,920398,155648,1302692,174080,47950,974499,47950,145408,3721550,425984,613198,805881,1461923,196608,6969678,182272,47951,460800,356352,587598,2191524,32768,408576,443392,3218254,32768,2292900,32768,1531726,1444686,307200,32768,7277902,183296,1143459,435200,1024846,32768,1936547,536398,6571854,510798,409600,32768,8883534,32768,477184,1601358,1470969]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[1202,2854919,1932466,1537202,1537202,1932466,2873693,1202,2852018,1544199,897024,602112,602112,897024,1541298,2882909,1932466,897024,360448,131072,131072,360448,897024,1932295,1537202,602112,131072,0,0,131072,602112,1537202,1537373,602112,131072,0,0,131072,602112,1537202,1932637,897024,360448,131072,131072,360448,897024,1932466,2873863,1547613,897024,602112,602112,897024,1551538,2859357,1202,2867890,1932466,1537202,1537202,1932466,2859357,1202]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-1),3072,0,0,0,0,0,0,(-1),0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := rowDomain #[117,118,118,112,114,101,109,88,103,69,116,121,114,84,68,122,114,49,109,20,80,69,118,123,103,66,53,90,111,125,100,15,103,100,81,33,117,103,103,113,117,34,117,38,46,100,117,94,109,48,103,44,117,32,81,124,81,104,117,1,117,106,31,16]
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
theorem actualGap : excess rent chair income=1201 := by decide +kernel
theorem joint0 : jointPage u v rent chair dom nextDom 0 (1201)=true := by decide +kernel
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint0
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=jointPayroll _ _ _ _ _ _ _ _ joint0
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem joint1 : jointPage u v rent chair dom nextDom 8 (1201)=true := by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint1
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=jointPayroll _ _ _ _ _ _ _ _ joint1
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
theorem joint2 : jointPage u v rent chair dom nextDom 16 (1201)=true := by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint2
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=jointPayroll _ _ _ _ _ _ _ _ joint2
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem joint3 : jointPage u v rent chair dom nextDom 24 (1201)=true := by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint3
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=jointPayroll _ _ _ _ _ _ _ _ joint3
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
theorem joint4 : jointPage u v rent chair dom nextDom 32 (1201)=true := by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint4
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=jointPayroll _ _ _ _ _ _ _ _ joint4
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem joint5 : jointPage u v rent chair dom nextDom 40 (1201)=true := by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint5
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=jointPayroll _ _ _ _ _ _ _ _ joint5
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
theorem joint6 : jointPage u v rent chair dom nextDom 48 (1201)=true := by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint6
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=jointPayroll _ _ _ _ _ _ _ _ joint6
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem joint7 : jointPage u v rent chair dom nextDom 56 (1201)=true := by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=jointEdge _ _ _ _ _ _ _ _ _ actualGap joint7
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=jointPayroll _ _ _ _ _ _ _ _ joint7
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step6
theorem advance(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
 apply enterExactNextRows q dom nextDom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact payroll0
   · exact payroll1
   · exact payroll2
   · exact payroll3
   · exact payroll4
   · exact payroll5
   · exact payroll6
   · exact payroll7
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · exact h
end Corner56Step6
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
namespace Corner56Step7
def dom : Cell→List Cell := rowDomain #[117,118,118,112,114,101,109,88,103,69,116,121,114,84,68,122,114,49,109,20,80,69,118,123,103,66,53,90,111,125,100,15,103,100,81,33,117,103,103,113,117,34,117,38,46,100,117,94,109,48,103,44,117,32,81,124,81,104,117,1,117,106,31,16]
def uBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[7,8,0,9,10],#[],#[0,11,12],#[0,0,0,13],#[14,15,16],#[17,0,18],#[19,20,0,21],#[0,22],#[23,24,25],#[26],#[27,28],#[29,30,31],#[32,33],#[34,35],#[],#[36,37],#[38,39],#[40,41],#[],#[42,43],#[],#[44,45],#[46,47]]
def uRate0 : Array Int := #[]
def uRate1 : Array Int := #[0,-4096,0,-13824,0,0,0,0]
def uRate2 : Array Int := #[0,0,0,0,0,-5221120,-5233408,-5237504]
def uRate3 : Array Int := #[0,0,0,0,0,0,4096,0]
def uRate4 : Array Int := #[-2983680,-2987776,-2993408,0,0,-3013888,-3017984,-3022080]
def uRate5 : Array Int := #[0,8218624,0,0,0,0,0,8184320]
def uRate6 : Array Int := #[38400,34304,28672,0,0,8192,4096,0]
def uRate7 : Array Int := #[0,0,0,4096,4096,0,0,0,0,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,4096,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,0,0]
def uRate8 : Array Int := #[0,18944,14848,0,0,0,0,0,18944,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6656,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,0,14848,2560,0,0,0,45056,0]
def uRate9 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-31232,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-27136,0]
def uRate10 : Array Int := #[0,0,20480,0,0,12288,0,0,0,0,0,0,0,0,0,0,14848,0,0,0,0,0,0,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,18944,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0]
def uRate11 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3727616,0,0,0,0,0,0,0,0,3719424,0,0,0,0,0,0]
def uRate12 : Array Int := #[0,-3757312,0,0,0,0,-3762944,0,0,0,0,0,0,0,0,-3746048,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3746048,0,0,0,0,0,0,-3746048,0,-3754240,0,0,0,0,-3754240,0]
def uRate13 : Array Int := #[0,68352,0,2048,2048,1024,0,0]
def uRate14 : Array Int := #[0,0,0,15360,0,0,0,0,0,19456,0,0,0,0,20224,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22784,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24576,0,0,0,0,30720,0,0,0,0,0,0,0,0,0]
def uRate15 : Array Int := #[0,0,0,0,0,0,-11264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate16 : Array Int := #[0,-30720,0,0,0,0,-24576,0,0,0,0,0,0,0,0,-13312,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8192,0,-21248,0,0,0,0,-10240,0]
def uRate17 : Array Int := #[0,0,0,2981888,2979328,0,0,0,0,2985984,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2981888,0,0,0,0,0,0,2980864,2981888,0,0,0,0,0,0,2981888,0,0,0,0,0,0,0,2997248,0,0,0,0,0,0,2997248,0,0,0,0,2981888,2981888,0,0,0]
def uRate18 : Array Int := #[0,0,-2990080,0,0,-2990080,0,0,-3005440,0,0,0,0,0,0,0,-2990080,0,0,0,0,0,0,-2990080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2989056,0,0,0,0,0,0,-2990080,0,0,0,0,0,0,0,-2994176,0,-2983680,-2987520,0,0,-2990080,-2994176,0]
def uRate19 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2816768,0,0,0,0,0,0,0,0,2831104,0,0,0,0,0,0,0,0,2818304,0,2779904,0,0,0]
def uRate20 : Array Int := #[0,95232,74240,0,0,-1536,0,0,100864,0,0,0,0,0,0,0,112640,0,0,0,0,0,0,-3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88064,0,0,0,0,0,0,-28160,0,0,0,0,0,0,0,-5632,0,110592,86016,0,0,10240,0,0]
def uRate21 : Array Int := #[0,-2833152,-2857728,0,0,-2933504,0,0,-2831104,0,0,0,0,0,0,0,-2819328,0,0,0,0,0,0,-2935552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2843904,0,0,0,0,0,0,-2960128,0,0,0,0,0,0,0,-2937600,0,0,-2845952,0,0,-2921728,0,0]
def uRate22 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-8192,-8192,-8192,-8192,0,0,0,-8192,0,0,0,0,-8192,0,0,-8192,0,0,0,0,-8192,0,0,-8192,0,0,0,0,-8192,0,0,-8192,0,0,0,0,-8192,0,0,0,-8192,-8192,-8192,-8192,0,0,0,0,0,0,0,0,0,0]
def uRate23 : Array Int := #[0,0,-1024,0,0,-3584,0,0,0,0,0,0,0,0,0,0,-2560,0,0,0,0,0,0,-3584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate24 : Array Int := #[0,-39936,0,0,0,0,-12800,0,0,0,0,0,0,0,0,-25088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-24064,0,0,0,0,0,0,-42496,0,-26624,0,0,0,0,-33792,0]
def uRate25 : Array Int := #[0,2560,0,0,0,0,8704,0,-2560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12288,0]
def uRate26 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-9216,-9216,0,0,0,0,0,-9216,0,0,-9216,0,0,0,-9216,0,0,0,0,-9216,0,0,-9216,0,0,0,0,-9216,0,0,0,-9216,0,0,-9216,0,0,0,0,0,-9216,-9216,0,0,0,0,0,0,0,0,0,0,0]
def uRate27 : Array Int := #[0,-2942976,-2942976,0,0,0,0,0,-3085312,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2937344,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2937856,0,0,0,0,0,0,0,0,0,-2922752,-2930688,0,0,-2930688,-2963456,0]
def uRate28 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2861056,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2868224,0]
def uRate29 : Array Int := #[0,0,0,1024,1024,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1024,0,0,0,0,0,0,1024,1024,0,0,0,0,0,0,1024,0,0,0,0,0,0,0,-23552,0,512,0,0,0,0,0,0,0,0,0,1024,1024,0,0,0]
def uRate30 : Array Int := #[0,11264,0,0,0,0,15872,0,0,0,0,0,0,0,0,27136,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2560,0,21504,0,0,0,0,0,0]
def uRate31 : Array Int := #[0,-53248,0,0,0,0,-31744,0,-58880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-29184,0,0,0,0,0,0,0,0,-43008,0,0,0,0,-47616,0]
def uRate32 : Array Int := #[0,0,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate33 : Array Int := #[0,0,-10240,0,0,-10240,0,0,0,-51200,0,0,0,0,-51200,0,-10240,0,0,0,0,0,0,-10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-9216,0,0,0,0,0,0,-10240,0,0,0,0,0,0,0,0,0,0,-10240,0,0,-10240,0,0]
def uRate34 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,124928,124928,0,0,0,0,0,124928,0,0,124928,0,0,0,0,124928,0,0,124928,0,0,0,0,0,124928,124928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate35 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-169984,-147456,-147456,-139264,0,0,0,-139264,0,0,0,0,-139264,0,0,-147456,0,0,0,0,-147456,0,0,-147456,0,0,0,0,-147456,0,0,-139264,0,0,0,0,-139264,0,0,0,-139264,-147456,-147456,-139264,0,0,0,0,0,0,0,0,0,0]
def uRate36 : Array Int := #[0,0,0,0,0,0,0,0,0,0,-20480,0,0,-2560,0,0,0,-2560,0,0,0,0,-2560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8192,0,0,0,0,-5632,0,0,0,-8192,0,0,-2560,0,0,0,0,0,0,0,0,0,0]
def uRate37 : Array Int := #[0,0,-17920,0,0,-12288,0,0,0,0,0,0,0,0,0,0,-14848,0,0,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-38400,-17920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5632,0,0,0,0,0]
def uRate38 : Array Int := #[0,0,0,0,0,0,0,0,0,-12288,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0]
def uRate39 : Array Int := #[0,0,-9728,0,0,-12288,0,0,0,0,0,0,0,0,-61440,0,-12288,0,0,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-12288,0,0,0,0,0,0,-12288,0,0,0,0,0,0,0,0,0,0,-12288,0,0,-12288,0,0]
def uRate40 : Array Int := #[0,0,-1536,0,0,0,0,0,0,-18432,0,0,0,0,-17664,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-22528,0,0,0,0,0,0,0,0,0,-22528,0,0,0,0,-7168,0,0,0,0,0,-62464,0,0,0]
def uRate41 : Array Int := #[0,-11264,0,0,0,0,4096,0,-11264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def uRate42 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,227328,227328,0,0,0,0,0,0,0,0,0,0,0,0,227328,0,0,0,0,227328,0,0,227328,0,0,0,0,227328,0,0,0,0,0,0,169984,0,0,0,0,0,227328,227328,0,0,0,0,0,0,0,0,0,0,0]
def uRate43 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-227328,-227328,-243712,0,0,0,0,0,0,0,0,0,0,0,-227328,0,0,0,0,-227328,0,0,-227328,0,0,0,0,-227328,0,0,-256000,0,0,0,0,-243712,0,0,0,-243712,-227328,-227328,-243712,0,0,0,0,0,0,0,0,0,0]
def uRate44 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,-40960,-40960,0,0,0,0,0,0,0,0,0,0,0,0,-40960,0,0,0,0,-40960,0,0,-40960,0,0,0,0,-40960,0,0,0,0,0,0,0,0,0,0,0,0,-40960,-40960,0,0,0,0,0,0,0,0,0,0,0]
def uRate45 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,40960,40960,0,0,0,0,10240,0,0,0,0,0,0,0,40960,0,0,0,0,40960,0,0,40960,0,0,0,0,40960,0,0,10240,0,0,0,0,0,0,0,0,10240,40960,40960,10240,0,0,0,0,0,0,0,0,0,0]
def uRate46 : Array Int := #[0,-16384,0,0,0,59392,0,0,-15104,0,0,0,0,0,0,0,-22272,0,0,0,0,0,0,62208,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23808,0,0,0,0,0,0,108288,0,0,0,0,0,0,0,101120,0,22784,26624,0,0,86016,102400,0]
def uRate47 : Array Int := #[0,-102400,-86016,0,0,-26624,0,0,-101120,0,0,0,0,0,0,0,-108288,0,0,0,0,0,0,-23808,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-62208,0,0,0,0,0,0,22272,0,0,0,0,0,0,0,15104,0,0,-59392,0,0,0,0,0]
def uVectors : Array (Array Int) := #[uRate0,uRate1,uRate2,uRate3,uRate4,uRate5,uRate6,uRate7,uRate8,uRate9,uRate10,uRate11,uRate12,uRate13,uRate14,uRate15,uRate16,uRate17,uRate18,uRate19,uRate20,uRate21,uRate22,uRate23,uRate24,uRate25,uRate26,uRate27,uRate28,uRate29,uRate30,uRate31,uRate32,uRate33,uRate34,uRate35,uRate36,uRate37,uRate38,uRate39,uRate40,uRate41,uRate42,uRate43,uRate44,uRate45,uRate46,uRate47]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-256)*Del8.x s+0*Del8.y s
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+7)^2+(Del8.y s+(-7))^2)) else 0
 | _=>vectorWage uBooks uVectors d i.val (row s) s.val
def vBooks : Array (Array Nat) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[1,2,3,4,5,0,0,6],#[],#[],#[7,0,0,8,9],#[],#[0,10,0,11]]
def vRate0 : Array Int := #[]
def vRate1 : Array Int := #[0,0,0,0,64768,0,73728,78592]
def vRate2 : Array Int := #[-50176,-46080,-41216,0,0,0,0,0]
def vRate3 : Array Int := #[0,4864,0,0,0,0,0,0]
def vRate4 : Array Int := #[-27648,-19200,-18688,0,0,-4864,0,4096]
def vRate5 : Array Int := #[0,0,0,0,0,0,-4096,0]
def vRate6 : Array Int := #[-31744,-26880,-22784,0,0,-8960,0,0]
def vRate7 : Array Int := #[0,0,17408,25600,25600,17408,0,0]
def vRate8 : Array Int := #[-2534400,-2534400,-2534400,-2534400,-2534400,-2534400,-2534400,-2534400]
def vRate9 : Array Int := #[2531840,0,0,2531840,2531840,0,0,2531840]
def vRate10 : Array Int := #[-2150400,-2150400,0,-2150400,-2150400,0,-2133248,-2150400]
def vRate11 : Array Int := #[2150400,0,2150400,0,2150400,2150400,2150400,2150400]
def vVectors : Array (Array Int) := #[vRate0,vRate1,vRate2,vRate3,vRate4,vRate5,vRate6,vRate7,vRate8,vRate9,vRate10,vRate11]
def v (d:Nat)(i s:Cell):Int:=vectorWage vBooks vVectors d i.val (col s) s.val
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 256 0)
 | 7=>some (.box 0 0)
 | 8=>none
 | 9=>some (.box 0 0)
 | 11=>none
 | 13=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,479488,183296,2112768,391168,2154496,182272,2721024,155648,2242560,5362688,0,155648,2839808,174080,0,2509824,2124800,270336,7266304,423424,0,2332672,2992640,423936,6972672,182272,0,460800,348160,2124800,0,32768,408576,443392,14545920,32768,3815680,32768,0,0,182272,32768,7277312,183296,2693120,443392,4712448,32768,3485440,4605440,6573056,2048000,182272,32768,8882944,32768,477184,3136000,0]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,1319424,397824,0,0,395264,1340928,0,1313792,4096,897024,602112,602112,897024,4864,1352192,395264,897024,360448,131072,131072,360448,897024,395264,0,602112,131072,0,0,131072,602112,0,0,602112,131072,0,0,131072,602112,0,396288,897024,360448,131072,131072,360448,897024,396288,1343488,9216,897024,602112,602112,897024,15360,1325056,0,1335552,397824,0,0,395264,1325056,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,19968,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem finalSalary0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=by decide +kernel
theorem finalBank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem finalSalary1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=by decide +kernel
theorem finalBank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem finalSalary2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=by decide +kernel
theorem finalBank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem finalSalary3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=by decide +kernel
theorem finalBank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem finalSalary4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=by decide +kernel
theorem finalBank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem finalSalary5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=by decide +kernel
theorem finalBank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem finalSalary6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=by decide +kernel
theorem finalBank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem finalSalary7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=by decide +kernel
theorem finalBank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
theorem finalCash : (∑i,rent i)+(∑s,chair s)<(4*64)*550472+(∑d∈Icc 1 32,income d):=by decide +kernel
theorem close(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply financeNarrow q dom fit u v rent chair income mode
 · intro t;fin_cases t
   · exact finalSalary0
   · exact finalSalary1
   · exact finalSalary2
   · exact finalSalary3
   · exact finalSalary4
   · exact finalSalary5
   · exact finalSalary6
   · exact finalSalary7
 · intro t;fin_cases t
   · exact finalBank0
   · exact finalBank1
   · exact finalBank2
   · exact finalBank3
   · exact finalBank4
   · exact finalBank5
   · exact finalBank6
   · exact finalBank7
 · exact finalCash
end Corner56Step7
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
section
open Finset
namespace DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
open DelacortePhysicalChannels ActualLocalDual
theorem input40:∀i s:Cell,(i=59 ↔ s=0)→(i=29 ↔ s=63)→(i=47 ↔ s=7)→(i=39 ↔ s=56)→s∈Corner40Step1.dom i:=by decide +kernel
theorem trueRaw40(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(hc:q 39=56):Del8.original q≤550468:=by
 by_contra! hi
 have start:∀i,q i∈Corner40Step1.dom i:=by
  intro i; apply input40
  · exact ⟨fun h=>(congrArg q h).trans h60, fun h=>q.injective (h.trans h60.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h30, fun h=>q.injective (h.trans h30.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h48, fun h=>q.injective (h.trans h48.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans hc, fun h=>q.injective (h.trans hc.symm)⟩
 exact (not_le_of_gt hi) (Corner40Step1.close q start)
theorem input54:∀i s:Cell,(i=59 ↔ s=0)→(i=29 ↔ s=63)→(i=47 ↔ s=7)→(i=53 ↔ s=56)→s∈Corner54Step1.dom i:=by decide +kernel
theorem trueRaw54(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(hc:q 53=56):Del8.original q≤550468:=by
 by_contra! hi
 have start:∀i,q i∈Corner54Step1.dom i:=by
  intro i; apply input54
  · exact ⟨fun h=>(congrArg q h).trans h60, fun h=>q.injective (h.trans h60.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h30, fun h=>q.injective (h.trans h30.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h48, fun h=>q.injective (h.trans h48.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans hc, fun h=>q.injective (h.trans hc.symm)⟩
 exact (not_le_of_gt hi) (Corner54Step1.close q start)
theorem input56:∀i s:Cell,(i=59 ↔ s=0)→(i=29 ↔ s=63)→(i=47 ↔ s=7)→(i=55 ↔ s=56)→s∈Corner56Step1.dom i:=by decide +kernel
theorem trueRaw56(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(hc:q 55=56):Del8.original q≤550468:=by
 by_contra! hi
 have start:∀i,q i∈Corner56Step1.dom i:=by
  intro i; apply input56
  · exact ⟨fun h=>(congrArg q h).trans h60, fun h=>q.injective (h.trans h60.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h30, fun h=>q.injective (h.trans h30.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans h48, fun h=>q.injective (h.trans h48.symm)⟩
  · exact ⟨fun h=>(congrArg q h).trans hc, fun h=>q.injective (h.trans hc.symm)⟩
 have s1:=Corner56Step1.advance q start hi
 have s2:=Corner56Step2.advance q s1 hi
 have s3:=Corner56Step3.advance q s2 hi
 have s4:=Corner56Step4.advance q s3 hi
 have s5:=Corner56Step5.advance q s4 hi
 have s6:=Corner56Step6.advance q s5 hi
 exact (not_le_of_gt hi) (Corner56Step7.close q s6)
theorem originalThree(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(other:q 39=56 ∨ q 53=56 ∨ q 55=56):Del8.original q≤550468:=by
 rcases other with h|h|h
 · exact trueRaw40 q h60 h30 h48 h
 · exact trueRaw54 q h60 h30 h48 h
 · exact trueRaw56 q h60 h30 h48 h
end DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative
end
end ThreeClosedDelacorteCornerFamilies
open Finset
open scoped BigOperators
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro q h60 h30 h48 others
  exact ThreeClosedDelacorteCornerFamilies.DelacortePhysicalChannels.SingleSheet.PriceByActualAxis.UnrestrictedAlternative.originalThree q h60 h30 h48 others
