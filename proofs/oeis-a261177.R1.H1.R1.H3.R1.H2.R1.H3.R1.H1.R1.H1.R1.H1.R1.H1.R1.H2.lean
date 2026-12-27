import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! In the registered 978-pair ordered arena, tile 36 on a high board lies at seat 48 or 62.
Twelve independent physical tariffs dismiss the four unwanted chairs. The 978-pair hypothesis is not proved in this file. Original marked order and confinement reduction: @damred. Registered fourth-corner split: @sbkoth; centered divisor formulation: @thehalvo. Earlier computational Delacorte work: Pavlovsky. -/
namespace WholeLandmarkOnTheActualGrid1
section
open Finset
open scoped BigOperators
namespace Landmarks
/-- On the registered arena, a high ordered board has only two possible chairs for tile 36. -/
def H2 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 31 < q 63 → 550468 < score q → q 35=48 ∨ q 35=62

end Landmarks
end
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
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
abbrev Menu := Cell→List Cell
structure OriginalPost where
  den : Int
  wage : Del8.Wage
  col : Cell→Int
  base : Nat→Int
inductive March where
  | dead (i:Cell)
  | mark (cut:Nat→Option Int) (next:March)
  | split (i:Cell) (each:Cell→March)
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet
open Grid
namespace Entry52
abbrev Cascade := List (Cell × Cell)
def candidates : List Cell := List.ofFn fun i:Cell=>i
theorem candid (i:Cell) : i∈candidates := List.mem_ofFn.mpr ⟨i,rfl⟩
end Entry52
end Grid.Sheet
end
section
namespace Grid.Sheet.Entry52
open Grid
end Grid.Sheet.Entry52
end
namespace Grid.Sheet.Entry52
def literalOrders:Cascade := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
end Grid.Sheet.Entry52
section
namespace ActualEightGridRoomGeometry
open Grid.Sheet.Entry52
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def baseRows : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
def base (i s:Cell):Bool:=((baseRows[i.val]?).getD 0).testBit s.val
def physical (pins:List (Cell×Cell))(i s:Cell):Bool:=
 base i s && pins.all (fun e => decide ((i=e.1) ↔ (s=e.2)))
def ranked (pins:List (Cell×Cell))(i s:Cell):Bool:=
 physical pins i s && (if i=31 then (List.finRange 64).any (fun u=>physical pins 63 u && decide (s<u))
 else if i=63 then (List.finRange 64).any (fun u=>physical pins 31 u && decide (u<s)) else true)
theorem placementRemains (q:Board)(b:∀i,base i (q i)=true)(pins:List (Cell×Cell))
 (atPlace:∀e∈pins,q e.1=e.2)(i:Cell):physical pins i (q i)=true:=by
 apply Bool.and_eq_true_iff.mpr
 refine ⟨b i,List.all_eq_true.mpr ?_⟩
 intro e he
 exact decide_eq_true (show (i=e.1) ↔ (q i=e.2) from ⟨fun h=>h ▸ atPlace e he,fun h=>q.injective (h.trans (atPlace e he).symm)⟩)
theorem canonicalPairPreserves (q:Board)(b:∀i,base i (q i)=true)(pins:List (Cell×Cell))
 (atPlace:∀e∈pins,q e.1=e.2)(rank:q 31<q 63)(i:Cell):ranked pins i (q i)=true:=by
 unfold ranked
 apply Bool.and_eq_true_iff.mpr
 refine ⟨placementRemains q b pins atPlace i,?_⟩
 split
 · rename_i h;subst i
   exact List.any_eq_true.mpr ⟨q 63, List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨placementRemains q b pins atPlace 63,decide_eq_true rank⟩⟩
 · split
   · rename_i h;subst i
     exact List.any_eq_true.mpr ⟨q 31,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨placementRemains q b pins atPlace 31,decide_eq_true rank⟩⟩
   · rfl
end ActualEightGridRoomGeometry
end
section
open Finset
namespace Grid.Sheet.ActualLocalDual
open Grid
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
end Grid.Sheet.ActualLocalDual
open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid
def read (a : Array Int) (z : Nat) : Int := a[z]?.getD 0
def tabulate (N : Nat) (f : Nat → Int) : Array Int := Array.ofFn (fun z : Fin (N+1) => f z.val)
theorem tabulate_at (N z : Nat) (hz : z ≤ N) (f : Nat → Int) : read (tabulate N f) z = f z := by
 have hit : z < N+1 := by omega
 simp [read, tabulate, hit]
theorem axis_small (b : Bool) (s : Cell) : axis b s ≤ 7 := by
 have h := s.isLt
 cases b <;> simp only [axis, Bool.false_eq_true, if_false, if_true, row, col] <;> omega
end Grid.Sheet.PriceByActualAxis
open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid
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
end Grid.Sheet.PriceByActualAxis


open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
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
end Grid.Sheet.PriceByActualAxis
open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
def originalTwelveChairTypes : Array (List Cell) := #[[0],[1],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,57,58,61],[1,2,5,6,8,15,16,23,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,23,40,47,55,58],[1,2,5,6,8,15,16,23,40,47,55,58,61],[1,2,5,6,8,15,16,23,40,47,58,61],[1,2,5,6,8,15,16,23,40,47,58,61,62],[1,2,5,6,8,15,16,40,47,48,57,58,61,62],[1,2,5,6,8,15,16,40,47,55,58,61],[1,2,5,6,8,15,16,40,47,58,61,62],[1,2,5,6,8,16,23,40,47,48,55,57,58,61],[1,2,5,6,8,16,23,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,23,40,47,55,58],[1,2,5,6,8,16,23,40,47,55,58,61],[1,2,5,6,8,16,23,40,47,55,58,61,62],[1,2,5,6,8,16,23,40,47,58,61],[1,2,5,6,8,16,23,40,47,58,61,62],[1,2,5,6,8,16,40,47,48,55,57,58,61,62],[1,2,5,6,8,16,40,47,55,58,61],[1,2,5,6,8,16,40,47,55,58,61,62],[1,2,5,6,8,16,40,47,58,61,62],[1,2,5,6,15,16,23,40,47,55,58,61],[1,2,5,6,15,16,23,40,47,55,58,61,62],[1,2,5,6,15,16,40,47,55,58,61,62],[1,2,5,6,15,23,47],[1,2,5,6,15,23,47,55],[1,2,5,6,23,47],[1,2,5,6,23,47,55],[1,2,5,8,15,16,23,40,47,48,55,57,58,61],[1,2,5,8,15,16,23,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,23,40,47,55,58,61],[1,2,5,8,15,16,23,40,47,55,58,61,62],[1,2,5,8,15,16,40,47,48,55,57,58,61,62],[1,2,5,8,15,16,40,47,55,58,61,62],[1,2,5,15,23,47,55],[1,6,8],[1,6,8,15,48,57,62],[1,6,8,15,55],[1,6,8,15,62],[1,6,8,48,55,57,62],[1,6,8,62],[1,6,15,55,62],[1,8,15,48,55,57,62],[1,8,15,55,62],[2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,31,39,47,54],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,5,6,8,15,16,23,40,47,48,57,58,61,62],[2,5,6,8,15,16,23,40,47,55,58,61],[2,5,6,8,15,16,23,40,47,55,58,61,62],[2,5,6,8,15,16,23,40,47,58,61,62],[2,5,6,8,15,16,40,47,55,58,61,62],[2,5,6,8,16,23,40,47,48,55,57,58,61,62],[2,5,6,8,16,23,40,47,55,58,61],[2,5,6,8,16,23,40,47,55,58,61,62],[2,5,6,8,16,23,40,47,58,61,62],[2,5,6,15,16,23,40,47,55,58,61,62],[2,5,6,15,23,47,55],[2,5,8,15,16,23,40,47,48,55,57,58,61,62],[2,5,8,15,16,23,40,47,55,58,61],[2,5,8,15,16,23,40,47,55,58,61,62],[2,5,8,15,16,40,47,55,58,61,62],[2,5,9,14,16,23,40,47,49,54,58,61],[2,5,15,23,47,55],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,23,24,31,39,54,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[5,6,8,15,16,23,40,47,55,58,61,62],[5,8,15,16,23,40,47,55,58,61,62],[5,15,23,40,47,57,58,61],[5,15,23,40,47,58,61],[5,23,40,47,57,58,61],[5,23,40,47,58,61],[6],[6,15,48,57,62],[6,15,55],[6,15,55,62],[6,15,62],[6,48,55,57,62],[6,55],[6,62],[7],[8],[8,15,55,62],[9,16,24,32,40,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[15],[15,48,55,57,62],[15,55,62],[18,19,20,21,26,29,34,37,42,43,44,45],[19,20,26,27,28],[20,26,27,28,29],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[34,35,36,37,43],[35,36,37,43,44],[48],[48,57],[55],[56],[57],[62],[63]]
def trueAllowedChairs (owners:Array Nat)(i:Cell):List Cell := originalTwelveChairTypes[owners[i.val]?.getD 0]?.getD []
end Grid.Sheet.PriceByActualAxis
open Finset
namespace OriginalNumberedCubeTwelvePhysicalGates
open ActualEightGridRoomGeometry
open Grid.Sheet.PriceByActualAxis
def key (j:Nat):Array Nat:=match j with
 | 0=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,80,50,76,99,114,72,48,67,35,96,119,96,31,71,97,76,84,106,73,71,102,107,116,108,49,32,96,109,92,100,51,71,49,110,45,76,45,75,77,111,0,112,77,37,63]
 | 1=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,82,50,76,99,114,72,48,67,20,96,119,96,13,71,97,76,101,106,73,71,89,107,116,108,49,14,96,109,92,100,51,71,49,110,42,76,42,75,77,111,0,112,77,30,57]
 | 2=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,80,50,76,99,114,72,48,67,10,96,119,96,4,71,97,76,115,106,73,71,85,107,116,108,49,5,96,109,92,100,51,71,49,110,39,76,39,75,77,111,0,112,77,27,52]
 | 3=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,47,99,81,50,76,99,113,72,48,67,66,96,119,96,64,71,97,76,117,106,73,71,103,107,116,108,49,65,96,109,92,100,51,71,49,110,1,76,84,75,77,111,0,112,77,68,79]
 | 4=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,47,99,81,50,76,99,113,72,48,67,56,96,119,96,53,71,97,76,117,106,73,71,87,107,116,108,49,54,96,109,92,100,51,71,49,110,1,76,94,75,77,111,0,112,77,62,78]
 | 5=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,36,96,119,96,33,71,97,76,117,106,73,71,103,107,116,108,49,34,96,109,92,100,51,71,49,110,84,76,46,75,77,111,0,112,77,37,65]
 | 6=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,3,99,81,50,76,99,113,72,48,67,26,96,119,96,24,71,97,76,117,106,73,71,87,107,116,108,49,25,96,109,92,100,51,71,49,110,93,76,44,75,77,111,0,112,77,28,61]
 | 7=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,23,96,119,96,18,71,97,76,117,106,73,71,91,107,116,108,49,19,96,109,92,100,51,71,49,110,101,76,115,75,77,111,0,112,77,29,60]
 | 8=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,21,96,119,96,15,71,97,76,117,106,73,71,118,107,116,108,49,16,96,109,92,100,51,71,49,110,101,76,38,75,77,111,0,112,77,30,58]
 | 9=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,22,96,119,96,16,71,97,76,117,106,73,71,90,107,116,108,49,17,96,109,92,100,51,71,49,110,101,76,43,75,77,111,0,112,77,30,59]
 | 10=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,12,96,119,96,8,71,97,76,117,106,73,71,88,107,116,108,49,9,96,109,92,100,51,71,49,110,115,76,41,75,77,111,0,112,77,27,55]
 | 11=>#[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,11,96,119,96,6,71,97,76,117,106,73,71,86,107,116,108,49,7,96,109,92,100,51,71,49,110,118,76,40,75,77,111,0,112,77,28,53]
 | _=>#[]
def permitted (j:Nat):Cell→List Cell:=trueAllowedChairs (key j)
def placed : Nat→List (Cell×Cell)
 | 0=>[(35,6)]
 | 1=>[(35,15)]
 | 2=>[(35,55)]
 | 3=>[(35,57),(23,48),(53,1),(55,6)]
 | 4=>[(35,57),(23,48),(53,1)]
 | 5=>[(35,57),(23,48),(53,6)]
 | 6=>[(35,57),(23,48),(53,8)]
 | 7=>[(35,57),(23,48),(53,15),(55,55)]
 | 8=>[(35,57),(23,48),(53,15),(39,62)]
 | 9=>[(35,57),(23,48),(53,15)]
 | 10=>[(35,57),(23,48),(53,55)]
 | 11=>[(35,57),(23,48),(53,62)]
 | _=>[]
def excluded : Nat→List (Cell×Cell)
 | 0=>[]
 | 1=>[]
 | 2=>[]
 | 3=>[]
 | 4=>[(55,6)]
 | 5=>[]
 | 6=>[]
 | 7=>[]
 | 8=>[(55,55)]
 | 9=>[(55,55),(39,62)]
 | 10=>[]
 | 11=>[]
 | _=>[]
def notAt (xs:List (Cell×Cell))(i s:Cell):Bool:=xs.all (fun e=>decide (i=e.1 → s≠e.2))
def realInclusion (j:Nat)(i:Cell):Bool:=(List.finRange 64).all (fun s=>decide (ranked (placed j) i s=true → notAt (excluded j) i s=true → s∈permitted j i))
theorem placesFit (q:Board)(baseFit:∀i,base i (q i)=true)(ord:q 31<q 63)(j:Nat)
 (pos:∀e∈placed j,q e.1=e.2)(neg:∀e∈excluded j,q e.1≠e.2)(inc:∀i,realInclusion j i=true)(i:Cell):q i∈permitted j i:=by
 have a:=canonicalPairPreserves q baseFit (placed j) pos ord i
 have b:notAt (excluded j) i (q i)=true:=by
  apply List.all_eq_true.mpr
  intro e mem
  apply decide_eq_true
  intro h;subst i;exact neg e mem
 exact (of_decide_eq_true (List.all_eq_true.mp (inc i) (q i) (List.mem_finRange _))) a b
theorem originalFinite0: ∀ i:Cell, realInclusion 0 i=true := by decide +kernel
theorem originalFinite1: ∀ i:Cell, realInclusion 1 i=true := by decide +kernel
theorem originalFinite2: ∀ i:Cell, realInclusion 2 i=true := by decide +kernel
theorem originalFinite3: ∀ i:Cell, realInclusion 3 i=true := by decide +kernel
theorem originalFinite4: ∀ i:Cell, realInclusion 4 i=true := by decide +kernel
theorem originalFinite5: ∀ i:Cell, realInclusion 5 i=true := by decide +kernel
theorem originalFinite6: ∀ i:Cell, realInclusion 6 i=true := by decide +kernel
theorem originalFinite7: ∀ i:Cell, realInclusion 7 i=true := by decide +kernel
theorem originalFinite8: ∀ i:Cell, realInclusion 8 i=true := by decide +kernel
theorem originalFinite9: ∀ i:Cell, realInclusion 9 i=true := by decide +kernel
theorem originalFinite10: ∀ i:Cell, realInclusion 10 i=true := by decide +kernel
theorem originalFinite11: ∀ i:Cell, realInclusion 11 i=true := by decide +kernel
theorem seat36 (s:Cell)(h:base 35 s=true):s=6 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=57 ∨ s=62:=by
 have whole:∀s:Cell,base 35 s=true → s=6 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=57 ∨ s=62:=by decide +kernel
 exact whole s h
theorem seat24 (s:Cell)(h:base 23 s=true):s=48 ∨ s=57:=by
 have whole:∀s:Cell,base 23 s=true → s=48 ∨ s=57:=by decide +kernel
 exact whole s h
theorem seat54 (s:Cell)(h:base 53 s=true):s=1 ∨ s=6 ∨ s=8 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=57 ∨ s=62:=by
 have whole:∀s:Cell,base 53 s=true → s=1 ∨ s=6 ∨ s=8 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=57 ∨ s=62:=by decide +kernel
 exact whole s h

theorem whereThirtySix (q:Board)(b:∀i,base i (q i)=true)(rank:q 31<q 63)
 (bad:∀j:Fin 12,(∀i,q i∈permitted j.val i)→False):q 35=48 ∨ q 35=62:=by
 have chosen (j:Fin 12)(pos:∀e∈placed j.val,q e.1=e.2)(neg:∀e∈excluded j.val,q e.1≠e.2):False:=by
  apply bad j;apply placesFit q b rank j.val pos neg;fin_cases j
  · exact originalFinite0
  · exact originalFinite1
  · exact originalFinite2
  · exact originalFinite3
  · exact originalFinite4
  · exact originalFinite5
  · exact originalFinite6
  · exact originalFinite7
  · exact originalFinite8
  · exact originalFinite9
  · exact originalFinite10
  · exact originalFinite11
 rcases seat36 (q 35) (b 35) with h|h|h|h|h|h
 · exact (chosen 0 (by intro e mem; change e ∈ [(35,6)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl; exact h) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
 · exact (chosen 1 (by intro e mem; change e ∈ [(35,15)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl; exact h) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
 · exact Or.inl h
 · exact (chosen 2 (by intro e mem; change e ∈ [(35,55)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl; exact h) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
 · have h24:q 23=48:=by
    rcases seat24 (q 23) (b 23) with a|a
    · exact a
    · have eq: (23:Cell)=35:=q.injective (a.trans h.symm)
      exact ((by decide : (23:Cell)≠35) eq).elim
   have n48:q 53≠48:=by
    intro x;exact (by decide : (53:Cell)≠23) (q.injective (x.trans h24.symm))
   have n57:q 53≠57:=by
    intro x;exact (by decide : (53:Cell)≠35) (q.injective (x.trans h.symm))
   rcases seat54 (q 53) (b 53) with t|t|t|t|t|t|t|t
   · by_cases s:q 55=6
     · exact (chosen 3 (by intro e mem; change e ∈ [(35,57),(23,48),(53,1),(55,6)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl | rfl <;> first | exact h | exact h24 | exact t | exact s) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
     · exact (chosen 4 (by intro e mem; change e ∈ [(35,57),(23,48),(53,1)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; change e ∈ [(55,6)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl; exact s)).elim
   · exact (chosen 5 (by intro e mem; change e ∈ [(35,57),(23,48),(53,6)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
   · exact (chosen 6 (by intro e mem; change e ∈ [(35,57),(23,48),(53,8)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
   · by_cases s:q 55=55
     · exact (chosen 7 (by intro e mem; change e ∈ [(35,57),(23,48),(53,15),(55,55)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl | rfl <;> first | exact h | exact h24 | exact t | exact s) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
     · by_cases z:q 39=62
       · exact (chosen 8 (by intro e mem; change e ∈ [(35,57),(23,48),(53,15),(39,62)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl | rfl <;> first | exact h | exact h24 | exact t | exact z) (by intro e mem; change e ∈ [(55,55)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl; exact s)).elim
       · exact (chosen 9 (by intro e mem; change e ∈ [(35,57),(23,48),(53,15)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; change e ∈ [(55,55),(39,62)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl <;> first | exact s | exact z)).elim
   · exact (n48 t).elim
   · exact (chosen 10 (by intro e mem; change e ∈ [(35,57),(23,48),(53,55)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
   · exact (n57 t).elim
   · exact (chosen 11 (by intro e mem; change e ∈ [(35,57),(23,48),(53,62)] at mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl | rfl | rfl <;> first | exact h | exact h24 | exact t) (by intro e mem; exact (List.not_mem_nil mem).elim)).elim
 · exact Or.inr h
end OriginalNumberedCubeTwelvePhysicalGates

namespace Grid.Sheet.PriceByActualAxis.Packed12
open Grid Grid.Sheet.ActualLocalDual
def chairOrdinalPool : Array (Array Nat) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,2,3,4,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,8,9,0,0,0,0,0,0,10,11,0,0,0,0,0,0,12,13,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,15,16,17,18,0,0],#[0,0,1,0,0,2,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,13,0,0,14,0,0],#[0,0,1,0,0,2,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,13,0,0,14,15,0],#[0,0,1,0,0,2,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,8,9,0,0,0,0,0,0,10,0,11,12,0,0,13,14,0],#[0,0,1,0,0,2,3,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,5,0,6,0,0,0,0,7,0],#[0,0,0,1,2,3,0,0,0,4,5,0,0,6,7,0,8,9,0,0,0,0,10,11,12,0,0,0,0,0,0,13,14,0,0,0,0,0,0,15,16,17,0,0,0,0,18,19,0,20,21,0,0,22,23,0,0,0,24,25,26,27,0,0],#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,6,0,0,0,0,0,0,7,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,12,0,0,0,0,0,0,13,0,14,0,0,0,0,15,0,0,0,16,17,18,19,0,0],#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,9,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0],#[0,0,0,1,2,3,0,0,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,6,7,0,0,0,0,0,0,8,9,0,0,0,0,0,0,10,11,0,0,0,0,0,0,12,0,0,0,0,0,0,13,0,0,0,14,15,16,17,0,0],#[0,0,0,0,0,1,2,0,3,0,0,0,0,0,0,4,5,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,8,9,0,0,0,0,0,0,10,0,11,12,0,0,13,14,0],#[0,0,0,0,0,1,0,0,0,2,0,0,0,0,3,0,4,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,7,0,8,0,0,0,0,9,0,0,0,10,0,0,11,0,0],#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,6,7,0,0,0,0,0,0,8,0,9,0,0,0,0,10,0,0,0,11,12,13,14,0,0],#[0,0,0,0,1,2,0,0,0,3,0,0,0,0,4,0,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,10,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,4,5,6,7,0,0,8,0,0,0,0,9,0,10,11,0,0,0,0,12,13,14,15,0,0,0,0,16,17,0,18,0,0,0,0,19,0,0,20,21,22,23,24,25,0,0,0,0,26,27,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,4,5,6,0,0,0,7,0,0,0,0,8,0,9,10,0,0,0,0,11,12,13,14,0,0,0,0,15,16,0,17,0,0,0,0,18,0,0,0,19,20,21,22,23,0,0,0,0,24,25,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,4,5,6,0,0,0,7,0,0,0,0,8,0,9,10,0,0,0,0,11,12,13,14,0,0,0,0,15,16,0,17,0,0,0,0,18,0,0,0,19,20,21,22,0,0,0,0,0,23,24,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,4,5,6,0,0,0,7,0,0,0,0,8,0,9,10,0,0,0,0,11,0,12,13,0,0,0,0,14,0,0,15,0,0,0,0,16,0,0,0,17,18,19,20,0,0,0,0,0,21,22,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,0,0,0,0,0,9,10,11,0,0,0,0,0,12,13,0,14,0,0,0,0,15,0,0,16,17,0,0,18,19,0,0,0,0,20,21,0,0,0],#[0,0,0,0,1,0,0,0,0,2,3,0,0,4,5,0,0,6,0,0,0,0,7,0,8,0,0,0,0,0,0,9,10,0,0,0,0,0,0,11,0,12,0,0,0,0,13,0,0,14,15,0,0,16,17,0,0,0,0,18,19,0,0,0],#[0,0,0,0,1,0,0,0,0,0,2,3,4,5,0,0,0,6,0,0,0,0,7,0,8,9,0,0,0,0,10,11,12,13,0,0,0,0,14,15,0,16,0,0,0,0,17,0,0,0,18,19,20,21,0,0,0,0,0,22,23,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,5,6,0,0,7,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,3,0,4,0,0,0,0,5,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,5,0,0,0,0,6,0,0,0,7,8,9,10,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,5,0,0,6,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,12,13,0,0,14,15,0,0,0,16,17,18,19,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,4,0,0,0,0,5,0,0,6,0,0,0,0,7,0,0,8,0,0,0,0,9,0,0,10,0,0,0,0,11,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,3,4,5,0,0,0,6,7,0,0,8,9,0,0,10,11,0,0,12,13,0,0,0,14,15,16,17,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,3,4,5,0,0,0,6,7,0,0,8,9,0,0,10,11,0,0,12,13,0,0,0,14,15,16,17,0,0,0,0,0,18,19,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,5,6,0,0,7,8,0,0,9,10,0,0,11,12,0,0,0,13,14,15,16,0,0,0,0,0,17,18,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,5,0,0,0,0,6,0,0,7,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def originalGeometryRows : Array Nat := #[32,31,29,26,29,15,28,20,18,20,29,13,29,14,8,25,29,1,29,22,9,20,29,40,16,7,12,4,26,42,26,2,15,27,20,23,33,17,15,23,34,41,35,8,3,26,36,24,30,10,15,8,37,6,20,6,19,21,38,0,39,21,5,11]
def chairIndex (i s:Cell):Nat:=((chairOrdinalPool[originalGeometryRows[i.val]?.getD 0]?.getD #[])[s.val]?).getD 0
inductive Law where
 | silent
 | tangent (x y:Int)
 | solitary (tile:Nat)(k x y:Int)
 | donor (byAxis:Bool)(profiles:Array (Nat×Nat))
def lookupWage (pool:Array (Array Int))(p s:Nat):Int:=(pool[p]?.getD #[])[s]?.getD 0
def remun (rules:Array Law)(pool:Array (Array Int))(vert:Bool)(d:Nat)(i s:Cell):Int:=
 match rules[d]?.getD .silent with
 | .silent=>0
 | .tangent x y=>if vert then 0 else -x*Del8.x s-y*Del8.y s
 | .solitary tile k x y=>if !vert && decide (i.val=tile) then -(k*((Del8.x s+x)^2+(Del8.y s+y)^2)) else 0
 | .donor byAxis ids=>
   let uv:Nat×Nat:=(ids[i.val/d]?).getD (0,0)
   if vert then if byAxis then lookupWage pool uv.2 (col s) else 0
   else lookupWage pool uv.1 (if byAxis then row s else chairIndex i s)
def instructions (rules:Array Law)(d:Nat):Option ActualInvoice:=
 if d=1 then some .zero else
 match rules[d]?.getD .silent with
 | .tangent x y=>some (.box x y)
 | .donor true _=>none
 | _=>some .small
end Grid.Sheet.PriceByActualAxis.Packed12

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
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
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case0
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,80,50,76,99,114,72,48,67,35,96,119,96,31,71,97,76,84,106,73,71,102,107,116,108,49,32,96,109,92,100,51,71,49,110,45,76,45,75,77,111,0,112,77,37,63]
def trueWalletPage0:Array (Array Int):=#[#[],#[(-15734),(-5494),(-3068),2048,(-510),(-3068),(-5494),6794],#[(-1896448),(-1940484),(-1938058),(-1923722),(-1935631),(-1938058),(-1940484),0],#[(-7172),(-9730),(-12288),0,5494,5494,0,3068],#[1940484,1944202,1946628,1945337,1942910,1940484,0,1941677],#[1400,(-1158),11130,0,0,20490,17932,17932],#[4853,2426,6045,0,0,4853,2426,0],#[0,5116,17404,0,0,24099,18712,24206]]
def trueWalletPage1:Array (Array Int):=#[#[2426,0,3899,0,0,5363,0,(-2426)],#[(-16532),(-19090),0,0,0,0,2048,0],#[0,2706,0,0,0,0,(-2426),0],#[(-19090),(-6802),(-683),0,0,2048,0,0],#[0,(-3962),(-1256),0,0,(-1536),0,(-6389)],#[(-2143129),(-2144495),(-2111727),(-2144495),(-2144495),(-2111727),(-2141764),(-2143129)],#[(-5905),(-5905),(-8176),(-7271),(-7271),(-9541),(-9541),(-13637)],#[27767,27767,(-822),0,0,(-2731),0,0]]
def trueWalletPage2:Array (Array Int):=#[#[19583,7731,3635,0,0,2270,0,0],#[0,(-1365),0,0,0,0,4096,0],#[15923,3635,0,0,0,0,0,0],#[2143129,2147225,2145860,2145860,2148591,2148591,2144495,2148591],#[5905,7731,3635,7731,6366,2270,4096,0],#[0,8192,0,2171,4096,0,0,0],#[0,2114560,2112000,2112000,2112000,2112000,2112000,0],#[0,1925,24576,0,0,24576,0,0]]
def trueWalletPage3:Array (Array Int):=#[#[(-2114560),(-2114560),(-2091909),(-2114560),(-2114560),(-2114560),(-2114560),(-2114560)],#[(-652),(-2560),(-2560),(-652),(-2560),(-2560),(-2560),(-2560)],#[2560,0,0,0,0,0,0,0],#[0,1908,1908,0,0,0,0,0],#[(-150623),(-156767),(-124138),(-138474),(-280576),(-66112),(-80448),(-95327),(-109663),(-48042),(-108544),(-59392),(-46175),(-51200),(-59392)],#[(-24576),0],#[0,(-1689600),(-1701888),(-1701888),(-1701888),(-1701888),(-1701888),0],#[0,0,0,0,0,0,12288,0]]
def trueWalletPage4:Array (Array Int):=#[#[1908,1908,1908,1908,1908,1908,1908,0],#[1701888,1699980,1699980,1699980,1699980,1699980,1699980,1699980],#[0,0,0,0,0,0,0,12288],#[1908,1908,1908,1908,1908,0,3973,0],#[0,0,0,2048,0,0,0,0],#[145786,143154,173874,127354,172328,160040,79601,145786,106142,37012,0],#[(-221834),(-203402),(-183004),0,(-240414),(-173874),(-204849),(-352552),(-293744),(-375730),(-326010),(-364988),(-346556),(-349188),(-343044)],#[158428,0,141394,191114,(-3010),55798,0,37218]]
def trueWalletPage5:Array (Array Int):=#[#[(-8192),(-32768),(-28088),(-3512),(-7024),1489,(-3685),1489,(-11877),(-7024),(-7024),(-7024),1168,4219,(-15158),(-6646),(-12263),(-20455),(-21919),(-6646)],#[(-1546),13727,12263,0,(-1546),6966,2796,(-1168),(-1168),3685,(-9681),(-1168),(-4680),19896,24576,0],#[7550,23934,35902,60478,72445,76220,25456,63611,55419,30843,101232],#[(-85161),(-92094),(-129279),0,(-76220),(-144182),(-64253),(-138113),(-15742),(-89602),(-3775),(-77635),0,(-24576),(-62731)],#[(-6086),(-68028),0,(-9072),(-88829),(-3002),(-76862),45508,(-28351),57476,(-16384),61251,54317,13357,0],#[0,(-1689600),(-1701888),(-1701888),(-1701888),(-1701888),(-1689600),0],#[0,1689600,1689600,1689600,1689600,1689600,1689600,0],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)]]
def trueWalletPage6:Array (Array Int):=#[#[32768,8192,8192,32768,8192,8192,8192,8192],#[(-42223),(-68485),(-7217),(-6839),(-68485),(-16117),0,(-27648),(-64372),0,11799,(-11980),16544,(-11980),(-27508),23330,17704,54601,29474],#[(-94504),0,(-69410),(-77734),(-12428),(-27956),(-20603),0],#[0,1951744,1951744,1951744,1951744,1951744,1951744,0],#[(-4608),(-4608),(-4608),(-4608),13824,(-4608),(-4608),(-4608)],#[(-1956352),(-1956352),(-1956352),(-1937920),(-1956352),(-1956352),(-1956352),(-1933824)],#[(-102400),(-102400),(-69632),(-89215),(-69632),(-64319),(-56447),(-56447)],#[0,(-13185),(-32768),(-13185),0,0]]
def trueWalletPage7:Array (Array Int):=#[#[(-104448),(-79872),(-79872),(-104448),(-104448),(-53330),(-91839),(-79872),(-79872),(-104448),(-79494)],#[0,49152,49152,0,0,49152,49152,0],#[(-10240),(-10240),(-12165),(-10240),(-10240),(-14517),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-20480),(-10240),14336,(-17610),(-10240),(-10240)],#[0,10240,10240,0,17610,44151,0,0,10240,10240,10240,10240,0,0,14517,12165,0,10240,10240,0],#[8192,8192,(-12288),(-20480),(-20480),(-22528),2048,(-20480),(-20480),2048,2048,(-20480),(-20480),2048,(-12288),(-20480),(-20480),(-22528),2048,2048],#[0,(-2048),(-2048),0,0,22528,12288,(-10240),(-2048),(-2048),(-2048),(-2048),0,22528,12288,(-10240),0,(-2048),(-2048),0],#[20480,0,0,0,0,0,0,0,0,0,0,(-20480),0,0,0,(-20480),0,0,0,0,(-20480),0,0,20480,0,0],#[(-20480),16968,0,(-20480),(-20480),(-20480),(-14575),16063,0,13333,0,(-20480),(-14575),0,0,0,(-20480),0]]
def trueWalletPage8:Array (Array Int):=#[#[(-2140020),(-2152308),(-2152308),(-2150342),(-2152308),(-2119540),(-2119540),(-2125766),(-2106931),(-2119540),(-2119540),(-2106931),(-2152308),(-2152308),(-2152308),(-2152308),(-2104201),(-2119540),(-2119540),(-2104201),(-2149578),(-2150400),(-2119540),(-2151930),(-2079649),(-2150400),(-2150400),(-2073505)],#[2138112,2150400,2150400,2138112,2151930,2149578,2140020,2140020,2152308,2152308,2152308,2152308,2140020,2140020,2125766,2152308,2150342,2152308,2152308,2140020],#[(-18432),(-15808),(-18432),(-15685),(-20538),(-15685),(-27167),(-37144),(-34791),(-37144),(-108519),(-37144)],#[18712,0,18712,16359,(-2747),2106,(-2624),0],#[(-2830718),(-2821786),(-2842184),0,(-2806142),(-2869022),(-2818430),(-2672636),(-2731444),(-2673096),(-2719156),(-2669000),(-2734536),(-2650305),(-2694580)],#[2694580,0,2719156,2673096,2869022,2806142,2844446,2830718],#[20480,(-22528),(-22528),20480,6144,(-22528),(-22528),6144,(-22528),(-22528),(-22528),(-22528),6144,(-18432),(-18432),6144,6144,(-22528),(-22528),0],#[0,0,0,22528,22528,(-6144),(-6144),(-6144),0,22528,22528,(-6144),32768,22528,22528,(-6144),(-6144),(-6144),(-6144),22528,22528,(-6144),(-6144),(-6144)]]
def trueWalletPage9:Array (Array Int):=#[#[4096,(-30720),(-30720),4096,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-18432),(-18432),0,4096,(-30720),(-30720),0],#[0,0,0,30720,30720,0,0,0,16384,30720,30720,0,16384,30720,30720,16384,0,0,0,30720,30720,0,0,0],#[0,9722,46907,0,(-7295),70224,(-13119),60741,(-58899),14961,(-74279),9138,(-61448),(-45064),16877],#[(-16877),45064,0,(-9138),74279,(-14961),58899,(-60741),13119,(-70224),7295,(-63291),(-46907),(-9722),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent (-773) 0,.tangent 0 0,.tangent 5120 (-1024),.tangent 0 0,.tangent 773 0,.donor true #[(1,2),(3,4),(5,6),(0,0),(7,8),(9,10),(11,12)],.donor true #[(13,14),(15,16),(0,0),(17,18),(19,20),(0,0)],.donor true #[(21,22),(23,24),(25,26),(27,0),(0,0)],.donor false #[(28,0),(29,0),(0,0),(0,0),(0,0)],.donor true #[(30,31),(32,0),(33,34),(35,36)],.donor false #[(37,0),(38,0),(0,0),(39,0)],.donor false #[(40,0),(0,0),(41,0),(0,0)],.donor false #[(42,0),(43,0),(0,0),(44,0)],.donor true #[(0,45),(0,46),(47,48)],.donor false #[(49,0),(0,0),(50,0)],.donor true #[(0,51),(52,53),(0,0)],.donor false #[(54,0),(55,0),(0,0)],.donor false #[(56,0),(0,0),(57,0)],.donor false #[(58,0),(59,0)],.donor false #[(60,0),(61,0)],.solitary 23 2048 (-7) 7,.donor false #[(62,0),(63,0)],.donor false #[(64,0),(65,0)],.donor false #[(66,0),(67,0)],.donor false #[(68,0),(69,0)],.donor false #[(70,0),(71,0)],.silent,.donor false #[(72,0),(73,0)],.donor false #[(74,0),(75,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,253721,155648,513024,183296,501760,(-1546240),(-1546239),2276864,1064135,(-1546240),826746,827536,984850,(-1546240),3209924,2135040,1317498,882688,(-1546240),124928,1963618,432128,(-1546239),791797,(-1546238),174080,6945792,192512,1312901,464384,2052096,578560,5150429,32768,(-1546240),2149516,1978517,32768,6780928,32768,1003813,1472291,327680,32768,7318528,183296,3283989,453632,3173529,32768,1907483,527360,4970941,501760,432128,32768,8904413,32768,466944,1640225,1372309]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2845395,1930680,1546240,1546240,1930680,0,0,2852937,1546240,890880,602112,602112,890880,1572782,2856597,1935680,890880,360448,131072,131072,360448,890880,1935681,1546240,602112,131072,0,0,131072,602112,1546240,1546240,602112,131072,0,0,131072,602112,1546240,1938411,890880,360448,131072,131072,360448,890880,1938411,2858399,1548970,890880,602112,602112,890880,1546618,2862059,0,2874782,1961054,1546240,1546240,1967198,2871147,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-12288),3072,0,(-1),(-2),0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case0
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case1
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,82,50,76,99,114,72,48,67,20,96,119,96,13,71,97,76,101,106,73,71,89,107,116,108,49,14,96,109,92,100,51,71,49,110,42,76,42,75,77,111,0,112,77,30,57]
def trueWalletPage0:Array (Array Int):=#[#[],#[11791,14668,20703,29616,29616,20703,20703,31297],#[3144,0,0,3144,3144,0,0,0],#[(-2878),0,(-1197),7716,16629,16629,0,7716],#[1436,1436,1436,1436,1436,(-1708),0,15264],#[(-22384),(-19507),(-8913),0,0,0,(-8913),0],#[4851,2277,2277,0,0,1708,(-1436),0],#[(-4056),0,10594,0,0,19507,10594,19507]]
def trueWalletPage1:Array (Array Int):=#[#[3462923,3462923,3464953,0,0,3464384,3459210,3459210],#[(-12130),(-21043),0,0,0,0,3081,(-1536)],#[(-3461885),(-3464459),0,0,0,0,(-3468172),(-3463568)],#[(-19507),0,213,0,0,4617,0,0],#[0,3713,5743,0,0,5743,569,0],#[(-2136569),(-2140240),(-2104895),(-2139814),(-2140974),(-2104895),(-2140240),(-2141708)],#[(-10586),(-10160),0,(-13831),(-13831),25185,(-10160),(-14682)],#[0,0,(-4830),0,0,(-5564),0,(-5139)]]
def trueWalletPage2:Array (Array Int):=#[#[11011,11011,7341,0,0,4096,0,0],#[2141708,0,0,0,0,0,2140240,2136569],#[10586,6915,0,0,0,0,(-426),0],#[5139,9235,8075,4830,8926,4830,4096,0],#[10586,11011,6915,6915,3245,3245,4096,0],#[0,0,0,4096,0,0,0,0],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)],#[(-2103252),(-2101760),(-2084847),(-2112000),(-2112000),(-2084847),(-2112000),(-2112000)]]
def trueWalletPage3:Array (Array Int):=#[#[2109440,2109440,2109440,2109440,2109440,2109440,2109440,2109440],#[0,0,0,0,0,4857,4857,0],#[(-99155),(-105299),(-82037),(-87625),(-44402),(-34199),(-39971),(-108544),(-69927),(-21874),(-25427),(-26624),(-23379),(-24204),(-32396)],#[(-26996),0],#[0,2048,2048,2048,2048,2048,2048,0],#[0,12288,0,0,0,0,0,0],#[8564,0,35345,0,0,35345,5695,0],#[0,0,0,0,21999,0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[(-2048),(-2048),(-1314),3181,(-2048),(-2048),(-2048),0],#[133495,178176,202651,49727,194935,208896,(-7242),178176,147456,79872,0],#[(-378681),(-331776),(-225655),(-207223),(-390969),0,(-409401),(-509276),(-336146),(-539996),(-352905),(-538323),(-489746),(-383625),(-365193)],#[157970,331100,145682,0,10615,183745,0,171457],#[6464073,6439497,6452253,6460445,6464073,6474433,6468369,6474433,6460177,6464073,6455668,6464073,6463860,6472265,6468361,6468930,6472265,6464073,6453552,6468930],#[(-6477122),(-6461744),(-6472265),(-6476553),(-6477122),0,(-6472265),(-6463860),(-6472265),(-6468369),(-6482625),(-6472265),(-6468637),(-6460445),(-6446522),(-6472265)],#[25145,32055,50434,75010,86122,88117,25145,92022,83830,59254,36672],#[(-99645),(-122226),(-159281),(-181862),(-88117),0,(-68159),(-168755),(-14091),(-117608),(-3904),(-104501),0,(-8192),(-96309)]]
def trueWalletPage5:Array (Array Int):=#[#[(-8192),(-96309),(-95447),0,0,13107,(-90410),64254,(-36343),77361,(-16384),77361,54780,17725,0],#[0,(-1687023),(-1699311),(-1699311),(-1699311),(-1699311),(-1687023),0],#[0,1687023,1687023,1687023,1687023,1687023,1687023,0],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[8192,8192,8192,8192,8192,8192,8192,30191],#[(-73534),(-61246),(-55628),(-55628),(-67916),(-52224),(-48958),(-39936),(-67916),(-27648),(-55628),(-27648),(-55628),(-34925),(-67916),12682,18671,18671,6383],#[(-52618),(-127891),(-34031),0,(-21172),(-49152),21310,0],#[0,1949167,1949167,1949167,1949167,1949167,1949167,0]]
def trueWalletPage6:Array (Array Int):=#[#[33775,(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[(-1953775),(-1953775),(-1953775),(-1953775),(-1953775),(-1953775),(-1953775),(-1953775)],#[0,0,2577,0,0,0,0,0],#[(-102400),0,(-69632),(-89391),(-69632),(-72007),(-56623),(-53006)],#[(-49394),0,(-32768),(-13009),0,0],#[(-96783),(-79872),(-79872),(-104448),(-79872),(-104448),(-89992),(-79872),(-79872),(-104448),(-104448)],#[0,56338,49152,0,0,49152,49152,0],#[(-10240),(-10240),(-20480),(-10240),(-24033),(-13793),(-18988),(-10240),(-18988),(-10240),(-19722),(-10974),6673,16913,(-20480),(-10240),(-10240),(-18070),(-10240),(-10240)]]
def trueWalletPage7:Array (Array Int):=#[#[0,22230,23454,0,18070,40947,734,9482,10974,19722,10240,18988,0,8748,13793,20480,29523,10240,10240,0],#[(-8192),(-2048),(-22528),(-30720),(-30720),(-22528),(-8192),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-22528),(-30720),(-30720),(-22528),(-8192),(-8192)],#[0,8192,8192,0,0,22528,22528,0,8192,8192,8192,8192,0,22528,22528,0,0,8192,8192,0],#[9711,0,0,(-20480),(-10769),2048,(-20480),(-20480),(-20480),9711,2048,2048,9711,9711,0,2048,(-10769),(-31249),(-20480),(-20480),0,0,(-20480),0,(-20480),(-20480)],#[0,41487,20480,0,0,0,10769,10769,(-9711),(-9711),(-9711),0,0,0,46652,0,(-9711),0],#[0,0,1223,0,(-11065),(-23353),(-12288),0,39699,36569,30874,48447,(-7341),1223,(-7341),1223,44104,36569,30874,52852,(-11065),1223,1223,(-8655),47825,1223,1223,44527],#[(-13511),12815,14038,(-13511),8655,31531,(-13511),(-4764),(-1223),7341,2293,7341,(-13511),(-4947),0,11065,0,(-1223),0,11065],#[(-18432),(-10990),(-18432),(-10990),(-18432),(-12293),(-159787),(-16802),(-86059),(-20456),(-86059),(-20456)]]
def trueWalletPage8:Array (Array Int):=#[#[2024,67627,2024,0,(-6139),0,(-7442),0],#[(-2674526),(-2694607),(-2800728),(-2843010),(-2661118),0,(-2616248),(-2517106),(-2681489),(-2519402),(-2687444),(-2494826),(-2507114),(-2612862),(-2669180)],#[2669180,2494826,2687444,0,2818434,2661118,2843010,2682319],#[(-1697263),(-1740271),(-1740271),(-1697263),(-1697263),(-1736175),(-1736175),(-1697263),(-1740271),(-1740271),(-1740271),(-1740271),(-1697263),(-1736175),(-1736175),(-1697263),(-1697263),(-1739292),(-1740271),(-1697263)],#[1711599,1710620,1711599,1740271,1739292,1710620,1711599,1711599,1711599,1740271,1740271,1711599,1711599,1740271,1740271,1711599,1711599,1711599,1711599,1740271,1740271,1711599,1711599,1711599],#[0,(-30720),(-30720),0,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-18432),(-18432),0,0,(-29741),(-30720),0],#[0,0,0,30720,29741,0,0,0,13807,30720,30720,0,13807,30720,30720,0,0,0,0,30720,30720,0,0,0],#[0,16384,56990,73374,(-7471),0,(-23855),76925,(-73518),30183,(-89902),20650,(-67597),(-51213),15490]]
def trueWalletPage9:Array (Array Int):=#[#[(-15490),51213,67597,(-20650),0,(-30183),73518,(-76925),23855,(-93309),7471,(-73374),(-56990),(-16384),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent (-856) 612,.tangent 0 0,.tangent 3072 (-1024),.tangent 0 0,.tangent 856 (-612),.donor true #[(1,2),(3,4),(5,6),(0,0),(7,8),(9,10),(11,12)],.donor true #[(13,14),(15,16),(0,0),(17,18),(19,20),(0,0)],.donor true #[(0,21),(22,23),(0,24),(0,0),(0,25)],.donor false #[(26,0),(27,0),(0,0),(0,0),(0,0)],.donor true #[(28,29),(29,30),(31,0),(32,0)],.donor false #[(33,0),(34,0),(0,0),(35,0)],.donor false #[(36,0),(0,0),(37,0),(0,0)],.donor false #[(38,0),(39,0),(0,0),(40,0)],.donor true #[(0,41),(0,42),(43,44)],.donor false #[(45,0),(0,0),(46,0)],.donor true #[(0,47),(48,49),(50,0)],.donor false #[(51,0),(52,0),(0,0)],.donor false #[(53,0),(0,0),(54,0)],.donor false #[(55,0),(56,0)],.donor false #[(57,0),(58,0)],.solitary 23 2048 (-7) 7,.donor false #[(59,0),(60,0)],.donor false #[(61,0),(62,0)],.donor false #[(63,0),(64,0)],.donor false #[(65,0),(66,0)],.donor false #[(67,0),(68,0)],.silent,.donor false #[(69,0),(70,0)],.donor false #[(71,0),(72,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,253772,155648,502784,183296,504337,418015,(-1543663),164864,1105040,157696,861713,7301211,997767,(-1543663),1264449,2132463,1309689,885265,(-1543663),114688,1976050,411648,607961,775876,(-1543659),(-1543663),6960128,192512,1299172,2576384,2049519,581137,5128844,32768,(-1543663),449536,4116461,32768,6795264,32768,1007587,(-1543662),337920,32768,7304192,183296,1172278,453632,1021724,32768,(-1543662),529938,4947758,504337,2149871,32768,8893780,32768,466944,1648238,1374110]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2844640,1928161,1543663,1543663,1924490,2841496,0,2848696,1543663,890880,602112,602112,890880,1560422,0,1934767,890880,360448,131072,131072,360448,890880,1934951,1543663,602112,131072,0,0,131072,602112,1543663,1543663,602112,131072,0,0,131072,602112,1543663,1939171,890880,360448,131072,131072,360448,890880,1939355,2853786,1547950,890880,603091,602112,890880,1548519,2860434,0,2876687,1969673,1543663,1543663,1966375,2869346,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-4096),3072,0,(-2),(-1),0,0,0,(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case1
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case2
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,80,50,76,99,114,72,48,67,10,96,119,96,4,71,97,76,115,106,73,71,85,107,116,108,49,5,96,109,92,100,51,71,49,110,39,76,39,75,77,111,0,112,77,27,52]
def trueWalletPage0:Array (Array Int):=#[#[],#[9421,9421,10112,10803,10803,10112,10112,10803],#[1321,0,0,1137,1137,0,0,0],#[(-2074),(-1382),(-691),(-691),(-691),(-691),0,0],#[1321,2458,2458,2458,1321,0,0,0],#[(-1382),(-1382),(-691),0,0,0,0,0],#[4726,1321,1321,0,0,1321,0,0],#[0,(-8192),(-7501),0,0,(-6810),(-6810),(-6810)]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,(-1321),(-1321)],#[(-1382),(-1382),0,0,0,0,0,0],#[1321,1321,0,0,0,0,0,0],#[0,(-2857),(-2857),0,0,(-2857),(-2857),(-4178)],#[(-2150881),(-2150461),(-2117693),(-2150400),(-2150400),(-2117693),(-2136484),(-2150881)],#[0,61,(-61),481,481,481,481,(-3615)],#[32584,39516,(-123),0,0,(-61),0,0],#[3615,40479,(-481),0,0,61,0,0]]
def trueWalletPage2:Array (Array Int):=#[#[33126,(-963),0,0,0,0,30413,0],#[3676,0,0,0,0,0,0,0],#[2150881,2151905,2151363,2155459,2151967,2151424,2151844,2151485],#[0,4096,0,4096,10721,481,4096,0],#[0,0,0,4096,0,0,0,0],#[0,2114621,2112061,2112061,2116157,2112061,2112061,0],#[0,10301,4096,0,0,0,0,0],#[(-2114621),(-2114621),(-2114621),(-2114621),(-2114621),(-2099866),(-2100224),(-2114621)]]
def trueWalletPage3:Array (Array Int):=#[#[(-2560),(-2560),(-2560),10844,10844,(-2560),(-2560),13404],#[2560,0,0,0,0,0,0,0],#[(-83968),(-108544),(-51200),(-93962),(-13588),676,(-5059),(-26624),(-44810),(-18432),(-20234),(-12042),(-3850),(-3850),(-12042)],#[(-6390),0],#[0,(-1689180),(-1701468),(-1701468),(-1701468),(-1701468),(-1701468),0],#[0,0,0,0,0,0,12288,0],#[0,0,0,0,0,33188,0,0],#[0,0,0,0,0,28129,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[24156,0,0,0,24156,0,0,0],#[1701468,1701468,1701468,1701468,1701468,1701468,1701468,1701468],#[0,0,0,2048,2048,0,12288,0],#[137216,167936,198656,45056,185344,206848,(-10240),167936,149504,57344,0],#[(-350208),(-321536),(-168960),(-197632),(-387072),(-198656),(-307558),(-500736),(-322560),(-519168),0,(-518144),(-489472),(-336353),(-365568)],#[167936,320512,131072,321536,1024,0,0,152576],#[(-7414),(-15606),(-15063),(-6871),(-8192),(-6871),(-8192),(-6871),(-16384),(-8192),(-17014),(-8192),6205,6205,6205,6205,6205,(-8192),(-8192),0],#[(-8192),0,0,(-6871),(-14397),(-14397),0,8822,6871,8192,0,0,(-1321),6871,7414,0]]
def trueWalletPage5:Array (Array Int):=#[#[16384,16384,40960,49152,57344,73728,1987,57344,49152,24576,0],#[(-73728),(-98304),(-155648),(-163840),(-73728),(-163840),(-65536),(-155648),(-24576),(-96317),0,0,0,(-24576),(-81920)],#[(-8192),(-65536),(-73728),16384,(-73728),6205,(-65536),65536,(-24576),90112,0,90112,65536,8192,0],#[0,0,0,6144,0,0,0,0],#[0,1701468,1701468,1701468,1701468,1701468,1701468,0],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),20060],#[(-2837023),(-2870610),(-2820229),(-2819912),(-2870610),(-2841626),(-2810752),(-2852157),(-2856571),(-2792428),(-2796841),(-2783898),(-2788311),(-2826506),(-2830920),(-2826506),(-2762593),(-2762276),(-2812370)],#[2786570,2786570,2781522,2763069,2842962,0,2830674,2727962]]
def trueWalletPage6:Array (Array Int):=#[#[0,1951324,1951324,1951324,1951324,1951324,1951324,0],#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[(-1955932),(-1955932),(-1955932),(-1937500),(-1955932),(-1955932),(-1955932),(-1915392)],#[0,0,420,0,0,420,420,0],#[(-102400),(-102400),(-69632),(-73247),(-69632),(-101980),(-69212),(-69212)],#[(-33188),(-420),(-32768),0,0,0],#[(-55296),(-30720),(-30720),(-55296),(-55296),(-13312),(-55296),(-30720),(-30720),(-36803),(-55296)],#[(-49152),0,0,(-49152),(-49152),0,0,0]]
def trueWalletPage7:Array (Array Int):=#[#[(-10179),(-10179),(-20480),(-10240),(-10179),(-20419),(-10240),(-10240),(-10179),(-10179),(-10179),(-10179),14817,420,(-20419),14817,61,(-10179),(-10179),(-10179)],#[(-61),10179,10179,(-61),10179,27587,(-61),(-61),10179,10179,10179,10179,0,0,28672,20480,(-61),10179,10179,0],#[(-2048),(-2048),(-22528),(-30720),(-30720),(-22528),(-8192),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-22528),(-30720),(-30720),(-22528),(-8192),(-8192)],#[0,8192,8192,0,0,22528,22528,10240,8192,8192,8192,8192,0,22528,22528,0,0,8192,8192,0],#[0,0,0,(-20480),2048,2048,(-20419),(-20480),(-20480),11868,(-40960),2048,(-20480),(-20480),0,(-20480),0,(-20480),(-20480),(-20480),0,2048,(-20480),(-26081),(-20480),11868],#[0,27105,20480,0,26081,0,0,0,20480,30116,20480,0,0,0,(-61),0,0,0],#[(-2138112),(-2150400),(-2150400),(-2138112),(-2150400),(-2150400),(-2145280),(-2132992),(-2099200),(-2150400),(-2117212),(-2099200),(-2150400),(-2150400),(-2150400),(-2150400),(-2132326),(-2150400),(-2150400),(-2138112),(-2131907),(-2117212),(-2150400),(-2138112),(-2099139),(-2150400),(-2150400),(-2138112)],#[2138112,2150400,2150400,2138112,2138112,2138112,2138112,2138112,2150400,2150400,2150400,2150400,2138112,2138112,2132992,2150400,2138112,2150400,2150400,2138112]]
def trueWalletPage8:Array (Array Int):=#[#[0,(-14285),(-14336),4393,0,4726,(-630),0,2775,0,2775,0],#[(-18432),(-21207),(-18432),(-17802),(-22825),0,(-4147),0],#[(-2685952),(-2698240),(-2850816),(-2838528),(-2710528),(-2838825),(-2712218),(-2518979),(-2697155),(-2515610),0,(-2517955),(-2530243),(-2682819),(-2670531)],#[2670531,2517955,2684867,2515610,2838825,0,2838528,2685952],#[6144,(-22528),(-22528),0,6144,(-22528),(-28672),0,(-22528),(-22528),(-22528),(-22528),0,(-28672),(-18432),6144,0,(-22528),(-22528),0],#[0,0,0,22528,22528,0,(-6144),0,(-6144),22528,22528,32348,32348,22528,22528,(-6144),0,(-6144),0,22528,22528,(-6144),(-6144),(-6144)],#[4096,(-30720),(-30720),4157,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-30720),(-18432),0,(-61),(-30720),(-30720),0],#[0,0,0,30720,30720,61,0,0,0,30720,30720,0,15964,30720,30720,0,0,0,0,30720,30720,0,0,0]]
def trueWalletPage9:Array (Array Int):=#[#[0,15841,73728,90112,(-32768),88791,(-16384),73728,(-57283),14459,(-72346),0,(-73667),(-57283),61],#[(-61),57283,73667,(-30843),72346,(-14459),57283,(-73728),16384,(-88791),0,(-90112),(-73728),(-15841),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 4265 (-410),.tangent 0 0,.tangent 0 0,.donor true #[(1,2),(3,4),(5,6),(0,0),(7,8),(9,10),(5,11)],.donor true #[(12,13),(14,15),(0,0),(16,17),(18,19),(0,0)],.donor true #[(20,21),(22,23),(24,25),(0,0),(0,0)],.donor false #[(26,0),(27,0),(0,0),(0,0),(0,0)],.donor true #[(28,29),(30,31),(32,0),(33,34)],.donor false #[(35,0),(36,0),(0,0),(37,0)],.donor false #[(38,0),(0,0),(39,0),(0,0)],.donor false #[(40,0),(41,0),(0,0),(42,0)],.donor true #[(0,28),(43,44),(45,45)],.donor false #[(46,0),(0,0),(47,0)],.donor true #[(0,48),(49,50),(0,51)],.donor false #[(52,0),(53,0),(0,0)],.donor false #[(54,0),(0,0),(55,0)],.donor false #[(56,0),(57,0)],.donor false #[(58,0),(59,0)],.solitary 23 2048 (-7) 7,.donor false #[(60,0),(61,0)],.donor false #[(62,0),(63,0)],.donor false #[(64,0),(65,0)],.donor false #[(66,0),(67,0)],.donor false #[(68,0),(69,0)],.silent,.donor false #[(70,0),(71,0)],.donor false #[(72,0),(73,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,506846,183296,502180,407424,(-1545820),2276925,1135727,(-1545820),849316,826788,967015,(-1545820),(-1545817),2134620,1315114,932260,(-1545820),114688,1980614,411648,(-1545819),794983,(-1545819),174080,6947479,192512,1302949,464384,2063964,578980,5096425,32768,(-1545820),449536,1982824,32768,6791211,32768,998760,1444262,337920,32768,7308245,183296,3298663,441344,4868097,32768,4740883,527780,4935016,502180,432128,32768,8908137,32768,466944,1588502,1376616]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2866779,1941083,1545820,1545820,1941083,2866779,0,2852381,1545820,890880,602112,602112,890941,1563228,2865458,1941084,890880,360448,131072,131072,360448,890880,1941084,1545820,602112,131072,0,0,131072,602112,1545820,1545820,602112,131072,0,0,131072,602112,1545820,1941145,890880,360448,131072,131072,360448,890880,1941145,2868161,1564313,890880,602112,602112,890880,1560217,0,0,2866841,1941145,1545820,1545820,1941687,2866840,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-8868),3072,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case2
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case3
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,47,99,81,50,76,99,113,72,48,67,66,96,119,96,64,71,97,76,117,106,73,71,103,107,116,108,49,65,96,109,92,100,51,71,49,110,1,76,84,75,77,111,0,112,77,68,79]
def trueWalletPage0:Array (Array Int):=#[#[],#[(-4096),0,3719,7438,8077,13370,18664,22760],#[99801,95970,92140,88309,84479,95488,91657,95325],#[0,(-17466),(-12173),(-8077),(-4358),(-639),0,5293],#[(-39954),(-43784),(-6621),(-24413),(-3668),0,(-3831),0],#[(-23399),(-22760),(-17466),0,0,(-4358),(-3719),1575],#[(-2834745),0,(-2842406),0,0,(-2853897),0,(-2886931)],#[0,0,0,0,0,0,19041,22760]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,3831,0],#[(-23399),(-22760),(-17466),0,0,(-4358),(-3719),0],#[2830914,0,2823253,0,0,2786389,2782559,2778728],#[3191610,3194648,3198263,3198263,3198263,3198263,3194648,3198263],#[8653,(-7230),(-3615),0,0,(-3615),(-7230),0],#[(-3615),(-3615),(-7230),(-3615),0,0,0,(-577)],#[19499,15884,14076,17691,21306,19499,0,0],#[(-6653),(-3615),0,0,0,0,(-3615),0]]
def trueWalletPage2:Array (Array Int):=#[#[12540,16155,19770,0,0,(-1536),2079,7389],#[(-3038),(-3615),1635,0,0,0,0,0],#[0,0,7230,0,0,0,(-10461),(-6846)],#[(-3188953),(-3185338),(-3173050),0,0,(-3173050),(-3185338),0],#[0,0,14076,0,0,7230,0,0],#[5827,8288,10749,6653,6653,9114,6557,9018],#[(-2157053),(-2158688),(-2117728),(-2156227),(-2159418),(-2153766),(-2155418),(-2157053)],#[0,(-4096),(-1635),0,0,(-1731),0,(-3366)]]
def trueWalletPage3:Array (Array Int):=#[#[23224,0,40434,0,0,(-2461),0,0],#[0,0,0,0,0,0,(-1731),730],#[0,0,0,0,0,0,1635,0],#[(-3191),809,(-3287),809,(-826),(-4922),(-826),0],#[2157053,2161149,2159514,2171033,2155401,2143113,2135464,2133829],#[0,8192,0,4096,4096,0,0,0],#[(-2112000),(-2101760),(-2078949),(-2112000),(-2112000),(-2079232),(-2112000),(-2112000)],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)]]
def trueWalletPage4:Array (Array Int):=#[#[8192,0,0,8192,0,0,0,0],#[2109440,2109440,2109440,2109440,2109440,2109440,2109440,2109440],#[0,(-1681408),(-1693696),(-1693696),(-1693696),(-1693696),(-1693696),0],#[3681280,3681280,3681280,3681280,3681280,3681280,3681280,3681280],#[(-1971200),(-1987584),(-1987584),(-1987584),(-1987584),(-1987584),(-1987584),(-1971200)],#[0,10795,0,0,2687,0,0,0],#[206927,200783,219215,176207,219215,218406,96335,212262,193830,236272,(-27354)],#[0,2778,21210,0,(-77094),(-34086),(-95526),(-224550),(-108623),0,(-127055),0,(-225359),(-206927),0]]
def trueWalletPage5:Array (Array Int):=#[#[0,(-8192),(-8192),0,(-8192),(-16384),0,0,(-8192),(-8192),(-26651),(-8192),673,12135,(-2075),12135,3191,(-5001),(-8192),0],#[0,0,(-3191),0,(-20327),(-6117),0,18459,0,0,0,0,0,0,0,0],#[2714,35482,38384,46576,40074,52805,(-24576),49152,24576,0,(-24576)],#[0,(-81034),(-142031),0,(-52805),(-153876),(-31882),(-145684),(-9270),(-137439),0,(-116517),0,(-30943),(-88287)],#[0,(-38246),0,47327,(-50091),68250,(-36539),90863,(-37307),0,(-16384),0,72842,11845,0],#[0,(-1693696),(-1693696),(-1693696),(-1693696),(-1693696),(-1693696),0],#[0,0,0,6144,6144,0,0,0],#[0,1693696,1693696,1693696,1693696,1693696,1693696,0]]
def trueWalletPage6:Array (Array Int):=#[#[(-4096),(-4096),(-4096),12288,(-4096),(-4096),(-4096),(-4096)],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,1943552,1943552,1943552,1943552,1943552,1943552,0],#[(-4608),(-4608),(-4608),(-4608),13824,(-4608),(-4608),(-4608)],#[(-1948160),(-1948160),(-1948160),(-1929728),(-1948160),(-1948160),(-1948160),(-1933824)],#[0,0,4922,0,0,0,4922,0],#[0,0,0,0,0,3270,3270,0],#[(-102400),(-102400),(-69632),(-122880),(-69632),0,(-90112),(-90112)]]
def trueWalletPage7:Array (Array Int):=#[#[0,20480,0,20480,0,0],#[(-90335),(-65759),(-65759),(-90335),(-90335),(-90335),(-90335),(-65759),(-65759),(-90335),(-114911)],#[0,35039,35039,0,(-14113),65533,35039,0],#[(-10240),(-18546),(-20480),(-10240),(-32351),(-20763),(-30720),(-10523),(-10240),(-10523),(-10240),(-10240),(-10240),(-10240),(-4123),(-7049),22528,(-12797),(-7049),(-10240)],#[0,10240,10240,(-3191),12797,4123,0,0,10240,10240,10523,10240,283,20480,22111,33124,22111,18546,10240,0],#[(-8192),(-8192),(-22528),(-30720),(-30720),(-22528),(-8192),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-32768),(-30720),(-30720),(-32768),(-8192),(-8192)],#[10240,8192,8192,10240,10240,53248,32768,10240,8192,8192,8192,8192,0,22528,22528,0,0,8192,8192,0],#[20480,0,0,(-20480),0,(-20480),(-45056),(-20480),(-4096),0,(-20480),18432,20480,(-20480),18432,0,20480,(-20480),(-4096),(-19224),(-39704),(-24576),(-4096),(-9980),(-19224),(-4096)]]
def trueWalletPage8:Array (Array Int):=#[#[(-16384),4096,19728,(-1256),9980,(-16384),0,(-20480),20480,(-20480),0,(-16384),0,0,24576,4096,(-20480),0],#[(-5781759),(-5831680),(-5831680),(-5783032),(-5831680),(-5790720),(-5790720),(-5828410),(-5784316),(-5790720),(-5790720),(-5749438),(-5831680),(-5831680),(-5831680),(-5831680),(-5785951),(-5790720),(-5790720),(-5748351),(-5825563),(-5790720),(-5790720),(-5811353),(-5737607),(-5828489),(-5831680),(-5778585)],#[5819392,5831680,5828489,5816201,5811353,5825563,5819392,5819392,5831680,5831680,5831680,5831680,5819392,5819392,5828410,5831680,5819392,5831680,5831680,5819392],#[0,(-28672),(-28672),0,0,(-28672),(-24576),0,(-28672),(-28672),(-28672),(-28672),(-6144),(-34816),(-24576),14336,(-6144),(-28672),(-28672),0],#[0,0,0,28672,28672,6144,0,6144,0,28672,28672,30720,30720,28672,28672,30720,0,0,0,28672,28672,0,0,0],#[0,(-30720),(-30720),0,0,(-30720),(-18432),0,(-30720),(-30720),(-30720),(-30720),4096,(-18432),(-18432),0,0,(-30720),(-30720),0],#[0,0,0,30720,30720,0,0,0,8192,30720,30720,8192,8192,30720,30720,8192,0,0,0,30720,30720,0,0,0],#[0,13594,82891,0,(-32768),121842,(-49152),138226,(-84590),102789,0,86405,0,(-50974),13096]]
def trueWalletPage9:Array (Array Int):=#[#[0,50974,0,(-86405),68206,(-102789),84590,(-138226),75254,0,32768,0,(-82891),(-13594),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 320 (-320),.tangent 0 0,.tangent 1024 (-1024),.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,8),(0,0),(0,0),(9,10)],.donor true #[(11,12),(13,14),(15,16),(0,0),(17,18),(0,0),(19,20)],.donor true #[(21,22),(23,24),(0,0),(25,26),(27,28),(0,0)],.donor true #[(29,0),(30,31),(32,0),(0,0),(33,0)],.solitary 11 1024 (-2) (-12),.donor true #[(0,34),(0,35),(0,36),(37,0)],.donor false #[(38,0),(39,0),(0,0),(0,0)],.donor false #[(40,0),(0,0),(41,0),(0,0)],.donor false #[(42,0),(43,0),(0,0),(44,0)],.donor true #[(0,45),(46,47),(48,49)],.solitary 17 1536 0 (-10),.donor true #[(0,50),(51,52),(53,54)],.donor false #[(55,0),(56,0),(0,0)],.donor false #[(57,0),(0,0),(58,0)],.donor false #[(59,0),(60,0)],.donor false #[(61,0),(62,0)],.silent,.donor false #[(63,0),(64,0)],.donor false #[(65,0),(66,0)],.solitary 26 4608 (-7) (-5),.solitary 27 3072 (-7) 5,.donor false #[(67,0),(68,0)],.silent,.donor false #[(69,0),(70,0)],.donor false #[(71,0),(72,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,251776,155648,492544,183296,615275,3588345,(-1538048),164864,1131392,(-1538048),905098,834561,919257,(-1538048),1247872,2126848,1293530,904993,(-1538047),114688,4871424,428032,(-1538046),776859,1198014,167936,6974464,192512,(-1538045),466944,2056192,586752,5098752,32768,(-1538048),(-1538048),2026714,32768,6809600,32768,1009152,1457507,337920,32768,7294336,183296,3296292,441344,6858240,32768,4813824,2644992,4967168,509952,438272,32768,8881152,32768,466944,(-1538046),4174110]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,0,1932032,1538048,1538048,1930761,0,0,2837783,1538048,890880,602112,602112,890880,1541318,2847270,1929474,890880,360448,131072,131072,360448,890880,1964355,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1927840,890880,360448,131072,131072,360448,890880,1965440,0,1544164,890880,602112,602112,890880,1558374,2861380,0,0,1976183,1541239,1538048,1935205,2851266,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-2),1,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case3
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case4
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,47,99,81,50,76,99,113,72,48,67,56,96,119,96,53,71,97,76,117,106,73,71,87,107,116,108,49,54,96,109,92,100,51,71,49,110,1,76,94,75,77,111,0,112,77,62,78]
def trueWalletPage0:Array (Array Int):=#[#[],#[184,92,0,(-92),(-92),(-184),1956,(-368)],#[(-276),(-420),(-381),(-433),158,105,53,0],#[0,459,368,276,184,92,0,0],#[0,(-53),538,486,525,473,420,0],#[0,(-92),(-184),0,0,(-368),(-459),(-551)],#[0,0,(-105),0,0,473,420,368],#[551,459,0,0,0,0,92,0]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,420,368],#[0,0,0,0,0,0,(-368),(-459)],#[(-368),0,0,0,0,0,53,0],#[459,368,276,0,0,92,0,(-92)],#[(-368),0,171,0,0,105,53,0],#[21465,24576,27687,41144,35801,26808,21465,39818],#[8835,(-16568),(-14336),0,0,(-14336),(-28423),0],#[(-7129),(-12472),(-21465),(-3111),0,3111,0,880]]
def trueWalletPage2:Array (Array Int):=#[#[51344,37258,51594,53826,51778,39490,0,0],#[(-13456),0,3111,0,0,3111,(-3111),0],#[50058,62346,64578,0,0,27714,12800,25088],#[3192543,3201720,3214008,0,0,3214008,3207785,3210896],#[0,0,14520,0,0,(-12682),(-37258),(-24970)],#[(-3215544),(-3203256),(-3190968),0,0,(-3194079),(-3200302),0],#[0,0,39490,0,0,12288,(-12288),0],#[(-2150997),(-2149343),(-2106322),(-2150420),(-2150420),(-2107202),(-2147479),(-2146901)]]
def trueWalletPage3:Array (Array Int):=#[#[0,(-1077),3019,578,(-3518),(-3125),(-5566),(-9662)],#[(-3518),(-3518),(-2941),0,0,15491,0,0],#[0,0,(-6538),0,0,(-12682),0,(-9662)],#[(-3518),(-3518),0,0,0,0,11343,0],#[0,0,0,0,0,0,2442,0],#[2150997,2153360,2153938,2153938,2153938,2153938,2154516,2156879],#[9662,13758,12682,22882,12721,8625,4529,0],#[0,8192,0,4096,4096,0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[0,2560,0,0,0,0,4096,0],#[(-2112039),(-2107943),(-2078326),(-2112039),(-2112039),(-2078326),(-2107943),(-2112039)],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)],#[7089,0,0,4096,0,0,0,7129],#[2560,0,0,0,0,0,0,0],#[2109479,2109479,2109479,2109479,2109479,2109479,2109479,2109479],#[0,2048,0,0,0,0,12288,0],#[0,(-1680345),(-1692633),(-1692633),(-1692633),(-1692633),(-1680345),0]]
def trueWalletPage5:Array (Array Int):=#[#[2048,2048,0,0,0,0,0,0],#[2048,4096,2048,0,0,0,0,0],#[1694681,1692633,1692633,1692633,1692633,1692633,1692633,1692633],#[0,6144,0,0,0,0,0,0],#[0,0,0,2048,0,0,0,0],#[157538,153600,184320,151394,172032,172032,132962,153600,122880,43008,0],#[0,(-141312),(-120674),(-126818),(-184320),0,(-202752),(-307200),(-286562),0,(-292706),0,(-294912),(-198525),(-304994)],#[0,0,108386,129024,0,0,0,(-36864)]]
def trueWalletPage6:Array (Array Int):=#[#[(-8192),(-27714),(-6656),1536,(-8192),(-14848),0,0,(-8192),(-8192),(-32768),(-8192),(-8192),0,(-6328),(-4096),(-6328),(-30904),(-15176),(-6984)],#[0,6984,22712,(-1864),(-4096),0,0,24576,0,0,0,0,0,(-1536),19522,0],#[(-91819),(-76813),(-70328),(-55637),(-38584),(-38584),(-36628),(-54968),(-79544),(-104120),(-95928)],#[0,(-2376),(-76104),(-100680),38584,(-100680),43691,(-81920),83627,(-8192),0,0,0,65536,40960],#[0,(-43336),(-66429),22200,(-67912),30392,(-50859),114688,(-21491),0,(-13299),0,98304,24576,0],#[0,0,(-12288),(-12288),(-12288),(-12288),0,0],#[0,(-1668057),(-1680345),(-1680345),(-1680345),(-1680345),(-1680345),0],#[0,1680345,1680345,1680345,1686489,1680345,1680345,0]]
def trueWalletPage7:Array (Array Int):=#[#[23473,8192,8192,8192,8192,8192,8192,8192],#[11067,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),11343],#[0,1942567,1942567,1942567,1942567,1942567,1942567,0],#[(-4608),(-4608),(-4608),(-4608),13824,(-4608),(-4608),12721],#[(-1947175),(-1947175),(-1947097),(-1928665),(-1947097),(-1947097),(-1947097),(-1947097)],#[39,39,0,0,0,0,0,0],#[(-79),(-79),9295,0,0,9295,0,0],#[(-102400),(-102400),(-69632),(-112062),(-69632),0,(-80161),(-80161)]]
def trueWalletPage8:Array (Array Int):=#[#[(-22239),10529,0,10529,0,0],#[(-92908),(-68332),(-68332),(-92908),(-92908),(-92751),(-92751),(-68175),(-68175),(-92751),(-92751)],#[0,37455,60600,(-11697),(-11540),37612,88405,0],#[(-10240),(-8665),(-14415),(-10240),(-8665),158,(-24655),(-10082),(-10358),(-10082),(-10358),(-10082),(-24694),(-10082),(-16384),(-6144),19535,(-10122),(-6144),(-10201)],#[(-39),10201,6144,(-4096),10122,24694,(-158),14454,10082,10358,10082,10358,(-158),14415,(-158),14415,(-1575),8665,10240,0],#[(-8192),(-8192),(-22528),(-30720),(-30720),(-32768),(-8192),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-22528),(-30720),(-30720),(-32768),(-8192),(-8192)],#[10240,8192,8192,10240,10240,53248,22528,10240,8192,8192,8192,8192,10240,32768,22528,0,10240,8192,8192,0],#[4936,(-15544),0,(-20480),3991,(-36024),(-22567),(-17579),(-18655),0,0,(-36024),(-15544),0,0,(-15544),4936,(-18458),(-18655),(-18498),(-18616),(-39096),(-18616),(-25377),1864,(-18616)]]
def trueWalletPage9:Array (Array Int):=#[#[(-1864),18616,(-1864),(-1982),25377,(-1825),22174,(-4936),0,15544,0,(-1825),0,0,2087,16830,(-4936),0],#[(-2103335),(-2152487),(-2150912),(-2105344),(-2156662),(-2112473),(-2110425),(-2137994),(-2101406),(-2152606),(-2150282),(-2084746),(-2152606),(-2150282),(-2152606),(-2150282),(-2101406),(-2112473),(-2150282),(-2066314),(-2158631),(-2110425),(-2108377),(-2146225),(-2091454),(-2146343),(-2150400),(-2095432)],#[2138112,2150400,2154023,2134055,2146225,2158631,2137994,2140318,2152330,2152606,2150282,2152606,2137994,2140318,2137994,2156662,2138624,2150912,2152487,2140199],#[0,(-29683),(-54377),(-112338),0,(-214423),(-12288),131597,148493,0,92777,0,82445,31337,85557],#[0,0,(-92777),(-143885),0,0,0,17395],#[(-6144),(-28672),(-28672),0,(-6144),(-34816),(-24576),(-6144),(-28672),(-28672),(-28672),(-28672),0,(-24576),(-24576),(-7024),14336,(-28672),(-28672),0],#[0,0,0,28672,28672,0,7024,0,0,28672,28672,0,0,28672,28672,29775,6144,6144,0,28672,28672,6144,0,0],#[0,(-30720),(-30720),0,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-18432),(-18432),(-880),0,(-30720),(-30720),0]]
def trueWalletPage10:Array (Array Int):=#[#[0,0,0,30720,30720,0,880,0,0,30720,30720,0,0,30720,30720,7247,0,0,0,30720,30720,0,0,0],#[0,(-3046),64722,51147,(-32768),76025,(-49152),90703,(-88904),6590,0,(-9794),0,(-62543),(-94799)],#[0,62543,46159,12879,72520,(-6590),88904,(-90703),49152,0,32768,0,(-64722),3046,0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9 ++ trueWalletPage10
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 (-20),.tangent 1024 (-788),.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,8),(0,0),(9,10),(11,12)],.donor true #[(13,14),(15,16),(17,18),(0,0),(19,20),(0,0),(21,22)],.donor true #[(23,24),(25,26),(0,0),(27,28),(29,30),(0,0)],.donor true #[(31,32),(33,34),(35,36),(37,0),(0,0)],.solitary 11 1024 (-2) (-12),.donor true #[(38,39),(40,41),(0,42),(43,44)],.donor false #[(45,0),(46,0),(0,0),(47,0)],.donor false #[(48,0),(0,0),(49,0),(0,0)],.donor false #[(50,0),(51,0),(0,0),(52,0)],.donor true #[(53,54),(0,55),(56,57)],.solitary 17 1536 0 (-10),.donor true #[(0,58),(59,60),(61,62)],.donor false #[(63,0),(64,0),(0,0)],.donor false #[(65,0),(0,0),(66,0)],.donor false #[(67,0),(68,0)],.donor false #[(69,0),(70,0)],.silent,.donor false #[(71,0),(72,0)],.donor false #[(73,0),(74,0)],.solitary 26 4608 (-7) (-5),.donor false #[(75,0),(76,0)],.donor false #[(77,0),(78,0)],.silent,.donor false #[(79,0),(80,0)],.donor false #[(81,0),(82,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155708,491836,183296,510806,407552,(-1536984),164864,1128764,(-1536985),847793,835644,880233,(-1536985),1249635,2125863,1297155,903523,(-1536984),114688,4876916,413573,(-1536984),805297,1311837,167936,6972952,192512,1388216,466944,2042841,587836,5103772,32768,(-1536985),2142169,2026781,32768,6811252,32768,3117135,4667123,337920,32768,7288204,183296,3317932,453632,3175503,32768,4815004,536636,2117606,511094,438272,32768,8882664,32768,466944,(-1536984),1417571]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,0,1932209,1536945,1538520,1928152,2806127,0,2860964,1536866,890880,602112,602112,890880,1551439,2830861,1932091,891760,360448,131072,131072,360448,890880,1946704,1536827,602112,131072,0,0,131072,602112,1537104,1536827,602112,131072,0,0,131072,602112,1537104,1932091,890880,360448,131072,131072,360448,890880,1965136,0,1538730,890880,602112,602112,890880,1541160,2845355,0,0,1942042,1541041,1536985,1936017,2825847,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-3),(-2),(-2),0,0,0,0,0,0,0,0,(-1),0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case4
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case5
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,36,96,119,96,33,71,97,76,117,106,73,71,103,107,116,108,49,34,96,109,92,100,51,71,49,110,84,76,46,75,77,111,0,112,77,37,65]
def trueWalletPage0:Array (Array Int):=#[#[],#[(-2048000),(-2048000),(-2039808),(-2048000),(-2048000),(-2039808),(-2048000),(-2048000)],#[0,69632,40960,0,4096,0,0,0],#[0,0,0,4096,8192,8192,0,0],#[0,0,0,0,0,0,8608768,8608768],#[(-3640320),(-3640320),0,0,0,0,(-3640320),(-3640320)],#[(-2920448),0,(-2920448),0,0,(-2920448),(-2920448),(-2920448)],#[(-1935360),(-1935360),(-1935360),(-1921024),(-1921024),(-1935360),(-1935360),(-1908736)]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,14336,14336,0,0,0],#[1935360,1935360,1935360,1935360,1935360,1935360,0,1935360],#[(-1536),(-1536),(-1536),0,0,(-1536),(-1536),(-1536)],#[(-1536),(-1536),(-1536),0,0,8192,8192,8192],#[0,0,0,0,0,8192,0,0],#[0,0,8192,0,0,8192,0,0],#[0,0,0,0,0,12288,0,0],#[(-2150400),(-2150400),(-2109440),(-2150400),(-2150400),(-2109440),(-2150400),(-2150400)]]
def trueWalletPage2:Array (Array Int):=#[#[0,0,0,0,0,0,0,(-4096)],#[0,0,0,0,0,24576,0,0],#[0,0,(-4096),0,0,(-4096),0,(-4096)],#[2150400,2150400,2150400,2150400,2150400,2150400,2150400,2150400],#[4096,32768,4096,32768,8192,4096,4096,0],#[0,8192,0,4096,4096,0,0,0],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)],#[(-2112000),(-2112000),(-2079232),(-2112000),(-2112000),(-2077184),(-2112000),(-2112000)]]
def trueWalletPage3:Array (Array Int):=#[#[2109440,2109440,2109440,2109440,2109440,2109440,2109440,2117632],#[0,0,0,0,0,2048,0,0],#[0,(-1681408),(-1693696),(-1693696),(-1693696),(-1693696),(-1681408),0],#[0,12288,0,0,0,0,0,0],#[(-2150400),(-2150400),(-2109440),(-2150400),(-2150400),(-2150400),(-2150400),(-2150400)],#[3844096,3844096,3844096,3844096,3844096,3844096,3844096,3844096],#[2972672,2991104,3021824,2941952,3021824,3021824,2911232,3021824,2984960,2917376,2839552],#[(-3009536),(-2980864),(-2948096),0,(-3034112),(-2929664),(-3052544),(-3144704),(-3075072),0,(-3081216),0,(-3142656),(-3111936),(-3093504)]]
def trueWalletPage4:Array (Array Int):=#[#[59392,0,47104,139264,0,0,0,(-24576)],#[0,(-8192),(-8192),0,(-8192),(-16384),(-8192),0,(-16384),(-8192),(-8192),(-16384),8192,(-8192),(-8192),(-8192),0,(-8192),(-8192),8192],#[0,0,0,0,0,0,8192,0,0,8192,0,0,0,0,0,0],#[(-57344),(-24576),0,8192,16384,32768,(-24576),16384,8192,0,(-24576)],#[(-32768),(-57344),(-98304),0,0,(-106496),8192,(-98304),49152,(-24576),0,0,0,49152,8192],#[(-57344),(-98304),0,(-32768),(-73728),(-24576),(-98304),49152,(-57344),0,(-32768),0,49152,8192,0],#[0,(-1681408),(-1693696),(-1693696),(-1693696),(-1693696),(-1693696),0],#[0,0,0,6144,6144,0,0,0]]
def trueWalletPage5:Array (Array Int):=#[#[0,1693696,1693696,1693696,1693696,1693696,1693696,0],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),12288],#[0,1943552,1943552,1943552,1943552,1943552,1943552,0],#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[(-1948160),(-1948160),(-1948160),(-1948160),(-1929728),(-1948160),(-1948160),(-1948160)],#[(-102400),(-61440),(-69632),(-98304),(-69632),0,(-69632),(-69632)],#[(-104448),(-79872),(-79872),(-104448),(-104448),(-104448),(-104448),(-79872),(-79872),(-59392),(-129024)]]
def trueWalletPage6:Array (Array Int):=#[#[0,49152,49152,0,0,49152,49152,0],#[(-10240),(-10240),(-10240),(-10240),(-12288),(-10240),22528,(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-12288),(-10240),(-10240),(-10240)],#[2048,10240,10240,0,10240,10240,0,0,10240,10240,10240,10240,0,0,10240,10240,2048,10240,10240,0],#[(-1654784),(-1654784),(-1675264),(-1683456),(-1683456),(-1675264),(-1654784),(-1683456),(-1683456),(-1654784),(-1654784),(-1683456),(-1683456),(-1654784),(-1675264),(-1683456),(-1683456),(-1675264),(-1654784),(-1654784)],#[1652736,1660928,1660928,1652736,1652736,1675264,1675264,1652736,1660928,1660928,1660928,1660928,1662976,1675264,1675264,1652736,1652736,1660928,1660928,1652736],#[4096,0,0,(-20480),2048,(-20480),(-20480),(-20480),(-20480),0,0,0,0,0,0,0,0,(-20480),(-20480),(-20480),0,0,(-20480),4096,4096,0],#[0,0,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0],#[12288,0,0,12288,0,0,0,(-12288),0,(-12288),0,12288,0,0,0,0,12288,40960,0,77824,20480,40960,40960,0,53248,0,0,12288]]
def trueWalletPage7:Array (Array Int):=#[#[(-12288),0,0,(-12288),0,(-20480),(-12288),(-12288),0,0,0,0,(-12288),0,20480,0,(-12288),0,0,(-12288)],#[(-24576),(-36864),(-69632),0,0,(-104448),(-12288),126976,81920,0,47104,0,77824,94208,59392],#[(-59392),0,(-47104),(-139264),0,0,0,24576],#[6144,(-22528),(-22528),6144,6144,(-22528),(-22528),20480,(-22528),(-22528),(-22528),(-22528),0,(-28672),(-18432),0,0,(-22528),(-22528),0],#[(-6144),(-6144),0,22528,22528,0,0,0,(-6144),22528,22528,(-6144),(-6144),22528,22528,(-6144),(-6144),(-6144),(-6144),22528,22528,(-6144),(-6144),(-6144)],#[0,(-30720),(-30720),0,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-30720),(-18432),0,0,(-30720),(-30720),0],#[0,0,0,30720,30720,0,0,0,0,30720,30720,0,0,30720,30720,0,0,0,0,30720,30720,0,0,0],#[0,16384,57344,0,(-32768),73728,(-49152),57344,(-90112),(-16384),0,(-32768),0,(-90112),(-49152)]]
def trueWalletPage8:Array (Array Int):=#[#[49152,90112,0,32768,73728,16384,90112,(-57344),49152,0,32768,0,(-57344),(-16384),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.donor true #[(0,1),(2,3),(0,0),(0,0),(0,4),(0,0),(0,5),(0,6)],.donor true #[(7,8),(9,0),(10,11),(0,0),(12,13),(0,0),(14,0)],.donor true #[(15,16),(17,18),(0,0),(0,0),(19,20),(0,0)],.donor true #[(0,21),(22,23),(0,24),(0,25),(0,0)],.solitary 11 1024 (-2) (-12),.donor true #[(26,27),(28,0),(29,0),(0,0)],.donor false #[(30,0),(31,0),(0,0),(32,0)],.donor false #[(33,0),(0,0),(34,0),(0,0)],.donor false #[(35,0),(36,0),(0,0),(37,0)],.donor true #[(27,38),(39,40),(41,42)],.solitary 17 1536 0 0,.donor true #[(0,43),(44,45),(0,0)],.donor false #[(46,0),(0,0),(0,0)],.donor false #[(47,0),(0,0),(48,0)],.donor false #[(49,0),(50,0)],.donor false #[(51,0),(52,0)],.silent,.donor false #[(53,0),(54,0)],.donor false #[(55,0),(56,0)],.solitary 26 4608 (-7) 5,.donor false #[(57,0),(58,0)],.donor false #[(59,0),(60,0)],.silent,.donor false #[(61,0),(62,0)],.donor false #[(63,0),(64,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,484352,183296,(-1538048),(-1538048),(-1538048),164864,1131520,(-1538048),3710976,834560,931840,(-1538048),3147776,2126848,1316864,890880,(-1538048),(-1538048),4887552,411648,(-1538048),775168,(-1538048),174080,6974464,192512,1349632,2576384,2056192,586752,5114880,32768,(-1538048),4293632,10597376,32768,6823936,32768,1006592,1458176,1990656,32768,7275520,183296,3307520,441344,1021952,32768,4811776,535552,(-1538048),509952,432128,32768,8881152,32768,466944,1647616,(-1538048)]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2861056,1935360,1538048,1538048,1935360,0,0,2861056,1538048,890880,602112,602112,890880,1538048,2861056,1935360,890880,360448,131072,131072,360448,890880,1935360,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1935360,890880,360448,131072,131072,360448,890880,1959936,0,1558528,890880,602112,602112,890880,1538048,2861056,0,0,1935360,1538048,1538048,1935360,2861056,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case5
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case6
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,3,99,81,50,76,99,113,72,48,67,26,96,119,96,24,71,97,76,117,106,73,71,87,107,116,108,49,25,96,109,92,100,51,71,49,110,93,76,44,75,77,111,0,112,77,28,61]
def trueWalletPage0:Array (Array Int):=#[#[],#[1229,819,5598,0,(-137),(-546),(-956),(-1365)],#[4915,4233,4028,3345,3550,7509,6827,3959],#[0,1365,1229,819,410,0,(-410),0],#[(-3891),(-4574),(-614),(-410),(-1092),(-1297),0,0],#[0,137,(-819),0,0,(-1229),(-2185),(-2594)],#[0,3959,4164,0,0,2594,1911,(-956)],#[546,(-410),0,0,0,0,(-1365),(-1775)]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,2867,0],#[2594,3140,0,0,0,0,1365,0],#[0,0,0,0,0,0,2594,1911],#[2594,2731,1775,0,0,4506,410,0],#[(-1980),0,2185,0,0,614,(-68),(-2935)],#[(-1894400),(-1935360),(-1935360),(-1921024),(-1921024),(-1935360),(-1935360),(-1917679)],#[26624,0,0,0,0,0,0,0],#[5122321,5122321,5121570,5129762,5130513,5148194,0,5148945]]
def trueWalletPage2:Array (Array Int):=#[#[36864,36864,36864,36864,36864,36864,0,0],#[(-8943),(-751),3345,0,0,4096,(-751),0],#[36864,36864,36864,0,0,26624,0,0],#[(-8943),(-751),3345,0,0,(-751),0,0],#[36864,50927,36864,0,0,26624,0,0],#[(-3186995),(-3178803),(-3154227),0,0,(-3154227),(-3178052),0],#[0,(-1536),(-1536),0,0,(-13824),(-38400),(-38400)],#[205,4096,4096,0,0,34987,4506,410]]
def trueWalletPage3:Array (Array Int):=#[#[(-2150400),(-2154496),(-2113946),(-2150605),(-2150810),(-2150400),(-2144427),(-2150400)],#[4301,3686,20890,0,0,4096,0,0],#[0,0,205,0,0,0,0,0],#[(-205),(-4301),0,0,0,0,(-3891),0],#[0,0,0,0,0,0,2157363,2153267],#[(-205),3891,4301,8397,4301,205,4096,0],#[(-2867),1229,(-2867),8602,8397,(-2867),1229,0],#[0,4096,0,4096,4096,0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[0,4096,0,4096,0,0,2560,0],#[(-4096),0,0,(-4096),(-4096),0,(-4096),(-4096)],#[(-2110464),(-2110464),(-2110464),(-2110464),(-2110464),(-2081587),(-2107904),(-2110464)],#[4096,1536,1536,4096,1536,1536,1536,1536],#[4096,0,0,0,0,0,0,5632],#[0,11025,3413,0,0,0,4369,0],#[2107904,2107904,2107904,2107904,2107904,2107904,2107904,2107904],#[0,2048,0,0,0,0,0,0]]
def trueWalletPage5:Array (Array Int):=#[#[0,(-1681408),(-1693696),(-1693696),(-1693696),(-1693696),(-1681408),0],#[2048,2048,2048,2048,2185,2048,2048,0],#[0,(-2048),(-2048),2048,(-2048),(-2048),(-2048),(-2048)],#[1693696,1693696,1693696,1693696,1693696,1693696,1693696,1705984],#[2048,13073,4096,2048,2048,0,0,0],#[6658697,6677129,6687198,6566537,6687198,6707849,6518409,6677129,6658697,6566537,6531891],#[(-3011994),(-2983458),(-2799343),(-2873924),0,(-2870682),(-3042714),(-3134874),(-2910413),0,(-2994586),0,(-3138799),(-3025988),(-3007556)],#[(-3691930),(-3554543),0,(-3550618),0,(-3675204),0,(-3687492)]]
def trueWalletPage6:Array (Array Int):=#[#[(-8192),(-18637),(-8192),0,(-8192),1877,(-8192),0,(-16384),(-8192),(-8192),(-8192),0,8192,(-7782),6281,(-7782),(-15974),(-8192),6281],#[(-14473),0,7782,(-410),0,(-410),0,0,0,8192,0,0,0,0,10445,0],#[(-116190),(-139264),(-131072),(-122880),(-114688),(-114688),(-237568),(-131072),(-155648),(-180224),(-117282)],#[98304,73728,(-16384),(-40960),0,(-40960),106496,(-10035),196608,(-8192),0,0,0,180224,90112],#[8192,(-81920),(-93867),0,(-106496),106496,(-81920),131072,2253,0,0,0,114688,24576,0],#[0,(-12288),(-12288),(-12288),(-12288),(-12288),0,0],#[0,(-1669120),(-1681408),(-1681408),(-1681408),(-1681408),(-1681408),0],#[0,0,0,6144,0,0,0,0]]
def trueWalletPage7:Array (Array Int):=#[#[0,1681408,1681408,1681408,1681408,1681408,1681408,0],#[8192,8192,8192,8192,8192,8192,8192,8192],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,1943552,1943552,1943552,1943552,1943552,1943552,0],#[(-4608),(-4608),(-4608),13824,(-4608),(-4608),(-4608),(-4608)],#[(-1948160),(-1948160),(-1948160),(-1929728),(-1948160),(-1948160),(-1948160),(-1933824)],#[0,0,8192,0,0,0,0,0],#[(-2935740),(-2966187),(-2933419),(-2964002),(-2933419),0,(-2931234),(-2931234)]]
def trueWalletPage8:Array (Array Int):=#[#[2828834,2861602,0,2861602,0,2863787],#[(-104038),(-79462),(-79462),(-104038),(-104038),(-104038),(-104038),(-79462),(-79462),(-104038),(-104038)],#[(-410),48742,61235,(-410),(-410),48742,56115,0],#[(-10240),(-10240),(-14336),(-10240),(-10445),(-6827),(-12151),(-10240),(-10240),(-10240),(-10240),(-11332),18432,15872,(-9830),22528,(-6349),1673,(-10035),(-10240)],#[0,10240,11196,(-205),(-1673),9830,1092,0,11332,10240,11196,10240,0,1911,6827,14336,205,10240,10240,0],#[(-2048),(-8192),(-22528),(-30720),(-30720),(-22528),(-2048),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-32768),(-30720),(-30720),(-22528),(-8192),(-8192)],#[0,8192,8192,10240,0,22528,32768,10240,8192,8192,8192,8192,0,22528,22528,0,0,8192,8192,0],#[4096,0,0,(-20480),2048,(-20480),(-20480),(-20480),(-20480),4096,(-20480),(-16384),4096,(-20480),2048,2048,4096,(-20480),(-20480),(-20685),2048,2048,(-20480),(-23757),(-20685),(-20480)]]
def trueWalletPage9:Array (Array Int):=#[#[0,20480,20685,205,23757,0,0,(-4096),20480,(-4096),0,0,0,0,0,0,(-4096),0],#[(-2102477),(-2152448),(-2152448),(-2102272),(-2152448),(-2111488),(-2111488),(-2142379),(-2097971),(-2111488),(-2111488),(-2082816),(-2152448),(-2152448),(-2152585),(-2152585),(-2140297),(-2111488),(-2150263),(-2099200),(-2152038),(-2111488),(-2111488),(-2137975),(-2099268),(-2150195),(-2150400),(-2138112)],#[2138112,2150400,2153404,2137907,2137975,2152038,2140297,2140297,2152585,2152585,2152448,2152448,2140160,2140160,2142379,2152448,2140160,2152448,2152448,2140160],#[(-24576),(-36864),(-221184),(-200192),0,(-195516),(-12288),114551,(-107998),0,(-71134),0,118682,(-58846),(-46558)],#[46558,(-130970),0,(-126839),0,0,0,24576],#[0,(-28672),(-28672),0,0,(-28672),(-24576),0,(-28672),(-28672),(-28672),(-28672),(-6144),(-24576),(-24576),(-6144),(-6144),(-28672),(-28672),0],#[0,0,0,28672,28672,6144,6144,6144,0,28672,28672,0,30720,28672,28672,0,0,0,0,28672,28672,0,0,0],#[0,(-30720),(-30720),0,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),0,(-18432),(-18432),0,0,(-30720),(-30720),0]]
def trueWalletPage10:Array (Array Int):=#[#[0,0,0,30720,30720,0,0,0,8192,30720,30720,0,8192,30720,30720,8192,0,0,0,30720,30720,0,0,0],#[0,16043,107520,91136,0,108066,(-7236),124450,(-110933),106223,0,76254,0,(-87654),3823],#[(-3823),87654,71270,0,94549,(-92638),110933,(-124450),7236,0,(-9148),0,(-107520),(-16043),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9 ++ trueWalletPage10
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent (-68) (-68),.tangent 0 0,.tangent 1024 (-1024),.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,8),(0,0),(9,10),(11,12)],.donor true #[(13,14),(15,16),(17,18),(0,0),(19,20),(0,0),(21,22)],.donor true #[(23,24),(25,26),(0,0),(27,28),(29,30),(0,0)],.donor true #[(31,32),(33,34),(35,36),(37,38),(0,0)],.solitary 11 1024 (-2) (-12),.donor true #[(39,40),(41,0),(42,43),(44,0)],.donor false #[(45,0),(46,0),(0,0),(47,0)],.donor false #[(48,0),(0,0),(49,0),(0,0)],.donor false #[(50,0),(51,0),(0,0),(52,0)],.donor true #[(53,54),(55,56),(57,58)],.solitary 17 1536 2 (-12),.donor true #[(0,59),(60,61),(62,0)],.donor false #[(63,0),(64,0),(0,0)],.donor false #[(65,0),(0,0),(66,0)],.donor false #[(67,0),(68,0)],.donor false #[(69,0),(70,0)],.silent,.donor false #[(71,0),(72,0)],.donor false #[(73,0),(74,0)],.solitary 26 4608 (-5) (-7),.donor false #[(75,0),(76,0)],.donor false #[(77,0),(78,0)],.silent,.donor false #[(79,0),(80,0)],.donor false #[(81,0),(82,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,250264,155648,492544,183296,514323,(-1538048),(-1538046),164864,1160872,(-1538048),7366283,834562,799472,(-1538048),6376996,2126848,(-1538047),891290,(-1538046),114688,4875128,411648,(-1538046),783498,(-1538045),167936,6974464,192512,1487124,468480,2043904,586752,5102728,32768,(-1538048),2141184,7030854,32768,6809600,32768,3115044,1488966,337920,32768,7289856,183296,1153229,453632,3176996,32768,4809728,535552,(-1538045),509952,438272,32768,8880200,32768,466944,(-1538046),1402336]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2857779,1932084,1538048,1538048,1932288,2820913,0,0,1538049,890880,602112,602112,890880,1548115,2829105,1936589,890880,360448,131072,131072,360448,890880,1951742,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1932493,890880,360448,131072,131072,360448,890880,1935360,0,1538456,890880,602112,602112,890880,1552519,2830266,0,0,1933242,1538251,1538048,1933447,2841868,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,(-2),0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case6
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case7
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,23,96,119,96,18,71,97,76,117,106,73,71,91,107,116,108,49,19,96,109,92,100,51,71,49,110,101,76,115,75,77,111,0,112,77,29,60]
def trueWalletPage0:Array (Array Int):=#[#[],#[0,(-8192),(-8192),(-12288),(-12288),(-22528),(-28672),0],#[110592,106496,102400,98304,98304,90112,77824,73728],#[0,36864,32768,24576,18432,10240,4096,0],#[(-77824),(-81920),(-86016),(-90112),(-94208),0,(-4096),0],#[8192,8192,4096,0,0,(-14336),0,(-28672)],#[(-28672),(-32768),(-36864),0,0,(-57344),(-61440),(-65536)],#[0,0,0,0,0,0,0,(-36864)]]
def trueWalletPage1:Array (Array Int):=#[#[36864,36864,32768,0,0,14336,0,0],#[36864,0,28672,0,0,8192,4096,0],#[531968,537088,537088,547328,547328,537088,537088,547328],#[380416,380416,380416,390656,390656,380416,380416,0],#[(-547328),(-537088),(-537088),(-531968),(-473600),(-492032),0,(-461312)],#[(-47104),(-36864),(-36864),(-36864),(-36864),0,0,(-6144)],#[13824,18944,18944,0,0,29184,18944,29184],#[(-61440),(-61440),(-30720),0,0,(-30720),0,0]]
def trueWalletPage2:Array (Array Int):=#[#[(-10240),(-5120),0,0,0,13824,0,0],#[(-18432),(-18432),(-2048),0,0,2048,(-8192),0],#[(-20480),0,(-10240),0,0,0,0,0],#[0,(-275456),(-273408),0,0,(-265216),(-265216),(-265216)],#[28672,24576,57344,28672,28672,57344,28672,28672],#[681984,686080,681984,681984,681984,665600,681984,661504],#[4096,0,(-24576),0,0,0,0,(-28672)],#[(-659456),0,(-663552),0,0,(-679936),0,(-679936)]]
def trueWalletPage3:Array (Array Int):=#[#[0,0,(-4096),36864,36864,0,4096,0],#[(-2048),24576,(-6144),36864,(-6144),(-18432),20480,0],#[0,(-4096),(-4096),(-4096),(-4096),(-4096),0,0],#[0,0,(-4096),0,0,(-4096),(-4096),0],#[732672,732672,732672,732672,732672,732672,732672,732672],#[1536,1536,5632,1536,1536,1536,1536,1536],#[0,0,0,16384,0,0,0,0],#[(-731136),(-731136),(-731136),(-731136),(-731136),(-731136),(-731136),(-731136)]]
def trueWalletPage4:Array (Array Int):=#[#[0,0,0,0,0,8192,0,0],#[0,1128448,1128448,1128448,1128448,1128448,1128448,0],#[0,26624,26624,26624,26624,26624,26624,0],#[0,0,40960,0,0,0,0,0],#[0,0,32768,0,0,0,0,0],#[(-24576),(-24576),(-24576),(-24576),(-24576),(-24576),(-24576),0],#[(-1103872),(-1101824),(-1103872),(-1103872),(-1103872),(-1103872),(-1101824),(-1103872)],#[(-2048),(-2048),(-2048),0,0,(-2048),(-2048),0]]
def trueWalletPage5:Array (Array Int):=#[#[(-6144),0,30720,0,0,(-12288),(-43008),(-37888),(-68608),0,0],#[7168,(-6144),(-6144),12288,(-12288),0,(-30720),(-153600),0,0,0,0,0,0,0],#[(-8192),(-16384),(-8192),0,(-8192),(-8192),6144,0,(-8192),(-8192),(-8192),(-8192),0,0,6144,(-8192),6144,(-8192),(-18432),(-8192)],#[0,10240,0,(-14336),0,0,0,0,0,0,0,0,0,0,8192,0],#[(-10240),(-8192),(-2048),4096,22528,38912,(-55296),32768,24576,0,(-40960)],#[(-55296),(-63488),(-143360),(-151552),(-38912),0,(-4096),(-133120),30720,(-47104),0,0,0,40960,(-32768)],#[(-10240),(-96256),(-104448),15360,0,8192,(-86016),77824,(-34816),0,0,0,88064,14336,0],#[0,1155072,1155072,1155072,1155072,1155072,1155072,0]]
def trueWalletPage6:Array (Array Int):=#[#[0,0,0,0,2048,0,0,0],#[0,(-1155072),(-1155072),(-1153024),(-1153024),(-1155072),(-1155072),0],#[0,(-4096),(-4096),(-4096),18432,(-4096),(-4096),0],#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,(-909312),(-909312),(-909312),(-909312),(-909312),(-909312),0],#[(-4608),(-4608),(-4608),(-4608),9728,(-4608),(-4608),(-4608)],#[904704,904704,904704,904704,904704,904704,904704,904704],#[(-102400),0,(-69632),(-108544),(-69632),0,(-83968),(-55296)]]
def trueWalletPage7:Array (Array Int):=#[#[(-47104),0,0,0,0,0],#[(-55296),(-30720),(-30720),(-55296),(-79872),(-55296),(-55296),(-30720),(-30720),(-55296),(-30720)],#[(-49152),0,0,(-49152),0,0,0,0],#[2048,2048,2048,22528,26624,(-8192),2048,(-6144),2048,2048,2048,2048,0,2048,10240,2048,2048,2048,2048,2048],#[(-12288),(-2048),(-2048),(-12288),(-2048),(-10240),(-12288),(-10240),(-2048),(-2048),(-2048),(-2048),(-4096),(-12288),14336,(-2048),(-12288),(-2048),(-2048),0],#[0,0,(-14336),(-22528),(-22528),(-14336),0,(-22528),(-22528),0,0,(-22528),(-22528),0,(-14336),(-22528),(-22528),(-14336),0,0],#[0,0,0,0,0,14336,14336,0,0,0,0,0,0,14336,14336,0,0,0,0,0],#[(-161792),(-161792),(-174080),(-194560),(-176128),(-176128),(-194560),(-194560),(-194560),(-161792),(-176128),(-182272),(-161792),(-161792),(-176128),(-176128),(-161792),(-194560),(-194560),(-194560),(-182272),(-182272),(-194560),(-174080),(-161792),(-161792)]]
def trueWalletPage8:Array (Array Int):=#[#[174080,161792,161792,174080,174080,174080,174080,161792,161792,161792,161792,174080,174080,174080,174080,161792,161792,198656],#[710656,710656,710656,722944,710656,698368,710656,710656,720896,698368,702464,714752,710656,710656,710656,710656,722944,710656,710656,722944,710656,710656,710656,710656,722944,710656,710656,722944],#[(-722944),(-710656),(-710656),(-722944),(-710656),(-710656),(-722944),(-722944),(-708608),(-710656),(-710656),(-710656),(-714752),(-710656),(-710656),(-710656),(-722944),(-710656),(-710656),(-710656)],#[0,(-28672),(-28672),0,0,(-24576),(-28672),0,(-28672),(-28672),(-28672),(-28672),(-10240),(-24576),(-24576),0,(-10240),(-28672),(-28672),0],#[0,0,0,28672,28672,10240,0,10240,0,28672,28672,0,0,28672,28672,0,0,0,0,28672,28672,0,0,0],#[4096,(-26624),(-26624),0,4096,(-26624),(-14336),0,(-26624),(-26624),(-26624),(-26624),0,(-30720),(-14336),0,0,(-26624),(-26624),0],#[0,0,0,26624,26624,0,0,0,0,26624,26624,0,0,26624,26624,0,0,(-4096),0,26624,26624,(-4096),0,0],#[0,16384,122880,135168,(-32768),0,(-40960),126976,(-49152),83968,0,0,0,(-45056),61440]]
def trueWalletPage9:Array (Array Int):=#[#[(-61440),45056,57344,(-100352),0,(-83968),49152,(-126976),40960,0,0,0,(-122880),(-16384),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,0),(0,0),(0,0),(8,9)],.donor true #[(10,11),(12,13),(14,15),(0,0),(16,17),(0,0),(18,19)],.donor true #[(20,21),(22,23),(0,0),(0,0),(24,25),(0,0)],.donor true #[(26,27),(28,29),(0,30),(31,0),(0,32)],.solitary 11 1024 (-2) (-12),.donor true #[(33,34),(35,36),(37,37),(38,39)],.donor false #[(40,0),(41,0),(0,0),(0,0)],.donor false #[(42,0),(0,0),(43,0),(0,0)],.donor false #[(44,0),(45,0),(0,0),(46,0)],.donor true #[(0,47),(48,49),(50,51)],.solitary 17 1536 2 2,.donor true #[(0,52),(53,54),(0,0)],.donor false #[(55,0),(56,0),(0,0)],.donor false #[(57,0),(0,0),(58,0)],.donor false #[(59,0),(60,0)],.donor false #[(61,0),(62,0)],.silent,.donor false #[(63,0),(64,0)],.donor false #[(65,0),(66,0)],.solitary 26 4608 (-5) 7,.solitary 27 3072 5 7,.donor false #[(67,0),(68,0)],.silent,.donor false #[(69,0),(70,0)],.donor false #[(71,0),(72,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,480256,183296,595968,1310720,1310720,156672,1119232,1310720,676864,822272,851968,1310720,667136,(-726016),604160,927744,1310720,122880,4887552,233472,1310720,727552,1486848,167936,6974464,196608,1310720,462848,(-796672),574464,5114880,32768,1310720,396288,1939456,32768,6823936,32768,250880,1437696,329728,32768,7275520,183296,1310720,437248,(-804864),32768,4811776,523264,4963328,497664,438272,32768,8881152,32768,462848,1310720,1374208]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2852864,1945600,1550336,1550336,1945600,2863104,0,2857984,1550336,894976,602112,602112,894976,1550336,0,1945600,894976,360448,131072,131072,360448,894976,1947648,1550336,602112,131072,0,0,131072,602112,1550336,1550336,602112,131072,0,0,131072,602112,1550336,1953792,894976,360448,131072,131072,360448,894976,1972224,0,1566720,894976,602112,602112,894976,1550336,0,0,0,1945600,1550336,1550336,1957888,2873344,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case7
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case8
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,21,96,119,96,15,71,97,76,117,106,73,71,118,107,116,108,49,16,96,109,92,100,51,71,49,110,101,76,38,75,77,111,0,112,77,30,58]
def trueWalletPage0:Array (Array Int):=#[#[],#[3133,4627,1494,(-2602),(-5734),(-8867),(-12963),(-16096)],#[6963,144,3277,4096,4096,8192,12288,12288],#[0,16096,12963,8867,7517,2602,(-1494),0],#[(-15421),(-12288),(-8192),(-8192),(-4096),0,0,0],#[0,1494,(-1638),0,0,(-12000),(-16096),(-19228)],#[(-2835327),(-2838892),(-2834796),0,0,(-2826604),(-2823471),(-2823471)],#[0,(-3133),0,0,0,0,0,0]]
def trueWalletPage1:Array (Array Int):=#[#[2842988,2847084,0,0,0,0,2858409,0],#[20192,20723,17590,0,0,7229,4096,0],#[(-19517),0,(-15421),0,0,(-8192),(-4096),0],#[(-10752),(-12288),(-15443),(-5203),(-5203),(-12288),(-12288),0],#[(-4384),0,6842,11226,15610,9709,14093,0],#[0,11909,11909,61880,34770,34770,0,41711],#[(-25319),(-18478),(-14093),(-7251),47893,1517,0,0],#[(-10752),(-10752),(-512),0,0,(-6940),(-12288),0]]
def trueWalletPage2:Array (Array Int):=#[#[(-26836),(-22452),(-15610),0,0,0,4384,(-1517)],#[23040,33614,45902,0,0,57810,57810,52463],#[(-25319),(-18478),2071,0,0,1517,1517,0],#[(-34770),0,(-11909),0,0,0,0,0],#[0,25300,32142,0,0,40911,39394,46235],#[3277,(-9011),1638,3277,43964,20480,42735,44783,1638,4096,1638,4096,(-819),0,11469,7373,0,4096,(-819),2867],#[(-9830),0,(-4096),55706,(-4096),0,14746,0],#[(-5734),(-9830),(-22118),(-20480),2458,(-1638),(-61440),24697,(-57344),2458,0,(-1638),0,0,4096,0,(-12288),(-32768)]]
def trueWalletPage3:Array (Array Int):=#[#[0,6963,0,0,0,0,0,0],#[0,5734,(-2458),(-1229),(-1229),(-1229),0,0],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)],#[2355,2355,3584,3584,3584,4813,4813,4813],#[2560,0,0,0,0,0,0,0],#[(-2458),(-2458),(-2458),(-1229),(-1229),(-1229),0,0],#[(-2458),(-2458),(-1229),(-1229),(-819),0,0,0],#[(-2458),(-2458),0,(-1229),(-1229),0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[0,(-1365),(-1092),0,137,137,2731,0],#[0,0,40414,0,0,0,0,0],#[(-4233),(-3140),(-2867),(-2867),(-2731),(-137),(-137),0],#[0,0,0,0,15838,0,0,15974],#[0,0,0,2731,2731,2867,3823,4096],#[(-137),0,0,2731,2731,2731,3823,4096],#[2968166,2968166,2986598,2957782,2986598,2986598,2965299,2968166,2949734,2882150,2802278],#[(-2898679),(-2867959),(-2849527),(-2588300),(-2947831),0,(-2953975),(-3005705),(-2992742),0,(-2998886),0,(-3033847),(-3009271),0]]
def trueWalletPage5:Array (Array Int):=#[#[12288,41104,0,0,0,0,0,0],#[410,(-7782),(-8192),0,(-9421),(-16384),(-1229),0,(-9421),(-8192),(-9421),(-18796),(-1229),(-6963),12023,(-6963),986,(-7782),(-14677),(-6485)],#[(-1229),6485,(-410),(-9178),(-1229),0,10604,1229,0,1229,0,1229,0,0,(-410),0],#[(-87078),(-37926),3034,27610,38958,55342,26116,55342,30766,26670,14382],#[(-88110),(-96302),(-137262),(-123434),(-71726),0,(-47150),(-126445),46118,(-28672),0,0,0,46118,0],#[24675,(-117843),(-104979),(-67630),0,(-35392),(-114688),65536,(-24576),0,0,0,65536,24576,0],#[0,(-11059),(-11059),(-11059),(-11059),(-11059),0,0],#[0,(-1672670),(-1684958),(-1683729),(-1683729),(-1683729),(-1680862),0]]
def trueWalletPage6:Array (Array Int):=#[#[0,0,0,2048,0,0,0,0],#[0,1676766,1676766,1679633,1679633,1679633,1680862,0],#[6963,6963,6963,6963,6963,6963,6963,6963],#[0,0,0,2867,2867,2867,4096,21163],#[0,1945873,1945873,1945873,1945873,1945873,1945873,0],#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),12049],#[(-1918259),(-1950481),(-1950481),(-1932049),(-1932049),(-1947614),(-1946385),(-1946385)],#[0,0,8329,0,0,0,0,0]]
def trueWalletPage7:Array (Array Int):=#[#[(-2867),(-2458),0,0,0,0,0,0],#[(-104448),(-79872),(-79872),(-104448),(-129024),(-101990),(-48742),(-77414),(-77414),(-101990),(-77824)],#[(-2458),60333,46694,(-2458),0,49152,49152,0],#[(-2125824),(-2125824),(-2127053),(-2095377),(-2093739),(-2108621),(-2094148),(-2092510),(-2127462),(-2124595),(-2127462),(-2124595),(-2094148),(-2124595),(-2105609),(-2095377),(-2093739),(-2125005),(-2125824),(-2125824)],#[2115584,2126234,2125824,2115584,2125005,2143437,2114355,2117222,2124595,2127462,2124595,2127462,2118739,2117222,2108621,2127053,2115584,2125824,2125824,2137558],#[(-2048),(-2048),(-22528),(-29491),(-29491),(-31539),(-6963),(-29491),(-29491),(-6963),(-6963),(-29491),(-29491),(-6963),(-34406),(-29491),(-29491),(-31539),(-6963),(-6963)],#[9011,6963,6963,11878,9011,31539,34406,13107,6963,6963,6963,6963,9011,31539,22528,0,9011,6963,6963,0],#[17749,(-2731),0,(-4369),(-2731),(-23211),(-2731),(-20480),(-1911),20480,0,(-22391),(-1911),20480,0,(-1911),18569,(-3959),1244,(-4369),0,0,(-2731),(-3671),(-18007),(-2731)]]
def trueWalletPage8:Array (Array Int):=#[#[(-17749),17598,18007,(-2473),3671,(-21724),(-16521),(-18569),(-20480),3671,(-20480),(-18569),0,0,(-17749),7767,(-17749),0],#[12288,0,(-1229),11059,(-2185),0,0,0,10513,(-14473),(-410),11878,(-1502),(-410),(-2321),(-410),54082,0,(-410),11878,(-12288),0,(-137),(-1502),73728,0,(-137),71263],#[(-12151),137,1229,(-12288),1502,18569,(-11878),(-9967),410,2321,410,1502,(-11878),2185,0,2185,(-11059),1229,0,(-12288)],#[(-158371),(-152227),(-169430),(-454656),(-105897),0,(-67440),(-12553),(-12288),0,0,0,36599,12288,0],#[(-24576),(-48887),0,0,0,0,0,0],#[(-2867),(-22528),(-22528),0,6144,(-18432),(-17203),0,(-22528),(-22528),(-22528),(-22528),6144,(-18432),(-17203),0,(-2867),(-22528),(-22528),0],#[0,0,0,22528,22528,2867,0,(-6144),24030,22528,22528,29355,24030,22528,22528,29355,0,(-6144),0,22528,22528,2867,(-6144),26897],#[(-2867),(-30720),(-30720),0,(-7251),(-18432),(-17203),0,(-30720),(-30720),(-30720),(-30720),0,(-18432),(-17203),0,(-2867),(-30720),(-30720),0]]
def trueWalletPage9:Array (Array Int):=#[#[0,10513,0,30720,30720,2867,0,0,7646,30720,30720,12971,0,30720,30720,0,0,7251,0,30720,30720,2867,0,0],#[(-16384),0,33997,17613,(-34505),0,(-48211),58140,(-127962),(-29271),0,(-45655),0,(-100253),0],#[(-36265),100253,83869,50639,0,29271,127962,(-58140),48211,0,34505,0,(-33997),0,0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 (-205),.tangent 0 (-478),.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(0,0),(0,0),(7,8),(9,10)],.donor true #[(11,12),(13,14),(15,16),(0,0),(17,18),(0,0),(19,20)],.donor false #[(21,0),(22,0),(0,0),(0,0),(23,0),(0,0)],.donor true #[(24,25),(26,27),(28,29),(0,30),(0,31)],.solitary 11 1024 (-2) (-12),.donor true #[(0,32),(33,34),(35,36),(0,37)],.donor false #[(38,0),(39,0),(0,0),(40,0)],.donor false #[(41,0),(0,0),(42,0),(0,0)],.donor false #[(43,0),(44,0),(0,0),(45,0)],.donor true #[(46,47),(48,49),(50,51)],.solitary 17 1536 2 2,.donor true #[(0,52),(53,54),(55,56)],.solitary 19 2048 0 (-2),.donor false #[(57,0),(0,0),(58,0)],.donor false #[(59,0),(60,0)],.donor false #[(61,0),(62,0)],.silent,.donor false #[(63,0),(64,0)],.donor false #[(65,0),(66,0)],.solitary 26 4608 (-5) 7,.donor false #[(67,0),(68,0)],.donor false #[(69,0),(70,0)],.silent,.donor false #[(71,0),(72,0)],.donor false #[(73,0),(74,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,251085,156263,484148,184525,516089,393095,614333,163635,1123124,155785,3656226,833674,941034,(-1539140),1247407,2130398,1281981,889788,(-1539140),115917,4884206,428375,608393,743903,(-1539139),175309,6979245,193741,(-1539139),465715,2040491,587093,5112490,32768,(-1539140),450765,4850689,32768,6820590,32768,3120265,1482333,337920,32768,7278866,184525,1130823,457728,1024820,32768,4815122,533437,4960651,508860,433357,32768,8876371,32768,468173,1657535,1385139]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2839209,1933994,1539140,1539140,1935223,2853303,0,2842532,1536682,889651,600883,600883,892518,1557572,0,1932765,889651,359219,131072,131072,360448,893747,1971678,1536273,600883,131072,0,0,131072,600883,1541598,1536273,600883,131072,0,0,131072,600883,1541598,1935921,889651,359219,131072,131072,360448,896902,1971678,0,1558126,889651,600883,600883,892518,1541188,2897373,0,0,1956932,1539140,1539140,1957197,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,(-1),0,(-1),0,0,(-1),0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case8
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case9
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,83,50,76,99,113,72,48,67,22,96,119,96,16,71,97,76,117,106,73,71,90,107,116,108,49,17,96,109,92,100,51,71,49,110,101,76,43,75,77,111,0,112,77,30,59]
def trueWalletPage0:Array (Array Int):=#[#[],#[64000,64000,64000,64000,64000,64000,64000,64000],#[0,(-64000),(-64000),(-55808),(-64000),(-64000),(-64000),(-64000)],#[13056,10076,10076,20480,15268,12288,12288,24576],#[(-4864),0,(-942),(-942),3922,0,0,0],#[(-24576),(-12288),(-12288),0,0,0,0,2212],#[(-9728),(-4864),(-4864),(-942),(-942),(-942),0,0],#[29000,26020,23040,0,0,28232,25252,37540]]
def trueWalletPage1:Array (Array Int):=#[#[1062492,1065472,1077760,0,0,1079644,1079644,1076244],#[(-14500),(-17480),(-4270),0,0,2980,2980,0],#[(-9728),(-2980),1516,0,0,(-942),(-942),0],#[(-17480),0,(-9308),0,0,2980,0,0],#[0,(-1049262),(-1045524),0,0,(-1047982),(-1053358),(-1052416)],#[(-39219),(-38400),(-41677),(-41677),(-41677),(-5632),(-38400),(-37530)],#[3277,0,32768,819,(-2458),1638,0,2458],#[(-3328),0,2458,0,0,0,0,(-3277)]]
def trueWalletPage2:Array (Array Int):=#[#[0,0,819,0,0,(-1638),0,(-819)],#[44954,0,0,0,0,0,45824,0],#[0,0,0,0,0,0,574925,571648],#[(-4147),(-51),(-4096),0,4096,0,4096,0],#[(-574106),(-547430),(-573286),(-563814),(-543334),(-575744),(-554496),(-572058)],#[0,0,0,4096,0,0,0,0],#[0,2560,0,0,0,0,0,0],#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)]]
def trueWalletPage3:Array (Array Int):=#[#[2560,0,0,0,0,0,0,0],#[0,377344,377344,377344,377344,377344,389632,0],#[0,26624,26624,26624,26624,26624,26624,0],#[0,(-2048),(-2048),(-2048),(-2048),(-2048),(-2048),(-2048)],#[0,0,0,0,768,33536,0,0],#[(-24576),(-24576),(-24576),(-24576),(-24576),(-24576),(-24576),0],#[(-350720),(-350720),(-350720),(-350720),(-350720),(-350720),(-350720),(-350720)],#[(-2048),(-2048),(-2048),(-2048),(-2048),(-2048),0,0]]
def trueWalletPage4:Array (Array Int):=#[#[870144,870144,888576,864000,888576,888576,833280,870144,839424,771840,691968],#[(-771840),(-765696),(-741120),(-747264),(-808704),0,(-839424),(-919296),(-894720),0,(-900864),0,(-943872),(-904960),(-925440)],#[24576,49152,0,0,0,0,0,(-129024)],#[0,(-8192),(-8192),0,(-8192),10240,0,0,(-8192),(-8192),(-8192),(-8192),0,0,(-2058),(-8192),1690,(-6502),(-8192),0],#[0,0,(-1690),(-6134),0,0,0,0,0,0,0,0,0,0,0,0],#[(-41677),(-6861),(-17101),(-8909),(-2765),13619,(-36250),973,(-7219),(-15411),(-36250)],#[(-9165),(-30003),(-67226),(-48026),(-9165),0,(-5427),(-63488),33485,(-24576),0,0,0,37222,0],#[(-30003),(-67226),(-48026),(-9165),0,(-5427),(-63488),33485,(-24576),0,0,0,37222,0,0]]
def trueWalletPage5:Array (Array Int):=#[#[0,403968,403968,403968,403968,403968,403968,0],#[0,(-403968),(-403968),(-403968),(-403968),(-403968),(-403968),0],#[0,(-4096),(-4096),(-4096),16384,(-4096),(-4096),0],#[0,(-160256),(-160256),(-160256),(-160256),(-160256),(-160256),0],#[(-4608),(-4608),(-4608),7680,(-4608),(-4608),(-4608),(-4608)],#[155648,155648,155648,155648,155648,155648,155648,155648],#[(-815411),0,(-818278),(-814592),(-803533),0,(-808397),(-808397)],#[705997,0,0,738765,0,0]]
def trueWalletPage6:Array (Array Int):=#[#[(-92508),(-67932),(-67932),(-92508),(-117084),(-49500),(-92508),(-67932),(-67932),(-92508),(-92508)],#[(-11940),37212,37212,(-11940),0,37212,37212,0],#[(-10240),(-10240),(-10240),(-10240),(-10240),8192,(-10240),(-10240),(-10240),(-10240),(-10240),(-10240),(-12288),(-10240),(-2048),(-8550),(-10240),(-10240),(-8550),(-10240)],#[0,10240,8550,(-1690),10240,2048,0,2048,10240,10240,10240,10240,0,0,0,10240,0,10240,10240,0],#[8192,8192,(-6144),(-14336),(-14336),(-6144),8192,(-14336),(-14336),8192,8192,(-14336),(-14336),8192,(-6144),(-14336),(-14336),(-6144),8192,8192],#[0,(-8192),(-8192),0,0,6144,6144,0,(-8192),(-8192),(-8192),(-8192),0,6144,6144,0,0,(-8192),(-8192),0],#[7066,15206,0,(-20480),(-13414),(-1178),(-17562),(-20480),(-17562),(-17562),(-38042),(-1178),15206,(-17562),(-38042),(-5274),15206,(-17562),(-17562),(-17562),(-17562),(-38042),(-17562),2918,2918,(-17562)],#[(-2918),17562,(-2918),(-2918),(-2918),(-2918),(-2918),(-15206),17562,(-15206),17562,(-2918),0,0,(-2918),(-15206),(-7066),0]]
def trueWalletPage7:Array (Array Int):=#[#[(-26112),(-38400),(-39168),(-26880),(-36352),(-3584),(-37120),(-17920),14848,(-3584),(-3584),(-24064),(-36352),(-36352),(-36352),(-36352),18944,(-3584),(-3584),29184,(-22374),(-34662),(-37120),(-36352),22682,(-34662),(-37120),(-13312)],#[24832,38400,38400,22374,36352,22374,24064,24064,36352,36352,36352,36352,24064,24064,24832,36352,26880,39168,38400,26112],#[(-155290),(-167578),(-168346),(-183962),(-128154),0,(-68352),15616,(-12288),0,0,0,43930,2560,14848],#[(-14848),(-56218),0,0,0,0,0,155290],#[0,(-28672),(-28672),0,0,(-28672),(-28672),0,(-28672),(-28672),(-28672),(-28672),0,(-28672),(-28672),0,0,(-28672),(-28672),0],#[0,0,0,28672,28672,0,0,0,0,28672,28672,0,0,28672,28672,0,0,0,0,28672,28672,0,0,0],#[0,(-24576),(-24576),0,0,(-12288),(-30720),0,(-24576),(-24576),(-24576),(-24576),0,(-12288),(-30720),0,0,(-24576),(-24576),0],#[0,0,0,24576,24576,0,0,0,0,24576,24576,0,0,24576,24576,0,0,0,0,24576,24576,0,0,0]]
def trueWalletPage8:Array (Array Int):=#[#[0,16384,51149,34765,(-9728),0,(-8960),51149,(-43776),24525,0,17101,0,(-43776),(-9011)],#[9011,43776,27392,(-17101),0,(-24525),43776,(-51149),8960,0,9728,0,(-51149),(-16384),0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 1024 (-1024),.tangent 0 0,.donor true #[(1,0),(2,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],.donor true #[(3,4),(5,6),(7,8),(0,0),(9,10),(0,0),(11,12)],.donor true #[(13,14),(15,16),(0,0),(17,18),(19,20),(0,0)],.donor true #[(21,22),(0,23),(23,24),(0,0),(0,0)],.solitary 11 1024 (-2) (-12),.donor true #[(25,26),(27,28),(29,29),(30,31)],.donor false #[(32,0),(33,0),(0,0),(34,0)],.donor false #[(35,0),(0,0),(36,0),(0,0)],.donor false #[(37,0),(38,0),(0,0),(39,0)],.donor true #[(0,40),(0,41),(42,42)],.solitary 17 1536 2 2,.donor true #[(0,43),(44,45),(0,0)],.donor false #[(46,0),(47,0),(0,0)],.donor false #[(48,0),(0,0),(49,0)],.donor false #[(50,0),(51,0)],.donor false #[(52,0),(53,0)],.silent,.donor false #[(54,0),(55,0)],.donor false #[(56,0),(57,0)],.solitary 26 4608 (-5) 7,.donor false #[(58,0),(59,0)],.donor false #[(60,0),(61,0)],.silent,.donor false #[(62,0),(63,0)],.donor false #[(64,0),(65,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,486400,183296,559616,403456,559616,164864,1133568,559616,1544960,820224,832307,559616,1223168,23040,559617,888484,559616,131072,4875264,408422,559616,1852580,559616,167936,6974464,198656,1363917,458240,(-47616),572416,5102592,32768,559616,394240,3309262,32768,6809600,32768,992256,1431378,321536,32768,7289856,183296,559617,435200,693248,32768,4824064,521216,2102682,495616,438272,32768,8881152,32768,460800,559616,1356544]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2870374,1948416,1552384,1552384,1945958,2866278,0,2860646,1552384,897024,602112,602112,897024,1570816,0,1947648,897024,360448,131072,131072,360448,897024,1949696,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1951744,897024,360448,131072,131072,360448,897024,1961984,0,1574912,897024,602112,602112,897024,1552384,2896640,0,0,1955482,1554074,1552384,1953024,2886912,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,0,(-1),0,0,0,0,0,(-1),0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case9
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case10
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,12,96,119,96,8,71,97,76,117,106,73,71,88,107,116,108,49,9,96,109,92,100,51,71,49,110,115,76,41,75,77,111,0,112,77,27,55]
def trueWalletPage0:Array (Array Int):=#[#[],#[0,819,819,(-410),(-410),410,819,1638],#[614,1024,1434,0,(-1434),(-1024),(-614),(-205)],#[0,410,(-819),0,0,0,(-1229),(-410)],#[1843,410,819,1229,1638,2048,614,0],#[(-1229),(-410),410,0,0,1638,0,410],#[819,1229,1638,0,0,1024,1434,0],#[1229,1229,0,0,0,0,0,2867]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,0,(-1434)],#[2458,3277,0,0,0,0,0,4096],#[4096,4506,0,0,0,0,2867,3277],#[(-5325),(-4506),(-3686),0,0,(-2458),0,(-3686)],#[(-2458),0,(-1638),0,0,(-4096),(-3686),(-3277)],#[4769,(-9567),(-14336),0,0,(-9567),(-9567),14482],#[4769,0,0,14336,14336,0,4769,0],#[0,24049,38385,52721,52721,52721,0,57490]]
def trueWalletPage2:Array (Array Int):=#[#[0,0,(-4769),0,146,146,0,146],#[9567,(-4769),9567,0,0,47952,47952,45904],#[0,0,4769,0,0,5061,5061,5061],#[0,0,24049,0,0,50673,0,43154],#[(-1536),3233,3379,0,0,3525,3379,3379],#[(-37873),(-13824),512,0,0,12800,0,0],#[0,0,0,0,0,0,(-146),0],#[(-4096),0,0,(-4769),(-4769),(-3584),380,(-2662)]]
def trueWalletPage3:Array (Array Int):=#[#[5149,4476,8572,4476,3043,4096,0,5149],#[4257,5442,6627,0,0,4769,0,0],#[3716,0,0,0,0,(-4476),0,(-1053)],#[7812,4769,0,0,0,0,0,9245],#[0,0,0,0,0,0,3803,(-293)],#[(-5149),0,0,0,(-3043),(-4769),(-673),(-3716)],#[673,4769,4096,0,293,(-380),0,(-4096)],#[0,0,0,4096,4096,0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[0,4096,4096,0,0,4096,4096,0],#[(-2560),(-2560),0,(-2560),(-2560),0,(-2560),(-2560)],#[0,0,6144,(-6144),0,0,(-30720),0,0,0,0],#[(-12288),0,0,0,(-18432),0,0,(-1755),0,0,0,0,(-24576),(-1346),(-24576)],#[12288,18432,(-6144),12288,0,0,0,0],#[28526,20158,15536,23728,28526,16238,31393,32622,23201,24430,2721,(-146),10913,44910,31539,24430,31539,6963,0,8192],#[(-16384),(-8192),11557,(-39731),(-32622),(-15536),(-5998),(-10913),(-32622),(-31393),0,0,0,(-23728),(-28350),(-36718)],#[(-35518),2867,0,0,(-1609),9772,2458,9772,2458,614,(-7578)]]
def trueWalletPage5:Array (Array Int):=#[#[(-20626),(-22469),(-40287),(-59363),(-9275),(-41253),1668,(-46168),27824,(-20012),0,0,0,22821,(-878)],#[(-3628),(-48976),(-60328),(-17086),(-49064),0,(-53979),20012,(-27824),0,0,0,20012,2662,(-497)],#[0,12288,0,0,0,0,0,0],#[(-4096),(-4096),(-4096),18432,18432,(-4096),(-4096),(-2662)],#[(-4096),(-4096),(-4096),18432,16998,(-4096),(-4096),(-4096)],#[20480,(-18432),(-18432),0,0,(-18432),(-18432),20480],#[(-4608),(-4608),(-2560),(-4608),(-4608),(-2560),(-4608),(-4608)],#[13824,13824,13824,13824,13824,13824,13824,13824]]
def trueWalletPage6:Array (Array Int):=#[#[4359,(-11103),0,(-2911),0,0,11864,11864],#[(-114264),(-81496),0,0,0,(-69632)],#[(-24576),0,0,(-7578),0,0,(-6144),0,0,0,0],#[(-79872),0,12376,(-79872),(-79872),(-24576),(-30720),0],#[0,0,0,0,0,(-7109),0,0,0,0,0,0,0,0,0,1434,0,(-4096),1434,0],#[0,0,(-1434),(-11674),4096,0,(-10240),(-10240),0,0,0,0,(-10240),(-4096),7109,0,(-10240),0,0,(-10240)],#[24576,24576,10240,2048,2048,0,24576,2048,2048,24576,24576,2048,2048,24576,0,2048,2048,0,24576,24576],#[(-22528),(-24576),(-24576),(-22528),(-22528),0,0,(-22528),(-24576),(-24576),(-24576),(-24576),(-22528),0,(-10240),(-17759),(-22528),(-24576),(-24576),(-22528)]]
def trueWalletPage7:Array (Array Int):=#[#[10240,10240,0,(-20480),0,0,(-20480),(-20480),(-20480),0,0,0,10240,10240,0,0,10240,(-20480),(-15711),(-20480),0,0,(-20480),0,11674,10240],#[0,(-10240),(-11674),0,0,(-4769),0,(-10240),(-10240),(-10240),0,0,10913,0,0,(-10240),(-10240),0],#[10474,0,0,12288,4096,0,0,0,6144,0,0,12288,0,0,0,0,12288,0,0,12288,7109,1434,0,0,13722,1434,0,0],#[0,0,(-1434),(-13722),0,(-7109),(-12288),(-12288),0,0,0,0,(-12288),(-6144),0,(-4096),(-12288),0,0,(-10474)],#[(-41019),3365,(-16881),(-76507),(-65595),(-52312),(-15448),(-13692),(-9304),0,0,0,15419,(-12288),0],#[0,(-27707),(-2984),1404,0,0,0,41019],#[22528,0,0,22528,17759,0,0,22528,0,0,0,0,22528,0,0,28672,22528,0,0,22528],#[8192,8192,(-22528),0,0,(-22528),(-28672),(-22528),8192,0,0,8192,8192,0,0,8192,(-22528),(-17759),(-22528),0,0,(-22528),9626,8192]]
def trueWalletPage8:Array (Array Int):=#[#[30720,0,0,30720,25951,0,0,30720,0,0,0,0,30720,0,0,30720,30720,0,0,30720],#[(-30720),(-16384),(-30720),0,0,(-30720),(-30720),(-30720),(-16384),0,0,(-16384),(-16384),0,0,(-16384),(-30720),(-25951),(-30720),0,0,(-30720),(-14950),(-16384)],#[(-22031),(-5647),9684,(-6700),(-54799),0,(-32271),16384,(-59655),(-4857),0,0,0,(-47952),(-28116)],#[28116,47952,31568,(-11527),43271,4857,59655,(-16384),38415,0,0,0,(-9684),5647,22031]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 0 0,.tangent 3072 0,.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,8),(0,0),(9,10),(11,12)],.donor true #[(13,14),(15,16),(17,18),(0,0),(19,20),(0,0),(21,22)],.donor true #[(23,24),(25,26),(0,0),(27,28),(29,30),(0,0)],.donor true #[(0,31),(0,32),(0,0),(0,0),(33,33)],.solitary 11 1024 (-2) (-12),.donor true #[(0,0),(0,0),(0,0),(0,0)],.donor false #[(34,0),(35,0),(0,0),(36,0)],.donor false #[(37,0),(0,0),(38,0),(0,0)],.donor false #[(39,0),(40,0),(0,0),(41,0)],.donor true #[(42,0),(0,0),(43,44)],.solitary 17 1536 12 2,.donor true #[(0,0),(0,45),(46,47)],.donor false #[(48,0),(49,0),(0,0)],.donor false #[(50,0),(0,0),(51,0)],.donor false #[(52,0),(53,0)],.donor false #[(54,0),(55,0)],.silent,.donor false #[(56,0),(57,0)],.donor false #[(58,0),(59,0)],.solitary 26 4608 5 7,.donor false #[(60,0),(61,0)],.donor false #[(62,0),(63,0)],.silent,.donor false #[(64,0),(65,0)],.donor false #[(66,0),(67,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,499712,183296,504013,387745,606589,164864,1136640,155648,683008,861038,915252,155648,1255395,183296,1392070,964608,580608,147456,4872192,411648,606208,783711,1460137,196608,6952960,223232,1357123,466944,362496,580608,5093376,32768,396288,449536,1927767,32768,6802432,32768,990208,1462404,305152,32768,7297024,183296,1144832,441344,1017856,32768,4796416,524288,2138903,513024,409600,32768,8902656,32768,436224,1570304,1385211]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2843677,1958268,1544192,1544192,1938023,2820477,0,2822670,1548288,890880,602112,602112,890880,1544192,2844672,1939456,890880,360448,131072,131072,360448,890880,1939456,1544192,602112,131072,0,0,131072,602112,1544192,1544192,602112,131072,0,0,131072,602112,1544192,1939456,890880,360448,131072,131072,360448,895649,1945600,0,1551301,890880,602112,602112,890880,1544192,0,0,0,1945746,1545626,1544192,1941270,2872407,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-4096),3072,(-3),0,4476,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case10
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Case11
def dom : Cell→List Cell := trueAllowedChairs #[105,104,99,96,99,71,98,76,74,76,99,69,99,70,49,95,99,2,99,81,50,76,99,113,72,48,67,11,96,119,96,6,71,97,76,117,106,73,71,86,107,116,108,49,7,96,109,92,100,51,71,49,110,118,76,40,75,77,111,0,112,77,28,53]
def trueWalletPage0:Array (Array Int):=#[#[],#[5341,3242,3287,3680,4073,4814,5207,8494],#[(-2048000),(-2049510),(-2050564),(-2054163),(-2055673),(-2053886),(-2054994),(-2053207)],#[0,52639,(-4511),(-4118),(-3725),(-3680),(-3287),0],#[2881,554,2340,1233,3019,1510,0,0],#[0,3287,3680,0,0,8101,9191,9584],#[0,(-1510),277,0,0,(-554),(-2881),(-5207)],#[(-8843),(-8450),0,0,0,0,0,0]]
def trueWalletPage1:Array (Array Int):=#[#[0,0,0,0,0,0,5686633,5684306],#[2849,3242,0,0,0,0,8450,0],#[(-3629464),(-3627678),0,0,0,0,(-3632345),(-3634672)],#[(-8887),(-5600),(-5207),0,0,(-786),3310,0],#[5207,0,5484,0,0,(-679),1108,0],#[3269799,3294402,3294402,3306690,3306690,3294402,3294402,3318978],#[(-5201090),(-5237954),(-5237954),(-5223618),(-5223618),(-5237954),(-5237954),0],#[(-49179),66600,(-12288),0,0,0,0,0]]
def trueWalletPage2:Array (Array Int):=#[#[5237954,5237954,5235033,5240875,5240875,5237954,0,5240875],#[(-23970),(-36891),(-12315),0,0,12288,613357,0],#[0,(-2921),0,0,0,2921,2921,0],#[(-49179),(-36864),(-12288),0,0,0,(-12288),0],#[(-2921),0,0,0,0,18958,0,0],#[(-3209868),(-3185292),(-3159511),0,0,(-3160690),(-3172978),0],#[0,4306,4306,0,0,4306,4306,4306],#[(-2151405),(-2147309),(-2117904),(-2148488),(-2148488),(-2117904),(-2150672),(-2151003)]]
def trueWalletPage3:Array (Array Int):=#[#[(-1912),(-2314),8795,1005,603,29677,272,634],#[133737,129177,98008,0,0,44398,0,0],#[1912,0,(-6280),0,0,(-3363),0,0],#[2151405,2151074,0,0,0,0,2149895,0],#[0,0,0,0,0,0,4096,0],#[(-402),1510,(-2586),1510,0,(-3765),331,0],#[1912,5677,5275,17328,17328,8192,4096,0],#[0,4096,0,4096,4096,0,0,0]]
def trueWalletPage4:Array (Array Int):=#[#[0,4096,0,0,0,0,0,0],#[(-2560),(-2042),1536,(-2560),(-2560),(-2560),(-2560),(-2560)],#[(-2112000),(-2112000),(-2112000),(-2112000),(-2112000),(-2087424),(-2112000),(-2112000)],#[2560,0,0,518,0,0,0,0],#[15866,0,0,13824,0,0,0,0],#[0,4091,0,0,0,0,0,0],#[2109440,2109440,2109440,2109440,2109440,2109440,2109440,2109440],#[0,1283,0,0,0,0,0,0]]
def trueWalletPage5:Array (Array Int):=#[#[0,2142509,2142509,2142509,2142509,2142509,2154797,0],#[2566,2566,1283,0,0,30222,0,0],#[(-2154797),(-2154797),(-2122431),(-2154797),(-2154797),(-2122029),(-2154797),(-2154797)],#[12288,12288,12288,12288,12288,12288,12288,24576],#[0,6139,0,2048,2441,0,0,0],#[3018779,3037211,3055643,2938205,3055643,3056346,2919773,3054826,3031770,2951195,2919082],#[(-3054250),(-2959863),(-2702217),(-2938205),(-3067931),(-2767013),(-3074075),(-3154650),(-3024221),0,(-3030365),0,(-3153947),(-3026816),0],#[(-25278),92160,(-37566),104448,0,0,0,0]]
def trueWalletPage6:Array (Array Int):=#[#[12718,4526,(-8192),0,5303,(-1120),7886,15264,(-306),7072,(-13773),7072,10323,15264,10431,4526,28507,4928,(-3666),4526],#[(-12718),(-4526),(-13120),(-18623),(-12718),(-18515),(-15264),5581,(-15264),(-7886),0,(-13495),0,0,(-12718),0],#[(-49927),(-24379),5620,5620,(-523),13093,2204,13093,(-9686),(-1494),16841],#[(-41409),(-33217),(-60561),(-83340),(-26821),(-83340),(-7669),(-58764),16187,(-21808),0,0,0,13419,0],#[(-3733),(-42896),(-53857),(-23815),(-53857),(-7669),(-45665),29287,(-21808),0,0,0,42903,20123,0],#[0,(-1689600),(-1701888),(-1701888),(-1701888),(-1701888),(-1701888),0],#[0,0,0,0,6144,0,0,0],#[0,1701888,1701888,1701888,1701888,1701888,1701888,0]]
def trueWalletPage7:Array (Array Int):=#[#[(-4096),(-4096),(-4096),20480,(-4096),(-4096),(-4096),(-4096)],#[(-4096),(-4096),(-4096),(-4096),20480,(-4096),(-4096),(-4096)],#[0,1951744,1951744,1951744,1951744,1951744,1951744,0],#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[(-1915392),(-1956352),(-1956352),(-1937920),(-1956352),(-1956352),(-1956352),(-1912846)],#[(-184320),(-200704),(-151552),(-102400),(-102400),0,(-33054),(-33054)],#[(-69346),(-36578),0,0,0,0],#[(-74880),(-50304),(-50304),(-55340),(-74880),(-72334),(-72334),(-47758),(-47758),(-72334),(-72334)]]
def trueWalletPage8:Array (Array Int):=#[#[(-32114),17038,17038,(-32114),(-29568),19584,19584,0],#[(-10240),(-14099),(-9981),(-10240),(-24450),(-17934),(-10240),(-7694),(-10240),(-7694),(-10240),(-7694),(-10240),(-7694),(-7288),(-9838),(-10240),(-10240),(-9838),(-10240)],#[0,10946,9838,(-402),10240,7288,(-2546),0,15447,10240,7694,10240,(-2546),0,17934,9981,14210,14099,10240,0],#[(-2048),(-8192),(-22528),(-30720),(-30720),(-22528),(-8192),(-30720),(-30720),(-8192),(-8192),(-30720),(-30720),(-8192),(-32768),(-30720),(-30720),(-32768),(-8192),(-8192)],#[10240,8192,8192,10240,10240,32768,32768,10240,8192,8192,8192,8192,0,22528,22528,0,0,8192,8192,0],#[26667,23803,14379,(-6101),6187,3323,(-17157),(-6101),(-6101),26667,16427,(-6101),14379,6187,16427,16427,(-6101),(-18311),(-6101),(-6101),(-26581),16427,(-6101),14379,(-6101),(-6101)],#[(-14379),6101,6101,(-14379),(-14379),(-14379),(-2169),6101,(-6187),(-14379),(-26667),(-14379),(-14379),(-14379),(-3323),(-23803),(-26667),0],#[12288,0,1831,14119,2608,0,1831,(-5345),46954,4397,6943,57253,4397,6943,4397,6943,16836,6943,6943,27134,7349,4799,4397,4397,17087,4799,4397,16685]]
def trueWalletPage9:Array (Array Int):=#[#[(-16685),(-1644),(-2751),(-17087),(-4397),(-7349),(-19231),(-16685),(-6943),(-4397),(-6943),(-4397),(-19231),(-16685),5345,(-2608),(-14119),1510,0,(-12288)],#[(-24576),(-61440),(-319488),(-444305),0,(-296849),50226,130801,2918,0,10351,0,146854,22639,0],#[(-34927),(-159142),(-10351),(-143089),0,0,0,0],#[0,(-28672),(-28672),0,0,(-24576),(-24576),0,(-28672),(-28672),(-28672),(-28672),(-6144),(-34816),(-24576),(-6144),(-6144),(-28672),(-28672),0],#[0,0,0,28672,28672,6144,6144,6144,0,28672,28672,0,0,28672,28672,0,0,0,0,28672,28672,0,0,0],#[0,(-30720),(-30720),0,0,(-30720),(-30720),0,(-30720),(-30720),(-30720),(-30720),4096,(-18432),(-18432),0,0,(-30720),(-30720),0],#[0,0,0,30720,30720,0,0,0,0,30720,30720,0,0,30720,30720,18930,0,0,0,30720,30720,0,0,0],#[(-16384),0,31859,15475,(-24873),17552,(-24912),33936,(-53190),(-7442),0,(-4474),0,(-35948),0]]
def trueWalletPage10:Array (Array Int):=#[#[(-77446),54379,19564,4474,36806,7442,53190,(-33936),24912,0,24873,0,(-31859),0,0]]
def pool:Array (Array Int):=trueWalletPage0 ++ trueWalletPage1 ++ trueWalletPage2 ++ trueWalletPage3 ++ trueWalletPage4 ++ trueWalletPage5 ++ trueWalletPage6 ++ trueWalletPage7 ++ trueWalletPage8 ++ trueWalletPage9 ++ trueWalletPage10
def laws:Array Packed12.Law:=#[.silent,.silent,.tangent 0 0,.tangent 0 0,.tangent 197 (-554),.tangent 0 0,.tangent 4096 0,.tangent 0 0,.donor true #[(1,2),(3,4),(0,0),(5,6),(7,8),(0,0),(9,10),(11,12)],.donor true #[(13,14),(15,16),(17,18),(0,0),(19,20),(0,0),(21,22)],.donor true #[(23,24),(25,26),(0,0),(27,28),(29,30),(0,0)],.donor true #[(31,32),(33,34),(35,36),(37,38),(0,0)],.solitary 11 1024 (-2) (-12),.donor true #[(39,40),(41,42),(0,43),(44,0)],.donor false #[(45,0),(46,0),(0,0),(47,0)],.donor false #[(48,0),(0,0),(49,0),(0,0)],.donor false #[(50,0),(51,0),(0,0),(52,0)],.donor true #[(0,53),(54,55),(56,57)],.solitary 17 1536 14 0,.donor true #[(0,58),(59,60),(0,0)],.donor false #[(61,0),(62,0),(0,0)],.donor false #[(63,0),(0,0),(64,0)],.donor false #[(65,0),(66,0)],.donor false #[(67,0),(68,0)],.silent,.donor false #[(69,0),(70,0)],.donor false #[(71,0),(72,0)],.solitary 26 4608 7 5,.donor false #[(73,0),(74,0)],.donor false #[(75,0),(76,0)],.silent,.donor false #[(77,0),(78,0)],.donor false #[(79,0),(80,0)]]
def u:Del8.Wage:=Packed12.remun laws pool false
def v:Del8.Wage:=Packed12.remun laws pool true
def mode:Nat→Option ActualInvoice:=Packed12.instructions laws
def rent (i:Cell):Int:=(#[32768,114688,140288,252823,155648,504832,183296,(-1546237),(-1546240),(-1546240),164864,1139195,2298157,3733240,839089,912064,(-1546240),6422614,2135040,1332435,912256,(-1546240),114688,4862209,426027,(-1546237),749942,(-1546236),167936,6945792,192512,1359624,466944,2064384,578560,5082059,32768,(-1546240),461824,9800523,32768,6795264,32768,3109371,1434198,337920,32768,7309449,183296,1139190,441344,1012942,32768,4783104,527360,(-1546236),501760,438272,32768,8907325,32768,466944,(-1546235),1388298]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2823139,1939690,1546240,1546240,1942612,2817235,0,2832532,1547017,890880,602112,602112,890880,1549603,2844357,1934141,890880,360448,131072,131072,360448,890880,1944442,1546240,602112,131072,0,0,131072,602112,1548786,1546240,602112,131072,0,0,131072,602112,1548786,1932962,890880,360448,131072,131072,360448,890880,1943260,0,1552142,890880,602112,602112,890880,1546240,2886235,0,0,1951146,1546642,1546240,1957386,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-8192),3072,(-3),(-1),0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem ceiling(q:Board)(fit:∀i,q i∈dom i):Del8.original q≤550468:=settleEntire q dom fit u v rent chair income mode (by decide +kernel)
end Case11
end Grid.Sheet.PriceByActualAxis

end
section
namespace Landmarks
open ActualEightGridRoomGeometry
open Grid.Sheet.Entry52
open Grid.Sheet.PriceByActualAxis
theorem actualLeaf2 : H2 := by
 intro p good rank hp
 change 550468 < Del8.original p at hp
 apply OriginalNumberedCubeTwelvePhysicalGates.whereThirtySix p good rank
 intro j jf
 fin_cases j
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case0.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case1.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case2.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case3.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case4.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case5.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case6.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case7.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case8.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case9.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case10.ceiling p jf)
 · exact (not_le_of_gt hp) (Grid.Sheet.PriceByActualAxis.Case11.ceiling p jf)
end Landmarks
end
end WholeLandmarkOnTheActualGrid1

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := WholeLandmarkOnTheActualGrid1.Landmarks.actualLeaf2
