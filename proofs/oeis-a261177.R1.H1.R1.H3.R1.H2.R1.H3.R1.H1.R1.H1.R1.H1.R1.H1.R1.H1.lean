import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Normalize a four-corner original board without changing its score.
This standalone archive proves the 978-pair normalization from three genuine original-board tariffs. It does not assert the tile-36 chair alternatives. Original marked order and confinement reduction: @damred. Registered fourth-corner split: @sbkoth; centered divisor formulation: @thehalvo. Earlier computational Delacorte work: Pavlovsky. -/
namespace OriginalThreeSalaryArena
section
open Finset
open scoped BigOperators
namespace Landmarks
/-- The score-preserving 978-pair normal form. -/
def H1 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, q 59=0 → q 29=63 → q 47=7 → q 41=56 → 550468 < score q →
    ∃p, score p = score q ∧ fits p ∧ p 31 < p 63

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
namespace Del8.TrueNames
open Finset
def PreservesDivisors (σ:Equiv.Perm Cell):Prop:=
 ∀d∈Icc 1 32,∀ i:Cell, σ i∈labels d ↔ i∈labels d
theorem mass_swap {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(i:Cell):mass (σ i)=mass i:=by
 unfold mass
 exact sum_congr rfl fun d hd=>by simp only [h d hd i]
theorem club_swap {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(d:Nat)(hd:d∈Icc 1 32)(f:Cell→Int):
 (∑i∈labels d,f (σ i))=∑i∈labels d,f i:=by
 classical
 have v:=Equiv.sum_comp σ (fun i=>if d∣i.val+1 then f i else 0)
 change (∑i∈univ.filter (fun i:Cell=>d∣i.val+1),f (σ i))=∑i∈univ.filter (fun i:Cell=>d∣i.val+1),f i
 rw [sum_filter,sum_filter]
 convert v using 1
 apply sum_congr rfl
 intro i hi
 have a:d∣(σ i).val+1 ↔ d∣i.val+1:=by simpa [labels] using h d hd i
 simp only [a]
theorem genuineScoreFixedByRelabeling {σ:Equiv.Perm Cell}(h:PreservesDivisors σ)(q:Board):
 original (σ.trans q)=original q:=by
 unfold original
 congr 1
 · calc (∑i,moment i ((σ.trans q) i))=∑i,moment (σ i) (q (σ i)):=by
          apply sum_congr rfl
          intro i _
          simp only [Equiv.trans_apply,moment,mass_swap h]
        _=∑i,moment i (q i):=Equiv.sum_comp σ (fun i=>moment i (q i))
 · apply sum_congr rfl
   intro d hd
   unfold scatter
   simp only [Equiv.trans_apply]
   rw [club_swap h d hd (fun i=>x (q i)),club_swap h d hd (fun i=>y (q i))]
def alike (i j:Cell):Prop:=∀d∈Icc 1 32,i∈labels d ↔ j∈labels d
theorem trueSwap {i j:Cell}(h:alike i j):PreservesDivisors (Equiv.swap i j):=by
 intro d hd k
 by_cases a:k=i
 · subst k
   simpa using (h d hd).symm
 by_cases b:k=j
 · subst k
   simpa using h d hd
 simp only [Equiv.swap_apply_of_ne_of_ne a b]
def potential (q:Board):ℤ:=∑i:Cell,(i.val:ℤ)*((q i).val:ℤ)
theorem twoChairExchange {i j:Cell}(ne:i≠j)(q:Board):
 potential ((Equiv.swap i j).trans q)-potential q=
 ((j.val:ℤ)-(i.val:ℤ))*(((q i).val:ℤ)-((q j).val:ℤ)):=by
 classical
 let A:ℤ:=(i.val:ℤ)*(((q j).val:ℤ)-((q i).val:ℤ))
 let B:ℤ:=(j.val:ℤ)*(((q i).val:ℤ)-((q j).val:ℤ))
 have hs (k:Cell):
   (k.val:ℤ)*((q (Equiv.swap i j k)).val:ℤ)-(k.val:ℤ)*((q k).val:ℤ)=
   (if k=i then A else 0)+(if k=j then B else 0):=by
    by_cases a:k=i
    · subst k;simp [ne,A] <;> ring
    by_cases b:k=j
    · subst k;simp [ne.symm,B] <;> ring
    simp [Equiv.swap_apply_of_ne_of_ne a b,a,b]
 simp only [potential,Equiv.trans_apply,←sum_sub_distrib]
 calc _ = ∑k:Cell,((if k=i then A else 0)+(if k=j then B else 0)):=sum_congr rfl fun k _=>hs k
      _ = A+B:=by simp [sum_add_distrib]
      _ = _:=by dsimp [A,B];ring
theorem canonicalOriginalBoard (q:Board)(pins:Finset Cell):
 ∃q':Board, original q'=original q ∧ (∀i∈pins,q' i=q i) ∧
  ∀i j:Cell,i∉pins→j∉pins→alike i j→i<j→q' i<q' j:=by
 classical
 let S:Finset Board:=univ.filter fun p=>original p=original q ∧ ∀i∈pins,p i=q i
 have hq:q∈S:=by simp [S]
 obtain ⟨p,hp,best⟩:=S.exists_max_image potential ⟨q,hq⟩
 have hy:original p=original q ∧ ∀i∈pins,p i=q i:=(mem_filter.mp hp).2
 refine ⟨p,hy.1,hy.2,?_⟩
 intro i j hi hj same ltij
 by_contra bad
 have diff:i≠j:=ne_of_lt ltij
 have neq:p i≠p j:=fun e=>diff (p.injective e)
 have strict:p j<p i:=lt_of_le_of_ne (le_of_not_gt bad) (Ne.symm neq)
 let v:Board:=(Equiv.swap i j).trans p
 have hv:v∈S:=by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · exact (genuineScoreFixedByRelabeling (trueSwap same) p).trans hy.1
  · intro k hk
    have ni:k≠i:=fun e=>hi (e▸hk)
    have nj:k≠j:=fun e=>hj (e▸hk)
    simpa [v,Equiv.swap_apply_of_ne_of_ne ni nj] using hy.2 k hk
 have b:=best v hv
 have eq:=twoChairExchange diff p
 have pos1:(0:ℤ)<(j.val:ℤ)-(i.val:ℤ):=by
  have t:(↑i.val:ℤ)<↑j.val:=by exact_mod_cast (show i.val<j.val from ltij)
  omega
 have pos2:(0:ℤ)<((p i).val:ℤ)-((p j).val:ℤ):=by
  have t:(↑(p j).val:ℤ)<↑(p i).val:=by exact_mod_cast (show (p j).val<(p i).val from strict)
  omega
 have g:=mul_pos pos1 pos2
 change potential ((Equiv.swap i j).trans p)≤potential p at b
 omega
def representative (i:Cell):Cell:=
 if i.val∈([0,36,40,42,46,52,58,60]:List Nat) then 0
 else if i.val=48 then 6 else if i.val=63 then 31 else i
theorem trueNameEntry : ∀ i:Cell,∀j:Fin 32,
 (j.val+1∣i.val+1 ↔ j.val+1∣(representative i).val+1):=by decide +kernel
theorem packAlike {i j:Cell}(h:representative i=representative j):alike i j:=by
 intro d hd
 obtain ⟨lo,hi⟩:=mem_Icc.mp hd
 let k:Fin 32:=⟨d-1,by omega⟩
 have hk:k.val+1=d:=by dsimp [k];omega
 have ha:=trueNameEntry i k
 have hb:=trueNameEntry j k
 rw [hk,h] at ha
 rw [hk] at hb
 simpa [labels] using ha.trans hb.symm
theorem matchPreservingAtAllRealCornerPins (q:Board)(t:Cell):
 ∃p:Board,original p=original q ∧ p 59=q 59 ∧ p 29=q 29 ∧ p 47=q 47 ∧ p t=q t ∧
 (∀i j:Cell,i∉({59,29,47,t}:Finset Cell)→j∉({59,29,47,t}:Finset Cell)→
 representative i=representative j→i<j→p i<p j):=by
 let pins:Finset Cell:={59,29,47,t}
 obtain ⟨p,h,fix,order⟩:=canonicalOriginalBoard q pins
 refine ⟨p,h,fix 59 (by simp [pins]),fix 29 (by simp [pins]),fix 47 (by simp [pins]),fix t (by simp [pins]),?_⟩
 intro i j fi fj rep lt
 exact order i j fi fj (packAlike rep) lt
end Del8.TrueNames
namespace Grid.Sheet.Entry52
open Grid
theorem physicalNormalization (q:Board):
 ∃p:Board,Del8.original p=Del8.original q ∧ p 59=q 59 ∧ p 29=q 29 ∧ p 47=q 47 ∧ p 41=q 41 ∧ (∀e∈literalOrders,p e.1<p e.2):=by
 obtain ⟨p,h,a,b,c,d,sort⟩:=Del8.TrueNames.matchPreservingAtAllRealCornerPins q 41
 refine ⟨p,h,a,b,c,d,?_⟩
 have correct : (literalOrders.all fun e=>decide (
    e.1∉({59,29,47,41}:Finset Cell) ∧ e.2∉({59,29,47,41}:Finset Cell) ∧
    Del8.TrueNames.representative e.1=Del8.TrueNames.representative e.2 ∧ e.1<e.2))=true:=by decide +kernel
 intro e he
 obtain ⟨left,right,rep,lt⟩:=of_decide_eq_true (List.all_eq_true.mp correct e he)
 exact sort _ _ left right rep lt
end Grid.Sheet.Entry52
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
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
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
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
def rankCoupon (a b:Cell)(level:Nat)(w:Int)(i s:Cell):Int :=
 (if i=a then (if s.val<level then w else 0) else 0) -
 (if i=b then (if s.val≤level then w else 0) else 0)
theorem rankCouponNonnegative (q:Board)(a b:Cell)(level:Nat)(w:Int)(hw:0≤w)(ordered:(q a).val<(q b).val):
 0≤∑i:Cell,rankCoupon a b level w i (q i):=by
 classical
 simp only [rankCoupon,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 split_ifs <;> omega
def anomaly (bad:Cell→Cell→Bool)(mu:Int)(i s:Cell):Int:=if bad i s then mu else 0
theorem singleAnomaly (q:Board)(bad:Cell→Cell→Bool)(mu:Int)(hm:0 ≤ mu)(h:∃i,bad i (q i)=true):
 mu≤∑i:Cell,anomaly bad mu i (q i):=by
 obtain ⟨i,hi⟩:=h
 have h0:∀k∈(univ:Finset Cell),0≤anomaly bad mu k (q k):=by
  intro k _
  unfold anomaly
  split <;> omega
 have one:=single_le_sum (f:=fun k:Cell=>anomaly bad mu k (q k)) h0 (mem_univ i)
 simpa [anomaly,hi] using one
theorem impossibleUnderActualOrderedPrice (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (a b:Cell)(level:Nat)(w:Int)(hw:0≤w)(ordered:(q a).val<(q b).val)
 (bad:Cell→Cell→Bool)(mu:Int)(hm:0 ≤ mu)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true)
 (s:∀i t,t∈A i→quickPay 4 (fun d i s=>u d i s+v d i s) i t+rankCoupon a b level w i t+anomaly bad mu i t≤r i+c t)
 (cut:(∑i,r i)+(∑i,c i)-(∑d∈Icc 1 32,income d)-mu<256*550472)
 (high:550468<Del8.original q):∀i,bad i (q i)=false:=by
 intro j
 cases yes:bad j (q j) with
 | false=>rfl
 | true=>
  exfalso
  let W:Del8.Wage:=fun d i t=>u d i t+v d i t
  have pay:=Finset.sum_le_sum (s:=univ) (fun i _=>s i (q i) (fit i))
  have sw:(∑i,c (q i))=∑i,c i:=Equiv.sum_comp q c
  simp only [Finset.sum_add_distrib,sw] at pay
  have coupon:=rankCouponNonnegative q a b level w hw ordered
  have bonus:=singleAnomaly q bad mu hm ⟨j,yes⟩
  have bound:=realIncomeLower q A fit u v income hint g
  have bill: ∀ d ∈ Icc 1 32, income d ≤ Del8.bank (4*64) (numbered W) q d:=by
   intro d h
   rw [bank_is_measured A 4 W d (mem_Icc.mp h).1 (mem_Icc.mp h).2 q]
   exact bound d h
  have paid:=Finset.sum_le_sum bill
  have real:(4*64)*Del8.original q = (∑t:Cell,quickPay 4 W t (q t))-∑ d ∈ Icc 1 32,Del8.bank (4*64) (numbered W) q d:=by
   simpa only [truePay] using Del8.exactPayroll q (4*64) (numbered W)
  have large : 550472 ≤ Del8.original q :=OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q high
  dsimp only [W] at real paid
  linarith only [pay,coupon,bonus,paid,real,large,cut]
end Grid.Sheet.PriceByActualAxis


open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
structure RankTariff where
 a:Cell
 b:Cell
 level:Nat
 weight:Nat
def handCoupons : List RankTariff → Cell → Cell → Int
 | [],_,_ => 0
 | t::ts,i,s=>rankCoupon t.a t.b t.level (t.weight:Int) i s + handCoupons ts i s
theorem physicalListCoupons (q:Board)(ts:List RankTariff)(sorted:∀t∈ts,(q t.a).val<(q t.b).val):
 0 ≤ ∑i:Cell, handCoupons ts i (q i):=by
 induction ts with
 | nil => simp [handCoupons]
 | cons t ts ih =>
   have h:=rankCouponNonnegative q t.a t.b t.level t.weight (by exact_mod_cast Nat.zero_le _) (sorted t (by simp))
   have ht:=ih (fun u hu=>sorted u (by simp [hu]))
   simp only [handCoupons,Finset.sum_add_distrib]
   exact add_nonneg h ht
theorem excludeRealOutsideOwnerGroup (q:Board)(A:Cell→List Cell)(fit:∀i,q i∈A i)(u v:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(hint:Nat→Option ActualInvoice)
 (ts:List RankTariff)(ordered:∀t∈ts,(q t.a).val<(q t.b).val)
 (bad:Cell→Cell→Bool)(mu:Int)(hm:0 ≤ mu)
 (g:∀j:Fin 8,checkFourNarrow hint A u v income (j.val*4)=true)
 (s:∀i t,t∈A i→quickPay 4 (fun d i s=>u d i s+v d i s) i t+handCoupons ts i t+anomaly bad mu i t≤r i+c t)
 (cut:(∑i,r i)+(∑i,c i)-(∑d∈Icc 1 32,income d)-mu<256*550472)
 (high:550468<Del8.original q):∀i,bad i (q i)=false:=by
 intro j
 cases yes:bad j (q j) with
 | false=>rfl
 | true=>
  exfalso
  let W:Del8.Wage:=fun d i t=>u d i t+v d i t
  have pay:=Finset.sum_le_sum (s:=univ) (fun i _=>s i (q i) (fit i))
  have sw:(∑i,c (q i))=∑i,c i:=Equiv.sum_comp q c
  simp only [Finset.sum_add_distrib,sw] at pay
  have coupon:=physicalListCoupons q ts ordered
  have bonus:=singleAnomaly q bad mu hm ⟨j,yes⟩
  have bound:=realIncomeLower q A fit u v income hint g
  have bill: ∀ d ∈ Icc 1 32, income d ≤ Del8.bank (4*64) (numbered W) q d:=by
   intro d h
   rw [bank_is_measured A 4 W d (mem_Icc.mp h).1 (mem_Icc.mp h).2 q]
   exact bound d h
  have paid:=Finset.sum_le_sum bill
  have real:(4*64)*Del8.original q = (∑t:Cell,quickPay 4 W t (q t))-∑ d ∈ Icc 1 32,Del8.bank (4*64) (numbered W) q d:=by
   simpa only [truePay] using Del8.exactPayroll q (4*64) (numbered W)
  have large : 550472 ≤ Del8.original q :=OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q high
  dsimp only [W] at real paid
  linarith only [pay,coupon,bonus,paid,real,large,cut]
end Grid.Sheet.PriceByActualAxis


open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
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
end Grid.Sheet.PriceByActualAxis


open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
def orderPage (u v:Del8.Wage)(r c:Cell→Int)(A:Cell→List Cell)(ts:List RankTariff)(bad:Cell→Cell→Bool)(mu:Int)(k:Nat):Bool:=
 (List.range 8).all fun n=>
  let i:Cell:=⟨(k+n)%64,by omega⟩
  (A i).all fun t=>decide (quickPay 4 (fun d i s=>u d i s+v d i s) i t+handCoupons ts i t+anomaly bad mu i t≤r i+c t)
theorem priceEveryOwner (u v:Del8.Wage)(r c:Cell→Int)(A:Cell→List Cell)(ts:List RankTariff)(bad:Cell→Cell→Bool)(mu:Int)
 (h:∀j:Fin 8,orderPage u v r c A ts bad mu (j.val*8)=true):
 ∀i t,t∈A i→quickPay 4 (fun d i s=>u d i s+v d i s) i t+handCoupons ts i t+anomaly bad mu i t≤r i+c t:=by
 intro i t it
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have rem:i.val%8<8:=by omega
 have chk:=List.all_eq_true.mp (h j) (i.val%8) (List.mem_range.mpr rem)
 have e:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 simp only [e] at chk
 exact of_decide_eq_true (List.all_eq_true.mp chk t it)
end Grid.Sheet.PriceByActualAxis


open Finset
namespace Grid.Sheet.PriceByActualAxis.RankedPass
open Grid
abbrev Order := List (Cell×Cell)
def snapshot (A:Cell→List Cell)(edges:Order)(i s:Cell):Bool:=
 edges.all fun p=>(decide (i≠p.1) || (A p.2).any (fun t=>decide (s<t))) &&
                  (decide (i≠p.2) || (A p.1).any (fun t=>decide (t<s)))
theorem snapshotSound (q:Board)(A:Cell→List Cell)(edges:Order)(fit:∀i,q i∈A i)(ord:∀p∈edges,q p.1<q p.2)(i:Cell):snapshot A edges i (q i)=true:=by
 apply List.all_eq_true.mpr
 intro p hp
 apply Bool.and_eq_true_iff.mpr
 constructor
 · by_cases hi:i=p.1
   · subst i
     exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q p.2,fit _,decide_eq_true (ord p hp)⟩))
   · simp [hi]
 · by_cases hi:i=p.2
   · subst i
     exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨q p.1,fit _,decide_eq_true (ord p hp)⟩))
   · simp [hi]
def validStep (A B:Cell→List Cell)(edges:Order):Bool:=
 (List.range 64).all fun n=>
  let i:Cell:=⟨n%64,by omega⟩
  (A i).all fun s=>decide (s∈B i) || !(snapshot A edges i s)
theorem transfer (q:Board)(A B:Cell→List Cell)(edges:Order)(fit:∀i,q i∈A i)(ord:∀p∈edges,q p.1<q p.2)(h:validStep A B edges=true):∀i,q i∈B i:=by
 intro i
 have e:(⟨i.val%64,by omega⟩:Cell)=i:=by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt
 have hi:=List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
 simp only [e] at hi
 have z:=List.all_eq_true.mp hi (q i) (fit i)
 simpa [snapshotSound q A edges fit ord i] using z
end Grid.Sheet.PriceByActualAxis.RankedPass


namespace Grid.Sheet.PriceByActualAxis.RankedPass.Triple
def edges : Order := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
def rankRows : Array (List Cell) := #[[0],[1,2,3,4,5,6,8,9,14,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61],[1,2,3,4,5,6,8,9,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,15,16,23,31,39,40,47,48,49,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,24,31,32,39,40,47,48,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,32,39,40,47,48,55,57,58,59,60,61,62],[1,2,3,5,6,8,15,16,23,40,47,48,55,57,58,59,61,62],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[1,4,6,8,15,16,23,32,39,40,47,48,55,57,60,62],[1,4,6,8,15,48,55,57,60,62],[1,6,8,15,16,23,48,55,57,62],[2,3,4,5,6,8,9,14,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[2,3,4,5,8,9,14,15,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,10,11,12,13,14,16,17,22,23,24,25,30,31,32,33,38,39,40,41,46,47,49,50,51,52,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,13,14,16,22,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,9,16,24,32,40,49,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,18,21,22,24,25,30,31,32,33,38,39,41,42,45,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,10,11,12,13,17,18,19,20,21,22,24,25,26,29,30,32,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[3,4,10,11,12,13,17,18,19,20,21,22,24,25,26,30,31,32,33,34,38,39,41,42,43,44,45,46,50,51,52,53],[3,4,11,12,17,18,19,20,21,22,24,25,26,29,30,31,32,33,34,37,38,39,41,42,43,44,45,46,51,52],[7],[10,11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52],[10,11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[18,19,20,21,26,27,28,29,34,35,36,37,42,43,44,45],[19,20,26,27,28],[19,20,26,27,28,29],[19,20,26,27,28,29,34],[19,20,26,27,28,29,34,35],[19,20,26,27,28,29,34,35,36],[19,20,26,27,28,29,34,35,36,37],[19,20,26,27,28,29,34,35,36,37,43],[19,20,26,27,28,29,34,35,36,37,43,44],[20,26,27,28,29],[20,26,27,28,29,34],[20,26,27,28,29,34,35],[20,26,27,28,29,34,35,36],[20,26,27,28,29,34,35,36,37],[20,26,27,28,29,34,35,36,37,43],[20,26,27,28,29,34,35,36,37,43,44],[26,27,28,29,34],[26,27,28,29,34,35],[26,27,28,29,34,35,36],[26,27,28,29,34,35,36,37],[26,27,28,29,34,35,36,37,43],[26,27,28,29,34,35,36,37,43,44],[27,28,29,34,35],[27,28,29,34,35,36],[27,28,29,34,35,36,37],[27,28,29,34,35,36,37,43],[27,28,29,34,35,36,37,43,44],[28,29,34,35,36],[28,29,34,35,36,37],[28,29,34,35,36,37,43],[28,29,34,35,36,37,43,44],[29,34,35,36,37],[29,34,35,36,37,43],[29,34,35,36,37,43,44],[34,35,36,37,43],[34,35,36,37,43,44],[35,36,37,43,44],[48,57],[56],[63]]
def snapshots : Array (Array Nat) := #[#[38,30,29,26,29,14,26,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,3,14,19,15,5,38,20,20,10,38,68,38,17,8,22,38,24,26,13,20,17,38,9,14,11,14,20,38,0,38,20,7,1],#[37,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,44,20,20,10,44,68,44,17,8,22,44,24,27,13,20,17,44,9,14,11,14,20,44,0,45,20,7,12],#[36,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,43,20,20,10,49,68,49,17,8,22,49,24,27,13,20,17,49,9,14,11,14,20,50,0,51,20,7,12],#[35,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,42,20,20,10,48,68,53,17,8,22,53,24,27,13,20,17,54,9,14,11,14,20,55,0,56,20,7,12],#[34,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,41,20,20,10,47,68,52,17,8,22,57,24,27,13,20,17,58,9,14,11,14,20,59,0,60,20,7,12],#[33,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,40,20,20,10,46,68,52,17,8,22,57,24,27,13,20,17,61,9,14,11,14,20,62,0,63,20,7,12],#[32,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,39,20,20,10,46,68,52,17,8,22,57,24,27,13,20,17,61,9,14,11,14,20,64,0,65,20,7,12],#[31,30,29,26,29,14,25,14,20,15,26,1,28,16,17,18,23,1,21,4,17,15,26,67,20,15,17,6,26,69,26,2,14,19,15,5,39,20,20,10,46,68,52,17,8,22,57,24,27,13,20,17,61,9,14,11,14,20,64,0,66,20,7,12]]
def dom (k:Nat)(i:Cell):List Cell:=(rankRows[((snapshots[k]?.getD #[])[i.val]?).getD 0]?).getD []
end Grid.Sheet.PriceByActualAxis.RankedPass.Triple

namespace Grid.Sheet.PriceByActualAxis.RankedPass.Triple
theorem audit0:validStep (dom 0) (dom 1) edges=true:=by decide +kernel
theorem audit1:validStep (dom 1) (dom 2) edges=true:=by decide +kernel
theorem audit2:validStep (dom 2) (dom 3) edges=true:=by decide +kernel
theorem audit3:validStep (dom 3) (dom 4) edges=true:=by decide +kernel
theorem audit4:validStep (dom 4) (dom 5) edges=true:=by decide +kernel
theorem audit5:validStep (dom 5) (dom 6) edges=true:=by decide +kernel
theorem audit6:validStep (dom 6) (dom 7) edges=true:=by decide +kernel
theorem conclusion(q:Board)(fit:∀i,q i∈dom 0 i)(ord:∀p∈edges,q p.1<q p.2):∀i,q i∈dom 7 i:=by
 have fit1:=transfer q (dom 0) (dom 1) edges fit ord audit0
 have fit2:=transfer q (dom 1) (dom 2) edges fit1 ord audit1
 have fit3:=transfer q (dom 2) (dom 3) edges fit2 ord audit2
 have fit4:=transfer q (dom 3) (dom 4) edges fit3 ord audit3
 have fit5:=transfer q (dom 4) (dom 5) edges fit4 ord audit4
 have fit6:=transfer q (dom 5) (dom 6) edges fit5 ord audit5
 have fit7:=transfer q (dom 6) (dom 7) edges fit6 ord audit6
 exact fit7
end Grid.Sheet.PriceByActualAxis.RankedPass.Triple

namespace Grid.Sheet.PriceByActualAxis.Triple
def chairPages : Array (List Cell) := #[[0],[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,14,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61],[1,2,3,4,5,6,8,9,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,9,15,16,23,31,39,40,47,48,49,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,24,31,32,39,40,47,48,55,57,58,59,60,61,62],[1,2,3,4,5,6,8,15,16,23,32,39,40,47,48,55,57,58,59,60,61,62],[1,2,3,5,6,8,15,16,23,40,47,48,55,57,58,59,61,62],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[1,4,6,8,15,16,23,32,39,40,47,48,55,57,60,62],[1,4,6,8,15,48,55,57,60,62],[1,6,8,15,16,23,48,55,57,62],[2,3,4,5,6,8,9,14,15,16,23,24,31,32,39,40,47,48,49,54,55,57,58,59,60,61,62],[2,3,4,5,8,9,14,15,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,10,11,12,13,14,16,17,22,23,24,25,30,31,32,33,38,39,40,41,46,47,49,50,51,52,53,54,58,59,60,61],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,13,14,16,22,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,9,16,24,32,40,49,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,18,21,22,24,25,30,31,32,33,38,39,41,42,45,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,10,11,12,13,17,18,19,20,21,22,24,25,26,29,30,32,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[3,4,10,11,12,13,17,18,19,20,21,22,24,25,26,30,31,32,33,34,38,39,41,42,43,44,45,46,50,51,52,53],[3,4,11,12,17,18,19,20,21,22,24,25,26,29,30,31,32,33,34,37,38,39,41,42,43,44,45,46,51,52],[7],[10,11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52],[10,11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[11,12,13,17,18,19,20,21,22,25,26,29,30,33,34,37,38,41,42,43,44,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[18,19,20,21,26,27,28,29,34,35,36,37,42,43,44,45],[19,20,26,27,28],[19,20,26,27,28,29,34,35,36,37,43,44],[20,26,27,28,29],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[34,35,36,37,43],[35,36,37,43,44],[48,57],[56],[63]]
def trueAllowedChairs (owners:Array Nat)(i:Cell):List Cell:=(chairPages[owners[i.val]?.getD 0]?).getD []
end Grid.Sheet.PriceByActualAxis.Triple

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Triple.Case0
def dom : Cell→List Cell := trueAllowedChairs #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,43,1,1,1,1,1,1,1,1,1,1,1,42,1,1,1,1,1,25,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 13 => (match i.val with | 12 => (#[(-2998272),(-2998272),(-2998272),(-2998272),(-2998272),(-2998272),(-2985984),(-2998272)]:Array Int)[row s]?.getD 0 | 38 => (#[0,0,0,0,16384,0,0,0]:Array Int)[row s]?.getD 0 | 51 => (#[0,16384,0,16384,12288,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[(-36864),(-43008),(-49152),(-55296),(-55296),(-61440),(-67584),(-36864)]:Array Int)[row s]?.getD 0 | 27 => (#[36864,30720,30720,24576,18432,12288,6144,0]:Array Int)[row s]?.getD 0 | 55 => (#[36864,30720,24576,24576,30720,24576,6144,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 15 => (match i.val with | 14 => (#[0,(-8192),(-16384),(-24576),(-26624),(-16384),(-8192),0]:Array Int)[row s]?.getD 0 | 44 => (#[0,8192,18432,26624,24576,16384,8192,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 16 => (match i.val with | 15 => (#[73728,86016,102400,114688,94208,102400,122880,131072]:Array Int)[row s]?.getD 0 | 31 => (#[(-131072),(-110592),(-102400),(-61440),(-36864),(-28672),(-8192),0]:Array Int)[row s]?.getD 0 | 63 => (#[(-131072),(-110592),(-102400),(-61440),0,(-28672),(-8192),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 16 => (#[256000,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)]:Array Int)[row s]?.getD 0 | 33 => (#[4096,0,0,0,0,0,0,0]:Array Int)[row s]?.getD 0 | 50 => (#[0,0,0,16384,16384,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[(-50688),16896,(-13824),(-1536),0,(-13824),16896,(-50688)]:Array Int)[row s]?.getD 0 | 35 => (#[0,24576,206848,378880,378880,206848,24576,0]:Array Int)[row s]?.getD 0 | 53 => (#[0,12288,36864,49152,49152,36864,12288,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 18 => (#[206336,(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)]:Array Int)[row s]?.getD 0 | 37 => (#[32768,0,0,0,0,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 20 => (match i.val with | 19 => (#[(-83968),(-51200),(-18432),0,0,(-18432),(-51200),(-83968)]:Array Int)[row s]?.getD 0 | 39 => (#[0,32768,65536,81920,81920,65536,32768,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 21 => (match i.val with | 20 => (#[(-150528),(-101376),(-76800),(-56320),(-56320),(-80896),(-107520),(-203776)]:Array Int)[row s]?.getD 0 | 62 => (#[53248,73728,122880,147456,147456,122880,73728,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 22 => (match i.val with | 21 => (#[0,(-4096),(-4096),(-14336),(-14336),(-4096),(-10240),0]:Array Int)[row s]?.getD 0 | 43 => (#[0,10240,4096,28672,14336,4096,4096,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 23 => (match i.val with | 22 => (#[0,(-22528),(-51200),(-59392),(-59392),(-51200),(-28672),(-51200)]:Array Int)[row s]?.getD 0 | 45 => (#[51200,28672,61440,59392,59392,61440,28672,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (#[0,(-20480),(-40960),(-36864),(-57344),(-40960),(-20480),0]:Array Int)[row s]?.getD 0 | 49 => (#[0,65536,40960,57344,36864,40960,20480,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 26 => (match i.val with | 25 => (#[0,(-12288),(-12288),(-24576),(-24576),(-12288),(-12288),0]:Array Int)[row s]?.getD 0 | 51 => (#[0,12288,12288,24576,24576,12288,12288,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 27 => (match i.val with | 26 => (#[8938496,8920064,8901632,8846336,8846336,8901632,8920064,8938496]:Array Int)[row s]?.getD 0 | 53 => (#[(-8938496),(-8920064),(-8827904),(-8846336),(-8700928),(-8827904),(-8920064),(-8938496)]:Array Int)[row s]?.getD 0 | _ => 0)
 | 28 => (match i.val with | 27 => (#[0,0,(-12288),(-49152),120832,12288,24576,36864]:Array Int)[row s]?.getD 0 | 55 => (#[(-36864),(-24576),131072,36864,49152,36864,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 29 => (match i.val with | 28 => (#[0,2048,(-16384),(-45056),(-45056),(-16384),2048,0]:Array Int)[row s]?.getD 0 | 57 => (#[0,(-2048),16384,45056,45056,16384,(-2048),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 31 => (match i.val with | 30 => (#[0,(-30720),(-61440),(-96256),(-96256),(-61440),(-30720),(-8192)]:Array Int)[row s]?.getD 0 | 61 => (#[8192,30720,65536,96256,96256,65536,30720,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 32 => (match i.val with | 31 => (#[0,(-16384),(-30720),(-47104),(-18432),(-104448),(-118784),(-131072)]:Array Int)[row s]?.getD 0 | 63 => (#[131072,118784,104448,88064,47104,30720,16384,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | _=>0
def v (d:Nat)(i s:Cell):Int:=match d with
 | 13 => (match i.val with | 25 => (#[0,0,24576,0,0,0,0,0]:Array Int)[col s]?.getD 0 | 51 => (#[0,0,0,16384,0,0,0,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[4369408,4375552,4363264,4369408,4369408,4375552,4381696,4387840]:Array Int)[col s]?.getD 0 | 27 => (#[(-4387840),(-4381696),(-4375552),(-4248576),(-4363264),(-4326400),(-4357120),(-4350976)]:Array Int)[col s]?.getD 0 | 55 => (#[(-36864),(-30720),(-18432),(-12288),(-6144),0,(-6144),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 15 => (match i.val with | 14 => (#[(-3668992),(-3677184),(-3685376),(-3685376),(-3693568),(-3685376),(-3677184),(-3668992)]:Array Int)[col s]?.getD 0 | 44 => (#[0,8192,16384,24576,16384,16384,8192,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 16 => (match i.val with | 15 => (#[4116480,4108288,4087808,4096000,4087808,4067328,4059136,4038656]:Array Int)[col s]?.getD 0 | 31 => (#[(-4116480),(-4124672),(-4145152),(-4050944),(-4145152),(-4165632),(-4173824),(-4194304)]:Array Int)[col s]?.getD 0 | 63 => (#[77824,69632,49152,57344,49152,28672,20480,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 16 => (#[(-2734080),(-2981888),(-2994176),(-2994176),(-2994176),(-2994176),(-2981888),(-2734080)]:Array Int)[col s]?.getD 0 | 33 => (#[57344,0,0,6144,0,0,0,0]:Array Int)[col s]?.getD 0 | 50 => (#[2990080,2990080,2990080,2990080,2990080,2990080,2990080,2990080]:Array Int)[col s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[(-4146688),(-4111872),(-4109824),(-4044288),(-4044288),(-4109824),(-4122112),(-4146688)]:Array Int)[col s]?.getD 0 | 35 => (#[0,24576,206848,378880,378880,206848,24576,0]:Array Int)[col s]?.getD 0 | 53 => (#[4096000,4108288,4132864,4145152,4145152,4132864,4108288,4096000]:Array Int)[col s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 18 => (#[(-2810368),(-3021312),(-3021312),(-3021312),(-3021312),(-3021312),(-3021312),(-3021312)]:Array Int)[col s]?.getD 0 | 37 => (#[32768,0,0,0,0,0,0,0]:Array Int)[col s]?.getD 0 | 56 => (#[3016704,3016704,3016704,3016704,3016704,3016704,3016704,3016704]:Array Int)[col s]?.getD 0 | _ => 0)
 | 20 => (match i.val with | 19 => (#[(-4247552),(-4159488),(-4165632),(-4149248),(-4149248),(-4165632),(-4198400),(-4231168)]:Array Int)[col s]?.getD 0 | 39 => (#[(-16384),32768,65536,81920,301056,65536,32768,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 21 => (match i.val with | 20 => (#[(-3757056),(-3712000),(-3683328),(-3662848),(-3662848),(-3683328),(-3705856),(-3757056)]:Array Int)[col s]?.getD 0 | 62 => (#[(-53248),20480,69632,178176,94208,69632,20480,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 22 => (match i.val with | 21 => (#[(-3415040),(-3425280),(-3392512),(-3429376),(-3429376),(-3392512),(-3419136),(-3415040)]:Array Int)[col s]?.getD 0 | 43 => (#[0,4096,4096,14336,14336,4096,10240,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 23 => (match i.val with | 22 => (#[(-2928640),(-2899968),(-2928640),(-2936832),(-2936832),(-2928640),(-2899968),(-2928640)]:Array Int)[col s]?.getD 0 | 45 => (#[0,(-22528),10240,8192,8192,0,(-22528),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 25 => (match i.val with | 24 => (#[(-3213312),(-3233792),(-3254272),(-3274752),(-3250176),(-3254272),(-3233792),(-3213312)]:Array Int)[col s]?.getD 0 | 49 => (#[0,20480,40960,86016,86016,40960,26624,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 26 => (match i.val with | 25 => (#[(-3430400),(-3442688),(-3442688),(-3454976),(-3454976),(-3418112),(-3442688),(-3430400)]:Array Int)[col s]?.getD 0 | 51 => (#[0,12288,12288,24576,40960,12288,12288,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 27 => (match i.val with | 26 => (#[(-12561408),(-12579840),(-12598272),(-12616704),(-12598272),(-12598272),(-12579840),(-12561408)]:Array Int)[col s]?.getD 0 | 53 => (#[0,18432,36864,36864,237568,36864,18432,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 28 => (match i.val with | 27 => (#[0,(-12288),(-24576),(-36864),77824,(-49152),(-36864),(-36864)]:Array Int)[col s]?.getD 0 | 55 => (#[36864,36864,49152,36864,36864,24576,12288,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 29 => (match i.val with | 28 => (#[(-2996224),(-2994176),(-3018752),(-3041280),(-3041280),(-3018752),(-2994176),(-2996224)]:Array Int)[col s]?.getD 0 | 57 => (#[0,(-2048),22528,45056,45056,22528,(-2048),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 31 => (match i.val with | 30 => (#[(-2938880),(-2969600),(-3000320),(-3035136),(-3035136),(-3000320),(-2969600),(-2947072)]:Array Int)[col s]?.getD 0 | 61 => (#[8192,30720,65536,96256,96256,65536,30720,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 32 => (match i.val with | 31 => (#[0,12288,26624,10240,104448,47104,61440,77824]:Array Int)[col s]?.getD 0 | 63 => (#[(-77824),(-61440),(-47104),(-26624),(-10240),(-26624),(-12288),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | _=>0
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 0 0)
 | 7=>some (.box 0 0)
 | 8=>some (.box 0 0)
 | 9=>some (.box 0 0)
 | 10=>some (.box 0 0)
 | 11=>some (.box 0 0)
 | 12=>some (.box 0 0)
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
 | 28=>none
 | 29=>none
 | 31=>none
 | 32=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,484352,183296,509952,397312,612352,164864,1199104,(-2842624),5021696,(-2842624),5150720,(-2842624),(-2842624),(-2842624),(-2842624),(-2842624),(-2842624),(-2842624),2036736,(-2842624),(-2842624),(-2842624),(-2842624),(-2842624),6974464,(-2842624),(-2842624),466944,362496,586752,2296832,32768,414720,449536,2039808,32768,6823936,32768,1025024,1484800,366592,32768,7275520,183296,1210368,3439616,1062912,32768,(-2842624),535552,2126848,3526656,452608,32768,8881152,32768,563200,1739776,1409024]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2842624,1918976,1538048,1538048,1918976,2842624,0,2842624,1538048,890880,602112,602112,890880,1544192,2842624,1918976,890880,360448,131072,131072,360448,890880,1918976,1538048,602112,131072,0,0,131072,602112,1538048,1538048,602112,131072,0,0,131072,602112,1538048,1918976,890880,360448,131072,131072,360448,890880,1918976,2842624,1538048,890880,602112,602112,890880,1538048,2842624,0,2842624,1918976,1538048,1538048,1918976,2842624,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3072,0,5120,2048,(-2998272),0,(-3668992),0,0,0,0,(-4147200),(-3659776),(-3415040),(-2928640),0,(-3213312),(-3430400),(-12561408),0,(-2996224),0,(-2938880),0]:Array Int)[i]?.getD 0
def nextDom : Cell→List Cell := trueAllowedChairs #[33,31,30,27,30,15,27,15,21,16,27,2,29,17,18,19,24,2,22,5,18,16,27,41,21,16,18,7,27,43,27,4,15,20,16,6,33,21,21,11,33,42,33,18,9,23,33,25,27,14,21,18,33,10,15,12,15,21,33,0,33,21,8,2]
theorem edge0 : oneChairPage u v rent chair income dom nextDom 0=true:=by decide +kernel
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem payroll0 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 0=true:=by decide +kernel
theorem edge1 : oneChairPage u v rent chair income dom nextDom 8=true:=by decide +kernel
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem payroll1 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 8=true:=by decide +kernel
theorem edge2 : oneChairPage u v rent chair income dom nextDom 16=true:=by decide +kernel
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem payroll2 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 16=true:=by decide +kernel
theorem edge3 : oneChairPage u v rent chair income dom nextDom 24=true:=by decide +kernel
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem payroll3 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 24=true:=by decide +kernel
theorem edge4 : oneChairPage u v rent chair income dom nextDom 32=true:=by decide +kernel
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem payroll4 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 32=true:=by decide +kernel
theorem edge5 : oneChairPage u v rent chair income dom nextDom 40=true:=by decide +kernel
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem payroll5 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 40=true:=by decide +kernel
theorem edge6 : oneChairPage u v rent chair income dom nextDom 48=true:=by decide +kernel
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem payroll6 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 48=true:=by decide +kernel
theorem edge7 : oneChairPage u v rent chair income dom nextDom 56=true:=by decide +kernel
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
theorem payroll7 : paySlice 4 (fun d i s=>u d i s+v d i s) dom rent chair 56=true:=by decide +kernel
end Triple.Case0
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis.Triple.Case0
open Grid ActualLocalDual
theorem actualFirstRestriction(q:Board)(fit:∀i,q i∈dom i)(h:550468<Del8.original q):∀i,q i∈nextDom i:=by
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
end Grid.Sheet.PriceByActualAxis.Triple.Case0

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Triple.Case1
def dom : Cell→List Cell := trueAllowedChairs #[32,31,30,27,30,15,26,15,21,16,27,2,29,17,18,19,24,2,22,5,18,16,27,41,21,16,18,7,27,43,27,3,15,20,16,6,34,21,21,11,35,42,36,18,9,23,37,25,28,14,21,18,38,10,15,12,15,21,39,0,40,21,8,13]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-1024)*Del8.x s+19*Del8.y s
 | 9 => 0*Del8.x s+(-19)*Del8.y s
 | 10 => (match i.val with | 9 => (#[0,1819,648,1172,1819,648,2905,0]:Array Int)[row s]?.getD 0 | 19 => (#[438,2258,1086,2258,2258,1086,3343,438]:Array Int)[row s]?.getD 0 | 39 => (#[0,(-2905),0,0,0,0,(-1819),0]:Array Int)[row s]?.getD 0 | 49 => (#[(-438),3658,648,4744,1838,648,2467,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 11 => (match i.val with | 10 => (#[0,1280,0,4096,0,0,1280,0]:Array Int)[row s]?.getD 0 | 32 => (#[(-1280),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-1280)]:Array Int)[row s]?.getD 0 | _ => 0)
 | 12 => (match i.val with | 11 => (match s.val with | 8 => (-665040) | 5 => (-648656) | 9 => (-640464) | 23 => (-632272) | 2 => (-621585) | 16 => (-619318) | 40 => (-613174) | 39 | 47 => (-609192) | 61 => (-606925) | 58 => (-606810) | 54 => (-601000) | 59 | 60 => (-598733) | 4 => (-586845) | 3 => (-586807) | 24 => (-580548) | 31 => (-578910) | 32 => (-578500) | 14 => (-577834) | 55 => (-576424) | 6 => (-558735) | 1 => (-558354) | 49 => (-557916) | 15 => (-552038) | 48 => (-540217) | 62 => (-533902) | 57 => (-533521) | _ => 0) | 23 => (match s.val with | 57 => 6696 | _ => 0) | 35 => (match s.val with | 8 => 493951 | 1 => 499876 | 2 => 524452 | 16 => 526719 | 3 | 6 => 540836 | 4 | 5 => 549028 | 24 => 551295 | 32 => 567679 | 15 => 573490 | 40 | 48 => 575871 | 57 | 62 => 582568 | 55 => 588493 | 23 => 589874 | 47 => 596685 | 31 | 39 => 598066 | 61 => 598952 | 60 => 607144 | 58 | 59 => 615336 | _ => 0) | _ => 0)
 | 13 => (match i.val with | 25 => (#[0,438,20918,0,0,0,0,0]:Array Int)[row s]?.getD 0 | 51 => (#[0,0,0,0,1610,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[(-35854),(-52486),(-24414),(-63764),(-63764),(-41674),(-47818),(-35854)]:Array Int)[row s]?.getD 0 | 27 => (#[46342,40198,23566,0,17422,12288,6144,0]:Array Int)[row s]?.getD 0 | 55 => (#[46342,40198,40198,0,0,0,6144,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 15 => (match i.val with | 14 => (match s.val with | 59 => (-8383) | 3 | 4 | 9 | 24 | 32 | 60 => (-8192) | 31 | 39 => (-6287) | 14 => (-3467) | 23 => 1905 | 49 | 58 | 61 => 2305 | 47 | 54 => 3515 | _ => 0) | 44 => (match s.val with | 8 => (-11707) | 1 | 6 => (-10497) | 15 => (-5773) | 48 => (-4725) | 16 | 40 => (-1905) | 5 => 191 | _ => 0) | _ => 0)
 | 16 => (match i.val with | 15 => (#[43970,73728,65679,57344,65536,65679,90255,98447]:Array Int)[row s]?.getD 0 | 31 => (#[(-98447),(-68689),(-65679),(-41103),(-32911),(-32768),(-8192),0]:Array Int)[row s]?.getD 0 | 63 => (#[(-98447),(-73871),(-65679),13755,(-32911),(-32768),(-8192),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 50 => (#[0,(-4096),(-4096),16384,16384,(-4096),(-4096),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[(-14774),6658,21623,53124,76481,27767,12745,0]:Array Int)[row s]?.getD 0 | 35 => (#[(-35447),(-20482),950,25983,13238,144929,(-18263),(-27141)]:Array Int)[row s]?.getD 0 | 53 => (#[(-8306),6658,59659,0,40379,31501,19213,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 37 => (#[(-4608),(-4608),(-4608),7680,7680,(-4608),(-4608),(-4608)]:Array Int)[row s]?.getD 0 | _ => 0)
 | 20 => (match i.val with | 19 => (match s.val with | 3 => (-915747) | 16 => (-914708) | 2 => (-910793) | 8 => (-909298) | 6 => (-908126) | 1 => (-906116) | 48 => (-903401) | 5 | 55 => (-899363) | 62 => (-897629) | 40 => (-869214) | 23 | 47 => (-866595) | 58 | 61 => (-864861) | 15 => (-859765) | 9 => (-850296) | 31 | 39 => (-850211) | 57 => (-850125) | 4 | 59 | 60 => (-848477) | 49 => (-834855) | _ => 0) | 39 => (match s.val with | 8 => 698659 | 6 => 778845 | 48 => 780579 | 1 => 786465 | 4 | 15 => 795229 | 57 | 62 => 796963 | 55 => 801125 | 60 => 846115 | _ => 0) | _ => 0)
 | 21 => (match i.val with | 20 => (match s.val with | 59 => (-213173) | 60 | 61 => (-188597) | 2 => (-141350) | 23 | 47 | 54 => (-139445) | 16 | 40 => (-124823) | 5 => (-122918) | 58 => (-122480) | 3 | 4 | 9 | 24 | 32 => (-116774) | 31 | 39 => (-114869) | 14 => (-109735) | 49 => (-100247) | _ => 0) | 62 => (match s.val with | 59 => (-104410) | 61 => (-30682) | 8 => (-11707) | 48 => (-4725) | 1 | 6 => 34997 | 15 => 36902 | 16 | 40 => 39055 | 58 => 41474 | 55 => 46704 | 2 => 86530 | 5 => 86645 | 23 | 47 => 89064 | 3 => 108725 | _ => 0) | _ => 0)
 | 22 => (match i.val with | 21 => (match s.val with | 9 => (-24576) | 49 => (-20937) | 17 => (-16241) | 24 | 32 => (-15803) | 13 => (-14336) | 3 | 4 | 50 | 54 | 59 | 60 => (-13898) | 31 | 39 => (-11993) | 14 => (-6858) | 16 | 40 => (-6001) | 2 | 5 => (-4096) | 58 | 61 => (-3658) | 23 | 47 => (-1753) | 10 | 22 | 46 | 53 => 10678 | _ => 0) | 43 => (match s.val with | 16 | 40 => 1753 | 2 | 5 => 3658 | 58 | 61 => 4096 | 23 | 47 => 6001 | 32 => 11993 | 3 | 4 | 9 | 24 | 59 | 60 => 13898 | 31 | 39 => 15803 | 14 => 20937 | 54 => 24576 | 49 => 30425 | _ => 0) | _ => 0)
 | 23 => (match i.val with | 22 => (match s.val with | 18 | 21 | 42 | 45 => (-22528) | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => (-14336) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 8192 | _ => 0) | 45 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-8192) | 19 | 20 | 26 | 34 | 43 | 44 => 14336 | 18 | 21 | 42 | 45 => 22528 | _ => 0) | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (match s.val with | 11 | 25 | 33 => (-40960) | 14 => (-26167) | 10 | 12 | 13 | 17 | 22 | 31 | 38 | 41 | 46 | 50 | 52 | 53 | 59 => (-20480) | 49 => (-16679) | 30 | 51 => (-4096) | _ => 0) | 49 => (match s.val with | 15 => (-3801) | 14 => 16679 | 4 | 31 | 39 | 60 => 20480 | 49 => 26167 | 32 => 31434 | _ => 0) | _ => 0)
 | 26 => (match i.val with | 25 => (match s.val with | 9 => 345964 | 49 => 349165 | 54 => 356204 | 3 | 4 | 10 | 13 => 357814 | 17 | 24 | 32 | 41 | 50 | 53 | 59 | 60 => 358252 | 22 | 31 | 39 | 46 => 360157 | 14 => 364854 | 2 | 5 => 370102 | 16 | 40 | 58 | 61 => 370540 | 23 | 47 => 372445 | _ => 0) | 51 => (match s.val with | 16 | 40 => (-372445) | 2 | 5 | 23 | 47 => (-370540) | 58 | 61 => (-370102) | 49 => (-364854) | 24 | 32 => (-360157) | 31 | 39 => (-358252) | 3 | 59 | 60 => (-357814) | 4 | 9 => (-356204) | 14 => (-349165) | 54 => (-344497) | _ => 0) | _ => 0)
 | 27 => (match i.val with | 26 => (match s.val with | 3 => (-73728) | 60 => (-61831) | 59 => (-57201) | 32 => (-32416) | 39 => (-26386) | 24 => (-18470) | 2 | 9 | 16 => (-18432) | 4 => (-18318) | 31 => (-16298) | 40 => (-13984) | 5 | 14 => (-11202) | 47 | 54 | 61 => (-6535) | 49 | 58 => (-1905) | 23 => 2134 | _ => 0) | 53 => (match s.val with | 6 => (-16527) | 1 | 8 => (-11897) | 48 | 57 => (-7230) | 15 => (-4448) | 40 => (-2134) | 16 => 7954 | 23 => 13984 | 39 => 18470 | 47 => 48285 | 4 => 57201 | 60 => 73728 | 32 => 158163 | _ => 0) | _ => 0)
 | 28 => (match i.val with | 27 => (match s.val with | 4 => (-49152) | 5 => (-12288) | 23 => (-7601) | 15 => 4687 | 2 => 11574 | 1 => 23862 | 8 => 34978 | 39 => 36883 | 3 => 43056 | 55 => 45723 | 47 => 49171 | 32 => 51438 | 62 => 56839 | 61 => 59554 | 40 => 63726 | 16 => 69603 | 58 => 71842 | 48 => 76014 | 57 => 80701 | 59 | 60 => 89398 | _ => 0) | 55 => (match s.val with | 6 => (-80701) | 15 => (-76014) | 23 => (-63726) | 1 => (-56839) | 16 => (-49171) | 8 => (-45723) | 55 => (-34978) | 62 => (-23862) | 48 => (-4687) | _ => 0) | _ => 0)
 | 29 => (match i.val with | 28 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-20480) | 18 | 21 | 42 | 45 => (-16384) | _ => 0) | 57 => (match s.val with | 9 => (-8630) | 14 => (-1591) | 54 => 3077 | 49 => 7897 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 20480 | _ => 0) | _ => 0)
 | 31 => (match i.val with | 30 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => (-16822) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-8192) | 18 | 42 | 45 => 4096 | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 16384 | _ => 0) | 61 => (match s.val with | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => (-16384) | 14 => 7039 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 8192 | _ => 0) | _ => 0)
 | 32 => (match i.val with | 31 => (match s.val with | 48 => (-53515) | 57 => (-48828) | 40 | 58 => (-42503) | 16 | 32 => (-9592) | 59 | 61 => (-8421) | 60 => 7963 | 9 => 22738 | 49 => 23033 | 54 => 24347 | 24 => 31225 | 1 => 39122 | 55 => 40731 | 2 | 47 => 55506 | 39 => 69546 | 31 => 72032 | 5 | 23 => 88416 | 6 => 94741 | 15 => 99428 | 3 => 121480 | 4 => 129672 | _ => 0) | 63 => (match s.val with | 49 => (-111125) | 48 => (-99428) | 57 => (-94741) | 40 | 58 => (-88416) | 32 => (-72032) | 60 => (-71890) | 24 => (-69546) | 16 | 61 => (-55506) | 8 => (-40731) | 62 => (-32768) | 9 => (-24347) | 59 => (-22880) | 54 => (-16384) | 3 => (-7963) | 39 => (-6792) | 2 => 8421 | 47 => 9592 | 4 | 31 => 26119 | 14 => 37131 | 5 | 23 => 42503 | 6 => 48828 | 15 => 53515 | _ => 0) | _ => 0)
 | _=>0
def v (d:Nat)(i s:Cell):Int:=match d with
 | 10 => (match i.val with | 9 => (#[(-43877),(-43877),(-12195),(-42058),(-42058),(-40886),(-42058),(-41972)]:Array Int)[col s]?.getD 0 | 19 => (#[43877,43687,42515,43687,43687,42515,45506,45506]:Array Int)[col s]?.getD 0 | 39 => (#[1362,1362,0,0,4353,0,1172,0]:Array Int)[col s]?.getD 0 | 49 => (#[(-1629),1362,1362,5458,1362,1362,191,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 11 => (match i.val with | 10 => (#[0,2560,0,4096,0,0,0,0]:Array Int)[col s]?.getD 0 | 21 => (#[(-2560),8118,(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)]:Array Int)[col s]?.getD 0 | 32 => (#[2560,0,0,0,15104,0,0,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 13 => (match i.val with | 12 => (#[0,400310,400310,400310,400310,400310,400310,0]:Array Int)[col s]?.getD 0 | 25 => (#[(-400310),(-388460),(-367542),(-400310),(-400310),(-367542),(-400310),(-400310)]:Array Int)[col s]?.getD 0 | 38 => (#[2343,2343,2343,22823,2343,2343,2343,2343]:Array Int)[col s]?.getD 0 | 51 => (#[(-2343),(-2343),(-2343),(-733),(-2343),(-2343),(-2343),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[0,6144,12288,6144,6144,23671,29815,35959]:Array Int)[col s]?.getD 0 | 27 => (#[(-35959),(-29815),(-12288),0,0,0,(-6144),0]:Array Int)[col s]?.getD 0 | 55 => (#[(-35959),(-29815),0,0,0,0,(-6144),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 16 => (match i.val with | 15 => (#[(-414794),(-422986),(-445219),(-447705),(-447705),(-445219),(-474976),0]:Array Int)[col s]?.getD 0 | 31 => (#[0,(-8192),(-30425),(-32911),(-41103),(-63336),(-64002),(-93760)]:Array Int)[col s]?.getD 0 | 63 => (#[508554,500362,478129,475643,467451,445219,437027,414794]:Array Int)[col s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 50 => (#[0,(-4096),(-4096),(-4096),16384,(-4096),(-4096),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[1337839,1357957,1372046,1390363,1387725,1372046,1356367,1342088]:Array Int)[col s]?.getD 0 | 35 => (#[6954,15870,35988,48276,56839,35988,15679,0]:Array Int)[col s]?.getD 0 | 53 => (#[(-1385870),(-1371781),0,0,(-1254912),0,(-1367342),(-1387651)]:Array Int)[col s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 37 => (#[(-2703),(-2703),(-2703),(-2703),(-2703),(-2703),(-2703),(-2703)]:Array Int)[col s]?.getD 0 | 56 => (#[(-1905),(-1905),(-1905),(-1905),(-1905),(-1905),(-1905),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | _=>0
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 1024 (-19))
 | 7=>some (.box 0 0)
 | 8=>some (.box 0 0)
 | 9=>some (.box 0 19)
 | 10=>none
 | 11=>none
 | 13=>none
 | 14=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,483385,228790,495616,391263,555958,164864,555959,555958,645106,820224,555958,155648,2653656,183296,555959,839642,555958,131072,1997296,405504,555958,784480,1526508,176128,6967429,215040,2516560,458240,356352,572416,2797511,32768,401265,445735,2766491,32768,6816635,32768,995914,1437830,321536,32768,7282821,137802,1141660,435200,649069,32768,555959,521216,2052015,493711,430080,32768,8888187,32768,444416,1672764,555958]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2871001,1947648,1552384,1552384,1947648,2870810,0,2869829,1552384,897024,602112,602112,897024,1559424,2875497,1945743,897024,360448,131072,131072,360448,897024,1949991,1552384,602112,131072,0,0,131072,602112,1554289,1552384,602112,131072,0,0,131072,602112,1554289,1945743,897024,360448,131072,131072,360448,897024,1949991,2876811,1568911,897024,602112,602112,897024,1564091,2882479,0,2881498,1948086,1552384,1552384,1948086,2881308,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,3053,0,0,(-1),0,0,0,(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
def toks : List RankTariff := [⟨6,48,52,45494⟩,⟨31,63,61,1172⟩,⟨31,63,62,1210449⟩]
def bad (i s:Cell):Bool:=(((#[0,103481868288,0,0,0,2594215222373842980,5702067305980928,0,18577900366217216,0,10205666933351424,0,10133099161583616,0,0,28,0,4810688826961870912,0,6377942049190118238,0,2594215222373842980,0,0,562949953437696,0,0,1729382810969440280,0,0,26543503441920,0,2594215222373842980,0,2594215222373842980,0,0,18577348462919680,0,0,0,0,0,0,0,26961742659608,0,0,0,0,0,0,0,1153063895666065424,0,8454144,0,18577348462920192,0,0,0,0,7926617918660477192,0]:Array Nat)[i.val]?).getD 0).testBit s.val
def mu:Int:=45494
theorem edge0 : orderPage u v rent chair dom toks bad mu 0=true:=by decide +kernel
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem edge1 : orderPage u v rent chair dom toks bad mu 8=true:=by decide +kernel
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem edge2 : orderPage u v rent chair dom toks bad mu 16=true:=by decide +kernel
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem edge3 : orderPage u v rent chair dom toks bad mu 24=true:=by decide +kernel
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem edge4 : orderPage u v rent chair dom toks bad mu 32=true:=by decide +kernel
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem edge5 : orderPage u v rent chair dom toks bad mu 40=true:=by decide +kernel
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem edge6 : orderPage u v rent chair dom toks bad mu 48=true:=by decide +kernel
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem edge7 : orderPage u v rent chair dom toks bad mu 56=true:=by decide +kernel
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Triple.Case1
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis.Triple.Case1
open Grid ActualLocalDual
theorem validOrderedTolls:∀t∈toks,(t.a,t.b)∈RankedPass.Triple.edges:=by decide +kernel
theorem actualOutsideDenial(q:Board)(fit:∀i,q i∈dom i)(ord:∀p∈RankedPass.Triple.edges,q p.1<q p.2)(h:550468<Del8.original q):∀i,bad i (q i)=false:=by
 apply excludeRealOutsideOwnerGroup q dom fit u v rent chair income mode toks (fun t ht=>ord (t.a,t.b) (validOrderedTolls t ht)) bad mu (by decide +kernel)
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · apply priceEveryOwner u v rent chair dom toks bad mu
   intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · decide +kernel
 · exact h
end Grid.Sheet.PriceByActualAxis.Triple.Case1

open Finset
namespace Grid.Sheet.PriceByActualAxis
open Grid ActualLocalDual
namespace Triple.Case2
def dom : Cell→List Cell := trueAllowedChairs #[32,31,30,27,30,15,26,15,21,16,27,2,29,17,18,19,24,2,22,5,18,16,27,41,21,16,18,7,27,43,27,3,15,20,16,6,34,21,21,11,35,42,36,18,9,23,37,25,28,14,21,18,38,10,15,12,15,21,39,0,40,21,8,13]
def u (d:Nat)(i s:Cell):Int:=match d with
 | 6 => (-1024)*Del8.x s+0*Del8.y s
 | 9 => 0*Del8.x s+(-341)*Del8.y s
 | 10 => (match i.val with | 9 => (#[0,0,2048,0,0,341,341,0]:Array Int)[row s]?.getD 0 | 19 => (#[341,341,341,341,341,341,341,0]:Array Int)[row s]?.getD 0 | 39 => (#[0,(-341),0,0,0,0,0,0]:Array Int)[row s]?.getD 0 | 49 => (#[0,0,341,4096,0,341,341,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 11 => (match i.val with | 10 => (#[0,0,0,4096,0,0,0,0]:Array Int)[row s]?.getD 0 | 32 => (#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)]:Array Int)[row s]?.getD 0 | 54 => (#[0,0,14336,0,0,14336,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 12 => (match i.val with | 11 => (match s.val with | 3 | 4 => (-816811) | 9 => (-814763) | 24 => (-810667) | 2 | 5 => (-809984) | 16 => (-806571) | 23 => (-805205) | 14 => (-804864) | 40 => (-800427) | 47 => (-799061) | 49 => (-797696) | 58 | 61 => (-795648) | 6 => (-792235) | 54 | 55 => (-790869) | 15 => (-790187) | 1 => (-788821) | 8 => (-786091) | 62 => (-775851) | 48 => (-774485) | 57 => (-772437) | 31 => (-764928) | 32 => (-763563) | 39 => (-762880) | 59 | 60 => (-757419) | _ => 0) | 23 => (match s.val with | 57 => 2048 | _ => 0) | 35 => (match s.val with | 1 => 698027 | 8 => 713045 | 2 => 717824 | 3 | 6 => 734208 | 16 => 737621 | 5 => 742400 | 24 => 754005 | 32 => 762197 | 15 => 766976 | 40 | 48 => 770389 | 57 | 62 => 772437 | 55 => 777216 | 23 => 783360 | 47 => 785408 | 61 => 788821 | 31 | 39 => 791552 | 58 => 792917 | 59 | 60 => 797013 | 4 => 1021611 | _ => 0) | _ => 0)
 | 13 => (match i.val with | 25 => (#[0,7509,0,0,0,0,0,0]:Array Int)[row s]?.getD 0 | 38 => (#[0,0,0,18432,0,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[(-43349),(-52565),(-58709),(-67925),(-67925),(-77483),(-60416),(-72021)]:Array Int)[row s]?.getD 0 | 27 => (#[46421,40277,36864,0,24576,15360,9216,0]:Array Int)[row s]?.getD 0 | 55 => (#[46421,37205,55296,0,0,0,6144,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 15 => (match i.val with | 14 => (match s.val with | 24 => (-16384) | 3 | 4 | 9 | 16 | 32 | 59 | 60 => (-8192) | 31 | 39 => (-7509) | 54 => (-6144) | 23 | 47 => 683 | 61 => 2731 | _ => 0) | 44 => (match s.val with | 15 | 48 | 57 => (-8192) | 1 | 6 | 8 => (-2048) | 16 | 40 => (-683) | 47 => 8192 | _ => 0) | _ => 0)
 | 16 => (match i.val with | 15 => (#[27989,49835,58027,51883,60075,58027,79872,88064]:Array Int)[row s]?.getD 0 | 31 => (#[(-88064),(-66219),(-58027),(-36181),(-27989),(-30037),(-8192),0]:Array Int)[row s]?.getD 0 | 63 => (#[(-88064),(-66219),(-58027),(-36181),(-27989),(-30037),(-8192),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 33 => (#[0,0,0,6144,0,0,0,0]:Array Int)[row s]?.getD 0 | 50 => (#[0,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[(-14336),10240,24576,36864,42325,30720,12971,0]:Array Int)[row s]?.getD 0 | 35 => (#[(-38400),(-23381),512,12800,14336,512,(-22016),(-33621)]:Array Int)[row s]?.getD 0 | 53 => (#[(-4779),9557,34133,0,46421,34816,22528,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 18 => (#[4608,0,0,0,0,0,0,0]:Array Int)[row s]?.getD 0 | 37 => (#[0,(-4608),(-4608),13824,13824,(-4608),(-4608),(-4608)]:Array Int)[row s]?.getD 0 | 56 => (#[0,0,6144,0,0,0,0,0]:Array Int)[row s]?.getD 0 | _ => 0)
 | 20 => (match i.val with | 19 => (match s.val with | 3 => (-1286485) | 16 | 40 => (-1239723) | 23 | 47 => (-1237333) | 2 | 5 => (-1236992) | 58 | 61 => (-1236651) | 6 | 15 => (-1232555) | 55 => (-1231189) | 62 => (-1230165) | 8 => (-1229483) | 1 => (-1229141) | 48 => (-1228117) | 57 => (-1226752) | 31 => (-1220949) | 4 => (-1172139) | 60 => (-1171797) | 9 => (-1171115) | 59 => (-1170773) | 39 => (-1170432) | 49 => (-1159509) | _ => 0) | 39 => (match s.val with | 1 => 1029461 | 8 => 1030485 | 4 => 1127765 | 6 => 1134251 | 48 => 1134933 | 15 | 55 => 1167019 | 57 | 62 => 1167701 | 60 => 1216853 | _ => 0) | _ => 0)
 | 21 => (match i.val with | 20 => (match s.val with | 16 | 40 => (-133803) | 58 | 61 => (-133120) | 24 | 32 | 59 | 60 => (-123563) | 49 => (-111957) | 5 => (-103083) | 54 => (-102400) | 2 => (-88064) | 23 | 47 => (-87381) | 3 | 4 | 9 => (-78507) | 31 | 39 => (-77824) | 14 => (-68608) | _ => 0) | 62 => (match s.val with | 61 => (-50517) | 1 | 6 | 8 => (-2048) | 15 => (-1365) | 48 => (-683) | 16 | 40 => 45056 | 2 | 58 => 47104 | 23 | 47 => 47787 | 5 => 49152 | 3 => 71680 | _ => 0) | _ => 0)
 | 22 => (match i.val with | 21 => (match s.val with | 17 => (-199509) | 3 | 4 | 9 | 13 | 24 | 32 | 50 | 59 | 60 => (-198827) | 31 | 39 | 46 => (-198144) | 54 => (-196779) | 14 => (-188928) | 49 => (-188587) | 10 | 22 | 41 | 53 => (-168107) | 16 | 40 => (-147627) | 2 | 5 | 58 | 61 => (-146944) | 23 | 47 => (-146261) | _ => 0) | 43 => (match s.val with | 16 | 40 => 187904 | 2 | 5 | 14 | 23 | 58 | 61 => 188587 | 49 => 188928 | 47 => 189269 | 9 => 196779 | 24 => 198144 | 3 | 4 | 31 | 39 | 54 | 59 | 60 => 198827 | 32 => 202240 | _ => 0) | _ => 0)
 | 23 => (match i.val with | 22 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => (-20480) | 18 | 21 | 42 | 45 => (-12288) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 2048 | _ => 0) | 45 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-2048) | 18 | 21 | 42 | 45 => 12288 | 19 | 20 | 26 | 34 | 43 | 44 => 20480 | _ => 0) | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (match s.val with | 51 => (-34816) | 10 | 13 | 17 | 22 | 25 | 41 | 46 | 50 | 53 | 54 => (-20480) | 11 | 12 | 33 | 52 | 59 => (-14336) | 30 | 38 => (-13653) | 3 | 4 | 32 | 60 => 6144 | 31 | 39 => 6827 | _ => 0) | 49 => (match s.val with | 24 | 32 => (-6827) | 3 | 31 | 59 | 60 => (-6144) | 4 => 14336 | 9 => 20480 | _ => 0) | _ => 0)
 | 26 => (match i.val with | 25 => (match s.val with | 49 => (-11605) | 9 => (-6827) | 3 | 4 | 13 | 24 | 50 | 53 | 59 | 60 => 683 | 22 | 31 | 39 | 46 => 1365 | 54 => 2731 | 14 => 3072 | 16 | 40 => 12288 | 2 | 58 | 61 => 12971 | 23 | 47 => 13653 | 10 => 32085 | 5 => 48469 | _ => 0) | 51 => (match s.val with | 16 | 40 => (-13653) | 2 | 5 | 58 | 61 => (-12971) | 23 | 47 => (-12288) | 49 => (-3072) | 9 => (-2731) | 24 => (-1365) | 3 | 4 | 59 | 60 => (-683) | 32 => 4779 | 31 | 39 => 5461 | 54 => 6827 | 14 => 11605 | _ => 0) | _ => 0)
 | 27 => (match i.val with | 26 => (match s.val with | 32 => (-75093) | 3 => (-73728) | 39 | 60 => (-68267) | 4 | 31 => (-66901) | 24 => (-64171) | 59 => (-62123) | 40 => (-19797) | 2 | 9 | 16 => (-18432) | 47 | 54 | 61 => (-12971) | 14 | 23 => (-11605) | 49 | 58 => (-6827) | 5 => (-683) | _ => 0) | 53 => (match s.val with | 6 => (-11605) | 48 | 57 => (-6827) | 1 | 8 => (-5461) | 15 => 1365 | 40 => 48469 | 4 | 39 => 64171 | 60 => 73728 | 16 => 84651 | 23 => 96939 | 47 => 102400 | 32 => 205483 | _ => 0) | _ => 0)
 | 28 => (match i.val with | 27 => (match s.val with | 39 => (-16725) | 60 => (-683) | 5 => 12971 | 47 => 20139 | 23 => 23211 | 2 => 26624 | 55 => 32427 | 59 => 38229 | 1 => 38912 | 16 => 39595 | 62 => 48469 | 8 => 51883 | 61 => 59392 | 58 => 75093 | 48 => 84309 | 57 => 87381 | 40 => 91136 | 32 => 161792 | _ => 0) | 55 => (match s.val with | 23 => (-91136) | 6 => (-87381) | 15 => (-84309) | 55 => (-51883) | 1 => (-48469) | 62 => (-38912) | 8 => (-32427) | 16 => 94891 | _ => 0) | _ => 0)
 | 29 => (match i.val with | 28 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => (-24576) | 21 | 45 => 4096 | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 22528 | _ => 0) | 57 => (match s.val with | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => (-22528) | _ => 0) | _ => 0)
 | 31 => (match i.val with | 30 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-20480) | 18 | 21 | 42 | 45 => (-8192) | 13 | 22 | 41 | 50 => 10240 | 10 | 17 => 12288 | 46 | 53 => 14336 | 19 | 20 | 26 | 29 | 37 | 44 => 16384 | _ => 0) | 61 => (match s.val with | 9 => (-45056) | 54 => (-43008) | 14 => (-35157) | 49 => (-33451) | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => (-10240) | 31 | 39 => 683 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 20480 | _ => 0) | _ => 0)
 | 32 => (match i.val with | 31 => (match s.val with | 49 => (-46763) | 57 => (-42325) | 48 => (-38912) | 40 | 58 => (-28672) | 32 | 59 => (-12288) | 16 | 61 => (-683) | 8 => 15019 | 54 => 26624 | 9 => 31403 | 55 => 43008 | 1 => 43691 | 3 => 58709 | 2 | 47 => 59392 | 4 | 31 => 70997 | 39 => 75776 | 5 | 23 => 87381 | 6 | 15 => 100352 | _ => 0) | 63 => (match s.val with | 49 => (-116736) | 48 | 57 => (-100352) | 40 | 58 => (-87381) | 24 => (-75776) | 59 => (-70997) | 32 => (-66901) | 16 | 61 => (-59392) | 60 => (-58709) | 62 => (-43691) | 8 => (-43008) | 54 => (-31403) | 9 => (-20480) | 55 => (-15019) | 47 => 683 | 2 => 4096 | 4 | 31 => 12288 | 5 | 23 => 28672 | 15 => 38912 | 6 => 42325 | 14 => 46763 | _ => 0) | _ => 0)
 | _=>0
def v (d:Nat)(i s:Cell):Int:=match d with
 | 10 => (match i.val with | 9 => (#[(-226987),(-226987),(-224256),(-226987),(-226987),(-224256),(-225280),(-228011)]:Array Int)[col s]?.getD 0 | 19 => (#[228011,226987,225963,226987,228011,225963,226987,226987]:Array Int)[col s]?.getD 0 | 39 => (#[1024,1024,0,0,2048,0,1024,0]:Array Int)[col s]?.getD 0 | 49 => (#[0,1365,1024,41301,1024,1024,0,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 11 => (match i.val with | 21 => (#[(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560),(-2560)]:Array Int)[col s]?.getD 0 | 32 => (#[0,0,0,0,0,0,0,2560]:Array Int)[col s]?.getD 0 | _ => 0)
 | 13 => (match i.val with | 12 => (#[0,227669,227669,227669,227669,227669,227669,0]:Array Int)[col s]?.getD 0 | 25 => (#[(-227669),(-227669),(-227669),(-227669),(-227669),(-227669),(-227669),(-227669)]:Array Int)[col s]?.getD 0 | 38 => (#[0,0,0,18432,0,0,0,0]:Array Int)[col s]?.getD 0 | 51 => (#[0,0,0,0,5461,0,0,0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 14 => (match i.val with | 13 => (#[0,6144,12288,6144,22528,35499,41643,47787]:Array Int)[col s]?.getD 0 | 27 => (#[(-47787),(-41643),(-25259),(-12288),(-6144),0,(-6144),0]:Array Int)[col s]?.getD 0 | 55 => (#[(-47787),(-41643),0,0,0,0,(-6144),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 16 => (match i.val with | 15 => (#[(-594261),(-602453),(-623616),(-622251),(-622251),(-623616),(-612011),0]:Array Int)[col s]?.getD 0 | 31 => (#[0,(-8192),(-29355),(-27989),(-36181),(-57344),(-64853),(-86699)]:Array Int)[col s]?.getD 0 | 63 => (#[680960,672768,651605,652971,644779,623616,615424,594261]:Array Int)[col s]?.getD 0 | _ => 0)
 | 17 => (match i.val with | 50 => (#[0,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | 18 => (match i.val with | 17 => (#[1530368,1554944,1567232,1579520,1579520,1567232,1548800,1536512]:Array Int)[col s]?.getD 0 | 35 => (#[6144,18432,43008,55296,55296,43008,18432,0]:Array Int)[col s]?.getD 0 | 53 => (#[(-1581056),(-1568768),0,0,(-1394005),0,(-1562624),(-1587200)]:Array Int)[col s]?.getD 0 | _ => 0)
 | 19 => (match i.val with | 18 => (#[3925,0,0,0,0,0,0,0]:Array Int)[col s]?.getD 0 | 37 => (#[0,(-3925),(-3925),(-3925),(-3925),(-3925),(-3925),(-3925)]:Array Int)[col s]?.getD 0 | 56 => (#[(-683),(-683),5461,(-683),(-683),(-683),(-683),0]:Array Int)[col s]?.getD 0 | _ => 0)
 | _=>0
def mode : Nat→Option ActualInvoice
 | 1=>some .zero
 | 2=>some (.box 0 0)
 | 3=>some (.box 0 0)
 | 4=>some (.box 0 0)
 | 5=>some (.box 0 0)
 | 6=>some (.box 1024 0)
 | 7=>some (.box 0 0)
 | 8=>some (.box 0 0)
 | 9=>some (.box 0 341)
 | 10=>none
 | 11=>none
 | 13=>none
 | 14=>none
 | 16=>none
 | 17=>none
 | 18=>none
 | 19=>none
 | _=>some .small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,489472,183296,507904,399017,383317,164864,383318,383317,666283,832512,383318,155648,2866007,183296,383318,890198,383317,124928,2013867,411648,383318,798380,1542486,196608,6967296,202752,2910891,464384,362496,584704,3006295,32768,406187,449536,3161429,32768,6816768,32768,1196544,1460567,327680,32768,7282688,183296,1157461,441344,1024683,32768,383319,533504,2061312,507221,409600,32768,8888320,32768,456704,1650007,383318]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2858325,1931947,1540096,1540096,1931947,2854912,0,2859007,1540096,890880,602112,602112,890880,1549995,2854913,1931264,890880,360448,131072,131072,360448,890880,1932630,1540096,602112,131072,0,0,131072,602112,1540779,1540096,602112,131072,0,0,131072,602112,1540779,1931264,890880,360448,131072,131072,360448,890880,1932630,2860373,1551701,890880,602112,602112,890880,1542144,2856278,0,2860373,1931947,1540096,1540096,1931947,2856960,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,2731,0,0,0,0,(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
def toks : List RankTariff := [⟨6,48,11,45056⟩,⟨31,63,2,3413⟩,⟨31,63,62,1574912⟩]
def bad (i s:Cell):Bool:=(((#[0,0,0,26543503441920,0,0,0,2600970906390042660,0,2594215222373842980,0,4792111478515745626,0,3171238928921468932,0,0,73123986800664,0,10205671245095960,0,4324019696052535296,0,10205666933351424,0,0,0,1729382813125312536,0,26543503441920,0,0,1747960161588216344,0,1747999744009191960,0,4323598035499155774,0,0,0,1152921504606847250,0,0,0,0,0,0,0,0,10205666933352448,562949953470720,0,0,0,0,2600970906390042660,0,2600970630438393892,0,0,0,0,18577348462920192,0,1747960161588232728]:Array Nat)[i.val]?).getD 0).testBit s.val
def mu:Int:=45056
theorem edge0 : orderPage u v rent chair dom toks bad mu 0=true:=by decide +kernel
theorem bank0 : checkFourNarrow mode dom u v income 0=true:=by decide +kernel
theorem edge1 : orderPage u v rent chair dom toks bad mu 8=true:=by decide +kernel
theorem bank1 : checkFourNarrow mode dom u v income 4=true:=by decide +kernel
theorem edge2 : orderPage u v rent chair dom toks bad mu 16=true:=by decide +kernel
theorem bank2 : checkFourNarrow mode dom u v income 8=true:=by decide +kernel
theorem edge3 : orderPage u v rent chair dom toks bad mu 24=true:=by decide +kernel
theorem bank3 : checkFourNarrow mode dom u v income 12=true:=by decide +kernel
theorem edge4 : orderPage u v rent chair dom toks bad mu 32=true:=by decide +kernel
theorem bank4 : checkFourNarrow mode dom u v income 16=true:=by decide +kernel
theorem edge5 : orderPage u v rent chair dom toks bad mu 40=true:=by decide +kernel
theorem bank5 : checkFourNarrow mode dom u v income 20=true:=by decide +kernel
theorem edge6 : orderPage u v rent chair dom toks bad mu 48=true:=by decide +kernel
theorem bank6 : checkFourNarrow mode dom u v income 24=true:=by decide +kernel
theorem edge7 : orderPage u v rent chair dom toks bad mu 56=true:=by decide +kernel
theorem bank7 : checkFourNarrow mode dom u v income 28=true:=by decide +kernel
end Triple.Case2
end Grid.Sheet.PriceByActualAxis

open Finset
namespace Grid.Sheet.PriceByActualAxis.Triple.Case2
open Grid ActualLocalDual
theorem validOrderedTolls:∀t∈toks,(t.a,t.b)∈RankedPass.Triple.edges:=by decide +kernel
theorem actualOutsideDenial(q:Board)(fit:∀i,q i∈dom i)(ord:∀p∈RankedPass.Triple.edges,q p.1<q p.2)(h:550468<Del8.original q):∀i,bad i (q i)=false:=by
 apply excludeRealOutsideOwnerGroup q dom fit u v rent chair income mode toks (fun t ht=>ord (t.a,t.b) (validOrderedTolls t ht)) bad mu (by decide +kernel)
 · intro t;fin_cases t
   · exact bank0
   · exact bank1
   · exact bank2
   · exact bank3
   · exact bank4
   · exact bank5
   · exact bank6
   · exact bank7
 · apply priceEveryOwner u v rent chair dom toks bad mu
   intro t;fin_cases t
   · exact edge0
   · exact edge1
   · exact edge2
   · exact edge3
   · exact edge4
   · exact edge5
   · exact edge6
   · exact edge7
 · decide +kernel
 · exact h
end Grid.Sheet.PriceByActualAxis.Triple.Case2

open Finset
namespace Grid.Sheet.PriceByActualAxis.Triple
open Grid
abbrev edges := RankedPass.Triple.edges
def verifiedOriginalMask (i s:Cell):Bool:=(((#[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]:Array Nat)[i.val]?).getD 0).testBit s.val
theorem pinBook : ∀ i s:Cell, (i=59 ↔ s=0)→(i=29 ↔ s=63)→(i=47 ↔ s=7)→(i=41 ↔ s=56)→s∈Case0.dom i:=by decide +kernel
theorem rankInput : ∀i s:Cell,s∈Case0.nextDom i→s∈RankedPass.Triple.dom 0 i:=by decide +kernel
theorem rankOutput : ∀i s:Cell,s∈RankedPass.Triple.dom 7 i→s∈Case1.dom i ∧ s∈Case2.dom i:=by decide +kernel
theorem fullBook : ∀i s:Cell,s∈Case1.dom i→Case1.bad i s=false→Case2.bad i s=false→verifiedOriginalMask i s=true:=by decide +kernel
theorem actualFourPinTriple (q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p42:q 41=56)
 (ord:∀p∈edges,q p.1<q p.2)
 (seed:(∀i,q i∈Case0.dom i)→∀i,q i∈Case0.nextDom i)
 (outsideA:(∀i,q i∈Case1.dom i)→∀i,Case1.bad i (q i)=false)
 (outsideB:(∀i,q i∈Case2.dom i)→∀i,Case2.bad i (q i)=false):
 ∀i,verifiedOriginalMask i (q i)=true:=by
 have inject {i j s:Cell} (h:q j=s):i=j ↔ q i=s:=by rw [←h];exact q.injective.eq_iff.symm
 have first:∀i,q i∈Case0.dom i:=fun i=>pinBook i (q i) (inject p60) (inject p30) (inject p48) (inject p42)
 have p:=seed first
 have rank:=RankedPass.Triple.conclusion q (fun i=>rankInput i (q i) (p i)) ord
 have dom:=fun i=>rankOutput i (q i) (rank i)
 have d1:=fun i=>(dom i).1
 have d2:=fun i=>(dom i).2
 exact fun i=>fullBook i (q i) (d1 i) (outsideA d1 i) (outsideB d2 i)
end Grid.Sheet.PriceByActualAxis.Triple

namespace Grid.Sheet.PriceByActualAxis.Triple
open Grid
theorem completeSortedOriginalArena (q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p42:q 41=56)
 (ord:∀p∈edges,q p.1<q p.2)(high:550468<Del8.original q):∀i,verifiedOriginalMask i (q i)=true:=
 actualFourPinTriple q p60 p30 p48 p42 ord (fun f=>Case0.actualFirstRestriction q f high)
  (fun f=>Case1.actualOutsideDenial q f ord high) (fun f=>Case2.actualOutsideDenial q f ord high)
end Grid.Sheet.PriceByActualAxis.Triple


namespace Grid.Sheet.PriceByActualAxis.Triple
open Grid
theorem completeOriginalArena (q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p42:q 41=56)
 (high:550468<Del8.original q):
 ∃p:Board,Del8.original p=Del8.original q ∧ (∀i,verifiedOriginalMask i (p i)=true) ∧ (∀e∈edges,p e.1<p e.2):=by
 obtain ⟨p,h,a,b,c,d,sort⟩:=Entry52.physicalNormalization q
 have hp:550468<Del8.original p:=by rwa [h]
 exact ⟨p,h,completeSortedOriginalArena p (a.trans p60) (b.trans p30) (c.trans p48) (d.trans p42) sort hp,sort⟩
end Grid.Sheet.PriceByActualAxis.Triple


end
end OriginalThreeSalaryArena

open OriginalThreeSalaryArena
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
 intro q a b c d high
 obtain ⟨p,h,fit,ranks⟩ := Grid.Sheet.PriceByActualAxis.Triple.completeOriginalArena q a b c d high
 exact ⟨p,h,fit,ranks (31,63) (by decide)⟩
