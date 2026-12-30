import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Tile 36 cannot be at 48 on a canonical high board.
Registered fourth-corner split: @sbkoth; centered divisor formulation: @thehalvo. Earlier computational Delacorte work: Pavlovsky. This proof specializes integer wages to the physical tile-36-at-48 case. -/
namespace WholeLandmarkOnTheActualGrid2
section
open Finset
open scoped BigOperators
namespace Landmarks
/-- Tile 36 cannot be at 48 on a canonical high board. -/
def H2 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 31 < q 63 → 550468 < score q → q 35≠48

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
namespace Grid.Sheet.Corner.FiveClaims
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
end Grid.Sheet.Corner.FiveClaims
end
section
namespace Grid.Sheet.Corner.PackedOwnership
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
end Grid.Sheet.Corner.PackedOwnership
end
section
namespace Grid.Sheet.Corner.FiveClaims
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
end Grid.Sheet.Corner.FiveClaims
end
section
namespace Grid.Sheet.Corner.FiveClaims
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
end Grid.Sheet.Corner.FiveClaims
end
section
namespace Grid.Sheet.Corner.FiveClaims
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
end Grid.Sheet.Corner.FiveClaims
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
def chairAlphabetP1V0:Array (Nat):=#[0,1,2,3,4,5,6,8,12,16,24,28,32,36,38,40,48,52,56,60]
def chairAlphabetP1V1:Array (Nat):=#[62,64,66,68,70,96,100,102,128,129,131,144,192,198,224,256,257,258,259,262]
def chairAlphabetP1V2:Array (Nat):=#[264,292,294,318,322,356,358,384,385,387,408,448,450,512,513,514,515,516,517,518]
def chairAlphabetP1V3:Array (Nat):=#[519,520,524,528,532,536,540,560,568,572,574,576,580,582,608,612,708,710,769,772]
def chairAlphabetP1V4:Array (Nat):=#[773,774,781,838,896,900,902,960,962,964,966,1024,1026,1028,1029,1030,1032,1048,1056,1064]
def chairAlphabetP1V5:Array (Nat):=#[1088,1092,1284,1408,1508,1536,1540,1541,1548,1560,1600,1604,1632,1636,1796,1988,2020,2048,2056,2057]
def chairAlphabetP1V6:Array (Nat):=#[2072,3072,3084,4096,4112,6144,6168,6680,7192,7680,8192,8200,8208,8216,8224,8712,8728,9216,9240,12304]
def chairAlphabetP1V7:Array (Nat):=#[14336,14360,14848,15360,15384,15872,15896,16384,16392,16400,16408,16416,16420,16424,16432,16436,16440,16444,16480,16896]
def chairAlphabetP1V8:Array (Nat):=#[16920,16932,16952,16956,17408,17432,17440,17448,18432,18440,23056,23064,24576,24584,24592,24600,24608,24624,24632,24636]
def chairAlphabetP1V9:Array (Nat):=#[25600,25616,25624,25660,26136,26172,28672,28688,31768,32280,32768,32800,32832,32834,32838,32864,32868,32870,32896,32912]
def chairAlphabetP1V10:Array (Nat):=#[32960,33024,33090,33124,33126,33216,33380,33732,33792,33888,34404,37008,37016,49152,49160,49184,49192,49248,49664,50208]
def chairAlphabetP1V11:Array (Nat):=#[65536,65538,65540,65542,65544,65548,65564,65568,65572,65574,65592,65632,65636,65638,65792,65793,65794,65796,65798,65801]
def chairAlphabetP1V12:Array (Nat):=#[65828,65830,65858,65862,65892,65894,65920,66048,66052,66060,66062,66068,66072,66076,66080,66084,66104,66108,66110,66305]
def chairAlphabetP1V13:Array (Nat):=#[66306,66308,66310,66366,66500,66560,66568,66592,67072,67076,67084,67108,67140,67332,67848,67849,67853,68868,68877,81920]
def chairAlphabetP1V14:Array (Nat):=#[81952,81956,81968,81976,81980,82432,82444,82460,82468,82480,82484,82492,98304,98336,98368,98400,98496,98560,98598,98630]
def chairAlphabetP1V15:Array (Nat):=#[98660,98662,98688,98692,98752,98756,98820,98884,98912,98916,99076,99204,99264,99268,99296,99328,99336,99360,99428,99744]
def chairAlphabetP1V16:Array (Nat):=#[99844,99908,99936,99940,100100,100228,100288,100292,100320,100324,104856,114688,114720,114784,115300,115712,115720,115744,115752,116320]
def chairAlphabetP1V17:Array (Nat):=#[116332,131072,131073,131074,131075,131078,131080,131584,131585,131586,131587,131588,131589,131590,131591,131592,131608,131841,131845,132096]
def chairAlphabetP1V18:Array (Nat):=#[132100,132101,132104,132136,132608,132610,132612,132613,132614,132615,132616,132632,133120,133128,134144,134656,134664,134680,137752,138240]
def chairAlphabetP1V19:Array (Nat):=#[138776,139272,140288,140312,140800,140808,140824,142336,143384,145424,145432,146432,146440,146448,146456,146944,146952,146968,147456,147464]
def chairAlphabetP1V20:Array (Nat):=#[147472,147488,147552,148076,148480,148488,148512,148520,149504,149512,155648,155656,155664,155672,156184,156672,156688,156696,157184,157208]
def chairAlphabetP1V21:Array (Nat):=#[157220,162832,162840,163328,163352,180320,196608,196616,196865,197120,197376,197377,197381,197384,197389,197632,197640,197664,198148,198156]
def chairAlphabetP1V22:Array (Nat):=#[198172,198204,198404,198405,198413,199432,199437,199949,200456,200460,200461,206364,206396,214024,214048,214596,222268,222756,222772,222780]
def chairAlphabetP1V23:Array (Nat):=#[229376,229900,230400,230408,230432,230924,245760,245768,245792,246784,246792,246816,246824,247364,247372,247392,247396,247404,262144,262146]
def chairAlphabetP1V24:Array (Nat):=#[262148,263168,263170,263172,263174,263686,264192,264200,268288,278528,280584,393216,393218,393730,394240,394244,394246,394754,394756,394758]
def chairAlphabetP1V25:Array (Nat):=#[395264,395272,396288,400384,408576,409600,411648,411656,524288,524289,524291,524292,525312,525316,525317,525324,525829,526085,526336,526344]
def chairAlphabetP1V26:Array (Nat):=#[527364,527372,527373,589824,590080,590081,591880,592137,592896,592908,593156,593161,593165,593677,655361,655363,655873,655877,656384,656388]
def chairAlphabetP1V27:Array (Nat):=#[656389,656897,656900,656901,721153,721665,721920,722692,722693,723721,723968,724236,724237,724741,724745,724748,724749,786432,787456,787460]
def chairAlphabetP1V28:Array (Nat):=#[787975,788480,792576,918528,918532,919043,919044,919047,1048576,1050624,1050632,1052688,1054728,1054744,1114112,1114369,1114377,1116425,1572864,1574920]
def chairAlphabetP1V29:Array (Nat):=#[1574921,1575177,1579008,1638657,1638665,1640448,1640457,1640705,1640712,1640713,1835008,1837056,1841152,2097152,2097168,2101248,2103296,2105344,2109440,2111488]
def chairAlphabetP1V30:Array (Nat):=#[2129920,2130048,2134160,2134424,2195840,2199952,2199960,2202008,2236416,2243584,2359296,2365440,2373632,2374656,2490368,2497536,2499584,2503680,2505728,3145728]
def chairAlphabetP1V31:Array (Nat):=#[3146136,3149824,3149840,3151872,3151880,3151888,3151896,3152024,3184664,3184792,3185048,3244416,3248512,3248528,3248536,3250176,3250200,3250328,3250576,3250584]
def chairAlphabetP1V32:Array (Nat):=#[3670016,3674112,3676160,3932160,3936256,3938304]
def chairAlphabetP2V0:Array (Array (Nat)):=#[chairAlphabetP1V0,chairAlphabetP1V1,chairAlphabetP1V2,chairAlphabetP1V3,chairAlphabetP1V4,chairAlphabetP1V5,chairAlphabetP1V6,chairAlphabetP1V7,chairAlphabetP1V8,chairAlphabetP1V9,chairAlphabetP1V10,chairAlphabetP1V11,chairAlphabetP1V12,chairAlphabetP1V13,chairAlphabetP1V14,chairAlphabetP1V15,chairAlphabetP1V16,chairAlphabetP1V17,chairAlphabetP1V18,chairAlphabetP1V19]
def chairAlphabetP2V1:Array (Array (Nat)):=#[chairAlphabetP1V20,chairAlphabetP1V21,chairAlphabetP1V22,chairAlphabetP1V23,chairAlphabetP1V24,chairAlphabetP1V25,chairAlphabetP1V26,chairAlphabetP1V27,chairAlphabetP1V28,chairAlphabetP1V29,chairAlphabetP1V30,chairAlphabetP1V31,chairAlphabetP1V32]
def chairAlphabetP3V0:Array (Array (Array (Nat))):=#[chairAlphabetP2V0,chairAlphabetP2V1]
def chairAlphabet (i:Nat):Nat:=((((((chairAlphabetP3V0[(i/400)%20]?).getD #[])[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
def chairWordP1V0:Array (Nat):=#[0x9c00000250000008c000001b0000006800000190000006000000160000005400000140000004c000001200000044000000e00000034000000c0000002c000000a0000002400000080000001c0000006000000100000002,0x1ec0000079000001d80000075000001b400000690000018400000600000016c000004600000114000004200000104000003f000000f8000003d000000e40000035000000b8000002d000000b0000002b000000a80000029,0x2b800000ac0000028c00000a200000280000009d00000270000009a0000025c00000960000025400000930000024800000900000023c000008c00000228000008900000220000008500000210000008200000200000007d,0x3c400000f0000003b000000ea000003a400000e50000039000000df0000037800000dd0000037000000cc0000031400000c30000030800000c10000030000000bf000002f800000bd000002f000000b9000002e000000af,0x5fc000017e000005e40000176000005c8000016c000005a800001670000058c000015b00000554000012d000004a8000010f0000043400001060000040400000fd000003f000000f9000003e000000f7000003d400000f4,0x12b0000049300001248000049000001224000048400001208000040000000a14000028400000a0c000026f0000094c000025100000908000022d000007b800001eb000007a000001de000006a0000018d0000060c0000182,0x206800008190000206000008150000204c000081000002038000080d000020300000804000020080000800000019a80000655000016a000005a3000016340000587000015f80000555000012e800004b6000012bc00004ae,0x24800000907000024080000901000023c400008e9000023a000008e70000239000008e30000237800008dc0000233000008cb0000231400008c40000230c00008a300002274000089c00002268000089700002104000081b,0x468c000118d000046080001173000045c8000116c000045a80001101000043e400010f8000043dc00010e20000437000010a200004180000104100004100000103d000040e4000103500004000000092d000024b00000923,0x2495c0008e63000239500008c7d000230000007e830001f90800072380001c0000002a3200009a0c0002092000077980001d76000075c80001d67000075540001c7d000070000001923000056a000015a30000471000011b7,0x37040000dc0b00037020000dc00000362e0000d8b6000362bc000d8ac0003624c000d89200036234000d88400036000000d4950003524c000d41300035024000d40000032a14000ca840002fa14000be6f0002898c000a000,0x5d00000170e40005b3780016c00000526a0001498d0005068c00139a80003c72c000ed230003a68c000e4410003901c000e400000382dc000e0b000037480000dd070003728c000dc9d00037270000dc9a0003725c000dc12,0x76554001d87d000761d4001d80000075000001ada30006a1040017d230005e60800175b80005d60800175730005d5c800175230005d3f400174f90005d3e000174f70005d3a800174dc0005d104001743f0005d0d40017407,0xdc0000035285000d3a140031e42000c690800319fc000c6000001fa500007c000001ec000007a5f0001e9780007a5c8001e80000078a14001e232000779a8001da850007698c001d9f7000767d8001d9ee0007659c001d95b,0x15d03000574000015c2e000570af0015c2b800570840015b1040056c0c0015b0240056c00001550000052a850014aa100052a6d001166340045441001139a8004487d000f69bc003ae57000eb61c003ac92000eb240003a800,0x17048c005c10200170370005bda30016f5a8005bc880016e220005b8410016e01c005b8000016968c005a0410016668c00595a8001652b8005816a0015f00000578b20015d41c00575010015d28c005749d0015d24c0057413,0x1de3c400778f0001de3b800778ec001de3a800778e9001de3a000778e5001de39000778df001de37800778dd001de37000778bf001de0940077823001de0080077800001c2628006fd88001bb68c006bcb8001ae000005c5cb,0x1f03840079501001e448c0079101001e34040078cfd001e33e40078cf8001e33dc0078cea001e33700078c39001e300000788e0001e13780078400001e06e40077d2d001df3a40077ce8001df3900077ce3001df000007792a,0x20956c0082555002080000081df7002075d80081d5b002075540081c00002061e400811a30020268c0080582002015c8008015b00200000007fd82001fd5f8007f155001fc224007f000001f348c007cd01001f3388007c845,0x6580000131e4200400000009ce850026e000009b400002529080094400002437e00090df70023da14008f6840023d778008f0000023b000008e80000239000008e0000022d6b400829a80020a634008258d002096280082572]
def chairWordP1V1:Array (Nat):=#[0x10dc000040057e010012b8040049301001000040000000e7fa14039b28500e5fa140397a8500a3e000028e2620092ea08024ba5100929000023a80000800000019ce500066e000019b4000065da140196a42006599080196400,0x1a4d9a80644e6a018eb994048b1a80122c634048518d0120f61c0483976011b2634046bda8011af2f0046bcac011af000046b0000115c2d804570b40115c2bc04570000115b000045540a01155000043ae65010eb634043ac00,0x1d5b0000755c0001c024b007008e901c023a007008e401c0231407008c301c022fc070089801c0225c070081b01c02068070081901c02034070080c01c02018070080001c003c007000be01c000a8070000401c000080700000,0x1df341c077cd0101df13900777d2c01ddf4800777cf101ddf3a40777ce801ddf3900777cbf01dde054077780001d6d39007584f701d5d48c07574e401d5d274075749701d5d050075741001d5d034075740c01d5d0000756c97,0x31e33dc0c78cdc031e30000c784de031df4800c778f7031de0000c5b8880305d3dc0c174880305d0f40c174000305b0000c010dc0300027c0c00093030000d40c00000025de3a8090000402400000080e0b301df348c077cd22,0x56010001580000055fd5f8157f167055fc00015001670540016c150000003df348c0f77d200362468c0c8bdad0320956c0c825550320568c0c805a3032015cc0c80572032015b00c8055b031fc5540c78d23031e33f40c78cf9,0x66095b019809a3066016081980573066015b0198056706601554198000005e14634178357b05dfd59c170055505642000158e0000560a634158258d056095b01582567056080001581d6c0560759c1581c000560659c1580582,0x952e9442537000089fc000219366a082437dc2090c00082146281e9fe8507676a141d9da84076729381d9ca2d076710001c9ca31072728b41c9c800072700001c8f0000723a0001c8e4000722c6281c8558a070761f41c00000,0xc674778319c9de0c672000319c0000c66b0003197e850c65f91831972850c65ca08314a4000c27fa14309ce850c272940309c9de0c27200030944000bd121f42f0000009a7aa142697a8509a5ea102696e850992e9b4264a400,0xce459a83390df70ce437d83390c000ce0f61c33000000c67fa10319fe830c67fa08319fe500c67f000319fa850c67ea00319f6500c67c778319ec000c679a14319e6810c678a08319e26b0c677a08319de510c675a14319d64f,0x144ea9444f8518d136459a84c9366a12e0268c4a000001264d9a8487f57e11e425f83b3be6a0ecea0003b000000e5fe218396bc820e5af00039554000e4ef634393ac900e4eb20839370000d4eb20835000840d400208349366a,0x16a3f9945a8fe5616a0f9a85a44e6a1664d9a85993587166437b8598518d1660f998597f000164eb9945890e6a162437ac578258d15e079a8569066a158eb95c563ac00158ea000554518d15000000539226a146409a85144e6a,0x16c043dc5b0092016c022845b0089816c0224c5b000a516c0024c5b0003916c000005a9366816a4d9985a9366416a4d9845a9365616a4c99c5a92e6916a4b9585a92e5516a4a9a85a9240016a479a85a91e6016a449a85a90dee,0x1755c2e05d570ac1755c24c5d570001755b0005d55800175550005d004ac174000005b8318e16de33dc5b5b84116d5d24c5b5740c16d5c2085b56c9716d5b2545b56c9316d5b0305b56c0016d550005b40cb616ceb24c5b174f7,0x18804370605c1231815d48c60575011815d280605749c1815d25c60574931815d114605740a1815d0006056c0018155000600d4001800225c6000893180003e06000045180000d46000000175bc6345d6c1a3175af24c5d6bc00,0x1a96068c6a570b81a95c2d86a570af1a95c2b06a570821a9550006a0e9821a22c6a0676f4ab19dbd2a8666b400195fc224648359f1920c650637cd2318ddf48063778f818c00000627cd23189e548c6278cf7189df4806277920,0x1ce2c634737087f1c9b26a0726bda81c61f68c71808891c5fd67c70000001be216846f8859f1be206846f8819f1be0d67c6f8358e1b8ea24c6c5c5cb1b16272c6a8b1a81aa1f68c6a865a31a9af6a06a6bcac1a9af2086a5bda3,0x1d5de3b875778ed1d5de37c75778dc1d5de05475008e91d4023a075008e31d40237075008c01d40206c750081a1d402064750080c1d40201875008001d40032875000c01d4002f8750002c1d40005475000061d400000748b1a8,0x1d9de05476778001d8024b4760092c1d8023a476008e81d80237076008c41d80230076008be1d80206c760081a1d80206476008151d802000760012d1d8003c076000151d80001876000001d5df3a47577ce81d5df38c7577cdc,0x24c000109300000215df3c48577cf0211df3c084778f1211de3c084778ec211de3a884778dc211de000840000020dde00082778ed209de000820000e2080003482000001d9df4b47677d2c1d9df3a47677c151d9de37476778dc]
def chairWordP1V2:Array (Nat):=#[0x24de33e09377d2d24ddf3a49377ce824ddf03093778f124dde3b893778ea24dde3a493778e324dde37c93778de24dde37493778dc24dde08c937780c24dde010937780224dde000935540024c0203093000ee24c0037893000dc,0x25de33dc9778c0025de2390977840025dde48097778ff25dde3ec97778f925dde3e0977780025c5d0e49716c0025c000009477d2d251df3a09477cbf251de01094008e825002030940080024ded1149378d0624de34149378d01,0x2a1df37ca877cdc2a1df064a877c002a1de37ca8778dd2a1de370a8778042a1de000a80081b2a002068a8008192a002018a8008002a000000a7778ff29dde3e0a67792029800000a40083527a2f6e49e8b40025de448c9778cf8,0x2b9de000ad0080c2b402000ac778ea2b1de38cac000002a5df4b4a977d2c2a5df390a977cdc2a5df068a977c192a5df054a977c042a5de378a9778dc2a5de010a9778002a4023a0a9008dc2a40206ca9008002a1df3a0a877ce5,0x30c00000c08056c30200000bf7cd232fc5d21cbf174002fc5b000bf000002f9e33f4be784002f86a104be1743d2f85d000be16c002f83502cbe010f72f8000f4be0000a2f800000af77c0d2bddf000ae77cf12b9de3b8ae778ed,0x35dde000d716c0035c00000d67cd07355e4408d516c0035400000d2891a334a1f68cd18040034035000d00000033e2c634cf8518d339fd680cd8558d322095e0c487da330e01604c38057230e015b0c38040030e00000c37f172,0x3e155000f80000037955000dc584a237161270dc584993715f288dc57c0037004110dc004ae37000000db7840036a2d000d98c1cb3662f6dcd98b800361f1390d77952335de348cd778cf935de33e0d778cf735de3000d778400,0x4356f68d0d570b84355c2d90d570ae4355c2b10d56c00435550010d00000430000010b78cf74296148d0a5749a425610010956c004255928909564414255500109010f742404289090009342400001088518d414eb22cf86bc00,0x49e015cd278057249e01555278040049e000012680c3549a0100126800354945d27d2478d02491b11fd2458c414905d0d524000094900000118778fb45dde3e1116bcbb445af22d1087da3440000010e589cb439550010d6bcae,0x4d8dc00135891a34d6246853587da34d61868d348056c4d20156d335bd9e4c9be63532570ac4c62c635308255b4c20955530824754c2090d530000004bdc26352f708924b9c11fd2e6e87f4b9b11fd28825554a0000012780582,0x4e60f61539834004e60b00139825784e6095b1397f0004e5c2635397007f4e5be635396bc904e4eb241393a8004e4dc00139000004e20a635388258d4e2095b138825554e1fc00138000004ddc2635376bc004ddae001366bc82,0x4ec3504d3b010f74ec040013b000004ea09635398b18d4e62c62d398b1554e62b5b1398ac004e626001398958d4e62562939888004e614631398518b4e61462539851874e6146153984c004e6115dd39845554e6100013983d8d,0x5055c001406bcaf501af2b1406b4005016068d40571a35015c2bd40570005015b00140554004fdc12ad3e87da34fa1968d3d78cf74f45d3dd3c7cc454f15d0013c000004edf24053b7c8dc4edf21153b778004ec5d3dd3b0e40a,0x50e1620943809a350e02685438058250e015cd438056c50dfc001436bcaf50d5c2b1435700050d5b001428056c50a0156d428055550a0100142800005080000141891a35062468541885a15061f68d4187d9f5056f68d4157093,0x50e1f6894387da150e1f6814387d9f50e1f6094387d8150e1f5b14387cb550e1e5b1438780050e1d67143874ae50e1d2b143871a350e1c609438718050e1b5cd438680050e1868d438619f50e182bd43860ae50e182b1438599f,0x51e27635478980051e25635478957a51e14635478517a51e12105478256451dc2635477088e51daf2f1476bc9051daf0014600000515af235456bc00511af2b143891a250e24685438919f50e245554388c0050e2200143885a3,0x52de33dd4b000005262c69d498b1a65262c695498b18d5262c555498a18d526256a149884ac5262124d4988400526146a1497f00052000001478b18b51e2c629478b18651e2c611478b09151e2b635478ad7c51e2a249478a481,0x544000d55100000541f304d507b410541de001505749d5415d04d4f78cf853d5524d4f174f753c000014e8ddcb5362f6e14d8b5b6531e348d4c78d01531e33f54c78cf7531e33714c78c00531e10014c7780052df23e94b78d02,0x552330015300000549f3485527cd1d549f3371527cca3549f3275527cc00549ef3e5527b400549e337152778005495d28d517cd23545e33e15178cf7545e30015156c955445d3dd51174dc5445b0d551010f7544043715101000,0x5696141d5a575075695d0315a57400568023c55a008bf568020a55a0080c568002f95a00000555df0695577c0c555de3c5555740c55402069550080c55400035550000c55400001548ddca55237721548d800552346dd548d1ad]
def chairWordP1V3:Array (Nat):=#[0x5f40000175008dc5d1df3a174008e95d002371740081b5d002065740080c5d00200174000005b9582c56b77d205a9de3fd6a574975a95d0316a574005a9550016a0000059d5d269675740c59d5500167174f759c000015a5c107,0x650000019385da464a2e00191778f8641df3c58f77d2d63ddf2f98f008bf63c022f98e77ce8639df0358e778f1639de3b18e778ea639de3a18e778e5639de3918e778dc639de0318e77800638020318e00800638003798e00000,0x661de37598778dc661de001980081b660020699800819660020019800015660000019777c0465c02285970089365c00001967b11d659de48196778f7659de00196008a1658000019500898654020019500000651de46594778dc,0x66dde0019b0080e66c020319b0080066c000019a77c0c669de0319a77800668000019977d27665df0399977800664024b599008c46640230d99008c0664000019877ce7661df3919877cdc661df0659877c00661de3c598778ec,0x6d95e2c5b5174f76d15d269b456c006d155001b378cf76cd7048db3575236cd5d269b3554006cc5d3ddb3010f76cc000d5b3000006ad55001aa000006a62e0019d77c0d675df0019d77800671de3c59c778ea671de0019b7780c,0x749e3001d25b4107495d001d2000007455e2c9d078cf773d7048dcf5c10173d5d001cf00000739f3405ce5c1237395d271ce574007395b001ce010f7738000d5ce000007355e2c1cc0000071e3772dc67b4dc7157048db7578b1,0x7555d275d55740075400001d47cd23751e548dd478d01751e3371d47840075000001d37cce674df338dd37ccdc74def41dd378d0674de3411d37780074c00001d27ccfe749f3371d27c40c749e341dd278d02749e33a9d278cdc,0x75c000d5d700000759f3401d67cc45759f23edd67c445759f1111d67c443759ed115d67b40c7597048dd65852375961405d65749d7595d25dd65740c7595d001d57ccdc755f2001d57c412755f1041d57b400755e33e1d577800,0x75df348dd77ccdc75df247dd77c90175df2001d77c52375df1269d77bcf975def3e1d77bcf775def371d77b80075ded471d77b49b75ded25dd778d2375de3405d778cf875de3001d77840075dde001d7574a375c5d3ddd717435,0x77637711dd8d800776352cddd8d4b17763470ddc8ddca77236001db0000076a3772dd98ddcb761f346dd87cd1a761f247dd87c91e761f2001d87c51b761f1275d87c49a761ee001d8784e4761e1379d8778007615d269d800000,0x7a9df4b1ea000007a5de3a9e97780079c024b5e7008c479c022f9e70000079800325e6000c179800301e6000be798000b1e6000257980008de60001679800001de0002c77800095de0002377800055de0000077637725dd8ddc8,0x7e9de4adfa778f27e9de3c1fa778ee7e9de3b5fa778ea7e9de371fa778007e800001f9778f37e5de3c1f9778ed7e5de3b1f9778ea7e5de371f9000157e400001f577d2d7d4024b1f5008dc7d402331f5000c57d000001eb00000,0x1fb77d277eddf30dfb778f17edde3b5fb778ea7edde001fb0092d7ec024b1fb008c37ec004b5fb00000]
def chairWordP2V0:Array (Array (Nat)):=#[chairWordP1V0,chairWordP1V1,chairWordP1V2,chairWordP1V3]
def chairWord (i:Nat):Nat:=((((chairWordP2V0[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
def cashPaidP1V0:Array (Int):=#[(-140000182),(-100000130),(-100000011),(-99993863),(-59998973),(-73440),(-73320),(-67588),(-66562),(-66225),(-64843),(-61444),(-59906),(-59595),(-58702),(-58034),(-57344),(-55338),(-54254),(-52224)]
def cashPaidP1V1:Array (Int):=#[(-51712),(-51204),(-50678),(-47789),(-47228),(-47114),(-47100),(-47064),(-46530),(-46200),(-45590),(-45585),(-45578),(-45244),(-45239),(-44764),(-43576),(-43537),(-43008),(-43006)]
def cashPaidP1V2:Array (Int):=#[(-43002),(-42340),(-42112),(-42103),(-41723),(-41487),(-41476),(-41460),(-41431),(-40899),(-40563),(-40450),(-40139),(-40114),(-40017),(-39948),(-39903),(-39361),(-39259),(-39128)]
def cashPaidP1V3:Array (Int):=#[(-38908),(-38673),(-38636),(-38416),(-38400),(-37917),(-37898),(-37888),(-37743),(-37694),(-37519),(-37468),(-37204),(-37202),(-37000),(-36907),(-36868),(-36627),(-36510),(-36307)]
def cashPaidP1V4:Array (Int):=#[(-36272),(-36235),(-36189),(-36183),(-36173),(-36125),(-36086),(-35880),(-35857),(-35850),(-35846),(-35840),(-35603),(-35586),(-35334),(-35326),(-34808),(-34784),(-34755),(-34581)]
def cashPaidP1V5:Array (Int):=#[(-34543),(-34396),(-34357),(-34314),(-34302),(-34256),(-34176),(-34135),(-34098),(-34072),(-33941),(-33789),(-33787),(-33786),(-33654),(-33506),(-33475),(-33348),(-33341),(-33290)]
def cashPaidP1V6:Array (Int):=#[(-33280),(-33269),(-33173),(-33124),(-33006),(-33005),(-32943),(-32891),(-32780),(-32776),(-32770),(-32768),(-32636),(-32614),(-32531),(-32266),(-32258),(-32246),(-32078),(-31945)]
def cashPaidP1V7:Array (Int):=#[(-31741),(-31726),(-31618),(-31526),(-31500),(-31405),(-31326),(-31193),(-31191),(-31138),(-31094),(-30892),(-30843),(-30836),(-30804),(-30728),(-30726),(-30720),(-30712),(-30444)]
def cashPaidP1V8:Array (Int):=#[(-30293),(-30292),(-30226),(-30149),(-30060),(-29864),(-29689),(-29684),(-29613),(-29472),(-29194),(-29188),(-29182),(-29148),(-29144),(-29125),(-28948),(-28847),(-28804),(-28674)]
def cashPaidP1V9:Array (Int):=#[(-28672),(-28667),(-28534),(-28518),(-28510),(-28459),(-28445),(-28322),(-28307),(-28262),(-28240),(-28150),(-28101),(-28077),(-28002),(-27863),(-27862),(-27850),(-27785),(-27704)]
def cashPaidP1V10:Array (Int):=#[(-27696),(-27670),(-27652),(-27651),(-27638),(-27554),(-27453),(-27447),(-27440),(-27334),(-27328),(-27151),(-27144),(-27104),(-27088),(-27044),(-26946),(-26886),(-26847),(-26799)]
def cashPaidP1V11:Array (Int):=#[(-26797),(-26757),(-26684),(-26652),(-26650),(-26626),(-26488),(-26486),(-26385),(-26313),(-26116),(-26108),(-26100),(-25964),(-25925),(-25924),(-25852),(-25828),(-25735),(-25680)]
def cashPaidP1V12:Array (Int):=#[(-25615),(-25576),(-25462),(-25351),(-25305),(-25240),(-25152),(-25119),(-25109),(-25102),(-25098),(-25092),(-25088),(-25085),(-25082),(-25074),(-25064),(-24958),(-24926),(-24924)]
def cashPaidP1V13:Array (Int):=#[(-24918),(-24676),(-24584),(-24582),(-24580),(-24578),(-24576),(-24573),(-24564),(-24484),(-24462),(-24438),(-24420),(-24279),(-24190),(-24178),(-24174),(-24166),(-24146),(-24090)]
def cashPaidP1V14:Array (Int):=#[(-24072),(-24068),(-24064),(-23951),(-23940),(-23912),(-23892),(-23881),(-23855),(-23838),(-23827),(-23742),(-23674),(-23608),(-23569),(-23563),(-23552),(-23547),(-23414),(-23388)]
def cashPaidP1V15:Array (Int):=#[(-23382),(-23376),(-23372),(-23324),(-23300),(-23285),(-23275),(-23270),(-23192),(-23179),(-23134),(-23076),(-23060),(-23046),(-23044),(-23040),(-23037),(-23034),(-22944),(-22914)]
def cashPaidP1V16:Array (Int):=#[(-22799),(-22734),(-22723),(-22661),(-22608),(-22564),(-22553),(-22534),(-22532),(-22530),(-22527),(-22523),(-22520),(-22485),(-22399),(-22274),(-22193),(-22093),(-22084),(-22063)]
def cashPaidP1V17:Array (Int):=#[(-22024),(-22019),(-22018),(-21960),(-21953),(-21846),(-21790),(-21736),(-21667),(-21560),(-21516),(-21514),(-21510),(-21508),(-21504),(-21497),(-21456),(-21410),(-21408),(-21353)]
def cashPaidP1V18:Array (Int):=#[(-21222),(-21200),(-21167),(-21002),(-20998),(-20996),(-20992),(-20951),(-20924),(-20893),(-20887),(-20852),(-20836),(-20830),(-20823),(-20805),(-20747),(-20742),(-20720),(-20714)]
def cashPaidP1V19:Array (Int):=#[(-20704),(-20696),(-20671),(-20626),(-20574),(-20502),(-20486),(-20485),(-20480),(-20473),(-20329),(-20236),(-20218),(-20210),(-20164),(-20120),(-20106),(-20024),(-19989),(-19986)]
def cashPaidP1V20:Array (Int):=#[(-19984),(-19978),(-19974),(-19966),(-19961),(-19958),(-19849),(-19836),(-19831),(-19668),(-19544),(-19540),(-19536),(-19504),(-19461),(-19460),(-19458),(-19452),(-19449),(-19434)]
def cashPaidP1V21:Array (Int):=#[(-19388),(-19303),(-19215),(-19194),(-19173),(-19152),(-19049),(-19040),(-19013),(-19007),(-18973),(-18952),(-18950),(-18944),(-18938),(-18936),(-18901),(-18826),(-18825),(-18801)]
def cashPaidP1V22:Array (Int):=#[(-18788),(-18758),(-18756),(-18744),(-18732),(-18724),(-18716),(-18708),(-18641),(-18620),(-18592),(-18578),(-18554),(-18528),(-18440),(-18436),(-18434),(-18431),(-18430),(-18429)]
def cashPaidP1V23:Array (Int):=#[(-18428),(-18426),(-18425),(-18422),(-18355),(-18352),(-18305),(-18248),(-18235),(-18232),(-18224),(-18137),(-18095),(-18073),(-18071),(-18067),(-18055),(-18034),(-18025),(-18008)]
def cashPaidP1V24:Array (Int):=#[(-18000),(-17979),(-17934),(-17926),(-17920),(-17913),(-17912),(-17903),(-17899),(-17835),(-17811),(-17808),(-17782),(-17772),(-17764),(-17760),(-17744),(-17741),(-17632),(-17625)]
def cashPaidP1V25:Array (Int):=#[(-17601),(-17599),(-17559),(-17558),(-17526),(-17525),(-17480),(-17477),(-17432),(-17425),(-17416),(-17414),(-17412),(-17402),(-17400),(-17397),(-17325),(-17206),(-17100),(-17070)]
def cashPaidP1V26:Array (Int):=#[(-17054),(-17052),(-17048),(-17028),(-16982),(-16950),(-16943),(-16905),(-16902),(-16900),(-16892),(-16886),(-16852),(-16795),(-16791),(-16789),(-16787),(-16784),(-16742),(-16709)]
def cashPaidP1V27:Array (Int):=#[(-16624),(-16618),(-16617),(-16572),(-16535),(-16528),(-16496),(-16492),(-16453),(-16446),(-16445),(-16444),(-16441),(-16398),(-16396),(-16392),(-16384),(-16383),(-16381),(-16379)]
def cashPaidP1V28:Array (Int):=#[(-16366),(-16343),(-16340),(-16337),(-16283),(-16262),(-16246),(-16239),(-16207),(-16193),(-16180),(-16171),(-16138),(-16134),(-16130),(-16128),(-16125),(-16123),(-16093),(-16043)]
def cashPaidP1V29:Array (Int):=#[(-16029),(-16021),(-15992),(-15968),(-15959),(-15888),(-15880),(-15876),(-15874),(-15868),(-15867),(-15847),(-15820),(-15817),(-15793),(-15790),(-15789),(-15754),(-15730),(-15670)]
def cashPaidP1V30:Array (Int):=#[(-15664),(-15662),(-15640),(-15620),(-15602),(-15505),(-15442),(-15440),(-15414),(-15403),(-15381),(-15372),(-15370),(-15364),(-15362),(-15360),(-15357),(-15356),(-15355),(-15353)]
def cashPaidP1V31:Array (Int):=#[(-15323),(-15313),(-15270),(-15218),(-15210),(-15205),(-15201),(-15199),(-15129),(-15115),(-15102),(-15054),(-15029),(-15018),(-15000),(-14999),(-14959),(-14953),(-14936),(-14915)]
def cashPaidP1V32:Array (Int):=#[(-14896),(-14858),(-14854),(-14852),(-14846),(-14845),(-14841),(-14828),(-14821),(-14811),(-14765),(-14756),(-14738),(-14716),(-14704),(-14690),(-14664),(-14635),(-14580),(-14531)]
def cashPaidP1V33:Array (Int):=#[(-14515),(-14490),(-14475),(-14463),(-14448),(-14382),(-14342),(-14336),(-14334),(-14329),(-14319),(-14315),(-14252),(-14250),(-14190),(-14136),(-14089),(-14041),(-14031),(-13981)]
def cashPaidP1V34:Array (Int):=#[(-13977),(-13975),(-13963),(-13956),(-13948),(-13943),(-13940),(-13896),(-13894),(-13880),(-13877),(-13864),(-13834),(-13828),(-13814),(-13812),(-13811),(-13806),(-13772),(-13754)]
def cashPaidP1V35:Array (Int):=#[(-13741),(-13717),(-13712),(-13708),(-13698),(-13695),(-13689),(-13680),(-13678),(-13673),(-13650),(-13624),(-13516),(-13462),(-13436),(-13426),(-13417),(-13410),(-13314),(-13311)]
def cashPaidP1V36:Array (Int):=#[(-13310),(-13308),(-13295),(-13263),(-13240),(-13233),(-13228),(-13220),(-13216),(-13214),(-13191),(-13145),(-13136),(-13111),(-13108),(-13091),(-13075),(-13026),(-13011),(-12981)]
def cashPaidP1V37:Array (Int):=#[(-12979),(-12970),(-12955),(-12951),(-12925),(-12895),(-12888),(-12844),(-12810),(-12806),(-12805),(-12804),(-12802),(-12801),(-12797),(-12795),(-12792),(-12779),(-12774),(-12745)]
def cashPaidP1V38:Array (Int):=#[(-12730),(-12720),(-12710),(-12678),(-12662),(-12660),(-12648),(-12638),(-12569),(-12554),(-12552),(-12504),(-12502),(-12456),(-12414),(-12375),(-12365),(-12340),(-12316),(-12314)]
def cashPaidP1V39:Array (Int):=#[(-12308),(-12294),(-12290),(-12288),(-12284),(-12278),(-12271),(-12189),(-12185),(-12163),(-12123),(-12081),(-12068),(-12057),(-12040),(-12006),(-12000),(-11995),(-11967),(-11955)]
def cashPaidP1V40:Array (Int):=#[(-11935),(-11929),(-11917),(-11904),(-11900),(-11894),(-11881),(-11872),(-11860),(-11788),(-11786),(-11767),(-11764),(-11754),(-11738),(-11694),(-11691),(-11687),(-11652),(-11638)]
def cashPaidP1V41:Array (Int):=#[(-11635),(-11630),(-11599),(-11557),(-11540),(-11524),(-11467),(-11461),(-11426),(-11384),(-11376),(-11365),(-11357),(-11317),(-11279),(-11274),(-11270),(-11269),(-11264),(-11260)]
def cashPaidP1V42:Array (Int):=#[(-11259),(-11232),(-11225),(-11222),(-11211),(-11173),(-11160),(-11106),(-11068),(-11040),(-11015),(-10989),(-10967),(-10952),(-10939),(-10937),(-10935),(-10934),(-10931),(-10929)]
def cashPaidP1V43:Array (Int):=#[(-10922),(-10904),(-10870),(-10862),(-10857),(-10854),(-10829),(-10804),(-10790),(-10766),(-10754),(-10752),(-10750),(-10745),(-10744),(-10700),(-10690),(-10679),(-10675),(-10670)]
def cashPaidP1V44:Array (Int):=#[(-10658),(-10614),(-10594),(-10568),(-10551),(-10546),(-10545),(-10536),(-10532),(-10514),(-10492),(-10481),(-10456),(-10411),(-10408),(-10395),(-10378),(-10372),(-10362),(-10326)]
def cashPaidP1V45:Array (Int):=#[(-10323),(-10307),(-10268),(-10255),(-10248),(-10245),(-10244),(-10242),(-10241),(-10240),(-10239),(-10237),(-10234),(-10233),(-10227),(-10211),(-10200),(-10189),(-10177),(-10160)]
def cashPaidP1V46:Array (Int):=#[(-10147),(-10144),(-10114),(-10089),(-10083),(-10081),(-10021),(-9966),(-9961),(-9884),(-9879),(-9872),(-9870),(-9858),(-9854),(-9834),(-9828),(-9785),(-9780),(-9773)]
def cashPaidP1V47:Array (Int):=#[(-9759),(-9734),(-9733),(-9730),(-9723),(-9708),(-9681),(-9645),(-9611),(-9592),(-9584),(-9580),(-9563),(-9529),(-9526),(-9496),(-9474),(-9450),(-9448),(-9447)]
def cashPaidP1V48:Array (Int):=#[(-9443),(-9413),(-9376),(-9327),(-9316),(-9305),(-9296),(-9284),(-9224),(-9220),(-9218),(-9199),(-9182),(-9139),(-9127),(-9118),(-9112),(-9101),(-9097),(-9093)]
def cashPaidP1V49:Array (Int):=#[(-9091),(-9078),(-8966),(-8948),(-8930),(-8913),(-8902),(-8883),(-8859),(-8828),(-8797),(-8788),(-8786),(-8784),(-8749),(-8712),(-8699),(-8698),(-8697),(-8635)]
def cashPaidP1V50:Array (Int):=#[(-8610),(-8583),(-8561),(-8532),(-8525),(-8499),(-8484),(-8465),(-8425),(-8419),(-8410),(-8406),(-8392),(-8384),(-8360),(-8355),(-8322),(-8303),(-8285),(-8258)]
def cashPaidP1V51:Array (Int):=#[(-8246),(-8236),(-8214),(-8198),(-8195),(-8192),(-8189),(-8187),(-8186),(-8183),(-8177),(-8172),(-8162),(-8158),(-8152),(-8147),(-8103),(-8068),(-8064),(-8043)]
def cashPaidP1V52:Array (Int):=#[(-8035),(-8027),(-7966),(-7959),(-7942),(-7924),(-7919),(-7898),(-7897),(-7881),(-7841),(-7808),(-7803),(-7786),(-7773),(-7772),(-7737),(-7706),(-7690),(-7688)]
def cashPaidP1V53:Array (Int):=#[(-7686),(-7681),(-7680),(-7679),(-7678),(-7677),(-7676),(-7675),(-7674),(-7673),(-7667),(-7647),(-7640),(-7590),(-7573),(-7564),(-7559),(-7550),(-7535),(-7524)]
def cashPaidP1V54:Array (Int):=#[(-7465),(-7452),(-7428),(-7408),(-7400),(-7391),(-7362),(-7359),(-7346),(-7338),(-7336),(-7313),(-7288),(-7262),(-7259),(-7257),(-7254),(-7239),(-7223),(-7222)]
def cashPaidP1V55:Array (Int):=#[(-7195),(-7182),(-7178),(-7172),(-7168),(-7166),(-7156),(-7150),(-7144),(-7142),(-7129),(-7128),(-7122),(-7105),(-7096),(-7087),(-7082),(-7043),(-7031),(-7028)]
def cashPaidP1V56:Array (Int):=#[(-6963),(-6956),(-6938),(-6937),(-6935),(-6934),(-6931),(-6927),(-6912),(-6911),(-6897),(-6876),(-6874),(-6865),(-6844),(-6826),(-6799),(-6790),(-6788),(-6765)]
def cashPaidP1V57:Array (Int):=#[(-6763),(-6761),(-6756),(-6746),(-6745),(-6727),(-6726),(-6712),(-6706),(-6702),(-6696),(-6685),(-6656),(-6655),(-6652),(-6649),(-6648),(-6644),(-6603),(-6602)]
def cashPaidP1V58:Array (Int):=#[(-6595),(-6593),(-6584),(-6566),(-6563),(-6534),(-6531),(-6500),(-6495),(-6491),(-6480),(-6469),(-6462),(-6459),(-6452),(-6435),(-6431),(-6425),(-6420),(-6418)]
def cashPaidP1V59:Array (Int):=#[(-6417),(-6416),(-6408),(-6398),(-6333),(-6329),(-6296),(-6293),(-6283),(-6282),(-6280),(-6277),(-6272),(-6256),(-6255),(-6248),(-6241),(-6219),(-6209),(-6206)]
def cashPaidP1V60:Array (Int):=#[(-6198),(-6192),(-6184),(-6154),(-6152),(-6150),(-6147),(-6146),(-6144),(-6142),(-6137),(-6136),(-6134),(-6112),(-6108),(-6105),(-6095),(-6085),(-6071),(-6067)]
def cashPaidP1V61:Array (Int):=#[(-6049),(-6039),(-6036),(-6035),(-6032),(-6023),(-6016),(-6014),(-6005),(-6000),(-5986),(-5984),(-5976),(-5970),(-5967),(-5964),(-5952),(-5951),(-5922),(-5910)]
def cashPaidP1V62:Array (Int):=#[(-5907),(-5903),(-5899),(-5898),(-5890),(-5844),(-5837),(-5829),(-5814),(-5812),(-5810),(-5782),(-5776),(-5775),(-5769),(-5764),(-5761),(-5760),(-5751),(-5734)]
def cashPaidP1V63:Array (Int):=#[(-5721),(-5718),(-5704),(-5695),(-5685),(-5670),(-5669),(-5663),(-5639),(-5635),(-5625),(-5620),(-5602),(-5593),(-5586),(-5565),(-5550),(-5549),(-5534),(-5533)]
def cashPaidP1V64:Array (Int):=#[(-5519),(-5502),(-5497),(-5495),(-5493),(-5476),(-5475),(-5473),(-5463),(-5461),(-5456),(-5449),(-5446),(-5445),(-5440),(-5423),(-5416),(-5409),(-5374),(-5362)]
def cashPaidP1V65:Array (Int):=#[(-5349),(-5347),(-5341),(-5338),(-5334),(-5328),(-5321),(-5319),(-5316),(-5313),(-5308),(-5302),(-5299),(-5274),(-5272),(-5269),(-5254),(-5228),(-5219),(-5215)]
def cashPaidP1V66:Array (Int):=#[(-5196),(-5193),(-5192),(-5189),(-5172),(-5160),(-5156),(-5155),(-5152),(-5139),(-5135),(-5132),(-5131),(-5130),(-5124),(-5123),(-5122),(-5120),(-5119),(-5118)]
def cashPaidP1V67:Array (Int):=#[(-5116),(-5113),(-5112),(-5111),(-5110),(-5103),(-5096),(-5089),(-5084),(-5076),(-5075),(-5071),(-5068),(-5065),(-5060),(-5059),(-5053),(-5049),(-5034),(-5018)]
def cashPaidP1V68:Array (Int):=#[(-4989),(-4982),(-4970),(-4965),(-4955),(-4949),(-4925),(-4919),(-4918),(-4915),(-4912),(-4908),(-4871),(-4856),(-4846),(-4831),(-4824),(-4810),(-4805),(-4796)]
def cashPaidP1V69:Array (Int):=#[(-4790),(-4784),(-4779),(-4760),(-4756),(-4755),(-4753),(-4745),(-4722),(-4721),(-4710),(-4705),(-4692),(-4683),(-4672),(-4662),(-4660),(-4647),(-4645),(-4641)]
def cashPaidP1V70:Array (Int):=#[(-4630),(-4629),(-4628),(-4625),(-4614),(-4612),(-4608),(-4602),(-4598),(-4594),(-4580),(-4575),(-4536),(-4533),(-4531),(-4530),(-4527),(-4518),(-4502),(-4497)]
def cashPaidP1V71:Array (Int):=#[(-4495),(-4491),(-4483),(-4481),(-4480),(-4466),(-4456),(-4451),(-4433),(-4425),(-4423),(-4413),(-4399),(-4397),(-4396),(-4390),(-4382),(-4381),(-4378),(-4360)]
def cashPaidP1V72:Array (Int):=#[(-4359),(-4346),(-4335),(-4324),(-4315),(-4284),(-4260),(-4248),(-4245),(-4242),(-4241),(-4233),(-4230),(-4226),(-4224),(-4218),(-4197),(-4192),(-4187),(-4172)]
def cashPaidP1V73:Array (Int):=#[(-4159),(-4158),(-4138),(-4136),(-4134),(-4130),(-4117),(-4116),(-4115),(-4102),(-4098),(-4096),(-4094),(-4090),(-4084),(-4083),(-4076),(-4063),(-4048),(-4031)]
def cashPaidP1V74:Array (Int):=#[(-4027),(-4025),(-4024),(-4020),(-4018),(-4011),(-4007),(-3994),(-3976),(-3972),(-3968),(-3966),(-3960),(-3956),(-3949),(-3896),(-3888),(-3884),(-3879),(-3850)]
def cashPaidP1V75:Array (Int):=#[(-3849),(-3816),(-3788),(-3782),(-3761),(-3760),(-3759),(-3758),(-3756),(-3754),(-3750),(-3741),(-3730),(-3721),(-3719),(-3718),(-3701),(-3700),(-3698),(-3692)]
def cashPaidP1V76:Array (Int):=#[(-3689),(-3687),(-3685),(-3684),(-3682),(-3666),(-3665),(-3656),(-3655),(-3646),(-3644),(-3639),(-3638),(-3637),(-3636),(-3632),(-3628),(-3613),(-3600),(-3594)]
def cashPaidP1V77:Array (Int):=#[(-3593),(-3592),(-3591),(-3590),(-3586),(-3584),(-3580),(-3563),(-3557),(-3555),(-3553),(-3550),(-3544),(-3540),(-3518),(-3505),(-3502),(-3491),(-3458),(-3457)]
def cashPaidP1V78:Array (Int):=#[(-3455),(-3454),(-3451),(-3450),(-3449),(-3448),(-3447),(-3446),(-3445),(-3438),(-3437),(-3428),(-3421),(-3408),(-3400),(-3399),(-3394),(-3390),(-3384),(-3378)]
def cashPaidP1V79:Array (Int):=#[(-3366),(-3363),(-3360),(-3346),(-3328),(-3327),(-3308),(-3298),(-3297),(-3295),(-3291),(-3288),(-3284),(-3275),(-3273),(-3268),(-3262),(-3259),(-3254),(-3249)]
def cashPaidP1V80:Array (Int):=#[(-3246),(-3242),(-3236),(-3233),(-3232),(-3216),(-3211),(-3207),(-3202),(-3192),(-3190),(-3182),(-3181),(-3164),(-3156),(-3154),(-3149),(-3135),(-3131),(-3130)]
def cashPaidP1V81:Array (Int):=#[(-3124),(-3120),(-3115),(-3113),(-3097),(-3090),(-3086),(-3084),(-3080),(-3078),(-3076),(-3072),(-3069),(-3068),(-3065),(-3060),(-3053),(-3051),(-3045),(-3013)]
def cashPaidP1V82:Array (Int):=#[(-3002),(-3001),(-3000),(-2994),(-2990),(-2986),(-2980),(-2970),(-2968),(-2965),(-2956),(-2946),(-2940),(-2936),(-2934),(-2929),(-2923),(-2914),(-2912),(-2900)]
def cashPaidP1V83:Array (Int):=#[(-2884),(-2860),(-2859),(-2855),(-2853),(-2848),(-2845),(-2835),(-2833),(-2831),(-2829),(-2823),(-2816),(-2815),(-2805),(-2800),(-2790),(-2780),(-2776),(-2765)]
def cashPaidP1V84:Array (Int):=#[(-2761),(-2743),(-2737),(-2727),(-2715),(-2712),(-2702),(-2692),(-2680),(-2673),(-2662),(-2660),(-2650),(-2648),(-2647),(-2640),(-2636),(-2631),(-2630),(-2628)]
def cashPaidP1V85:Array (Int):=#[(-2615),(-2611),(-2610),(-2608),(-2605),(-2583),(-2574),(-2569),(-2565),(-2563),(-2562),(-2561),(-2560),(-2559),(-2556),(-2555),(-2553),(-2544),(-2540),(-2539)]
def cashPaidP1V86:Array (Int):=#[(-2535),(-2530),(-2528),(-2510),(-2490),(-2488),(-2485),(-2458),(-2442),(-2429),(-2423),(-2410),(-2405),(-2400),(-2398),(-2394),(-2387),(-2386),(-2370),(-2361)]
def cashPaidP1V87:Array (Int):=#[(-2351),(-2339),(-2325),(-2321),(-2318),(-2305),(-2295),(-2291),(-2270),(-2267),(-2264),(-2260),(-2253),(-2251),(-2243),(-2240),(-2236),(-2235),(-2227),(-2226)]
def cashPaidP1V88:Array (Int):=#[(-2220),(-2218),(-2216),(-2212),(-2206),(-2203),(-2200),(-2197),(-2195),(-2193),(-2190),(-2189),(-2187),(-2184),(-2181),(-2180),(-2160),(-2137),(-2136),(-2135)]
def cashPaidP1V89:Array (Int):=#[(-2121),(-2120),(-2116),(-2114),(-2109),(-2107),(-2101),(-2093),(-2091),(-2087),(-2085),(-2080),(-2076),(-2073),(-2069),(-2064),(-2062),(-2060),(-2058),(-2054)]
def cashPaidP1V90:Array (Int):=#[(-2053),(-2052),(-2049),(-2048),(-2046),(-2044),(-2042),(-2040),(-2038),(-2035),(-2025),(-2015),(-2008),(-2005),(-2003),(-2000),(-1992),(-1990),(-1988),(-1980)]
def cashPaidP1V91:Array (Int):=#[(-1977),(-1954),(-1953),(-1943),(-1930),(-1927),(-1916),(-1915),(-1898),(-1882),(-1867),(-1862),(-1860),(-1856),(-1851),(-1840),(-1839),(-1834),(-1829),(-1813)]
def cashPaidP1V92:Array (Int):=#[(-1807),(-1792),(-1788),(-1780),(-1774),(-1771),(-1764),(-1762),(-1761),(-1752),(-1750),(-1729),(-1727),(-1723),(-1715),(-1710),(-1704),(-1701),(-1696),(-1692)]
def cashPaidP1V93:Array (Int):=#[(-1690),(-1689),(-1688),(-1678),(-1666),(-1665),(-1664),(-1649),(-1648),(-1646),(-1638),(-1630),(-1627),(-1622),(-1621),(-1620),(-1618),(-1616),(-1605),(-1601)]
def cashPaidP1V94:Array (Int):=#[(-1582),(-1554),(-1550),(-1546),(-1541),(-1538),(-1536),(-1528),(-1526),(-1516),(-1509),(-1503),(-1498),(-1484),(-1477),(-1474),(-1459),(-1450),(-1448),(-1443)]
def cashPaidP1V95:Array (Int):=#[(-1440),(-1433),(-1412),(-1410),(-1406),(-1403),(-1402),(-1389),(-1382),(-1355),(-1353),(-1350),(-1346),(-1345),(-1342),(-1331),(-1330),(-1326),(-1317),(-1309)]
def cashPaidP1V96:Array (Int):=#[(-1295),(-1290),(-1282),(-1281),(-1280),(-1272),(-1270),(-1264),(-1260),(-1240),(-1235),(-1224),(-1214),(-1211),(-1192),(-1178),(-1170),(-1162),(-1156),(-1143)]
def cashPaidP1V97:Array (Int):=#[(-1141),(-1140),(-1137),(-1134),(-1124),(-1123),(-1122),(-1119),(-1112),(-1105),(-1094),(-1091),(-1089),(-1086),(-1083),(-1080),(-1078),(-1073),(-1070),(-1068)]
def cashPaidP1V98:Array (Int):=#[(-1067),(-1065),(-1060),(-1059),(-1058),(-1054),(-1052),(-1047),(-1044),(-1038),(-1036),(-1035),(-1034),(-1032),(-1029),(-1028),(-1027),(-1025),(-1024),(-1022)]
def cashPaidP1V99:Array (Int):=#[(-1021),(-1020),(-1019),(-1016),(-1015),(-1014),(-1013),(-1012),(-1010),(-1007),(-1004),(-1000),(-994),(-993),(-984),(-982),(-981),(-967),(-952),(-950)]
def cashPaidP1V100:Array (Int):=#[(-944),(-940),(-932),(-931),(-930),(-911),(-910),(-909),(-904),(-903),(-902),(-896),(-891),(-877),(-876),(-875),(-873),(-860),(-855),(-849)]
def cashPaidP1V101:Array (Int):=#[(-848),(-846),(-844),(-836),(-819),(-818),(-814),(-807),(-801),(-793),(-787),(-782),(-779),(-774),(-770),(-769),(-768),(-767),(-763),(-760)]
def cashPaidP1V102:Array (Int):=#[(-758),(-757),(-756),(-755),(-746),(-736),(-726),(-718),(-716),(-702),(-694),(-686),(-680),(-676),(-673),(-661),(-660),(-658),(-657),(-650)]
def cashPaidP1V103:Array (Int):=#[(-640),(-636),(-631),(-629),(-627),(-625),(-620),(-614),(-612),(-610),(-602),(-596),(-587),(-579),(-574),(-564),(-555),(-554),(-550),(-549)]
def cashPaidP1V104:Array (Int):=#[(-546),(-541),(-538),(-531),(-522),(-521),(-519),(-517),(-513),(-512),(-510),(-506),(-480),(-470),(-469),(-458),(-455),(-452),(-451),(-448)]
def cashPaidP1V105:Array (Int):=#[(-446),(-438),(-436),(-435),(-431),(-424),(-419),(-418),(-413),(-405),(-387),(-368),(-366),(-361),(-358),(-356),(-351),(-349),(-342),(-339)]
def cashPaidP1V106:Array (Int):=#[(-338),(-328),(-320),(-314),(-310),(-307),(-301),(-297),(-284),(-276),(-275),(-273),(-272),(-269),(-267),(-265),(-260),(-259),(-250),(-246)]
def cashPaidP1V107:Array (Int):=#[(-236),(-216),(-215),(-200),(-192),(-191),(-190),(-188),(-182),(-180),(-178),(-177),(-170),(-168),(-166),(-162),(-155),(-154),(-152),(-149)]
def cashPaidP1V108:Array (Int):=#[(-144),(-143),(-142),(-140),(-132),(-130),(-128),(-126),(-124),(-123),(-114),(-105),(-104),(-97),(-94),(-91),(-84),(-77),(-76),(-63)]
def cashPaidP1V109:Array (Int):=#[(-61),(-59),(-54),(-50),(-35),(-30),(-26),(-25),(-23),(-22),(-14),(-12),(-10),(-7),(-6),(-5),(-4),(-2),(-1),0]
def cashPaidP1V110:Array (Int):=#[2,6,7,10,14,22,35,41,54,55,60,61,62,63,80,84,86,106,128,130]
def cashPaidP1V111:Array (Int):=#[134,135,137,151,171,172,177,200,212,214,233,243,246,248,249,250,256,264,273,279]
def cashPaidP1V112:Array (Int):=#[291,295,297,303,311,324,342,351,361,362,364,392,401,405,413,416,417,419,424,438]
def cashPaidP1V113:Array (Int):=#[448,452,455,456,469,470,472,474,475,480,483,509,510,512,520,522,524,531,544,545]
def cashPaidP1V114:Array (Int):=#[554,558,571,574,579,585,587,596,621,625,640,650,652,660,670,673,680,686,687,688]
def cashPaidP1V115:Array (Int):=#[690,692,707,709,714,718,729,749,760,768,770,779,782,790,807,812,814,816,819,822]
def cashPaidP1V116:Array (Int):=#[823,836,837,848,852,855,870,875,876,877,891,892,894,896,898,904,909,910,927,931]
def cashPaidP1V117:Array (Int):=#[944,950,954,958,965,982,986,994,997,1010,1012,1014,1016,1020,1024,1025,1027,1036,1038,1058]
def cashPaidP1V118:Array (Int):=#[1059,1060,1065,1068,1086,1089,1090,1095,1130,1141,1143,1149,1154,1164,1173,1178,1186,1190,1202,1206]
def cashPaidP1V119:Array (Int):=#[1214,1224,1227,1239,1253,1265,1266,1272,1280,1293,1300,1309,1314,1319,1325,1326,1330,1334,1342,1346]
def cashPaidP1V120:Array (Int):=#[1347,1354,1366,1376,1380,1382,1383,1388,1394,1402,1403,1406,1412,1420,1423,1426,1427,1430,1440,1443]
def cashPaidP1V121:Array (Int):=#[1449,1472,1473,1477,1484,1491,1498,1509,1510,1511,1512,1531,1534,1536,1544,1546,1548,1550,1556,1563]
def cashPaidP1V122:Array (Int):=#[1577,1579,1590,1596,1601,1604,1618,1622,1630,1649,1651,1660,1665,1666,1673,1686,1689,1704,1720,1723]
def cashPaidP1V123:Array (Int):=#[1724,1728,1730,1734,1750,1762,1780,1785,1788,1807,1813,1819,1820,1824,1834,1848,1856,1862,1879,1888]
def cashPaidP1V124:Array (Int):=#[1903,1909,1916,1928,1947,1950,1982,1988,1990,1993,2001,2008,2038,2040,2042,2046,2048,2051,2056,2058]
def cashPaidP1V125:Array (Int):=#[2070,2084,2087,2092,2093,2104,2120,2150,2160,2168,2170,2181,2184,2185,2187,2190,2192,2193,2220,2225]
def cashPaidP1V126:Array (Int):=#[2230,2236,2240,2251,2254,2260,2264,2281,2290,2292,2299,2304,2311,2320,2322,2327,2343,2344,2361,2370]
def cashPaidP1V127:Array (Int):=#[2380,2390,2394,2397,2400,2413,2424,2425,2428,2436,2478,2496,2499,2502,2510,2512,2539,2544,2553,2555]
def cashPaidP1V128:Array (Int):=#[2556,2560,2562,2565,2566,2568,2572,2575,2580,2583,2611,2618,2631,2633,2636,2642,2656,2662,2673,2684]
def cashPaidP1V129:Array (Int):=#[2702,2709,2723,2733,2750,2785,2800,2805,2809,2810,2812,2816,2823,2835,2851,2863,2867,2884,2912,2918]
def cashPaidP1V130:Array (Int):=#[2923,2934,2936,2940,2946,2952,2954,2956,2959,2963,2966,2980,2985,2986,3000,3002,3009,3013,3042,3060]
def cashPaidP1V131:Array (Int):=#[3062,3064,3066,3072,3073,3078,3080,3084,3090,3093,3115,3124,3131,3136,3142,3149,3164,3178,3182,3202]
def cashPaidP1V132:Array (Int):=#[3208,3209,3212,3221,3245,3258,3260,3262,3286,3296,3299,3301,3336,3338,3340,3346,3349,3353,3360,3366]
def cashPaidP1V133:Array (Int):=#[3368,3388,3390,3404,3408,3413,3421,3434,3440,3446,3451,3454,3455,3460,3464,3465,3472,3478,3482,3484]
def cashPaidP1V134:Array (Int):=#[3491,3495,3502,3504,3511,3516,3544,3572,3582,3583,3584,3586,3590,3600,3601,3612,3618,3628,3632,3636]
def cashPaidP1V135:Array (Int):=#[3655,3658,3662,3666,3682,3690,3693,3698,3700,3713,3719,3722,3752,3768,3769,3793,3800,3807,3812,3815]
def cashPaidP1V136:Array (Int):=#[3816,3828,3830,3832,3834,3839,3896,3925,3929,3932,3942,3947,3953,3956,3958,3960,3966,3968,3970,3971]
def cashPaidP1V137:Array (Int):=#[3974,3986,3990,3994,4004,4018,4020,4024,4025,4027,4030,4044,4058,4084,4088,4089,4090,4096,4101,4102]
def cashPaidP1V138:Array (Int):=#[4103,4106,4109,4112,4116,4125,4130,4142,4145,4158,4172,4186,4197,4198,4204,4205,4226,4233,4240,4241]
def cashPaidP1V139:Array (Int):=#[4245,4248,4260,4264,4270,4276,4297,4321,4337,4351,4360,4381,4382,4390,4397,4410,4431,4466,4480,4536]
def cashPaidP1V140:Array (Int):=#[4540,4545,4558,4568,4590,4598,4600,4601,4602,4603,4607,4608,4614,4630,4637,4648,4662,4681,4687,4694]
def cashPaidP1V141:Array (Int):=#[4701,4705,4706,4710,4718,4724,4727,4734,4772,4790,4802,4805,4819,4824,4827,4835,4846,4914,4949,4955]
def cashPaidP1V142:Array (Int):=#[4956,4960,4965,4970,4979,4995,5018,5022,5025,5027,5042,5054,5071,5076,5087,5102,5103,5112,5113,5116]
def cashPaidP1V143:Array (Int):=#[5117,5120,5123,5124,5126,5131,5133,5152,5168,5170,5172,5177,5192,5206,5230,5246,5269,5271,5274,5275]
def cashPaidP1V144:Array (Int):=#[5293,5321,5328,5334,5373,5374,5446,5456,5481,5486,5493,5519,5543,5555,5557,5602,5614,5624,5634,5642]
def cashPaidP1V145:Array (Int):=#[5644,5662,5695,5700,5704,5759,5760,5761,5775,5812,5816,5834,5837,5890,5899,5922,5926,5942,5946,5951]
def cashPaidP1V146:Array (Int):=#[5970,5979,5988,6000,6006,6024,6039,6071,6072,6127,6134,6142,6144,6146,6147,6150,6154,6158,6192,6206]
def cashPaidP1V147:Array (Int):=#[6209,6226,6235,6248,6257,6267,6272,6277,6292,6293,6311,6330,6332,6350,6364,6383,6390,6408,6416,6423]
def cashPaidP1V148:Array (Int):=#[6424,6444,6491,6534,6546,6552,6563,6584,6587,6593,6595,6610,6616,6650,6653,6696,6706,6727,6748,6756]
def cashPaidP1V149:Array (Int):=#[6763,6825,6834,6887,6935,6960,6990,6999,7028,7040,7062,7080,7105,7128,7135,7136,7168,7182,7188,7198]
def cashPaidP1V150:Array (Int):=#[7223,7256,7270,7308,7369,7379,7380,7404,7420,7425,7432,7490,7550,7561,7588,7590,7592,7673,7675,7680]
def cashPaidP1V151:Array (Int):=#[7681,7686,7692,7693,7734,7770,7773,7791,7805,7817,7965,7967,7975,7978,8014,8067,8104,8116,8158,8175]
def cashPaidP1V152:Array (Int):=#[8186,8190,8192,8198,8200,8201,8204,8264,8268,8298,8312,8345,8364,8384,8391,8410,8441,8470,8523,8610]
def cashPaidP1V153:Array (Int):=#[8625,8632,8633,8666,8699,8710,8737,8788,8817,8826,8840,8859,8886,8892,8997,9000,9051,9078,9123,9206]
def cashPaidP1V154:Array (Int):=#[9208,9212,9214,9218,9220,9256,9265,9276,9296,9327,9359,9360,9372,9376,9409,9433,9443,9460,9500,9503]
def cashPaidP1V155:Array (Int):=#[9546,9572,9611,9631,9643,9659,9673,9688,9721,9730,9736,9738,9742,9750,9787,9791,9823,9838,9868,9973]
def cashPaidP1V156:Array (Int):=#[10081,10106,10189,10198,10223,10227,10230,10232,10233,10235,10236,10237,10240,10241,10243,10244,10248,10252,10255,10294]
def cashPaidP1V157:Array (Int):=#[10330,10360,10376,10423,10424,10448,10450,10456,10462,10499,10666,10745,10752,10766,10775,10872,10876,10877,10880,10895]
def cashPaidP1V158:Array (Int):=#[10903,10931,10947,11002,11018,11106,11180,11198,11203,11218,11253,11262,11272,11274,11286,11304,11357,11387,11459,11461]
def cashPaidP1V159:Array (Int):=#[11532,11540,11553,11557,11576,11599,11626,11652,11669,11688,11691,11695,11721,11754,11760,11773,11780,11786,11828,11917]
def cashPaidP1V160:Array (Int):=#[11929,11955,11994,12000,12020,12062,12068,12073,12112,12128,12163,12222,12271,12282,12284,12285,12286,12291,12293,12294]
def cashPaidP1V161:Array (Int):=#[12298,12316,12347,12365,12375,12390,12408,12409,12480,12492,12496,12502,12549,12556,12600,12623,12662,12675,12778,12787]
def cashPaidP1V162:Array (Int):=#[12793,12795,12797,12798,12808,12810,12867,12951,12955,12970,13002,13091,13103,13240,13259,13300,13305,13311,13314,13318]
def cashPaidP1V163:Array (Int):=#[13324,13335,13426,13445,13498,13587,13624,13673,13680,13717,13733,13779,13811,13812,13824,13830,13832,13834,13940,13952]
def cashPaidP1V164:Array (Int):=#[14074,14114,14194,14229,14250,14264,14266,14295,14315,14329,14332,14336,14343,14360,14398,14445,14454,14463,14475,14531]
def cashPaidP1V165:Array (Int):=#[14598,14663,14690,14728,14738,14765,14824,14830,14844,14846,14858,14896,14910,14915,14926,14999,15000,15005,15045,15052]
def cashPaidP1V166:Array (Int):=#[15183,15201,15212,15218,15228,15353,15360,15362,15370,15372,15486,15501,15607,15620,15629,15664,15728,15749,15790,15793]
def cashPaidP1V167:Array (Int):=#[15869,15875,15878,15880,15945,15959,16067,16106,16153,16163,16170,16217,16283,16286,16310,16380,16402,16423,16437,16445]
def cashPaidP1V168:Array (Int):=#[16464,16709,16728,16783,16886,16888,16893,16898,16904,16955,17142,17325,17406,17525,17551,17591,17601,17626,17768,17808]
def cashPaidP1V169:Array (Int):=#[17835,17899,17913,17930,17934,18106,18122,18137,18315,18352,18355,18422,18430,18432,18434,18435,18554,18620,18716,18732]
def cashPaidP1V170:Array (Int):=#[18925,18950,18965,19150,19152,19263,19336,19432,19449,19453,19504,19536,19544,19758,19818,19823,19828,19964,19966,19972]
def cashPaidP1V171:Array (Int):=#[20099,20157,20164,20249,20360,20376,20475,20512,20530,20557,20671,20738,20823,20852,20996,21000,21098,21218,21279,21366]
def cashPaidP1V172:Array (Int):=#[21459,21497,21504,21518,21606,21790,21811,21911,22014,22096,22178,22193,22681,22894,22899,22944,23034,23036,23040,23044]
def cashPaidP1V173:Array (Int):=#[23120,23132,23192,23209,23509,23601,23646,23697,23825,23912,23945,23961,23970,24093,24105,24146,24314,24346,24473,24574]
def cashPaidP1V174:Array (Int):=#[24580,24692,24727,24763,24924,25074,25088,25090,25102,25205,25216,25251,25257,25267,25354,25410,25530,25576,25600,25916]
def cashPaidP1V175:Array (Int):=#[26108,26110,26318,26563,26616,26617,26619,26622,26626,26671,26719,26799,27271,27778,27862,27864,28158,28168,28309,28438]
def cashPaidP1V176:Array (Int):=#[28564,28670,28672,28725,28802,28952,29276,29302,29647,29663,30028,30380,30460,30712,30720,30722,30728,30732,30968,31405]
def cashPaidP1V177:Array (Int):=#[31732,31788,32085,32256,32780,33077,33228,33272,33940,34349,35182,35328,35840,35966,35999,36221,36295,36860,36864,37192]
def cashPaidP1V178:Array (Int):=#[37815,37929,38416,38467,39648,40243,41033,41307,41654,41988,42084,42112,42185,43008,43696,43764,43874,43967,44676,45596]
def cashPaidP1V179:Array (Int):=#[46011,46080,46582,46990,48053,48239,50176,53760,53968,56776,57704,64358,70134,71680,73920,85610,20000011,60000078,100000130,140000182]
def cashPaidP2V0:Array (Array (Int)):=#[cashPaidP1V0,cashPaidP1V1,cashPaidP1V2,cashPaidP1V3,cashPaidP1V4,cashPaidP1V5,cashPaidP1V6,cashPaidP1V7,cashPaidP1V8,cashPaidP1V9,cashPaidP1V10,cashPaidP1V11,cashPaidP1V12,cashPaidP1V13,cashPaidP1V14,cashPaidP1V15,cashPaidP1V16,cashPaidP1V17,cashPaidP1V18,cashPaidP1V19]
def cashPaidP2V1:Array (Array (Int)):=#[cashPaidP1V20,cashPaidP1V21,cashPaidP1V22,cashPaidP1V23,cashPaidP1V24,cashPaidP1V25,cashPaidP1V26,cashPaidP1V27,cashPaidP1V28,cashPaidP1V29,cashPaidP1V30,cashPaidP1V31,cashPaidP1V32,cashPaidP1V33,cashPaidP1V34,cashPaidP1V35,cashPaidP1V36,cashPaidP1V37,cashPaidP1V38,cashPaidP1V39]
def cashPaidP2V2:Array (Array (Int)):=#[cashPaidP1V40,cashPaidP1V41,cashPaidP1V42,cashPaidP1V43,cashPaidP1V44,cashPaidP1V45,cashPaidP1V46,cashPaidP1V47,cashPaidP1V48,cashPaidP1V49,cashPaidP1V50,cashPaidP1V51,cashPaidP1V52,cashPaidP1V53,cashPaidP1V54,cashPaidP1V55,cashPaidP1V56,cashPaidP1V57,cashPaidP1V58,cashPaidP1V59]
def cashPaidP2V3:Array (Array (Int)):=#[cashPaidP1V60,cashPaidP1V61,cashPaidP1V62,cashPaidP1V63,cashPaidP1V64,cashPaidP1V65,cashPaidP1V66,cashPaidP1V67,cashPaidP1V68,cashPaidP1V69,cashPaidP1V70,cashPaidP1V71,cashPaidP1V72,cashPaidP1V73,cashPaidP1V74,cashPaidP1V75,cashPaidP1V76,cashPaidP1V77,cashPaidP1V78,cashPaidP1V79]
def cashPaidP2V4:Array (Array (Int)):=#[cashPaidP1V80,cashPaidP1V81,cashPaidP1V82,cashPaidP1V83,cashPaidP1V84,cashPaidP1V85,cashPaidP1V86,cashPaidP1V87,cashPaidP1V88,cashPaidP1V89,cashPaidP1V90,cashPaidP1V91,cashPaidP1V92,cashPaidP1V93,cashPaidP1V94,cashPaidP1V95,cashPaidP1V96,cashPaidP1V97,cashPaidP1V98,cashPaidP1V99]
def cashPaidP2V5:Array (Array (Int)):=#[cashPaidP1V100,cashPaidP1V101,cashPaidP1V102,cashPaidP1V103,cashPaidP1V104,cashPaidP1V105,cashPaidP1V106,cashPaidP1V107,cashPaidP1V108,cashPaidP1V109,cashPaidP1V110,cashPaidP1V111,cashPaidP1V112,cashPaidP1V113,cashPaidP1V114,cashPaidP1V115,cashPaidP1V116,cashPaidP1V117,cashPaidP1V118,cashPaidP1V119]
def cashPaidP2V6:Array (Array (Int)):=#[cashPaidP1V120,cashPaidP1V121,cashPaidP1V122,cashPaidP1V123,cashPaidP1V124,cashPaidP1V125,cashPaidP1V126,cashPaidP1V127,cashPaidP1V128,cashPaidP1V129,cashPaidP1V130,cashPaidP1V131,cashPaidP1V132,cashPaidP1V133,cashPaidP1V134,cashPaidP1V135,cashPaidP1V136,cashPaidP1V137,cashPaidP1V138,cashPaidP1V139]
def cashPaidP2V7:Array (Array (Int)):=#[cashPaidP1V140,cashPaidP1V141,cashPaidP1V142,cashPaidP1V143,cashPaidP1V144,cashPaidP1V145,cashPaidP1V146,cashPaidP1V147,cashPaidP1V148,cashPaidP1V149,cashPaidP1V150,cashPaidP1V151,cashPaidP1V152,cashPaidP1V153,cashPaidP1V154,cashPaidP1V155,cashPaidP1V156,cashPaidP1V157,cashPaidP1V158,cashPaidP1V159]
def cashPaidP2V8:Array (Array (Int)):=#[cashPaidP1V160,cashPaidP1V161,cashPaidP1V162,cashPaidP1V163,cashPaidP1V164,cashPaidP1V165,cashPaidP1V166,cashPaidP1V167,cashPaidP1V168,cashPaidP1V169,cashPaidP1V170,cashPaidP1V171,cashPaidP1V172,cashPaidP1V173,cashPaidP1V174,cashPaidP1V175,cashPaidP1V176,cashPaidP1V177,cashPaidP1V178,cashPaidP1V179]
def cashPaidP3V0:Array (Array (Array (Int))):=#[cashPaidP2V0,cashPaidP2V1,cashPaidP2V2,cashPaidP2V3,cashPaidP2V4,cashPaidP2V5,cashPaidP2V6,cashPaidP2V7,cashPaidP2V8]
def cashPaid (i:Nat):Int:=((((((cashPaidP3V0[(i/400)%20]?).getD #[])[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
def fiveDigitsP1V0:Array (Nat):=#[229376,12812288,14909440,221184,15138817,2326529,13045762,13045763,13062148,14909445,15138822,15138823,14909448,15138825,15007754,15138826,15106059,14909452,14909453,14909454]
def fiveDigitsP1V1:Array (Nat):=#[4423695,14909455,14934031,14680080,14712848,14909456,12816401,14909458,14909459,16220179,14909460,14909461,14909462,14909463,4653080,15138840,16187416,15138841,14680090,14909467]
def fiveDigitsP1V2:Array (Nat):=#[12816412,14909469,14909470,12816415,14909472,12816417,14909474,14909475,12816420,14909477,258086,15138855,15138856,14909481,258090,14909483,12816428,14909485,14909486,14909487]
def fiveDigitsP1V3:Array (Nat):=#[14909488,14909489,14909490,14909491,14909492,14909493,14909494,14909495,12816440,14909497,14909498,14909499,14909500,12816445,14909502,16773183,14909504,14909505,14909506,14680131]
def fiveDigitsP1V4:Array (Nat):=#[14909507,16482371,14909508,14909509,14909510,14909511,14909512,14909513,10743881,14938185,14909514,12816459,12816460,14909517,14909518,229455,14909519,15433807,14929999,14934095]
def fiveDigitsP1V5:Array (Nat):=#[14938191,14909520,14909521,14909522,14909523,14909524,14909525,14909526,14909527,14909528,12816473,14909530,14909531,12816476,14909533,14909534,14909535,14909536,14909537,14909538]
def fiveDigitsP1V6:Array (Nat):=#[14909539,15138916,12816485,14909542,14909543,12816487,14909544,14909545,14909546,14909547,14909548,14909549,14909550,14909551,14909552,12816497,14909554,14938227,12816500,14909557]
def fiveDigitsP1V7:Array (Nat):=#[14909558,14909559,14909560,14909561,14909562,14909563,229500,4423804,14909564,14930044,229501,14909565,14930045,14934141,14909566,14909567,14909568,14909569,14909570,2326659]
def fiveDigitsP1V8:Array (Nat):=#[4423811,14909571,4452483,14909572,14909573,14909574,12816519,14909576,12816521,14909578,14909579,14909580,14909581,14909582,12816527,14909584,14909585,14909586,14909587,14909588]
def fiveDigitsP1V9:Array (Nat):=#[15433876,14909589,14909590,14909591,12816536,14909593,14909594,14909595,13045915,14909596,4423837,14909597,13045918,15138975,14909600,14909601,12816546,14909603,14909604,16482468]
def fiveDigitsP1V10:Array (Nat):=#[14909605,14909606,14909607,14909608,14876841,12816554,14909611,14155948,14909612,14909613,14909614,14909615,14844080,14909617,12816562,13045939,12816564,14909621,14909622,15138999]
def fiveDigitsP1V11:Array (Nat):=#[14909624,14909625,14909626,14909627,14909628,14909629,14909630,14938302,14909631,14909632,14909633,14909634,14909635,14909636,13045956,14909637,14909638,12816583,14909640,12816585]
def fiveDigitsP1V12:Array (Nat):=#[14909642,15139019,15139020,14909645,14909646,4423887,14909648,14909649,14909650,12816595,14909652,14917845,15139030,12816599,14909656,14909657,14909658,14909659,13045979,14909660]
def fiveDigitsP1V13:Array (Nat):=#[14909661,4423902,14909662,14909663,14909664,14909665,14917858,14909667,13045988,12816613,13045990,15106279,14909671,14909672,14909673,14909674,14909675,14909676,12816621,10715374]
def fiveDigitsP1V14:Array (Nat):=#[14876911,14909679,12816624,14909681,14909682,14909683,12816628,14909685,14909686,14909687,14909688,16773369,14909690,14909691,258300,14909693,13046014,255,14909696,12816641]
def fiveDigitsP1V15:Array (Nat):=#[14909698,13046019,14909700,14909701,13046022,12816647,14909704,13046025,12816650,14909707,15106316,14909709,14909710,14909711,13046032,14909713,15139090,14909714,14909715,13046036]
def fiveDigitsP1V16:Array (Nat):=#[14909717,13046038,14909719,12718359,14909720,12816665,14745882,14909722,16744730,14680347,14909724,16773405,14909726,14909727,12816672,14909729,13046050,14909731,12816676,12816677]
def fiveDigitsP1V17:Array (Nat):=#[14909734,13046055,14909736,13046056,14909737,2351401,14909738,13046059,13046060,13046061,14917934,14909743,13046064,13046065,14909746,12841267,14876980,14909748,15139125,13046070]
def fiveDigitsP1V18:Array (Nat):=#[13046071,13046072,13046073,13046074,14909755,13046075,13046076,12812605,14909757,12718397,13046077,13046078,13046079,14909760,14909761,14909762,14909763,14414148,12816709,13046086]
def fiveDigitsP1V19:Array (Nat):=#[12812615,14909768,13046089,14909770,14909771,13046092,14909773,14909774,13046095,13046096,14909777,13046098,13046099,14909780,13046100,14909781,14909782,12816727,13046104,13046105]
def fiveDigitsP1V20:Array (Nat):=#[14909786,13865307,13046108,4424029,14909789,15434077,14938461,15462749,16482654,14909791,12816736,13046113,16515426,12816739,13046116,15139173,14909797,233830,13046119,13603176]
def fiveDigitsP1V21:Array (Nat):=#[14909801,14909802,14909803,13046124,14909805,13046126,10715503,14938479,14909808,15434096,10715505,14909810,13046131,14909812,15139189,14909813,12816758,14909815,15139192,12812665]
def fiveDigitsP1V22:Array (Nat):=#[13046138,14909819,14909820,14909821,382,12812671,14909824,13046145,14909826,16744835,14909828,14909829,14909830,14877063,12816776,14909833,14909834,12816779,13046156,12816781]
def fiveDigitsP1V23:Array (Nat):=#[14909838,12816783,14909840,14909841,12718481,13046162,14909843,13046163,14909844,14909845,14909846,14909847,12816792,13046169,15139226,14909850,16744858,14909851,12816795,14909852]
def fiveDigitsP1V24:Array (Nat):=#[14909853,14909854,12816799,14909856,14909857,14909858,14909859,12816804,15139237,14909861,14909862,13046183,424,16773545,14909866,13046187,14909868,14909869,14909870,14909871]
def fiveDigitsP1V25:Array (Nat):=#[14909872,13046193,13046194,14909875,12816820,14909877,13046198,14909879,14909880,14909881,14909882,15139259,14909883,15139260,14909884,14909885,14909886,229823,14909887,4653504]
def fiveDigitsP1V26:Array (Nat):=#[16515521,14909890,14909891,14909892,16482757,14909894,14909895,16552392,14909897,14909898,14909899,14680524,14909901,12816846,14909903,16552399,14909904,14414289,14909906,14909907]
def fiveDigitsP1V27:Array (Nat):=#[14909908,14909909,16744917,14909910,12812759,14909911,37335,13046232,14909913,14909914,14909915,14909916,14909917,14909918,14909919,14877152,14909920,14414304,13046241,16773602]
def fiveDigitsP1V28:Array (Nat):=#[12816867,12816868,258533,14909926,14909927,488,14909929,37353,14909930,16515563,14909932,14414317,14909934,14909935,14909936,14909937,13046258,14909939,14909940,14909941]
def fiveDigitsP1V29:Array (Nat):=#[14909942,14909943,13046263,14909944,14909945,14909946,14909947,16736764,12816893,14909950,13046271,14909952,13046273,14909954,14909955,12812804,14909956,37380,13046277,14909958]
def fiveDigitsP1V30:Array (Nat):=#[14909959,14909960,14680585,14909961,12055050,14909963,14909964,14909965,14909966,14909967,14909968,14909969,13046290,14909971,12816916,12816917,14746134,14909974,14909975,14909976]
def fiveDigitsP1V31:Array (Nat):=#[14909977,15139354,539,14909980,14909981,12816926,14877215,14909984,14414369,14909986,14909987,14909988,14909989,14909990,4424231,14909991,14909992,14909993,14414378,14909995]
def fiveDigitsP1V32:Array (Nat):=#[10715692,14909996,13046317,14909998,14909999,2351663,14910000,2359857,2556465,15139377,16712241,14910002,14910003,14910004,14910005,14910006,14910007,15434295,14910008,12816953]
def fiveDigitsP1V33:Array (Nat):=#[12812858,10715707,14910011,14910012,14910013,12812862,14910015,12841535,14938687,14910016,14910017,14910018,14910019,14910020,13046341,14910022,13046343,14910024,14910025,14910026]
def fiveDigitsP1V34:Array (Nat):=#[13046346,14910027,14910028,13046349,14910030,15139407,14910032,14910033,2617938,14910035,16482899,14910036,14910037,14910038,13046359,14910040,12812889,14910042,12812891,14910043]
def fiveDigitsP1V35:Array (Nat):=#[14910044,16745052,14910045,13046366,13046367,14910048,14910049,13046370,15139427,14910051,14414435,14910052,14910053,16552550,14910055,14910056,14910057,14910058,2351722,2617962]
def fiveDigitsP1V36:Array (Nat):=#[221803,2351723,14910060,14910061,12812910,623,14910064,4424305,14910065,14930545,14934641,15139442,14910066,14910067,14910068,14910069,14910070,14910071,12817016,14910073]
def fiveDigitsP1V37:Array (Nat):=#[14877306,14910074,12817018,12055162,14910075,12817019,14910076,15139453,14910078,221823,640,14910081,14910082,14910083,14910084,12817029,14910086,14910087,15139464,14910089]
def fiveDigitsP1V38:Array (Nat):=#[14910090,14910091,16552588,14910093,14910094,12812943,14680720,14910097,12817041,14877330,14910099,13046419,14910100,14910101,37526,15139479,14910103,14910104,12812953,12812954]
def fiveDigitsP1V39:Array (Nat):=#[16515739,14910107,14910108,2351773,14910110,671,14877344,14910113,14910114,16700067,12825252,14910117,14910118,14910119,14910120,14910121,14910122,14910123,12817068,13603500]
def fiveDigitsP1V40:Array (Nat):=#[12817069,14910126,14910127,14910128,14910129,12817073,14910130,14910131,14910132,13046453,14910134,15106743,14910135,14910136,14910137,14910138,14910139,16220859,14910140,14910141]
def fiveDigitsP1V41:Array (Nat):=#[14910142,14910143,14877376,14910145,12817089,14910146,14910147,14910148,14918340,14910149,12817093,14910150,14910151,14910152,14910153,13046474,715,12817100,13046477,16552654]
def fiveDigitsP1V42:Array (Nat):=#[14910159,14910160,14910161,14910162,12813011,16552660,13046485,12813014,12817111,13046488,12817113,14910170,15139547,14910171,14877404,14910173,14910174,15139551,14910175,14910176]
def fiveDigitsP1V43:Array (Nat):=#[14844641,14910177,14910178,14910179,14910180,14877413,15139558,12813030,14910182,14910183,12813032,14910185,14910186,14910187,15139564,14910188,12817133,14910190,14910191,16552688]
def fiveDigitsP1V44:Array (Nat):=#[14910193,14910194,12817138,14910195,12817139,14910196,14910197,14910198,13046518,14910199,14910200,14910201,14910202,14910203,14910204,14910205,12813054,14910206,14910207,14910208]
def fiveDigitsP1V45:Array (Nat):=#[14910209,14910210,14910211,772,14910213,14910214,15139591,12813063,14910215,12813064,14910217,13046538,14910219,14910220,14910221,4424462,14910222,16552718,14942991,15106831]
def fiveDigitsP1V46:Array (Nat):=#[16679695,15139599,16712463,14910223,14930703,14910224,12817169,786,14910226,15139603,14910227,16745235,14910228,14910229,14910230,16745238,14910231,16773912,14910233,14910234]
def fiveDigitsP1V47:Array (Nat):=#[14910235,13046556,14910237,12813086,16483103,14910240,14910241,13046561,14877474,14910243,15139620,14910245,12817190,14943015,15139623,15696680,14910249,14910250,14910251,14910252]
def fiveDigitsP1V48:Array (Nat):=#[14910253,12813102,14910255,14910256,14910257,14910258,14910259,14910260,14910261,16515894,16773943,15139640,14910264,14910265,14910266,14910267,14910268,14910269,14910270,15139647]
def fiveDigitsP1V49:Array (Nat):=#[14910272,14910273,14910274,14910275,14910276,14910277,14910278,14910279,14910280,13046601,12813130,14910283,14910284,14910285,14910286,14910287,14910288,15139665,14910289,14910290]
def fiveDigitsP1V50:Array (Nat):=#[14910291,13046612,14910293,222038,14910295,12813144,14910297,14910298,14910299,14910300,12813149,14910302,12817246,14910303,14910304,13046625,12813154,12813155,14910308,16773989]
def fiveDigitsP1V51:Array (Nat):=#[2351974,16515943,13046632,16515945,14910313,14910314,14910315,14910316,14910317,13046638,14910319,14910320,14910321,14910322,15139699,14910324,14914420,14910325,12817270,37751]
def fiveDigitsP1V52:Array (Nat):=#[12817272,14910329,14910330,16483195,14910332,14910333,14910334,13046655,14910336,14910337,12813186,14910339,14910340,14910341,14910342,12813191,15139720,12813192,14910344,14910345]
def fiveDigitsP1V53:Array (Nat):=#[14910346,14910347,14910348,14910349,14910350,13046671,12817296,14910353,14910354,14910355,14812052,16552853,6521750,12817303,14910360,14910361,13046682,14910363,14910364,16745372]
def fiveDigitsP1V54:Array (Nat):=#[14910365,14910366,14910367,16516000,15434657,12817314,14910371,14910372,13046693,14910374,13046695,14910376,12817321,14910378,14910379,12813228,13046701,14910382,943,14910384]
def fiveDigitsP1V55:Array (Nat):=#[14910385,12813234,14910387,16774068,14910389,12817334,13046711,14910392,12813241,13075385,14910394,13046714,14877627,230332,14910397,14910398,14123967,960,15696833,2618306]
def fiveDigitsP1V56:Array (Nat):=#[14910403,14910404,15139781,14910406,16483271,14910408,13046729,16552906,14910411,14910412,12817357,14910414,13046735,14910416,14910417,14910418,13046739,12686292,14910421,12817366]
def fiveDigitsP1V57:Array (Nat):=#[14877655,14910424,12817369,14910426,14910427,13046748,14910429,12813278,37855,14910432,14910433,14910434,14910435,16552932,14910437,14910438,14910439,16774120,14910441,14910442]
def fiveDigitsP1V58:Array (Nat):=#[14910443,14910444,13046765,14910446,16483311,16483312,16483313,14910450,14910451,16745459,14910452,12817396,222197,14910454,14910455,14910456,14910457,14910458,14910459,16516092]
def fiveDigitsP1V59:Array (Nat):=#[4195325,15991805,66557,4424701,10716157,14910461,16745469,12817406,14910463,14910464,13046784,230401,14910465,2352129,13046786,13046787,14910468,14910469,14910470,8848391]
def fiveDigitsP1V60:Array (Nat):=#[15139847,16712711,14877704,14910472,14910473,222218,14877707,14910475,14910476,14910477,16516110,14910479,14910480,13046801,2352146,14910483,8619028,14910484,14910485,14910486]
def fiveDigitsP1V61:Array (Nat):=#[14910487,14414872,14910489,14910490,14910491,15139868,14910492,14910493,16483358,164895,230431,14910495,14930975,6751264,8848416,10945568,15139872,16712736,14910497,14910498]
def fiveDigitsP1V62:Array (Nat):=#[15139875,14910499,14910500,13046820,14910501,14910502,13046823,14910504,13341737,15139882,14910506,14910507,16553003,13046827,12817451,14910508,4195373,14910509,12817454,14910511]
def fiveDigitsP1V63:Array (Nat):=#[14910512,14681137,14910514,14910515,14910516,14156853,14910518,14910519,14877752,14910521,12817466,14910523,12817468,12813373,14910525,14931006,14935102,14910527,14910528,14910529]
def fiveDigitsP1V64:Array (Nat):=#[14910530,12055619,14910532,37957,14910534,14910535,14910536,14910537,15139914,14922827,16548940,230476,14910540,12751948,12817484,14939212,16774221,14910542,14910543,14681168]
def fiveDigitsP1V65:Array (Nat):=#[16516176,66640,2327632,14910544,14918736,14910545,14910546,14910547,14910548,12817493,14910550,16553047,14877784,16483416,259161,14910554,16483418,15139931,14910556,14910557]
def fiveDigitsP1V66:Array (Nat):=#[14681182,230494,14910558,14939230,259167,14922848,13046881,14910562,14681187,14713955,14812259,14910563,16483427,14877796,14910564,14910565,14910566,14910567,4424808,14910569]
def fiveDigitsP1V67:Array (Nat):=#[14910570,16483434,16745578,14910571,14910572,14910573,14681198,14713966,16614510,14812270,230510,6521966,14910574,15697006,15959150,16745582,14939246,14939247,13046896,14910577]
def fiveDigitsP1V68:Array (Nat):=#[14910578,12817523,14910580,14910581,14910582,14931063,14935159,14910584,14812281,14910586,14910587,1148,14910589,14910590,14910591,12817535,8623232,14681217,14713985,14976129]
def fiveDigitsP1V69:Array (Nat):=#[14812289,230529,6521985,8619137,14910593,16745601,14926977,14935169,15197313,14939265,4195458,14910595,14910596,14910597,12817542,14935175,2618504,222345,16553098,12817547]
def fiveDigitsP1V70:Array (Nat):=#[14910604,14910605,14910606,14910607,14910608,14910609,14746770,12817555,14910612,14910613,14746774,16581782,12055703,6522008,14415001,14910618,38043,14910620,13046941,14877854]
def fiveDigitsP1V71:Array (Nat):=#[14910623,14910624,12817569,2618530,16774307,14910628,14910629,12817574,2618535,16516264,14910632,14910633,12829866,14910635,15467692,6522028,14910637,16516270,259246,14910639]
def fiveDigitsP1V72:Array (Nat):=#[14922927,14910640,14910641,14910642,14910643,14910644,14779573,14910645,2618550,16516279,14910647,16553143,13046967,16737464,6550712,14910649,14910650,14910651,12817595,14910652]
def fiveDigitsP1V73:Array (Nat):=#[16745661,165054,197822,14877886,12817599,14910656,14910657,14931137,14939329,16700610,14910659,14910660,14910661,14910662,234694,14910663,14910664,14910665,13046985,16745674]
def fiveDigitsP1V74:Array (Nat):=#[14910667,14910668,14877901,14910669,14918861,14910670,16483535,14877904,14910673,14910674,16516307,8389844,14910677,16516310,14910679,14910680,14914776,222425,16221402,2618587]
def fiveDigitsP1V75:Array (Nat):=#[14910684,14910685,14910686,14910687,16483551,14910688,15160544,14746849,14779617,14845153,15107297,4424929,6522081,10716385,14910689,15434977,15959265,16221409,14927073,14910690]
def fiveDigitsP1V76:Array (Nat):=#[14910691,14415076,16774373,14910694,13047015,259304,14910697,234730,2331882,12817642,14910699,12817643,16483564,14910701,14910702,14877935,16745712,12817649,12817650,16516339]
def fiveDigitsP1V77:Array (Nat):=#[12817652,16483573,14910710,14910711,15140088,14910712,14877945,14910714,14910715,12817659,14714108,230652,2327804,14910716,16483580,14935292,14939388,14910717,14910718,14910719]
def fiveDigitsP1V78:Array (Nat):=#[16737536,66817,14877953,14886145,14910722,12817666,14910723,12817667,14877956,14910725,14910726,13047047,14910728,14714121,14812425,2327817,14910729,16483593,14935305,14910730]
def fiveDigitsP1V79:Array (Nat):=#[16483594,14910731,259340,13047053,12055822,14910735,14910736,14910737,14910738,16516371,14910740,14910741,14910742,12817687,259352,15140121,14910746,14910747,12817692,14910749]
def fiveDigitsP1V80:Array (Nat):=#[14910750,14910751,14910752,14910753,12813602,14415139,15435044,14910757,2131238,14910759,12817703,12829991,14415144,14415145,14910762,14910763,38188,12817709,15009070,14910767]
def fiveDigitsP1V81:Array (Nat):=#[14910768,14910769,14910770,14910771,16745779,1332,14910773,14746934,14845238,14878006,14910774,13047094,14910775,14415160,14910777,12817721,12838201,14939449,14910778,13047098]
def fiveDigitsP1V82:Array (Nat):=#[14910779,14910780,14910781,14910782,16553278,14910783,14910784,14910785,12817729,2352449,14878018,14878019,12817732,14910789,14910790,16553287,222535,16516424,14910793,12817738]
def fiveDigitsP1V83:Array (Nat):=#[14910795,12817740,2327885,14910797,16745805,14910798,16483662,165199,230735,14910799,16221519,16745807,14910800,14910801,1362,14415187,15009108,2327893,15172949,16553301]
def fiveDigitsP1V84:Array (Nat):=#[14935381,14910806,14910807,15140184,14910808,14910809,15959385,14910810,14910811,14910812,13047133,14910814,14910815,14910816,13047136,14910817,2618722,14910819,12813668,14910820]
def fiveDigitsP1V85:Array (Nat):=#[14910821,13047142,14910823,2327912,13047145,14878058,14910827,14910828,14910829,14910830,13047150,13047151,14910832,13047153,14910834,14910835,14910836,12817780,14910837,14910838]
def fiveDigitsP1V86:Array (Nat):=#[13047159,14910840,12817784,12817785,14812538,6522234,8619386,14910842,15697274,16745850,14923130,14910843,12817787,12813692,13047164,14910845,13047166,13047167,14910848,14910849]
def fiveDigitsP1V87:Array (Nat):=#[14910850,13047171,16516484,13047172,14681477,15992197,10716549,16221573,16188806,14910855,14910856,14910857,12817801,14910858,222603,14910860,12817804,14747021,14910861,14910862]
def fiveDigitsP1V88:Array (Nat):=#[14910863,14910864,259472,1425,14415250,14910867,14910868,14910869,14910870,2299287,12817815,13079959,12838295,14878104,13047193,12817818,14910875,16516508,14910876,14910877]
def fiveDigitsP1V89:Array (Nat):=#[14910878,38303,14910880,15140257,16287138,16483746,16745890,16487842,14910883,38308,16516517,14910886,14898599,14931367,10716584,14910888,14910889,4457898,4654506,2352554]
def fiveDigitsP1V90:Array (Nat):=#[14910891,4457900,14943660,15992236,16582060,15140268,16713132,14910892,16733612,14910893,2352557,14910894,14910895,14910896,14914993,14910898,1459,14681523,14747059,14845363]
def fiveDigitsP1V91:Array (Nat):=#[14878131,15140275,16713139,12813747,14910899,16221619,16483763,16745907,12817843,222643,14923188,4425141,4453813,14910902,38327,14910904,16553401,14910906,15435194,16774587]
def fiveDigitsP1V92:Array (Nat):=#[14910908,14910909,13047230,14812607,2327999,14910911,16483775,14935487,14910912,14910913,16553410,14910915,14910916,14935493,14910918,14910919,14910920,14910921,15140298,14910922]
def fiveDigitsP1V93:Array (Nat):=#[15140299,16483787,1484,14910925,14910926,165327,230863,4425167,14910927,15697359,16745935,14931407,14910928,14915024,14910929,14910930,16483794,14415315,14910932,14910933]
def fiveDigitsP1V94:Array (Nat):=#[14747094,14845398,2328022,6522326,10716630,14910934,15435222,14910935,2618839,14910936,14910937,14910938,14910939,14910940,15173084,14910941,12817885,12817886,14910943,16483808]
def fiveDigitsP1V95:Array (Nat):=#[14910945,10487266,14910946,239074,16754146,14910947,14910948,243173,247269,12813798,14910951,14415336,13047273,14910954,12813803,14910955,13047276,14910957,14910958,15173102]
def fiveDigitsP1V96:Array (Nat):=#[14910959,14910960,14878193,14878194,14910963,1524,16451060,14910964,12838388,14910965,14910966,14910967,222712,14910969,14910970,14935546,14910971,14910972,12817916,13047293]
def fiveDigitsP1V97:Array (Nat):=#[14747134,14910974,16221694,14415359,235008,12817920,14910977,14910978,14910979,4425220,14910980,14910981,16737798,2618887,222728,14910985,14919178,14910987,14910988,12817933]
def fiveDigitsP1V98:Array (Nat):=#[14910990,14931470,14910991,16553488,15435281,13047314,14910995,14910996,14910997,14878230,14910999,16553496,2352665,1562,14812699,14911003,14911004,13047325,14911006,14911007]
def fiveDigitsP1V99:Array (Nat):=#[12817951,16221728,14878241,222753,4425250,14911011,14911012,14911013,13047333,14911014,16483878,235046,2332198,4429350,12817958,13080102,12834342,12838438,14911015,14911016]
def fiveDigitsP1V100:Array (Nat):=#[16483880,16700969,14911018,16700970,14911019,14911020,14911021,14681646,14943790,14747182,14878254,15140398,16713262,10716718,12813870,14911022,16221742,16483886,16746030,14919214]
def fiveDigitsP1V101:Array (Nat):=#[14931502,15164974,14935598,14939694,1583,2352687,14747184,14911024,16221744,14919216,14923312,14931504,14911025,14911026,14681651,14714419,2295347,230963,14911027,15959603]
def fiveDigitsP1V102:Array (Nat):=#[15197747,14939699,14911028,15435316,13047349,14911030,14911031,14911032,16483897,14911034,12817979,222780,14878269,14911038,14911039,2618944,16483905,230978,14919234,14911043]
def fiveDigitsP1V103:Array (Nat):=#[14911044,15173188,12817988,14911045,2352709,2618949,14911046,14911047,16553544,14911049,16746057,14935625,14911050,14911051,16701003,14911052,16774733,14386766,14911055,16483920]
def fiveDigitsP1V104:Array (Nat):=#[230993,14911058,14911059,12818003,14911060,222804,15009365,14911061,14923349,16774742,14911063,14911064,16737881,6522458,16737883,14911068,14911069,14911070,13047390,14779999]
def fiveDigitsP1V105:Array (Nat):=#[14911071,15435359,15697503,15959647,16746079,13047391,14915167,15697504,14911073,14911074,14911075,12818019,14911076,14911077,14911078,14911079,13047400,14681705,6522473,14911081]
def fiveDigitsP1V106:Array (Nat):=#[16553578,2618986,14911083,12818027,14911084,14911085,12781166,14878318,12813934,16483950,13047406,12818030,2618990,14415470,2299503,12818031,13100655,1648,14911089,14415474]
def fiveDigitsP1V107:Array (Nat):=#[12813939,14911092,14911093,14911094,14911095,16483959,14878328,14911096,222840,14911097,259706,14911099,16774780,14911101,13047421,12813950,243327,14878336,222849,14911106]
def fiveDigitsP1V108:Array (Nat):=#[16774787,14911108,14911109,14911110,14911111,2328200,14911112,14915208,14878345,14911114,1675,13047436,14911117,14927501,14911118,8619663,15959695,14919311,14911120,16553617]
def fiveDigitsP1V109:Array (Nat):=#[12813970,14911123,16746132,14911125,16774806,13047447,13047448,222873,2619034,14911131,16746140,12818076,14911133,14911134,13047455,2619040,12813985,16553633,2352801,12818082]
def fiveDigitsP1V110:Array (Nat):=#[14878371,16713379,14911139,16746147,14415523,14911140,1701,16484006,14812839,4425383,14911143,14919335,12813992,1705,14415530,12818091,14415532,14911149,14911150,16553646]
def fiveDigitsP1V111:Array (Nat):=#[13047470,2619054,14911151,14911152,15959728,16746160,12818097,13047474,12818099,14911156,38580,14911157,14911158,16737975,14415544,13047481,14911162,14911163,13047484,14911165]
def fiveDigitsP1V112:Array (Nat):=#[14911166,16701119,14911168,16516801,14911170,14911171,14911172,12617413,12781253,14878405,2328261,12814021,14911173,13076165,13338309,16484037,12834501,12838597,14415557,14911174]
def fiveDigitsP1V113:Array (Nat):=#[222918,13047495,14911176,14911177,16737994,14911179,12818123,14845644,14911180,16746188,16766668,14681805,14681806,14812878,14845646,8619726,10716878,14911182,16746190,14919374]
def fiveDigitsP1V114:Array (Nat):=#[14415567,2619088,14911185,16484050,13047507,15140564,14911188,15435476,14911189,14911190,12818134,14911191,13047512,16484057,14911194,16484059,14911196,13047517,14911198,14878431]
def fiveDigitsP1V115:Array (Nat):=#[14911200,12818144,14911201,14911202,14919395,16451300,12056293,12818150,14911207,16221927,14915303,14919399,14931687,12818152,14878441,14911209,12981993,2561769,6756073,13047529]
def fiveDigitsP1V116:Array (Nat):=#[13571817,13833961,13059817,13063913,13068009,14878442,14911210,15435498,15959786,12818154,12056298,13047531,14358251,13059819,13063915,14911212,14911213,15140590,14747375,231151]
def fiveDigitsP1V117:Array (Nat):=#[14911215,16746223,14931695,16553712,12818160,14911217,14911218,13047539,14911220,14911221,12818165,13047542,2619127,14911224,13047545,13047546,16774907,14911228,14911229,16553725]
def fiveDigitsP1V118:Array (Nat):=#[14911230,13047551,14911232,16221952,14911233,14911234,14911235,12818180,14911237,12818181,16738053,15107846,14911238,12818183,14681864,8619784,15959816,14911241,14911242,14747403]
def fiveDigitsP1V119:Array (Nat):=#[2328331,4425483,14911243,16484107,16746251,13047563,13604619,14919435,14747404,14911244,16746252,4425485,14911246,222991,2352911,4425488,14911248,2332433,14911250,12818194]
def fiveDigitsP1V120:Array (Nat):=#[14911251,2619156,14911253,14911254,14911255,13047576,12814105,14911258,14911259,13047579,14911260,13047581,16516894,12814111,15140640,14911264,13047585,14911266,14939939,12814116]
def fiveDigitsP1V121:Array (Nat):=#[6526756,12818212,12814117,13076261,12818214,14911271,14415656,14911273,14780202,13047595,14911276,12818220,16516909,13047598,14911279,14911280,14911281,14919473,10716978,14911282]
def fiveDigitsP1V122:Array (Nat):=#[16222002,14911283,14911284,16516917,13047606,12818230,13604662,14911287,13047608,13047609,13047610,13047611,16222012,2619197,8623934,13866814,13891390,13047615,14911296,16701248]
def fiveDigitsP1V123:Array (Nat):=#[12814145,13047618,14911299,14911300,13047621,14911302,14911303,13047624,2619209,16222026,16553803,4425548,14911308,12814157,16484173,15959886,10745678,15140687,16713551,14911311]
def fiveDigitsP1V124:Array (Nat):=#[14878544,15140689,14911313,16746321,14911314,14911315,14911316,14415701,14911318,14911319,14911320,10717017,12818266,14911323,14911324,14939997,14714718,16549726,14747486,231262]
def fiveDigitsP1V125:Array (Nat):=#[4425566,14911326,13047646,14919518,14878559,14911327,12818271,16516960,14911329,16701282,223074,14911331,1892,1893,14915430,14911335,14911336,14911337,8390506,14714730]
def fiveDigitsP1V126:Array (Nat):=#[14747498,14911338,16746346,14940010,14911339,14681964,12781420,10717036,14911340,14124908,16222060,13047660,14940012,13047661,16713582,14911342,14911343,223088,2353008,14911345]
def fiveDigitsP1V127:Array (Nat):=#[14911346,231283,14911347,14940019,14911348,14911349,12818294,14911351,14911352,16484216,13047673,14157690,223098,14911355,16775036,16701309,4425598,16775039,223104,14911361]
def fiveDigitsP1V128:Array (Nat):=#[14911362,14681987,14976899,231299,2328451,6522755,14911363,15697795,16746371,14927747,15198083,14940035,6551428,14911365,13047685,14911366,14911367,15435655,14911368,16615305]
def fiveDigitsP1V129:Array (Nat):=#[14911369,16746377,12818314,14911371,14911372,13047693,14911374,16746382,14919566,67471,231311,14911376,12814225,14124945,14415762,14682003,14944147,14714771,14976915,14747539]
def fiveDigitsP1V130:Array (Nat):=#[14878611,13043603,15140755,16451475,231315,2328467,12814227,14911379,15173523,16484243,14931859,16484244,16775060,4425621,13047702,16517015,14911384,231321,12814234,14911386]
def fiveDigitsP1V131:Array (Nat):=#[16484250,16484251,14915484,14415773,12818334,14682015,16222111,14747552,4425632,12814240,14911392,14935968,10717089,16222113,14682018,12818339,16517028,16484261,12818342,10717095]
def fiveDigitsP1V132:Array (Nat):=#[14911399,16746407,2295720,14911400,12838824,15198120,12818345,2353066,16553899,223148,14714797,14813101,231341,14911405,15697837,15959981,16746413,16758701,14940077,14911406]
def fiveDigitsP1V133:Array (Nat):=#[14911407,15173552,14845873,14911410,16738226,12617651,12715955,12781491,4425651,12814259,14124979,12818355,12838835,14911412,13047733,16484278,14911415,14911416,14682041,14813113]
def fiveDigitsP1V134:Array (Nat):=#[6522809,8619961,14911417,15173561,15697849,15959993,16484281,14919609,14935993,14940089,14813114,16189370,2328506,6522810,14911418,15173562,16553914,2332602,16734138,2353082]
def fiveDigitsP1V135:Array (Nat):=#[14940090,14747579,4425659,14911419,16746427,14919611,12814268,14911421,14911422,4425663,14911423,14911424,14911425,14911426,14911427,14911428,14911429,14415814,14845895,14878663]
def fiveDigitsP1V136:Array (Nat):=#[14415816,14911433,198602,14878666,13047754,16553931,13047756,8853453,14911438,16287695,14878671,16713679,231375,2328527,14911439,16484303,14936015,16508879,14940111,10717136]
def fiveDigitsP1V137:Array (Nat):=#[14911440,15435728,16222160,14940112,15464400,12818385,14780370,8619986,14911442,15435730,14923730,14927826,14931922,2003,14911444,14911445,16775126,231383,14911448,14911449]
def fiveDigitsP1V138:Array (Nat):=#[12814298,2011,16517083,223196,14415837,14878686,4425694,14911454,16746462,16517087,15140832,14911456,14931937,2328546,16484322,223203,14911460,13047780,14911461,12818406]
def fiveDigitsP1V139:Array (Nat):=#[14911463,260072,14911465,15173609,14936041,14911466,16222186,15140843,12814316,12818413,13047790,16553967,14911472,12818417,14682098,16320498,2328562,14911474,16025587,16484340]
def fiveDigitsP1V140:Array (Nat):=#[15140853,16517110,14911479,14936056,14878713,14911482,14911483,13047804,14682109,14714877,6522877,14911485,14940157,15960062,15992831,16222208,14911489,16222209,16222210,12818435]
def fiveDigitsP1V141:Array (Nat):=#[16775171,16484356,14915589,14911494,10717191,14911495,15140872,15161353,231434,15108107,14911499,12818444,14911501,14911502,14682127,14911503,12818448,14911505,14944274,12814355]
def fiveDigitsP1V142:Array (Nat):=#[15173651,16746515,38932,16701460,14415893,14845974,14911510,16746518,38935,16492567,2619416,14911513,223258,2353178,14911515,231452,4425756,14911516,16746524,16255005]
def fiveDigitsP1V143:Array (Nat):=#[12814365,14911517,16484381,12818462,14911519,14911520,14911521,14682146,15140899,16713763,15144995,14911524,16554021,12818470,13015079,10950695,13047847,13309991,13051943,2328616]
def fiveDigitsP1V144:Array (Nat):=#[15988777,12818474,12752939,14878764,14911532,13047853,2619437,14915630,14911535,13047855,14911536,2619441,14813234,16517171,14911540,14911541,16554037,2619445,14747702,2328630]
def fiveDigitsP1V145:Array (Nat):=#[4425782,14911542,15173686,16222262,14915638,14923830,14927926,14932022,14936118,14911543,12818488,14911545,223289,14911546,14911547,16517180,16554044,16775228,14911549,14911550]
def fiveDigitsP1V146:Array (Nat):=#[14911551,14911552,38977,14682178,15435843,13047876,15140933,12884038,12982342,13015110,10950726,13047878,13310022,13051974,14911559,16746567,14911560,16484425,14911562,15206475]
def fiveDigitsP1V147:Array (Nat):=#[14911563,239691,14878796,16451660,16746572,14936140,16509004,14911565,14911566,12814415,13047888,14911569,14911570,2131,15435860,14878805,12818517,14911574,8620119,15698007]
def fiveDigitsP1V148:Array (Nat):=#[14911576,16517209,14911578,14911579,14682204,67676,14747740,231516,4425820,14911580,16222300,16746588,14932060,2619485,14911582,2353247,14911584,12818528,14911585,14780514]
def fiveDigitsP1V149:Array (Nat):=#[8620130,14911586,15960162,16746594,14923874,14927970,14940258,14911587,16517220,13047909,14682214,231526,14911591,14911592,16746600,14911593,16746601,16754793,13047914,13047915]
def fiveDigitsP1V150:Array (Nat):=#[12814444,67693,231533,14911597,12056686,14911599,2353263,2619503,14415984,2328689,14911601,16484465,14936177,39026,12818547,14911604,14911605,15698037,235637,12818549]
def fiveDigitsP1V151:Array (Nat):=#[12834933,12839029,2619509,14911606,14911607,14911608,14911609,14911610,13047931,14911612,13047932,12884093,12982397,2562173,4659325,8853629,13047933,13310077,13572221,14096509]
def fiveDigitsP1V152:Array (Nat):=#[13056125,13060221,13064317,13047934,4425855,10717311,14911615,15435903,16222335,14940287,14911616,16517249,13047938,16517251,14911620,14911621,14911622,13047943,16775304,10819721]
def fiveDigitsP1V153:Array (Nat):=#[12916873,12982409,13015177,14063753,13047945,13310089,14100617,13064329,13047946,14682251,13047948,166029,14846093,231565,14911629,13047950,16775310,14911631,13047951,14911632]
def fiveDigitsP1V154:Array (Nat):=#[12818576,16775313,14911634,13047954,15141011,14911636,16255125,14911637,16484502,13047958,2199,2099351,14682263,2361495,14944407,14157975,16255127,16517271,12617879,14715031]
def fiveDigitsP1V155:Array (Nat):=#[14977175,16550039,12650647,14747799,15009943,14780567,15042711,12716183,14813335,15075479,12748951,14846103,2525335,4622487,15108247,16156823,16681111,12781719,14878871,2558103]
def fiveDigitsP1V156:Array (Nat):=#[4655255,6752407,15141015,15665303,16451735,16713879,231575,2328727,4425879,6523031,8620183,10717335,12814487,14911639,13076631,15173783,13338775,15435927,15698071,13863063]
def fiveDigitsP1V157:Array (Nat):=#[15960215,14125207,16222359,16484503,16746647,39063,13408407,16554135,12916887,12949655,137367,12720279,2496663,12982423,12753047,13015191,12785815,2562199,4659351,6756503]
def fiveDigitsP1V158:Array (Nat):=#[8853655,10950807,13047959,13310103,13572247,13834391,14096535,14358679,2332823,4429975,12818583,14915735,13080727,15116439,13052055,239767,2336919,14919831,16754839,15153303]
def fiveDigitsP1V159:Array (Nat):=#[243863,14923927,13060247,15157399,12830871,14928023,15128727,16701591,13064343,12834967,14932119,223383,2320535,13592727,16738455,256151,2353303,12839063,14936215,260247]
def fiveDigitsP1V160:Array (Nat):=#[10746007,14940311,2619543,13629591,12056727,14416023,16513175,16775319,14682264,14944408,15173784,13047961,2202,14911643,12818587,12834971,2204,12818589,2206,2328735]
def fiveDigitsP1V161:Array (Nat):=#[4425887,14911647,14911648,12818593,14911650,14936226,14911651,14911652,260261,14416038,14878887,4425896,14911657,14932137,6293674,8620202,14911658,14911659,12818603,14911660]
def fiveDigitsP1V162:Array (Nat):=#[13047981,14911662,10717359,2328752,39089,14911666,16554163,15141044,4425908,14911668,15435956,14911669,16484534,16746678,231607,14911671,14911672,14911673,14911674,2353338]
def fiveDigitsP1V163:Array (Nat):=#[2619578,14911675,16484539,10487996,14911677,16775358,12814527,14387391,14911680,2619585,12814530,13048003,14878916,14911685,16701638,14911687,15141064,14911689,14911690,14878923]
def fiveDigitsP1V164:Array (Nat):=#[12814540,2619597,2254,223438,14911695,14911696,14911697,16554194,2619602,14747859,10717395,12814547,14911699,16484563,223443,260308,14911701,223445,14911702,16746711]
def fiveDigitsP1V165:Array (Nat):=#[231640,4425944,14911704,16746712,14911705,15206618,14911706,12818651,14911708,14878941,6523101,12814557,14911709,13048030,14911711,14911712,16746721,14878946,14911715,14911716]
def fiveDigitsP1V166:Array (Nat):=#[223461,14911718,16484582,14911719,15436007,12818663,2619624,16713961,16554218,16554219,14911724,14878957,2328813,12814573,14911725,15173869,14936301,14911726,16713967,14846192]
def fiveDigitsP1V167:Array (Nat):=#[14911728,16746736,14932208,14911729,12818673,13048050,2332914,12818674,13080818,14911731,14911732,14416117,4425974,13048055,14878968,2297,14911738,14911739,16484603,15165692]
def fiveDigitsP1V168:Array (Nat):=#[16738556,67837,231677,14911741,14919933,14911742,12785918,2332926,12818686,2619647,16517376,14911745,15436033,15960322,2619651,14911748,2619653,16517382,12785926,13080838]
def fiveDigitsP1V169:Array (Nat):=#[14911751,223496,16484617,39178,2562315,13048075,14911756,14911757,16517390,12753167,12835087,14911760,14911761,14911762,14911763,13048083,14416148,14878997,12814613,14911765]
def fiveDigitsP1V170:Array (Nat):=#[16484629,14911766,13048087,260375,14879000,4426008,14911768,8853784,13048088,14911769,16554266,14911771,13048091,12814620,16517405,14911773,16775453,14682398,15436062,12949790]
def fiveDigitsP1V171:Array (Nat):=#[2562334,13048094,2619678,14911775,15141152,14911776,15165728,2337,14911778,14940450,16775459,14911780,14911781,14911782,14911783,16746791,14911784,223529,14911786,15141163]
def fiveDigitsP1V172:Array (Nat):=#[13048108,14911789,16484653,14416174,14911791,14911792,13048113,4196658,14682418,14780722,133426,14813490,231730,14911794,16746802,13048114,12818738,2353458,12843314,14940466]
def fiveDigitsP1V173:Array (Nat):=#[14911795,14911796,14911797,14911798,14846263,14879031,16714039,16554295,14899511,223544,2353464,16554297,235834,6527290,12818746,231739,14911803,16222524,16746812,14936380]
def fiveDigitsP1V174:Array (Nat):=#[8390973,14911805,14940477,16484670,14911807,2328896,15173952,14932288,2369,16484674,14879043,231748,14911812,14911813,14911814,14944583,16701768,13048137,13048138,14911819]
def fiveDigitsP1V175:Array (Nat):=#[12814668,14911821,14940494,14911823,14879056,12818769,14911826,14911827,13048148,14911829,14416214,2391,14911832,14911833,14911834,14747995,231771,14911835,2396,14911837]
def fiveDigitsP1V176:Array (Nat):=#[15141214,14911838,2619742,14911839,12814688,14911841,15436129,13048162,14911843,16554340,14911845,2619749,14911846,14911847,14416232,14911849,2619754,16554347,14682476,13048173]
def fiveDigitsP1V177:Array (Nat):=#[13048174,14911855,14682480,14911857,14920049,14944626,4655474,15141234,15403378,4426098,12814706,14911858,13076850,12839282,14940530,14911859,14911860,14911861,14911862,14911863]
def fiveDigitsP1V178:Array (Nat):=#[16775544,16517497,2426,16775546,15141243,14911867,12818812,14911869,2430,14846335,16738687,14879104,14936449,14940545,14879106,14911875,14940548,14911877,14940549,14911878]
def fiveDigitsP1V179:Array (Nat):=#[16746886,14936454,14911879,14932360,14911881,223626,15108491,14911884,14911885,6293902,6523278,14911886,15698318,14911887,231824,14911888,223633,2353553,14911890,13048211]
def fiveDigitsP1V180:Array (Nat):=#[14911892,14748053,14879125,16714133,14887317,16484758,16484759,16451992,14911896,14911897,13048217,12814746,16484763,170396,12818844,12835228,14682525,6523293,14911902,14911903]
def fiveDigitsP1V181:Array (Nat):=#[231840,223649,14911906,16554403,14682532,14944676,12781988,4655524,4426148,14911908,13076900,13339044,14911909,15141286,14911911,16517544,14911913,260522,14911915,16484779]
def fiveDigitsP1V182:Array (Nat):=#[14911916,14911917,12818862,14911919,14911920,14911921,14911922,16222642,14911923,14911924,14911925,14911926,16517559,16222648,14911929,14911930,14911931,14911932,16554429,14911934]
def fiveDigitsP1V183:Array (Nat):=#[13048254,14911935,13048255,14911936,16222656,13048256,14911937,14911938,14911939,13048259,14682564,2329028,15174085,13048262,223686,14911943,2504,14715336,13048265,14911946]
def fiveDigitsP1V184:Array (Nat):=#[16701898,12786123,2333131,12818891,13081035,13101515,223692,14911949,16517582,14911951,14911952,14911953,16222674,199123,14879187,231891,14911955,12818900,14879189,14911957]
def fiveDigitsP1V185:Array (Nat):=#[14911958,14911959,14911960,14911961,2619866,2619867,14911964,14911965,14911966,16746975,14416352,14911969,13048290,4426211,14911971,16484835,14940643,14911972,14911973,16746982]
def fiveDigitsP1V186:Array (Nat):=#[14911975,15141352,14911976,14911977,14911978,14911979,14911980,14911981,16746989,231918,14911982,14920174,14911983,14682608,14944752,12650992,2558448,15141360,2329072,12814832]
def fiveDigitsP1V187:Array (Nat):=#[14911984,13076976,15174128,12823024,12835312,14748145,14911985,15174129,14920177,15182321,16746994,13048307,15108596,14911989,14911990,14911991,14682616,14911992,14911993,16738810]
def fiveDigitsP1V188:Array (Nat):=#[16747003,14911996,14911997,14416381,16738814,14911999,14912000,14912001,14940673,14912002,223746,256514,15108611,14912004,14912005,14912006,14912007,14912008,16747016,14936584]
def fiveDigitsP1V189:Array (Nat):=#[16775689,16775690,14912011,16554508,223756,14912013,16484878,8391183,16484880,14912017,16554514,14912019,2580,2581,16222742,16493078,12818967,14912024,14912025,16747033]
def fiveDigitsP1V190:Array (Nat):=#[14920217,16755225,16775706,14912027,2619931,16583196,12818973,4430366,12818974,14912031,15960607,14912032,2593,14912034,14912035,14912036,2597,16517670,14912039,14879272]
def fiveDigitsP1V191:Array (Nat):=#[14912040,14912041,16747050,14912043,14912044,13048365,14912046,14912047,14912048,12818993,13048370,14682675,14944819,2558515,15141427,14912051,13077043,15174195,14416435,13048372]
def fiveDigitsP1V192:Array (Nat):=#[14912053,14912054,223798,14912055,14912056,14912057,14912058,14912059,12819003,14912060,14912061,2622,16517694,14813759,8620607,14912063,2624,16517696,14912065,2626]
def fiveDigitsP1V193:Array (Nat):=#[14912066,14912067,14912068,223813,2630,15141447,14912072,16747080,16517705,14912074,2619979,2636,223821,14912078,14912079,223823,2353743,14912080,232017,14912081]
def fiveDigitsP1V194:Array (Nat):=#[14748242,14912083,12819028,14912085,14912086,2353750,2619990,16554583,14912088,12819033,13343321,14912090,14912091,16222812,14924381,14912094,16775775,14912096,14912097,14748258]
def fiveDigitsP1V195:Array (Nat):=#[14846562,232034,14912098,39522,14932578,14912099,13056612,14912101,14912102,14912103,14912104,14912105,14912106,14912107,13048428,14912109,16775790,14912111,223856,14912113]
def fiveDigitsP1V196:Array (Nat):=#[15141490,15436403,2676,16484981,13048438,14912119,14912120,14912121,12814970,14920314,16493178,16484987,14912124,14912125,223870,14912127,14879360,14912129,14912130,16554627]
def fiveDigitsP1V197:Array (Nat):=#[14912132,14912133,14912134,14912135,16485000,223881,15141514,14912138,14912139,16554636,14912141,14912142,14912143,16775824,14912145,14912146,16485011,14416532,14912149,14912150]
def fiveDigitsP1V198:Array (Nat):=#[14912151,13048472,14912153,14682778,14912155,14912156,232093,14912158,14912159,14912160,14912161,12819106,14912163,12819108,14912165,14912166,12815015,14912168,14748329,14912169]
def fiveDigitsP1V199:Array (Nat):=#[16747177,16755369,14748330,14912170,15162027,14912172,16738989,14932654,14912175,14912176,14912177,12786354,12819122,12753587,236211,14912180,223925,16517814,14912183,16517816]
def fiveDigitsP1V200:Array (Nat):=#[16775865,14416570,12815035,16517820,14912189,14912190,39615,12819136,223937,2353857,12819138,14912195,14912196,10717893,14912197,15698629,16222917,14920389,14912198,14912199]
def fiveDigitsP1V201:Array (Nat):=#[14912200,14912201,14912202,236235,2764,14912205,223950,14912207,12819152,2620113,16517842,14748370,232146,14912210,39634,16554706,16702162,16517843,14912212,14912213]
def fiveDigitsP1V202:Array (Nat):=#[16485078,14912215,14158552,14912217,14940890,16554715,14912220,14887645,14920413,14912222,12819166,14912223,14912224,14912225,13048546,13048547,14912228,14912229,15141606,14912230]
def fiveDigitsP1V203:Array (Nat):=#[14912231,2792,260840,12819177,14912234,14912235,14748396,16775917,16517870,260847,14912240,14912241,2620146,16554739,14912244,2620149,14912246,14912247,14879480,14912248]
def fiveDigitsP1V204:Array (Nat):=#[14912249,12819194,14682875,14912251,4430587,13048572,14912253,232190,2620158,12815103,14912256,12815105,14912258,14912259,14912260,12819205,12819206,12819207,14912264,14912265]
def fiveDigitsP1V205:Array (Nat):=#[14912266,14912267,14912268,14912269,16517902,14912271,232208,14879505,14912273,14912274,14682899,14912275,14912276,13048597,224022,14936855,14748440,14912280,16747288,14912281]
def fiveDigitsP1V206:Array (Nat):=#[15141658,16775963,13048604,14912285,14912286,14932767,4426528,13048609,16747298,14912291,224036,224037,2620197,14912294,14912295,16517928,16554792,16739112,224041,2620201]
def fiveDigitsP1V207:Array (Nat):=#[14912298,16702250,14912299,13048620,2329389,14912301,15174445,13048621,12819245,16493357,12839725,14912302,232239,14912303,13048623,14912304,16775985,14912306,16485171,13048628]
def fiveDigitsP1V208:Array (Nat):=#[14912309,15141686,14912310,16485175,12815160,2620216,14912313,14912314,16554811,14912316,14912317,14912318,14912319,4660032,14912321,14912322,14416706,16517955,14912324,14912325]
def fiveDigitsP1V209:Array (Nat):=#[16485189,16517958,2620231,14912328,14912329,14912330,14912331,14912332,13048653,14912334,224079,2896,13048657,14912338,14912339,14912340,14912341,2620246,14416727,14912344]
def fiveDigitsP1V210:Array (Nat):=#[2620248,13048665,12819290,16517979,2908,14416733,14912350,14912351,14912352,15174496,12819297,14682978,14912354,260963,15141732,14912357,12819302,14912359,14912360,14912361]
def fiveDigitsP1V211:Array (Nat):=#[14912362,14879595,14912363,13048683,14932843,14912364,14912365,14912366,14912367,14912368,16554865,14912370,14912371,13048691,2354035,2620275,6523764,14912372,224117,14682998]
def fiveDigitsP1V212:Array (Nat):=#[14912374,16485238,13048694,13048695,14916471,14912376,14912377,14912378,14912379,16518012,14912381,12815230,14912383,13048704,14912385,260994,14912387,14912388,2949,14912390]
def fiveDigitsP1V213:Array (Nat):=#[14912391,14912392,14912393,14912394,14912395,14912396,14912397,14912398,14912399,14912400,39825,14912402,14912403,14879636,14912405,15141782,14912406,224151,16554904,16554905]
def fiveDigitsP1V214:Array (Nat):=#[14912410,14912411,14912412,14912413,14912414,2620319,16776096,14932897,15141794,14912418,14912419,14941092,14912421,14912422,2620327,14879656,14912424,12819369,14715818,14912427]
def fiveDigitsP1V215:Array (Nat):=#[16518060,2620333,13048750,16747439,16518064,224177,16485298,14912435,16518068,13048756,261044,2997,14912438,12815287,14912440,39865,12819386,14879675,14912444,14912445]
def fiveDigitsP1V216:Array (Nat):=#[14912446,14912447,14941120,14912449,14912450,14912451,2620356,14912453,14912454,14912455,14912456,14912457,224202,12819403,15141836,14912460,14912461,14912462,16518095,12815312]
def fiveDigitsP1V217:Array (Nat):=#[14912465,14912466,3027,14912468,15141845,14912470,13048791,14912472,14912473,14912474,14912475,12815324,14912477,16747485,14912478,14912479,14912480,12819424,14912481,14912482]
def fiveDigitsP1V218:Array (Nat):=#[13048802,14912483,12819427,14912484,16616421,14912485,15109094,14912487,12819432,14912489,14912490,14416875,14912492,16554989,14912494,14912495,12819440,14912497,14912498,3059]
def fiveDigitsP1V219:Array (Nat):=#[13048820,14912501,14912502,12819447,2354168,14912505,14912506,14912507,14912508,12819453,14912510,6523903,14912512,14912513,14912514,14912515,14748676,14912517,13048838,14916615]
def fiveDigitsP1V220:Array (Nat):=#[14912520,13048841,14912522,2620426,224267,14912524,14879757,14912526,14912527,14912528,14912529,3090,14912531,12815380,14912533,14912534,14912535,16776216,14912537,14941210]
def fiveDigitsP1V221:Array (Nat):=#[13048859,14912540,14715933,3102,13048863,2620448,14912545,14937122,15141923,14912548,16776229,14912550,14912551,14912552,12819497,14912554,14912555,14912556,14912557,14912558]
def fiveDigitsP1V222:Array (Nat):=#[14912559,16739376,14912561,224306,14912563,14912564,14912565,14912566,14912567,14912568,14912569,14912570,14912571,14941244,224317,14912574,14912575,14912576,15699008,14912577]
def fiveDigitsP1V223:Array (Nat):=#[14912578,14912579,12819524,16518213,14912582,14912583,14912584,14912585,14416970,14416971,14912588,14912589,13077582,14912591,261199,2620495,16518224,13048912,261200,3153]
def fiveDigitsP1V224:Array (Nat):=#[14912594,14912595,14912596,14912597,14912598,14912599,14941272,14912601,12819546,12819547,14912604,16485468,14912605,14912606,14912607,14912608,16223329,14912610,4426851,14912611]
def fiveDigitsP1V225:Array (Nat):=#[2620515,14912612,14912613,14912614,14912615,14912616,13048937,14912618,14912619,14879852,14417005,14912622,3183,14912624,261233,14912626,14912627,14912628,14912629,16739446]
def fiveDigitsP1V226:Array (Nat):=#[14912631,4426872,14912633,16518266,14941306,14912635,14912636,14912637,16747646,14912639,14912640,2329729,14912642,16747650,14937218,14912643,14912644,14912645,3206,14912647]
def fiveDigitsP1V227:Array (Nat):=#[2329736,14912648,14879881,14912650,14912651,14912652,16776332,14912653,14912654,13048975,14912656,2354320,14912657,14912658,14912659,14912660,14912661,14912662,14912663,16485527]
def fiveDigitsP1V228:Array (Nat):=#[14912664,14417048,12786841,12819609,14912666,14912667,14912668,14912669,12815518,16776351,14912672,232609,14879906,16485539,14912676,14912677,14912678,14912679,15109288,14912680]
def fiveDigitsP1V229:Array (Nat):=#[14912681,14912682,14912683,14912684,6524077,14912685,14912686,14912687,14912688,14417072,14912689,14912690,14912691,16223411,4656308,224437,14912694,13049015,14912696,14912697]
def fiveDigitsP1V230:Array (Nat):=#[224442,14912699,14912700,14912701,16776382,14912703,2620608,14912705,14912706,16702659,14912708,14912709,16256198,13049031,14912712,14417097,15994058,16190666,14912715,14912716]
def fiveDigitsP1V231:Array (Nat):=#[232653,14912717,14417102,14912719,12815568,14847185,14912722,15142099,15174867,15142100,14912725,14912726,14912727,16776408,14912729,16555225,14912730,16518363,16190683,16518364]
def fiveDigitsP1V232:Array (Nat):=#[14912733,12819678,16485599,14912736,232673,14912737,15142114,16714978,14912739,15142116,14912741,12815590,14912743,224488,14912745,12819690,14912747,14912748,14748909,14912750]
def fiveDigitsP1V233:Array (Nat):=#[16776431,14912752,16555249,14912754,14912755,16702707,14879988,14912756,14912757,14912758,14912759,14879992,14417145,14912762,16776443,14912764,16555261,14912766,224511,14912768]
def fiveDigitsP1V234:Array (Nat):=#[15142145,14912770,14912771,14912772,14912773,16485638,14912775,14912776,14912777,2620682,14912779,14912780,14912781,14912782,13049103,14912784,15142161,16223506,14912787,14912788]
def fiveDigitsP1V235:Array (Nat):=#[13049109,14912790,14912791,14912792,14912793,14912794,15109403,14912795,14912796,14912797,10718494,14417183,13049120,16776481,14880034,16485667,14912804,14912805,14912806,14683431]
def fiveDigitsP1V236:Array (Nat):=#[14912807,14912808,14912809,14912810,15142187,14912811,14912812,16485677,14912814,14912815,14417200,14912817,14912818,261427,14912820,16776501,16518454,14912823,3384,14912825]
def fiveDigitsP1V237:Array (Nat):=#[14912826,15142203,14912827,14912828,15142205,14912830,224575,2620736,14912833,224578,14912835,14912836,261445,14912838,40263,13049160,14912841,224586,14912843,3404]
def fiveDigitsP1V238:Array (Nat):=#[14912845,14912846,3407,14912848,14912849,14912850,14912851,40276,14912853,10718550,14912854,16223574,16252246,14912855,14912856,13049177,14912858,13049178,14921051,14912860]
def fiveDigitsP1V239:Array (Nat):=#[14912861,14912862,14912863,14880096,14912865,14912866,14912867,14847332,14912869,16776550,12815719,14912872,14912873,13049193,14912874,3435,14912875,14912876,14912877,14912878]
def fiveDigitsP1V240:Array (Nat):=#[14912879,14912880,16518513,14912881,261490,3443,14912884,14912885,14847350,15437175,14933367,14941560,13049209,13049210,14912891,14912892,14912893,14912894,13049215,14912896]
def fiveDigitsP1V241:Array (Nat):=#[14912897,14912898,14912899,14912900,14912901,14880134,14912902,14912903,14749064,232840,14912904,14912905,14912906,14912907,14912908,3469,14912910,14912911,14912912,14912913]
def fiveDigitsP1V242:Array (Nat):=#[15142290,14912915,13049235,14912916,14912917,14912918,14912919,15142296,14912921,14912922,14912923,14912924,16776605,16518558,14912927,3488,14912929,14912930,14912931,14912932]
def fiveDigitsP1V243:Array (Nat):=#[14912933,14912934,14912935,14912936,14912937,14716330,232874,14912938,14912939,14912940,14912941,14749102,200110,14880174,14912943,14912944,14912945,14912946,14912947,14159284]
def fiveDigitsP1V244:Array (Nat):=#[14683573,14880182,13049271,14683576,14912952,14912953,13049274,14912955,14912956,3517,14912958,14912959,14749120,14912960,14912961,13049281,16518594,15175106,14912963,12819908]
def fiveDigitsP1V245:Array (Nat):=#[14912965,16747974,16518599,14912968,16747977,14749130,4427210,14912970,14912971,16682444,16747980,13049293,14912974,14912975,14912976,13049296,14912977,14941650,14912979,15142356]
def fiveDigitsP1V246:Array (Nat):=#[16715220,14912981,16715222,16518615,261591,14912984,12815833,14912986,14847451,16682459,16715227,14912988,14941661,14912990,14912991,14912992,14912993,14912994,14880227,16518628]
def fiveDigitsP1V247:Array (Nat):=#[15109605,14912998,14912999,14913000,14913001,3562,14913003,16518636,16518637,14913006,16518639,14913008,14913009,261618,16518643,14913012,16518645,261621,14913014,14913015]
def fiveDigitsP1V248:Array (Nat):=#[14913016,261625,15142394,14880251,16518652,14913021,14913022,14880255,14880256,14921217,261634,16518659,14847492,14913028,14880261,14913030,16518663,14913032,261641,16518666]
def fiveDigitsP1V249:Array (Nat):=#[261643,13057548,10718733,13045262,12815886,14913039]
def fiveDigitsP2V0:Array (Array (Nat)):=#[fiveDigitsP1V0,fiveDigitsP1V1,fiveDigitsP1V2,fiveDigitsP1V3,fiveDigitsP1V4,fiveDigitsP1V5,fiveDigitsP1V6,fiveDigitsP1V7,fiveDigitsP1V8,fiveDigitsP1V9,fiveDigitsP1V10,fiveDigitsP1V11,fiveDigitsP1V12,fiveDigitsP1V13,fiveDigitsP1V14,fiveDigitsP1V15,fiveDigitsP1V16,fiveDigitsP1V17,fiveDigitsP1V18,fiveDigitsP1V19]
def fiveDigitsP2V1:Array (Array (Nat)):=#[fiveDigitsP1V20,fiveDigitsP1V21,fiveDigitsP1V22,fiveDigitsP1V23,fiveDigitsP1V24,fiveDigitsP1V25,fiveDigitsP1V26,fiveDigitsP1V27,fiveDigitsP1V28,fiveDigitsP1V29,fiveDigitsP1V30,fiveDigitsP1V31,fiveDigitsP1V32,fiveDigitsP1V33,fiveDigitsP1V34,fiveDigitsP1V35,fiveDigitsP1V36,fiveDigitsP1V37,fiveDigitsP1V38,fiveDigitsP1V39]
def fiveDigitsP2V2:Array (Array (Nat)):=#[fiveDigitsP1V40,fiveDigitsP1V41,fiveDigitsP1V42,fiveDigitsP1V43,fiveDigitsP1V44,fiveDigitsP1V45,fiveDigitsP1V46,fiveDigitsP1V47,fiveDigitsP1V48,fiveDigitsP1V49,fiveDigitsP1V50,fiveDigitsP1V51,fiveDigitsP1V52,fiveDigitsP1V53,fiveDigitsP1V54,fiveDigitsP1V55,fiveDigitsP1V56,fiveDigitsP1V57,fiveDigitsP1V58,fiveDigitsP1V59]
def fiveDigitsP2V3:Array (Array (Nat)):=#[fiveDigitsP1V60,fiveDigitsP1V61,fiveDigitsP1V62,fiveDigitsP1V63,fiveDigitsP1V64,fiveDigitsP1V65,fiveDigitsP1V66,fiveDigitsP1V67,fiveDigitsP1V68,fiveDigitsP1V69,fiveDigitsP1V70,fiveDigitsP1V71,fiveDigitsP1V72,fiveDigitsP1V73,fiveDigitsP1V74,fiveDigitsP1V75,fiveDigitsP1V76,fiveDigitsP1V77,fiveDigitsP1V78,fiveDigitsP1V79]
def fiveDigitsP2V4:Array (Array (Nat)):=#[fiveDigitsP1V80,fiveDigitsP1V81,fiveDigitsP1V82,fiveDigitsP1V83,fiveDigitsP1V84,fiveDigitsP1V85,fiveDigitsP1V86,fiveDigitsP1V87,fiveDigitsP1V88,fiveDigitsP1V89,fiveDigitsP1V90,fiveDigitsP1V91,fiveDigitsP1V92,fiveDigitsP1V93,fiveDigitsP1V94,fiveDigitsP1V95,fiveDigitsP1V96,fiveDigitsP1V97,fiveDigitsP1V98,fiveDigitsP1V99]
def fiveDigitsP2V5:Array (Array (Nat)):=#[fiveDigitsP1V100,fiveDigitsP1V101,fiveDigitsP1V102,fiveDigitsP1V103,fiveDigitsP1V104,fiveDigitsP1V105,fiveDigitsP1V106,fiveDigitsP1V107,fiveDigitsP1V108,fiveDigitsP1V109,fiveDigitsP1V110,fiveDigitsP1V111,fiveDigitsP1V112,fiveDigitsP1V113,fiveDigitsP1V114,fiveDigitsP1V115,fiveDigitsP1V116,fiveDigitsP1V117,fiveDigitsP1V118,fiveDigitsP1V119]
def fiveDigitsP2V6:Array (Array (Nat)):=#[fiveDigitsP1V120,fiveDigitsP1V121,fiveDigitsP1V122,fiveDigitsP1V123,fiveDigitsP1V124,fiveDigitsP1V125,fiveDigitsP1V126,fiveDigitsP1V127,fiveDigitsP1V128,fiveDigitsP1V129,fiveDigitsP1V130,fiveDigitsP1V131,fiveDigitsP1V132,fiveDigitsP1V133,fiveDigitsP1V134,fiveDigitsP1V135,fiveDigitsP1V136,fiveDigitsP1V137,fiveDigitsP1V138,fiveDigitsP1V139]
def fiveDigitsP2V7:Array (Array (Nat)):=#[fiveDigitsP1V140,fiveDigitsP1V141,fiveDigitsP1V142,fiveDigitsP1V143,fiveDigitsP1V144,fiveDigitsP1V145,fiveDigitsP1V146,fiveDigitsP1V147,fiveDigitsP1V148,fiveDigitsP1V149,fiveDigitsP1V150,fiveDigitsP1V151,fiveDigitsP1V152,fiveDigitsP1V153,fiveDigitsP1V154,fiveDigitsP1V155,fiveDigitsP1V156,fiveDigitsP1V157,fiveDigitsP1V158,fiveDigitsP1V159]
def fiveDigitsP2V8:Array (Array (Nat)):=#[fiveDigitsP1V160,fiveDigitsP1V161,fiveDigitsP1V162,fiveDigitsP1V163,fiveDigitsP1V164,fiveDigitsP1V165,fiveDigitsP1V166,fiveDigitsP1V167,fiveDigitsP1V168,fiveDigitsP1V169,fiveDigitsP1V170,fiveDigitsP1V171,fiveDigitsP1V172,fiveDigitsP1V173,fiveDigitsP1V174,fiveDigitsP1V175,fiveDigitsP1V176,fiveDigitsP1V177,fiveDigitsP1V178,fiveDigitsP1V179]
def fiveDigitsP2V9:Array (Array (Nat)):=#[fiveDigitsP1V180,fiveDigitsP1V181,fiveDigitsP1V182,fiveDigitsP1V183,fiveDigitsP1V184,fiveDigitsP1V185,fiveDigitsP1V186,fiveDigitsP1V187,fiveDigitsP1V188,fiveDigitsP1V189,fiveDigitsP1V190,fiveDigitsP1V191,fiveDigitsP1V192,fiveDigitsP1V193,fiveDigitsP1V194,fiveDigitsP1V195,fiveDigitsP1V196,fiveDigitsP1V197,fiveDigitsP1V198,fiveDigitsP1V199]
def fiveDigitsP2V10:Array (Array (Nat)):=#[fiveDigitsP1V200,fiveDigitsP1V201,fiveDigitsP1V202,fiveDigitsP1V203,fiveDigitsP1V204,fiveDigitsP1V205,fiveDigitsP1V206,fiveDigitsP1V207,fiveDigitsP1V208,fiveDigitsP1V209,fiveDigitsP1V210,fiveDigitsP1V211,fiveDigitsP1V212,fiveDigitsP1V213,fiveDigitsP1V214,fiveDigitsP1V215,fiveDigitsP1V216,fiveDigitsP1V217,fiveDigitsP1V218,fiveDigitsP1V219]
def fiveDigitsP2V11:Array (Array (Nat)):=#[fiveDigitsP1V220,fiveDigitsP1V221,fiveDigitsP1V222,fiveDigitsP1V223,fiveDigitsP1V224,fiveDigitsP1V225,fiveDigitsP1V226,fiveDigitsP1V227,fiveDigitsP1V228,fiveDigitsP1V229,fiveDigitsP1V230,fiveDigitsP1V231,fiveDigitsP1V232,fiveDigitsP1V233,fiveDigitsP1V234,fiveDigitsP1V235,fiveDigitsP1V236,fiveDigitsP1V237,fiveDigitsP1V238,fiveDigitsP1V239]
def fiveDigitsP2V12:Array (Array (Nat)):=#[fiveDigitsP1V240,fiveDigitsP1V241,fiveDigitsP1V242,fiveDigitsP1V243,fiveDigitsP1V244,fiveDigitsP1V245,fiveDigitsP1V246,fiveDigitsP1V247,fiveDigitsP1V248,fiveDigitsP1V249]
def fiveDigitsP3V0:Array (Array (Array (Nat))):=#[fiveDigitsP2V0,fiveDigitsP2V1,fiveDigitsP2V2,fiveDigitsP2V3,fiveDigitsP2V4,fiveDigitsP2V5,fiveDigitsP2V6,fiveDigitsP2V7,fiveDigitsP2V8,fiveDigitsP2V9,fiveDigitsP2V10,fiveDigitsP2V11,fiveDigitsP2V12]
def fiveDigits (i:Nat):Nat:=((((((fiveDigitsP3V0[(i/400)%20]?).getD #[])[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
def digit (x atBit len:Nat):Nat:=(x >>> atBit) % (2^len)
def chairMasks (m:Nat):Nat:=
 let z:=digit (chairWord (m/24)) (30*(m%24)) 30
 (chairAlphabet (digit z 0 10) <<< 0) + (chairAlphabet (digit z 10 10) <<< 22) + (chairAlphabet (digit z 20 10) <<< 44)
def recorded (i:Nat):Claim:=
 let z:=fiveDigits i
 ⟨cashPaid (digit z 0 12),digit z 12 3,digit z 15 3,digit z 18 3,digit z 21 3⟩
def horizontalP1V0:Array (Int):=#[0,255,1418,(-3841),(-1537),99,(-1281),(-3841),511,(-3073),(-2593),6143,6085,(-387),1535,(-14),2559,1535,(-513),100]
def horizontalP1V1:Array (Int):=#[43,(-257),511,512,(-214),(-1280),1535,(-1),1279,1535,(-2561),1023,(-3841),0,2303,3839,3839,(-1025),(-5121),(-2899)]
def horizontalP1V2:Array (Int):=#[1023,3071,189,2015,(-148),145,469,(-641),630,(-1),(-1711),892,767,(-513),37,2303,(-145),(-144),(-257),(-3073)]
def horizontalP1V3:Array (Int):=#[(-172),63,3583,3071,(-513),2798,1535,(-513),296,(-13),(-1627),(-5121),(-3700),(-3073),(-1537),1096,(-1025),(-126),1023,(-257)]
def horizontalP1V4:Array (Int):=#[2815,763,(-4097),(-3585),(-1537),(-1537),1535,(-257),1023,73,0,(-114),(-2561),(-257),(-513),511,(-5121),(-1),(-513),(-20000001)]
def horizontalP1V5:Array (Int):=#[377,511,(-331),1535,(-2561),(-769),(-1921),(-4071),3840,3327,7,(-7169)]
def horizontalP2V0:Array (Array (Int)):=#[horizontalP1V0,horizontalP1V1,horizontalP1V2,horizontalP1V3,horizontalP1V4,horizontalP1V5]
def horizontal (i:Nat):Int:=((((horizontalP2V0[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def verticalP1V0:Array (Int):=#[0,383,1535,3839,2015,(-2561),(-1281),(-1647),447,1023,3071,(-1),(-6145),(-512),0,(-28),(-7681),(-1537),(-75),(-512)]
def verticalP1V1:Array (Int):=#[767,469,(-513),1241,707,1279,639,4607,(-454),(-1009),1023,3072,(-3841),3071,(-3978),3839,(-1),(-2561),1452,2286]
def verticalP1V2:Array (Int):=#[1022,(-4609),180,(-1537),(-257),255,(-255),2559,(-257),(-3073),(-1025),(-257),(-769),383,(-1),(-32),1535,19999999,84,2943]
def verticalP1V3:Array (Int):=#[(-1943),511,(-3585),(-1537),(-860),(-3214),1022,127,(-513),38,2559,780,(-3584),(-1),(-1879),1535,1023,165,1364,(-769)]
def verticalP1V4:Array (Int):=#[(-2817),1023,(-2459),3531,4607,(-1),(-513),(-155),(-1028),(-1),(-59),(-1537),(-1537),159,(-675),(-1537),4073,2047,(-2561),2]
def verticalP1V5:Array (Int):=#[(-249),255,768,421,(-428),711,2559,1678,3840,255,(-8),3391]
def verticalP2V0:Array (Array (Int)):=#[verticalP1V0,verticalP1V1,verticalP1V2,verticalP1V3,verticalP1V4,verticalP1V5]
def vertical (i:Nat):Int:=((((verticalP2V0[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def angles (n:Nat):Int × Int:=(horizontal n,vertical n)
def cell (v:Nat):Cell:=⟨v%64,Nat.mod_lt _ (by decide)⟩
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
open Grid
namespace Room2
def basePayP1V0:Array (Nat):=#[0x20d85de84c9678db45f22d416e8b745c5005,0x1b6e9298681488bb29fd2ca18b4c5a676025,0x5dc32f86614b096b2343b00cbc7023cd045,0x15829b483597d4cf0d663501bccde6730105,0x23743e382898e90dc3a92c790cc8664691a5,0xd146983673f95e410197f59a60d366a41c5,0x8ba4b85f6b2713fd1416e812e0aa4557345,0x18246752eac1d6046c878121c3ce1e70f385,0x1cb84261e4c68a2cc9348a491e08f04993a5,0x22364b482a98b8f7e4852ed93589ac506585,0x1e3e88760cb1fd9c281c5a5a3cd1e68f3605,0x1b7c98f4c038d5c4a9fa6e5a67d33e9b6665,0x5572ab9498aaf5573579796aed007,0x3c69df9758aef3bf34c107e83e027,0x124090d72281f121bc786002ff047,0x31a17bd3968f72f7b9e0d6a6b4107,0x2ef977d2d85e02efb4b8d886c31a7,0x3a99d4dc887543c8a3a4f247f1247,0x3409a04c6a682340bef52326f4267,0x321990df3aeca321a24ccf669b287]
def basePayP1V1:Array (Nat):=#[0x4062685f3ecfa406201d01c8692a7,0x291948c936524291c33578c5dc2c7,0x1f60fb1f46e1c1f626548884842e7,0x31598acb5262c315c1595726f05c7,0x28a945ea2f67c291945ea6d008,0x7fc4002004128aec4002ba048,0xc1c61030878b8e8874444d0c8,0x7a03d21e994a8a3451a34c228,0x24850e88744e7221510a894248,0x26b535e9af700a6c9364a20588,0xbd854a2a556b8c706383af648,0x13247e03ec1f58fb07d83ed708,0x100040020018008004001728,0x32bd732a384fc28e1470ac8748,0x13849c44e27ce14bca5e644808,0x2bc13048424322109084884868,0x1820c1260982f1aacd56775888,0x182479537cb21d568a5d009,0xdc6689430bf8d71084d029,0x37827347acad5104332049]
def basePayP1V2:Array (Nat):=#[0x250427810608bc6603270c9,0xab65a13b5c2f9992743109,0x21444c62469640c9e6151a9,0x1f704f52909cbcd4c73f249,0x1dd058724721a0ec46b6269,0x13a25bf44fb7a0e5a77b2a9,0x192053c209b010cbc67a2c9,0xf6a58051ebd30daa638309,0x19182b92fe302466a3dc329,0x114a7d63a2bb1179e9cf549,0x10f47724003b696129685a9,0x13a065524637ad02a7a55c9,0x6881bb81f47f05ea2025e9,0x113c5962323b14f026b0609,0x8943ab7adc538af43e4709,0xe8c641526be812c67807a9,0x46a32d302c9fcccc3be849,0x2ebb1fc14218600d,0xa8ab7408c07f04d,0x2ce352c1081201ad]
def basePayP1V3:Array (Nat):=#[0x41f4b1049e25b22d,0x34cc3581e01f02cd,0x113c27c1460e534d,0x1e74d846f208f44d,0x37b45f824a24a68d,0x26fcda83c80707cd,0x1964cf06540ff7ed,0x3c74d646d20c682d,0x609249190eabc00e,0x9a881b00960ba0ee,0x3f40345e700f814e,0x648125d8086622ce,0x3da9891e985b930e,0x8bf86ec7f61d63ce,0x1888e8243246850e,0x61eb06587a5fb00f,0x36f34f0dac2e904f,0x7eacc812c419a12f,0x8234d4e08010d14f,0x2b8cceca340a836f]
def basePayP1V4:Array (Nat):=#[0x854cbd5c002303cf,0x7da4b09bce19d42f,0x24d4d905c205b4cf,0x8624d2de0614e4ef,0x7b64d69eca0fd76f,0x8d34c9a3481d88cf,0x1f04d584b00718ef,807691597078544,825561546895856,595492623486993,0x75651412f0b1,446253347004625,764787790295058,439582460584370,0xf9c8004401d2,735653819261426,523700737462866,545690164626034,48385123152978,75603204089074]
def basePayP1V5:Array (Nat):=#[97319129147378,849413942591507,0x4b14330199933,858276173500436,0xce6ba023174,2915880202644,98657923093,63759314997,24262287445,18456703157,29966688469,60402885045,34362991061,64564335189,55068058325,29228868405,14530687957,58390116021,97785673429,96175024309]
def basePayP1V6:Array (Nat):=#[65441267736,27518968024,42252784312,22083056472,14162752696,63831355417,17082318937,22484771033,7786156345,26444960217,17015022137,43963941465,43561476729,38896280281,21847552825,10571654105,1577370937,51918366041,100998926362,4362236154]
def basePayP1V7:Array (Nat):=#[83684942650,32078304218,12885038074,2684456987,2147557467,50368114811,20166598811,2113999067,59661152603,9160876923,42749396219,4028164380,44371525662,2786517118,12620103870,4699422974,2820097054,8861267006,3961029726,2752943230]
def basePayP1V8:Array (Nat):=#[5706265758,5067325471,1845727327,7584604351,2919592159,302027167,402702879,2315539551,9564652927,5872948799,4463331071,7986956191]
def basePayP2V0:Array (Array (Nat)):=#[basePayP1V0,basePayP1V1,basePayP1V2,basePayP1V3,basePayP1V4,basePayP1V5,basePayP1V6,basePayP1V7,basePayP1V8]
def basePay (i:Nat):Nat:=((((basePayP2V0[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def couponsP1V0:Array (Nat):=#[2476052729075,2454042457777,633508201009,1340050769585,634046644785,1340586854065,634605535793,502119281201,872112469681,1857441235505,1163843602097,2391127099057,2387603889019,2339704151803,2123047379835,1584749094651,2335408702057,1935654044905,1605856133417,1966661436009]
def couponsP1V1:Array (Nat):=#[1115522073833,1341750773289,1259840252201,2298901473897,995771854377,2103062825577,1783927409897,1150940614185,2107795083561,2146513228393,1225697039593,2100944214313,2358576192105,2027358824745,1843226258025,1745924959465,1831606511913,2120742431337,2342470120041,1328660968681]
def couponsP1V2:Array (Nat):=#[692583662195,1402213500147,693202584179,2204468785713,0xfa8df036b1,757032288817,1659467990705,757565751857,1656787568305,636873867825,2433868891825,987156753001,1746461306089,1991348104745,2182767972969,1514956395753,2408273679913,2492597015785,2200509879849,1958344133225]
def couponsP1V3:Array (Nat):=#[1512744947241,0xecd4f4ab18,2018779639352,556552737560,2429176567352,967444791956,1661083846612,968556020372,2478198228948,1786261275284,2478735099860,970801021588,2011158544549,1217770815845,2261303689765,2259156993701,1990077739365,2117324273317,2207985725989,1337734464346]
def couponsP1V4:Array (Nat):=#[1970858886842,342367204186,2586111178426,247354424154,2618552549050,2650015652847,2650015653871,966904775316,1664321587156,18261760660,2641108164564,967980352148,1664856885204,19545741972,2641645035476,7561831060,511638530004,1662156277716,969733833364,1677964347348]
def couponsP1V5:Array (Nat):=#[129601135252,512415262676,1677427738580,2359130401560,1160436067896,1418573382457,0xeda0340679,1420461867833,0xee08a40679,2511206910777,419733212793,1200602755765,2114355475829,1122397590197,2246154392949,1853968615033,2114351007093,2133678239093,2398333550889,2312000619753]
def couponsP1V6:Array (Nat):=#[2032389853481,176632172973,525512545133,2127619495661,323199469997,2533497802477,356776708525,2537272151789,652836385197,914315588461,2131611924205,141494978989,0xf53ae20b6d,0xf1fa5e0eed,0xf51afa0b6d,2026055536365,1120519061933,85468382061,1678795343597,1121050952109]
def couponsP1V7:Array (Nat):=#[87224222573,692091138477,1731855692653,1457511773933,2209456849773,803603220205,917425951597,2397671069421,378788153773,2534051450605,326179355053,2372339367661,1682061132205,2649478137581,668448956845,2618876602093,2658687005563,62720325371,377613466590,2535654178750]
def couponsP1V8:Array (Nat):=#[211721454558,2594751973310,208501480414,2595300057022,712092429278,2456268844990,641226050526,2513193734078,293871096798,2562603685822,206898797534,2597139587006,548887143390,2446299572158,1426557763881,1473557561961,959085544681,1488533849641,2538929486121,461560183401]
def couponsP1V9:Array (Nat):=#[2531367156969,313420250665,2347530719529,1426020892969,1472475955817,708671178686,709281712062,710584567742,1990188433573,1480953528677,1769533703845,2278488105125,1902717788517,2288150733349,749168060069,2160925343909,2040150360421,788006961701,995054847653,0xf5555470a5]
def couponsP1V10:Array (Nat):=#[1990060700197,1842701244581,1350665607525,1478958619173,1364095508133,1477903385038,1257805972878,2318885503438,0xec7b10c58e,1463597437522,1763143881906,1248922474258,1252071047762,1239826302130,1494457779986,2013984324178,2588407365394,2373032950354,2546444876978,1435766135378]
def couponsP1V11:Array (Nat):=#[2065496579858,1252704387666,1241033737394,1494983902994,1241564841138,1625417843890,1234045834418,2640483784466,1583895544402,1294523198034,1109460544690,2130311671570,2177189835346,2047406011570,630634084114,1253237850706,1240497128626,1570473802322,1598041653010,1883521155600]
def couponsP1V12:Array (Nat):=#[1893721733648,2202276489381,1759400978789,706136009253,2411624165029,2037460762789,2040687231333,1218835382821,2259693864613,0xfa5548e0a5,1322211139941,1322194100773,1491870475941,718152984741,1951404452389,1740004454053,326835644977,2437399719601,945524363693,177620702061]
def couponsP1V13:Array (Nat):=#[2622635169517,94787408301,1897214374765,2281068689133,2194294258555,683878727419,2372683715451,1954114175867,43930355451,1953582285691,1953577830139,2097697122921,1936190205161,2169748370025,1104248878313,1781696083497,1658090509545,1271737177641,2145174176361,2106377651433]
def couponsP1V14:Array (Nat):=#[2648941790957,12906922875,42416998139,2588164021115,405244534523,517461250939,2557557085947,2557561803643,517449455355,636071182897,1162331293361,2039077667173,2162011234469,1902181704037,933769339429,2337536042661,1718907568755,1721649071347,104419310426,2653216063162]
def couponsP1V15:Array (Nat):=#[526898973497,2506130738809,1588425392953,0xf80f940679,576828011321,2538342512249,1589011284793,0xf7b6a80679,2121722271353,574552552249,2360110757497,1419924996921,0xede6940679,2107372510841,553952004921,2388604276345,982913692473,1923967661689,113182067513,2654445325945]
def couponsP1V16:Array (Nat):=#[1683479855929,1171596772985,472886809401,2441903871609,479329028921,2437145988729,1909410584185,513125651257,2414150948473,672066204473,2321857148537,28136200852,1550296023832,1298568054328,1802143793713,1678795343537,1158252331866,1970316248762,2473739162217,2015836771881]
def couponsP1V17:Array (Nat):=#[10999300954,1615450343098,1432033952008,1792750387752,1823955747656,1393185260936,1393184212648,1393722132424,1320869990664,1355212952104,1267237425992,1980524434824,2046015084200,1997701945288,599337480456,499971797544,507012461384,2493770904968,2484638594728,1936497326024]
def couponsP1V18:Array (Nat):=#[1432537006344,1411826058056,1398117500296,1398554494632,1396406486984,2196529070344,2409084863016,2331846493000,541083157896,658647926440,2332410365896,1583554232584,1793565917736,1825214038856,1747969115528,1487375435720,1824677167944,1747080185224,2674880006408,2676446579240]
def couponsP1V19:Array (Nat):=#[2675970526024,105762184,2684473000,2675231805384,1497118540040,1839233500552,80393274367,82591877119,2625937900543,40178583551,1793824129576,1825566360392,1873583539592,1400603412136,1397717993416,143190918143,359070697471,139985425407,1910631569407,2010621673637]
def couponsP1V20:Array (Nat):=#[1217233944933,2260766818853,2275799729829,851298013349,2301944713573,2304085643813,1363559110309,2652932146043,990969857787,2276336600741,881757834074,2508818534074,1974089823000,1916204234296,684750538751,733068919807,82058676223,150173979647,1943575009279,1345452306927]
def couponsP1V21:Array (Nat):=#[2580763964399,610473349615,2581423199215,943332792303,2625538952175,2604276977647,456751460847,2580438201327,2502809237487,2038015867375,2655388844015,286580083183,2603685317615,755454589423,2653778492399,249185194479,2570143683567,2500795324399,2568096863215,864791040495]
def couponsP1V22:Array (Nat):=#[2633048003567,2582265206767,2621545666543,2159906128367,2529048658927,2612519503855,865327911407,2640178058223,2582803388399,1657763006129,1869220151848,1790320575304,1793601832328,1488113108648,2440216790414,1840842016136,1434305167624,1794639659560,1791392744264,1841378887048]
def couponsP1V23:Array (Nat):=#[1541062264776,837399382568,2520869800776,2525155069320,691730157512,2594213087036,2011695415461,2039613489509,1218305065509,2276873471653,2128194308261,2197991197029,1148207237669,2284926537381,2012230975653,788540686885,2036925726885,804609327653,1956168601765,2366744301925]
def couponsP1V24:Array (Nat):=#[2352407908901,2134505690789,1586168071002,1616962127546,1833754954025,2188424252009,1954549612841,904517404201,1917896360233,1473020691049,959831868649,1344116098601,1475144843726,1255846708622,2575976387022,623217759630,2588793696718,410080834958,2492746185166,1739033427342]
def couponsP1V25:Array (Nat):=#[1476831478222,1505299793294,2303254346190,2268844801422,1477367300558,1476282286542,1257057551758,2324375056846,1132179010958,561364388137,2283991255657,2411108027625,747006643753,789576206953,2228645580329,1422727053609,957798417641,0xf282f00629,1470874518121,2350751682857]
def couponsP1V26:Array (Nat):=#[2462465004137,2455553053929,1587663079589,1870604274213,2012767846565,1789006447432,1399527573160,1539988522952,1434834698504,1401650414120,1412898751304,1401687377288,1433635389704,1790857446216,1401140020904,1540525393864,467400952072,2514419486088,2316476123688,1474320400846]
def couponsP1V27:Array (Nat):=#[1255255049614,2600672186830,1431388291336,1788538520392,1395378357640,1753740476680,1754089128200,1761025333512,1260950526504,1184181132104,2050868518280,2092726886056,1950498561992,1292033204488,1929392562728,2193810137928,1332965680520,1332210182088,2369525649672,2515078222376]
def couponsP1V28:Array (Nat):=#[1682409788232,1119282796200,2075248826312,1366568222885,2179736813925,1995694948901,2203875821221,174911148527,2483809440751,2622123694063,1665961296879,2611882493935,2088678982127,2431184536559,2613206583279,2088152072687,2626394785775,2627163654127,558766545391,2662785146863]
def couponsP1V29:Array (Nat):=#[1586685805336,1219773859384,1552728457513,1479339410025,1409289553449,1425187012905,1471951143529,0xf2d6a40629,1886952637033,0xfe19604629,2274976072571,1682458281723,545746686216,517832020520,1159260377928,2333802861960,2265065559720,2521145907144,1869294339464,1682466145147]
def couponsP1V30:Array (Nat):=#[2274727560955,1160880861976,2366044386872,449471859183,2645168770031,2385909657897,719964615913,2417018811945,1423344402729,1660006696489,1598375629287,1177081648103,1869942133991,2142114977511,2017585567719,1500018901223,1819557757415,1465141429479,1722281887463,1465904007143]
def couponsP1V31:Array (Nat):=#[1846046136551,2199125531111,2054324001767,1954752798439,0xf9faf49fe7,1901360619751,1374788297703,2169192621287,985602238183,2239521662951,1539210477799,1810044814311,1657769822183,1511516801255,1409177881063,1893405035495,1771371236583,0xeffa780ee7,2124302258151,1538442959079]
def couponsP1V32:Array (Nat):=#[1302361841639,1569274462439,1657762219751,1605244291047,1942492063975,1202453261287,2117439106279,1783392153319,1745812500455,1374190874855,2263550046695,2258868941799,1847814305511,1236865431527,911414702311,1891782670311,763859089895,1788178643943,2235437202663,2381464780519]
def couponsP1V33:Array (Nat):=#[1531072528359,1500591423719,1810579850215,1466428556519,1722818758375,1510756845543,1598970685671,2084243794407,1551813340135,2238757498599,1770706726887,2352899428583,826136072679,2269751546855,2538231043303,790729332711,1368926237927,1458046285543,1621778760167,1470336336871]
def couponsP1V34:Array (Nat):=#[1469857924327,1470393485031,2368931908591,2610291560431,2055942439407,2647563437039,2451804260335,1799756800264,1871150932808,1929519654280,1405535217320,1392296419592,1333195530792,1871684920136,1930056525192,1406605813416,1330608957384,231228582911,597561454591,1225142166527]
def couponsP1V35:Array (Nat):=#[131443058687,790857790463,201034053631,0xea20542bff,122318237695,444043113471,371658602495,685280331775,444576314367,48230053887,2446659163135,2185834642431,91130430463,1996127733759,2630918628351,35888326655,1430776447240,1394812389320,1891965112584,1335895823176]
def couponsP1V36:Array (Nat):=#[1908604441992,1998237767336,1913429727176,1832376717576,1550860276264,1554686793096,1891400275624,1889806440392,1755887173896,1838479050696,1869757022760,1839552792520,2522894832233,2515473274089,1647658402089,1237721023721,1334466150697,2175654003305,1489722246377,0xf2196d8629]
def couponsP1V37:Array (Nat):=#[988184883497,1523147368877,1532470782829,2238235832045,2258217484905,2034109269225,695631610483,1410031945257,1961564572265,1316787326505,1326773437208,0xf3af5c0638,429653772783,2624270914543,2487234090991,511258194415,2639262970863,203048169967,0xf34eb533ef,2656981563375]
def couponsP1V38:Array (Nat):=#[261864634863,2471461469167,2597965086703,609591755775,358001149951,79176139775,80636282879,733598712831,135202342911,2135368777727,940501152569,2154207426169,0xf0ccb402b5,1577867019637,452358845109,2461604787573,2281709802869,2293528636789,466768687797,2573775992181]
def couponsP1V39:Array (Nat):=#[1131498963637,1687228515701,734539049653,2182943632757,0xf113fc02b5,1579047716213,448084626101,2462692199797,711697412789,2214951695733,362727090869,2544877972853,1106804212405,1780408386933,773437524661,2140833058165,2254529367413,2065111561589,411244696245,2496829068661]
def couponsP1V40:Array (Nat):=#[565670867637,2407211496821,1167583350313,2393371324713,438999462505,720500962537,2174975751721,2247371548969,797810912489,1923183308329,1423856894249,1427307233577,1425693212969,1343042618921,2124937442303,453009348137,2016204600295,1368390153959,2016204601319,1926348706023]
def couponsP1V41:Array (Nat):=#[2017585828839,0xf8cdf894e7,0xf8b06097e7,1501249405159,1620386775527,1466836976615,1467273971431,1731208954087,1499909079527,972673270759,2244562666727,2244025796583,1891401774823,1368398542823,1820094628327,1582063944935,1469321053927,1469329442791,1848350651623,0xf8b06493e7]
def couponsP1V42:Array (Nat):=#[1466836977639,2243816604647,972728846311,1368343491559,1581478839271,2260382036455,1813705392615,1765790712807,1580244141287,1579712776167,1513127149799,1814239379943,1767633322983,1580781012199,1723355629287,1580781012967,2132070930919,2126112398311,0xfa1a5c9ce7,994629742823]
def couponsP1V43:Array (Nat):=#[2181567443431,1818767225831,1751715247335,1590654498535,1751187290087,1579713037287,1765790713831,1580781011943,1767633324007,0xf9f7a49be7,2126112399335,1751131976679,1818830927847,1622314320359,1469272818663,1157122765064,973609907016,2167991448968,1937037342376,2484101724104]
def couponsP1V44:Array (Nat):=#[2452721504520,2283165979464,769791366536,1637719081800,2200740169096,1336815781544,2302102603720,1840777265992,78488798207,2434405762737,107047946669,0xf59ac20b6d,1577231191789,12202541914,1617497425594,172187290623,1505928515583,1681496211885,86155461485,1789406482861]
def couponsP1V45:Array (Nat):=#[131785560941,2644630050541,223880676351,358533826559,256487283711,591002689535,12353274747,2660446507899,1411154969128,1488898753352,1480258749832,1839225112232,635376763441,2427220668968,2432587805512,2493234034056,498895960008,0xea005c2bff,239594385407,791353242623]
def couponsP1V46:Array (Nat):=#[47628433407,1393183687208,1410409956168,1394275779976,1396098991784,1465031066477]
def couponsP2V0:Array (Array (Nat)):=#[couponsP1V0,couponsP1V1,couponsP1V2,couponsP1V3,couponsP1V4,couponsP1V5,couponsP1V6,couponsP1V7,couponsP1V8,couponsP1V9,couponsP1V10,couponsP1V11,couponsP1V12,couponsP1V13,couponsP1V14,couponsP1V15,couponsP1V16,couponsP1V17,couponsP1V18,couponsP1V19]
def couponsP2V1:Array (Array (Nat)):=#[couponsP1V20,couponsP1V21,couponsP1V22,couponsP1V23,couponsP1V24,couponsP1V25,couponsP1V26,couponsP1V27,couponsP1V28,couponsP1V29,couponsP1V30,couponsP1V31,couponsP1V32,couponsP1V33,couponsP1V34,couponsP1V35,couponsP1V36,couponsP1V37,couponsP1V38,couponsP1V39]
def couponsP2V2:Array (Array (Nat)):=#[couponsP1V40,couponsP1V41,couponsP1V42,couponsP1V43,couponsP1V44,couponsP1V45,couponsP1V46]
def couponsP3V0:Array (Array (Array (Nat))):=#[couponsP2V0,couponsP2V1,couponsP2V2]
def coupons (i:Nat):Nat:=((((((couponsP3V0[(i/400)%20]?).getD #[])[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def forestP1V0:Array (Nat):=#[804,66072,201458688,335807488,201720832,537330712,671679488,3223983686,3760215366,4296542278,4832887110,721408,5910842838,6442980822,873202700,1007551504,8060424158,1141900384,0x541404c120800,1650812388948]
def forestP1V1:Array (Nat):=#[10210058022,1857172342276,11284796870,11820301726,2063532295752,2149516364,2407465551444,2485388468,14509235750,15045566246,15581856550,2619737272,16658746782,17191947598,2754085888,2754216960,18808327502,2955609112,3089957888,3224306688]
def forestP1V2:Array (Nat):=#[3358655488,21495287766,22031630550,22567998790,3645625271892,3851985225224,24182299846,3896050696,25257069982,4030399492,26332085838,4164748372,4299097192,27944163014,4433445888,4567794688,4702143488,4702274560,30631091794,31167388754]
def forestP1V3:Array (Nat):=#[31703697234,5282745958270976,5172364344,33317982422,5239473208,34392770886,5373887488,5508236408,5642585212,36542353366,37078696150,5571308,5636844,5911282688,6045631532,39766741498,6179980288,6314329132,41378926074,41904247290]
def forestP1V4:Array (Nat):=#[42452123986,6448677936,6513951744,6650201088,44603281402,45139624698,6784549936,6849758208,46752858874,47289244754,47823456594,6986073236,7120421888,7254770688,7389119556,50514664654,51050973390,7523468312,7657817096,52664359598]
def forestP1V5:Array (Nat):=#[7537152,7602688,7668500,7993689312,3920641918472,55888596382,8460690851464,8396735556,8531084356,8942197409368,9148557362948,59112953454,9286130534148,60187965918,60723056094,61259386846,61795729630,9492490618368,9492692141568,9836423874136]
def forestP1V6:Array (Nat):=#[63949749870,64485951854,9973996914176,9874572424,66099313006,10008921156,10143270140,67711291358,68247623134,68782915806,10277618688,10411967696,10546316312,10680665116,10815014016,10949362700,11083711508,11218060420,11352409224,11486758028]
def forestP1V7:Array (Nat):=#[11621106832,75234931446,75771262198,76307583222,76843926262,77380225526,77916564982,78452896246,0x2c4b02bcae0800,0x2d4b42ccb208bc,80071460550,3837133832,81146170782,12360025088,82221186638,12124672,12190208,12255744,84370595830,84906870518]
def forestP1V8:Array (Nat):=#[0xbe2f4bc06c0,0x308c1300bf08b0,0x318c5310c30800,87057500486,87593849046,0xc8130c70638,0x330cb328c908cc,89207214150,89743465518,13837861888,13972210784,91356759730,0xd3348d10648,0xd6354d40600,14509606140,93506326602,94042672458,14643954844,14778303564,0xdf378dd0600]
def forestP1V9:Array (Nat):=#[96193385546,96729625162,14979957760,14746112,15248524424,98880366486,99416666774,99952920726,100487148182,14942720,0xe7398e50634,0xea3a4e80638,102642142102,0xdf3b0eb0600,15987442748,104254345186,104790499042,15663616,15729212,0x3d0f33c8f10834]
def forestP1V10:Array (Nat):=#[0x3e0f73d8f50800,107478546198,0x3f0fb3e8f90870,108553346094,0xff3f8fd0674,109628231750,110090520902,17263756308,17884462057064,0x93249050688,17666802936,112852473310,113388818398,17801151644,17433128,18002674688,18137023488,116076842974,116613430894,117149537646]
def forestP1V11:Array (Nat):=#[18271372532,18916261824088,18607244456,119301232070,18741593120,120376245838,120911435342,18800444416,18943116288,19077465196,123062981998,19211813896,19346162696,19480511488,5282760588003328,0x49d264952408b0,107497420566,109645533254,127361091910,19950732288]
def forestP1V12:Array (Nat):=#[20085081116,20219429924,20353778688,130049320038,20488127608,20622476288,131661505638,20185672,20823999512,20958348288,133810976870,20513356,21159871588,21294220376,21428569252,136497926758,21562917888,21697266696,138110049894,21831615556]
def forestP1V13:Array (Nat):=#[21365416,22033138696,22167487544,140797019750,141333655502,141869992654,142406193358,142941456078,143476717518,144013050830,144549369294,145084653774,145620994254,146156290510,6849627136,147130943058,6061491244,148320555002,22369010688,22503359488]
def forestP1V14:Array (Nat):=#[22637708288,23299615753736,22906405888,0x56d5a5655855d560c00,0x5856057d5e5755c0c48,0x59d665956458d620c18,153157270818,0x16c5ad6a5a5680a00,0x5c9715c16f5b96d0ce0,154769452066,0x1775d9755d1730a00,0x5ad795e1680800,0x5fd7e5f57c5ed7a0ce4,156919032866,157455348514,0x177605755d1800a00,158531159730,159065331122,159600612786,160135907762]
def forestP1V15:Array (Nat):=#[25996428288,26130777152,161755658750,0x18a6258861d860a00,26600997888,26735346696,163905033598,0x649916418f0800,0x65995651930868,165517199686,27407090688,0x6644a48c480800,27608613988,27742962712,27808367616,161763005694,27944485888,28078834824,170353988734,28213183608]
def forestP1V16:Array (Nat):=#[29096686192136,28549055620,172503359230,29440619448088,28884927772,29234796889732,174652940030,175189490046,175725744254,176260931454,29153625372,30059699308072,172509126398,30059833525800,30334845912584,179489496830,29690627112,30609992517120,30816352470536,181639077118]
def forestP1V17:Array (Nat):=#[182175402494,182711974270,183247179902,183782891390,184319263550,30132470784,0x1c5711c3709800a00,29754016,0x1c571dc35d1800a00,0x1cc72dca725c80a00,0x741cf739cd0844,188087815674,30475040,0x755d474dd20800,0x765d875dd60804,0x665db311da0800,190774785046,191311253574,0x755dd74ddc0800,0x785e077dde0808]
def forestP1V18:Array (Nat):=#[32445170688,32579519492,33485073286688,0x7adea7a5e80800,195073935814,195610415182,33116914688,33251263528,197223615410,33385612408,33519961116,33654309888,199373199538,199909443642,200445789498,33788658716,13857457152,202060098482,33990181888,34124530776]
def forestP1V19:Array (Nat):=#[203672485298,0x801ff7f9fd0864,0x809ff805fd0864,35562631398912,1477872584192,22716810248,206896701222,207432983334,207969323462,208505802830,34997798152,209583623582,0x7660b75e0a0804,0x754f73da0c0800,190795354182,211712738838,0x83e0e5e60d5d1680c00,0x84e12846100800,0x85e165da1561a140c00,213882938914]
def forestP1V20:Array (Nat):=#[214419271970,0x1d0865ce736180a44,215494970874,36933398562372,216569876550,36274111488,33254343720,218181948850,0x56d5a8821f55e1e0c00,0x605c35d2210800,219794140082,0x85e1661a220800,220868903674,0x8a22789a25892230d0c,0x22d8b22b8aa290b10,222481108658,0x2328c6308be2e0a08,223555879674,224091312198,0x8da358d2330820]
def forestP1V21:Array (Nat):=#[142404585166,225617967054,226154300366,226690618830,227225903310,227762243790,228297540046,39139537258024,38356517888,39483470513664,230542040958,39620708337152,39689628943872,232154226558,38893913196,233229014526,233764296190,234299591166,39028261888,0x9220491e460800]
def forestP1V22:Array (Nat):=#[0x92cb092a490800,236453458982,40494533707296,237528173982,40350156064256,238603189838,39700005888,0x9565494e52946500cc8,0x1c5959c35d1800a00,240752549554,40304575488,40438924312,40573273124,41753430001176,41884829353472,206396457414,206933924902,245050688294,245550818086,120499228062]
def forestP1V23:Array (Nat):=#[0x2669966498e620a48,0x26b9aa699a2670a00,0x2709be6e9b66c0a4c,0x2759d2739ca710a50,248813729310,249349801502,0x9e26a9a6779a2760c00,0x9fa7d9f27b9ea790c04,0x2809be6e9b67f0a4c,251500648990,252036777246,252573350398,253107396350,0xa0e829a6779a2810c00,0x288a1e86a16840a54,0x28da328ba2a890a58,255262286366,255798543134,0x28fa328ba2a8e0a58,0x294a4e92a46900a5c]
def forestP1V24:Array (Nat):=#[257411800318,257948123646,258482372830,0xa6698a5e969a2950c00,0x29ea769ca6e9a0a34,0x2a3a8aa1a829f0a08,260636307486,261172529182,0xa36a5a928ba2a8e0c58,262248335614,0xaa6a8a9ea60800,263323123934,263856344478,46981210375716,47187575440896,265472728830,0xacab1ac2af08b0,0xae2b7adab5ad2b30cb0,267085048866,46887666708]
def forestP1V25:Array (Nat):=#[47022015728,47156364312,47290713108,269772101630,47425061912,47471854592,47626585112,271921674750,272457930238,46531080,46596828,47895282688,48029631536,275145820414,275682392446,276218646654,276754879870,277289112958,277824408190,0xb355a8821f70acc0c00]
def forestP1V26:Array (Nat):=#[0x83d8170dc20800,279445007282,0x2d2b46d0b3ece0a48,279446580146,0x2d7b5ad5b52d30ae8,0x20f715c370ad80a00,282131990818,282668330274,283204134690,0xb65c570dc20800,284281556474,0xb6e12b69c80800,49238770696,41899534452224,0xb8ee2b86e008c0,286968514086,0x44d12446e40858,287994546374,288580174278,289115607118]
def forestP1V27:Array (Nat):=#[51108414555700,50044863520,19980223488,50142381056,50313561092,50447909888,40583037988,50649433128,293954650238,50783782008,52209000973976,52415360927388,296104330814,51321177088,163498688894,51455525888,51589874688,298791229310,50397916,299866019326]
def forestP1V28:Array (Nat):=#[51791397976,142027795150,301319983310,301855246030,302390507470,302926840782,303463159246,303998443726,304534784206,305070080462,51925746688,52060095512,306852335446,50856520,50922196,52328793208,52463141888,309539316822,52597490740,52731839488]
def forestP1V29:Array (Nat):=#[311151392854,52866188388,53000537176,53134885908,313300973142,53269234688,53403583492,314913071958,52167172,52232920,53672281096,53806629944,317600040534,318136683438,318672935854,319209214126,319744476846,320279738030,320816043438,321351321774]
def forestP1V30:Array (Nat):=#[321886619054,322422965166,322959311278,35218698143332,53853094916,324586198982,0xc9b25c93230818,55648333530676,1477924488704,33774132463104,0xcb4b02e32c0800,327810819366,328346967846,328883248678,329419588390,329839018438,330492940366,50014323744,331572333982,47163769880]
def forestP1V31:Array (Nat):=#[56041371338504,33516399494688,333721916870,0x332cc6a4cc28a0a58,0xcda65cd73498b330c48,0xceb39ce3370800,0x33fcfb3dcf33b0a20,336408983838,336945272094,0xd0740a9330a2a8e0c58,0xd1744d0f420800,338558457310,339094798558,339629069822,0xd0731d1b30a2a8e0c58,340708260254,0x99a65cd74798b330c48,0xd233ace3370800,0x34acfb49cf33b0a20,342857726238]
def forestP1V32:Array (Nat):=#[343394014494,0xccb40a934ba2a8e0c58,0xd12a8d33420800,345007199710,345543540958,0xccb31d1b4ba2a8e0c58,346619607454,0xd16a8d33420800,347694192126,348225295742,0x332cc6a4cc34d0a58,0xd466ad434fd3a760c00,0xd5f56d5754d4f520c00,0x9c26fd6b59d627f0c4c,350918760990,351454889246,0xd835fd7b5dd735b0cb8,352530727134,353064998398,0xd0731d1b30d368e0c58]
def forestP1V33:Array (Nat):=#[354143140254,0xd8a6ad4361d3a760c00,0xd9356d5763d4f520c00,0xd9a6fd6b65d627f0c4c,356292712990,356828841246,0xda35fd7b67d735b0cb8,357904679134,0xccb31d1b4bd368e0c58,358979697054,0xd16a8dab690800,360054281726,360586433918,361117615678,0x36fdbb6ddb36b0a18,0x231dcb718bf700a08,362741394722,0xddb75dd3730900,0x1c5607775d1800a00,364353525170]
def forestP1V34:Array (Nat):=#[364889770162,0x2d9717775d1800a00,365965607162,51463586816,271477921278,298858861950,18158060544,368412987614,59681670144,61357625575172,60053849088,60188198084,9543610336768,61976705435144,372414349534,60658418688,60792767660,373821584510,374563411326,18984076288]
def forestP1V35:Array (Nat):=#[59441672,376176115822,0x5df8fe3b8de31800c00,59719549952,0xe5393e4b910818,61666034708,61800383512,379400632318,0xb379ce6f9ae65560c00,0x15be739be6b990a00,18851103744]
def forestP2V0:Array (Array (Nat)):=#[forestP1V0,forestP1V1,forestP1V2,forestP1V3,forestP1V4,forestP1V5,forestP1V6,forestP1V7,forestP1V8,forestP1V9,forestP1V10,forestP1V11,forestP1V12,forestP1V13,forestP1V14,forestP1V15,forestP1V16,forestP1V17,forestP1V18,forestP1V19]
def forestP2V1:Array (Array (Nat)):=#[forestP1V20,forestP1V21,forestP1V22,forestP1V23,forestP1V24,forestP1V25,forestP1V26,forestP1V27,forestP1V28,forestP1V29,forestP1V30,forestP1V31,forestP1V32,forestP1V33,forestP1V34,forestP1V35]
def forestP3V0:Array (Array (Array (Nat))):=#[forestP2V0,forestP2V1]
def forest (i:Nat):Nat:=((((((forestP3V0[(i/400)%20]?).getD #[])[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def aliasesP1V0:Array (Nat):=#[0,0,0,0,0,0xc00000b0000000a0000000000000000000000000000090800070000000000000000000000060500000000040000000000030201,0,0x18000000000000000000000000000000000000000000001716151413120000000011000000001000000000000f0e0d,0x2524000023000000000022212000000000001f00000000001e000000000000000000000000000000000000000000000000001d1c000000000000000000001b0000001a0019,0x39000000003800000000370000000000000036353433000032000000000000000000000000000000003130002f2e002d2c000000002b000000002a0029000000282726,0,0,0,0x4400434200000000000000000041000000000000000000000000000000000040000000000000003f0000003e000000003d0000003c000000000000000000003b003a,0x4b0000000000000000004a000000000049004800000000000000000000004700004600000000000045,0x575600000000000000000000550000000000000000000000000000000000000054530000000052000051000050000000000000000000000000000000004f4e0000000000004d004c,0x59000000000000000000000000000058,0x5c5b000000005a,0x650000000000000000000000000000000000000000000000640000000063000000000000000000000000000062610000605f5e0000000000000000000000005d,0x6700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066]
def aliasesP1V1:Array (Nat):=#[0x6a690000000000000000000068,0x7800000000000000000000000000007776000000000000000000000000000000000000000000007500000000740000730000007200000071700000000000006f6e00006d6c6b,0,0,0x7d000000000000000000007c000000007b00000000000000000000000000007a000000000079,0x8a8900000000000000000000880000000087000086000085848300008200000000810000800000007f007e,0x8f8e000000008d00000000000000000000000000000000008c0000000000008b,0x97000000000000000000000096000000000000000000000000000000009500000094009392910090,0x98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0xa1a09f9e9d0000000000000000000000000000000000000000000000009c009b009a000099,0xac00000000ab0000000000aa0000000000a90000000000000000a80000000000000000000000000000000000a7000000a60000000000a5a40000a300a2]
def aliasesP2V0:Array (Array (Nat)):=#[aliasesP1V0,aliasesP1V1]
def aliases (i:Nat):Nat:=((((aliasesP2V0[(i/20)%20]?).getD #[])[(i/1)%20]?).getD 0)
def basis (d a:Nat)(i:Cell):Claim:=
 let j:=digit (aliases (d-1)) (a*8) 8
 let z:=basePay (j-1)
 recorded (digit z (12+13*((i.val+1)/d-1)) 13)
def grant (n:Nat):Coupon:=
 let z:=coupons n
 ⟨cell (digit z 5 6),chairMasks (digit z 18 11),recorded (digit z 29 13)⟩
def actual (d:Nat):Catalog:=⟨angles,basis d,grant⟩
def decode : Nat → Nat → Tree
 | 0,_=>.empty 0
 | fuel+1,n=>
  let z:=forest n
  if z%4=0 then .fee ⟨digit z 2 7,(List.range (digit z 9 7)).map (fun i=>digit z (16+10*i) 10)⟩
  else if z%4=1 then .empty (cell (digit z 2 6))
  else .split (cell (digit z 2 6)) (chairMasks (digit z 8 11)) (decode fuel (digit z 19 10)) (decode fuel (digit z 29 10))
end Room2
end Grid.Sheet.Corner.FiveClaims.OriginalCashRegister
end
section
namespace Grid.Sheet.Corner.BitProgram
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
end Grid.Sheet.Corner.BitProgram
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
namespace Grid.Sheet.Corner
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
def good (b:Tariff)(t:ActualTicket):Bool:=t.support.all (dividend b t.site) && (List.finRange 64).all (checkedRow b t) &&
 decide ((∑i,b.rent i)+(∑s,b.chair s)<(b.den*64)*550472+(∑i,pay t.row i)+(∑s,pay t.col s)+(∑d∈Icc 1 32,money b t.support d))
end Grid.Sheet.Corner
end
section
open Finset
namespace Grid.Sheet.Corner
open Grid
end Grid.Sheet.Corner
end
section
namespace Grid.Sheet.Corner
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
end Grid.Sheet.Corner
end
section
open Finset
namespace Grid.Sheet.Corner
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
end Grid.Sheet.Corner
end
section
open Finset
namespace Grid.Sheet.Corner.CompactInvoice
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
end Grid.Sheet.Corner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.Corner.CompactInvoice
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
end Grid.Sheet.Corner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.Corner
open Grid
theorem financialConstructor (k:Int)(w:Del8.Wage)(r c:Cell→Int)(income:Nat→Int)(fare:Cell→Cell→Int)(domain:Cell→List Cell)(menu:Nat→Cell→Nat)
 (pos:0<k*64)(noLoss:∀i s,0≤fare i s)
 (numbers:∀i s,s∈domain i → fare i s=r i+c s-quickPay k w i s)
 (donors:∀q:Board,(∀i,q i∈domain i)→∀d∈Icc 1 32,income d≤realBill q (w d) (rows domain d) (k*weight d)):
 Grounded (Tariff.mk k w r c income fare domain menu):=by
   exact ⟨pos,noLoss,numbers,donors⟩
end Grid.Sheet.Corner
end
section
namespace Grid.Sheet.Corner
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
end Grid.Sheet.Corner
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
def actualPhysicalRowsOnly : Array (List Cell) := #[[0],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,55,58,61],[1,2,5,6,8,15,16,23,40,47,55,58,61,62],[1,2,5,6,8,15,16,40,47,55,58,61,62],[1,2,5,6,15,23,47,55],[1,6,8,15,55,62],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[2,3,4,5,9,14,23,31,39,47,54],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[2,5,6,8,15,16,23,40,47,55,58,61,62],[2,5,9,14,16,23,40,47,49,54,58,61],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,23,24,31,39,54,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[5,15,23,40,47,58,61],[6,15,55,62],[7],[9,16,24,32,40,49,54,58,59,60,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[18,19,20,21,26,29,34,37,42,43,44,45],[19,20,26,27,28],[20,26,27,28,29],[26,27,28,29,34],[27,28,29,34,35],[28,29,34,35,36],[29,34,35,36,37],[34,35,36,37,43],[35,36,37,43,44],[48],[56],[57],[63]]
def pr (bits origin code:Nat) (vs:Array Int) (n:Nat) : Int := vs[((code >>> (bits*(n-origin))) % 2^bits)]?.getD 0
def slash (s:Cell):Nat:=s.val/8+s.val%8
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom2
def den:Int := 1
def actualRowSlots : Array Nat := #[32,31,29,26,29,15,28,20,18,20,29,13,29,14,8,25,29,1,29,22,9,20,29,42,16,7,12,4,26,43,26,2,15,27,20,40,33,17,15,23,34,41,35,8,3,26,36,24,30,10,15,8,37,6,20,6,19,21,38,0,39,21,5,11]
def possible (i : Cell) : List Cell := (actualPhysicalRowsOnly[actualRowSlots[i.val]?.getD 0]?).getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-37)*Del8.x s+129*Del8.y s
  | 5 | 11 | 13 => 13*Del8.x s+27*Del8.y s
  | 6 => (-856)*Del8.x s+31*Del8.y s
  | 7 => 13*Del8.x s+13*Del8.y s
  | 8 => 64*Del8.x s+(-90)*Del8.y s
  | 9 => 144*Del8.x s+27*Del8.y s
  | 10 => (match i.val with | 9 => (pr 4 0 0x81BCACC3425CCBCC967 #[-365,-1054,-963,-451,-178,-50,-25,0,132,1024,1536,2048,4096] ((possible i).idxOf s)) | 19 => (pr 3 0 48293 #[-944,-911,0,1154,2048,2560,5008] ((possible i).idxOf s)) | 39 => (pr 2 0 8199 #[-3156,-4335,-2206,0] (s.val/8)) | 49 => (pr 4 0 0x78271677773485877 #[-3636,-3136,-2843,-1773,-1536,-1091,-860,0,2048] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 4 0 0x986A5C2D4BA173 #[-2827,-43214,-37376,-34551,-33114,-21992,-21231,-16143,-9210,-3186,0,4096,6144,8192] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 71910965811284 #[-952,-32768,-5792,-4096,0,3072,4955,8192,16384,32768] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 3 0 80480 #[0,-5907,-950,4864,35328,35840] ((possible i).idxOf s)) | _ => (pr 4 0 160819591268 #[-21931,-22093,-17042,-16166,-6156,-5424,-3852,-3120,0,5120] ((possible i).idxOf s)))
  | 15 => (match i.val with | 14 => (pr 4 0 0x43D9EFB7182F07AC65C #[1024,-932,-916,-899,-679,-181,-4,0,256,293,1051,1948,2048,2474,2480,3072] ((possible i).idxOf s)) | 44 => (pr 4 0 0x7639597241984 #[-758,-2180,-1652,-608,0,128,300,512,1536,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 0xA64B29181357 #[16437,0,288,794,6812,11537,11828,16832,25088,27912,33940,34446] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 0x7A54B2918136 #[20736,0,324,830,6912,12480,18333,23233,25600,28564,33976,34482] ((possible i).idxOf s)) | _ => (pr 4 0 225243924018 #[-1712,-5734,-56,0,1024,2963,3072,3296,4112,6537] ((possible i).idxOf s)))
  | 17 => (match i.val with | 33 => (pr 4 0 0xB96D3C5B4A18872 #[140,-180,-153,-101,-87,-37,-22,0,36,112,138,144,191,192] ((possible i).idxOf s)) | 50 => (pr 4 0 0x80004073880080006105002000 #[0,-320,-293,-242,-162,-105,-2,52,2048] ((possible i).idxOf s)) | _ => (pr 4 0 0xCA972095B083B6841CB #[1536,-166,-88,-78,-43,-36,-10,-4,0,16,32,1280,1408] ((possible i).idxOf s)))
  | 18 => (match i.val with | 35 => 0 | 53 => (pr 3 0 21596 #[10240,-2816,-1536,-2,0,11994] ((possible i).idxOf s)) | _ => (pr 4 0 0xB98A7B999629539914 #[1024,-8236,-7991,-7954,-7535,-7424,-6452,-5768,-3498,0,687,4096] ((possible i).idxOf s)))
  | 19 => (match i.val with | 37 => (pr 4 0 0x7A94830CE00BD0615002000 #[0,-2197,-2139,-2048,-1971,-1924,-1812,-1808,-1754,-114,-101,-73,-56,-16,-5] ((possible i).idxOf s)) | 56 => (pr 4 0 0x1000A9BC4BC3A7008265 #[0,-818,-680,-402,-352,-270,-241,-178,-116,-98,128,256,4096] ((possible i).idxOf s)) | _ => (pr 5 0 0x194C5952E810ED7851188CA2 #[-1935,-2189,-2183,-2166,-2087,-2046,-2044,-1981,-1942,-1909,-1863,-284,-281,-254,-243,-29,-26,0] ((possible i).idxOf s)))
  | 20 => (match i.val with | 39 => (pr 2 0 57348 #[-7773,-1141,-1024,0] (s.val/8)) | 59 => 0 | _ => (pr 3 0 13074 #[0,-7195,-6656,-1141,-1030] ((possible i).idxOf s)))
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 34431094809 #[1024,0,557,12288,13312,13824] (slash s)) | _ => (pr 4 0 311442089841 #[-2619,-4230,-3813,-3246,-2891,-2588,-1091,0,558] ((possible i).idxOf s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0xAA57C629A8A41BB3773 #[132,-314,-102,0,157,160,512,2560,2718,2768,3072,3584,4096] ((possible i).idxOf s)) | _ => (pr 4 0 0x61FFAFD8472FCBEF935 #[-3060,-3682,-3270,-3232,-3229,-3203,-3069,-2861,-2756,-2632,-2528,-2226,-255,-12,-2,0] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 4 0 0x6500870626108700430 #[512,-40,-18,-16,0,32,64,6144,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0x465408300710442400 #[6144,-17,-9,-1,0,24,40,42,64] ((possible i).idxOf s)))
  | 25 => (match i.val with | 49 => (pr 4 0 0x98599199996394792 #[-902,-3593,-3545,-3185,-2325,-1915,-1492,-256,-128,0] ((possible i).idxOf s)) | _ => (pr 4 0 0x87757307700760914772000 #[4096,-1648,-959,-733,-469,-269,-30,0,330,378] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 4 0 0x9968A72999951AA3994 #[-3313,-3759,-3547,-3445,-3437,-3288,-3283,-2715,-22,0,1024] ((possible i).idxOf s)) | _ => (pr 4 0 0x7601BB9CBB0A4820B909BB90350 #[4096,-1067,-638,-428,-425,-399,-265,-256,-57,0,48,2048,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => (pr 3 0 10060 #[1024,-143,0,2048,2070,4096] ((possible i).idxOf s)) | _ => (pr 4 0 0x948652B173A #[-1008,-58034,-35636,-34221,-2853,-1554,-1114,-783,-641,-272,-36,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 3 0 8971 #[1848,-37888,-4096,0,6144] ((possible i).idxOf s)) | _ => (pr 4 0 0x694397181256 #[1848,-57344,-32768,-5120,-4296,-1024,0,4096,6144,36864] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 5 0 0x34F5991037DA2A75209304B28898B #[-1479,-5620,-5606,-5541,-5501,-5424,-5373,-5329,-5302,-1825,-1786,-1745,-1719,-1530,-1307,-1281,-26,0,22,110,131,132,160] ((possible i).idxOf s)) | _ => (pr 4 0 0xB900420C6A503100870 #[8192,-364,-277,-180,-101,-26,-1,0,20,108,130,132,160] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 5 0 0x30D4914E3756096CDE8304918096A #[-4807,-7031,-7004,-6976,-6897,-6882,-6791,-6751,-5153,-5114,-5073,-5047,-4858,-4635,-4609,-26,0,22,110,131,132,160] ((possible i).idxOf s)) | _ => (pr 4 0 0x75B099B8261099AB43B #[8704,-26,-1,0,20,108,130,132,160,1024,8192,8448] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 4 0 90675806292390 #[-16128,-33005,-32078,-27104,-22272,-20663,-15857,-7362,-2944,0,2320,3246] ((possible i).idxOf s)) | _ => (pr 4 0 43438017124965 #[-13903,-33006,-32078,-26488,-21408,-13120,-9097,-6746,-2652,0,2320,3246] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7770,28250,34650,62749,38558,123655,45506,123889,98217,149535,40862,295769,38558,165347,207164,230406,38506,319836,43489,344186,239149,139932,35972,425806,106596,149136,198273,372124,48886,1738121,55542,347667,114970,88853,143081,1273666,7770,99962,110618,491275,7770,1699775,7770,248747,361824,82152,7770,1825173,45506,282424,110472,252726,7770,493096,130295,523678,123785,102134,7770,2225139,7770,108790,411293,347703]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716615,485955,387947,387977,486865,714977,0,716827,388889,224340,150794,150817,224527,391453,715927,484895,224312,90352,33190,33190,90508,224630,487550,387813,150768,33190,422,422,33190,150925,388687,387865,150794,33190,422,422,33216,150954,388714,485070,224390,90430,33190,33190,90586,224684,488337,0,390471,224470,150904,150928,224632,388529,718689,0,789929,485755,388263,388341,486661,718595,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-1376,742,0,597,-4092,1240,12800,0,2120,2341,45403,1858,10669,-1848,16267,20525,-512,5656,2048,1905,-641,3824,1848,130,0,130,-29760]:Array Int)[i]?.getD 0
end PhysicalRoom2
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom2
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
end Grid.Sheet.Prices.PhysicalRoom2
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.ActualStandaloneFare
open Grid
def fares:Array Int:=#[0,1,2,3,4,5,6,9,13,15,16,17,18,20,21,23,24,25,26,27,29,30,31,36,41,42,43,48,50,51,52,53,56,59,64,68,71,78,80,81,82,85,88,89,90,92,94,95,103,104,107,109,112,113,114,115,116,126,127,134,136,137,150,152,154,162,172,181,189,193,203,205,210,216,219,230,233,240,243,245,257,260,262,274,276,281,286,289,297,303,314,317,321,330,337,354,358,365,372,376,379,403,404,428,442,453,454,456,476,495,522,523,576,599,617,619,625,657,661,662,677,678,686,700,720,725,741,743,746,755,757,758,769,781,811,824,831,866,884,895,898,910,928,932,933,937,940,956,975,993,1020,1024,1026,1041,1044,1047,1048,1056,1060,1062,1063,1067,1070,1079,1080,1083,1096,1100,1104,1108,1112,1119,1132,1133,1146,1156,1158,1159,1160,1161,1168,1179,1184,1185,1186,1188,1233,1242,1251,1270,1289,1310,1312,1313,1314,1318,1328,1333,1334,1335,1340,1343,1353,1354,1355,1360,1362,1368,1372,1380,1385,1390,1391,1409,1413,1428,1440,1443,1470,1527,1530,1547,1556,1559,1573,1601,1607,1610,1626,1630,1632,1634,1644,1646,1652,1660,1684,1698,1707,1740,1746,1754,1769,1774,1776,1797,1801,1810,1837,1838,1845,1857,1908,1912,1969,1972,1978,1986,2002,2021,2022,2032,2039,2052,2064,2077,2080,2082,2100,2111,2116,2119,2123,2126,2142,2156,2177,2178,2197,2221,2255,2256,2266,2278,2285,2327,2341,2345,2365,2415,2420,2422,2443,2506,2529,2545,2556,2569,2581,2592,2610,2614,2620,2628,2645,2695,2707,2711,2723,2730,2738,2754,2819,2879,2890,2912,2913,2919,2951,2967,2968,2992,2993,2996,3023,3026,3045,3046,3056,3073,3076,3095,3103,3106,3122,3124,3150,3188,3202,3208,3214,3226,3228,3229,3238,3250,3264,3266,3282,3347,3455,3457,3486,3556,3785,3811,3835,3865,3886,3914,3964,3969,3993,4000,4044,4064,4095,4099,4101,4115,4119,4141,4153,4165,4181,4204,4206,4258,4281,4282,4299,4311,4323,4338,4357,4374,4381,4382,4403,4405,4429,4471,4474,4493,4504,4523,4534,4554,4584,4611,4612,4614,4767,4839,4859,4865,4889,4984,5010,5031,5033,5047,5073,5080,5120,5141,5144,5153,5158,5165,5168,5171,5189,5198,5217,5228,5229,5248,5257,5278,5281,5303,5335,5336,5372,5385,5426,5430,5437,5485,5527,5537,5554,5603,5619,5649,5669,5728,5729,5769,5833,5859,5883,5921,5935,6006,6013,6017,6030,6031,6041,6054,6147,6189,6192,6221,6222,6241,6247,6252,6271,6272,6302,6311,6325,6329,6330,6347,6373,6376,6377,6402,6405,6455,6547,6561,6644,6844,6907,6944,6960,6993,7153,7160,7169,7249,7288,7408,7551,7775,7827,7855,7909,7913,7939,8010,8054,8088,8095,8143,8166,8176,8225,8244,8299,8303,8359,8371,8485,8649,8651,8666,8676,8690,8763,8824,8851,9034,9060,9067,9083,9125,9170,9191,9194,9201,9220,9263,9367,9743,9805,9939,10657,10709,10810,11219,11407,11508,11899,11923,12341,12357,12398,12526,12527,12548,12763,12961,13575,13599,13732,13988,14361,15541,15920,15958,15963,18557,18715,21019,21387,21519,22233,27653,29966,30984,37278,38694,41497,42494,42799,46761,59545]
def table:Array Nat:=#[0,0x80400001fb000000000004800000000000000000000000000000000000007f800001f9000000000000000000000000000000000000000000000,0x21685000000000000053c0000140000000021804800000008400000215000000000083c000000051c000013a000000000000212840000000000000000000000000000,0x8207e2521900000002056ec00001d1868000003000000000002e8000000000000000002b400001fc6bc00001c584400000007fc511b60c0000000000000000000000000,0x14552000000000000000002080060000000143000000003c534000014200000000415340000000000260ec06000000000000146528000000000000000000000000000,0x22789800000000021f826348d60b8b400001e900000000007a8007c62800000000008adeb6fa1e0000000000881aa000f100000000003c0000019c005ef7c0004e00000000000070600000000,0x180000000000000954f5400000000000155400000152000000001354000001560000000000095525580000000000000000f048000000000000000000000000000,0x200800000000002a0cc0000043488000003d00000000001300016400000000000000000174000000000000000020004f000000000016c000015c14c000005c2a400000000000a0880000000,0x2258900000000000000011144c0000000000560000000000148000012e00000000004d62a0013900000000005062c000a60000000000270000000031d5e580bf8c800000000022e8bc0000000,0x6f0080000000000c378800001802480000182000000000060000230000000000000000403540000000000000000000185000000000060000000bd60c00001800000000000000010000000000,0x102414000000000000000982900600000000ff25c00000b242c00000fe25c00000b842c0000000000a82c00600000000000010341c000000000000000000000000000,0x88e3a8f63e0000000236000000000090800004000000000000002435b400000000000000245774000000000000000000000000000000000024400000000000000000000000008a4000023f00000,0x14552000000000000000002080060000000143000000003c534000014200000000415340000000000260ec06000000000000146528000000000000000000000000000,0x238000000000000231000000000000000000000000000000000004a800000000000000000150000000000000002373e0000000000000000000000000000000008c0000000077c6a4dc0000000,0x4588927c0300000000000000000000044003c8000000000000000041b0000000000000000911280000000000000008b278000000000000000880015d0000000000008000000037c071208600000,0x7057252c2b000000021d00000000000000000000000000000000001000000000000000000050000000000000000009b0000000000000000013e0000000000000006b80000000000000000000000,0xdc39c00000000000005c000340000000000de048000001e3a800000db028000002e39000000000000a084000000000000000dd3a8000000000000000000000000000,0x286228cd9900000000000000000000000000000000000000000016b7b4000000000000002218700000000000000021b428000000000000000f40000000000000007d60600000155a56b00179c00,0xa4000000000000008d836414000000000035c00000b7030000001a35800000b90b8000000000cb12c4240000000000000000d8000000000000000000000000000,0xc00000000000000000000000000000000008000000000000000ab00000000000000000000000000000000000000000d8000000000000000004c00000000000000000000000510000000000000,0x13f0000000000000004c400000000000000000004000000000000000000000000000000000000047800000000000000000001890000000000584000000047404000fd00000,0x900000000000007f54800001523d80000155000000000055000000000000000000000020c40000000000000000b00159000000000057c000011e55c00001521a40000000000050000000000,0x9a258000000000000448020310100000000a2010000001a23400000990000000021228000000042019074fc000000000000090234000000000000000000000000000,0,0x17e5f00000000001860018a63071000000005f0000000000280006418800000000006397363d87000000000064571000000000000000400000000021d8b634be6980000000001735d40000000,0x7dc09001ee000000008f71c00001c7424006d9ca000000000071de6000000000000000000020c400000000000000044835cd00000000007e9e40013d72c00001c71d0000000080805001f200000,0x3e8000006100000000000000000000000005b8000000000000000e90000000000000000000000000000000000000000904000000000000000850024600000000000000000000900000011f00000,0x1648000007200000000000000000000000004c8000000000000000660000000000000000000000000000000000000000000000000000000001768f0000000000000000450023b8e4000012600400,0x5e0020096c000000017931400000ca5a00000000000000000000400000010000000000000000017731800000ce59800000005c003001670000000000000000000000000,0,0x3a402008ef00000000ed464000010c3ac000000000000000000040000001000000000000000000e845400001043e400000003d403000e30000000000000000000000000,0x80000000000000000000800000000000000001000000000000000000000000000000000000000000c000000000000000044ac00000000000000060000f300800000000b000,0x16a5a400000000016f001d27540076400000100000000000000005edd00000000000761635e9cf0000000000761620001b000000000000000001ec045d375c006500000000001635900000000,0x40e05001000000000100000000000000000000000000000008c000000c00000000000b40000001000000000000400000000000c058020000000000000000000000000,0x800000000002675000001da48c00001d600000000007800015c0000000000000000016800000000000000000001de000000000078c000015a78400001e329c0000000000000700000000,0,0,0x203800000000000000008d4344030000000000000000000000000828d000000000002cdf481ccd00000000002b9f30000400000000000900000000020b52bc188380000000001f87d80000000,0x1cc7240000000001ce001a76a4008100000010000000000000000771a400000000006b5c376da300000000006b5c20001b00000000000000000217045a86ac007a00000000001c37100000000,0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df000000000000000,0,0,0,0x671dc02000000006b000000000048c001c0000000000000000320440000000000000009d00000000000000000093000000000000000000000010e00000000002a800000000004d1b81200000,0x18c0000006000000f8000000000000000002380000000000000005e00000000000000000000000000000000000000002940000000000000007c00800000000000000006000022ec00000b400000,0x39820088da00000000ec56c00001a234c00000280000000000010000001f000000000000000000e5544000019d300000000036c07008c80000000000000000000000000,0,0,0x40180000000000000954f5400000000000155400000152000000001354000001560000000000095525580000000000000000f000000000000000000000000000000,0x3319b5308800000001a1000000000000000380000000000000000016c4000000000000001956c0000000000000001932540000000000000004200000000000000059400000001cd496580000000,0x1c8718000000000174001a0678007f400000000000000000000005fd4e0000000000661b95f59f000000000065db700000000000000000000002130019a660017940000000001bd6f00000000,0xa330400000000007200000000005240018000000000000000032188000000000000000ee160000000000000000e2000000000000000000000011800000000002f00000000000641d80c00000,0x4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x11400000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003840000000000000012700000000000000000c00,0x54000000000010440000011c494000010f00000000004800011c0000000000000003412c00000000000000034001170000000000490000015346c00001212d80000000000000940000000,0x300000000000000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d40000000000000000000065000000000000400,0x3906c0000000000ac140000002f464000004300000000000d40013984000000000000002125810000000000000000003a00000000000dc00001580fc000002732c0000000000030080000000,0x1ba6e000000000000032402000ca00000000cf000000000030400700000000000000001b36fc000000000000001b2000d20000000000308000000031401000c40000000000001b56d00000000,0x4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,0x4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1364cc000000000000208020007a000000008400000000001ec004f0000000000000001294ec000000000000001280008100000000001e0000000020c010007900000000000012d4b00000000,0x1f4000000000000000004340000000000000000000000000000000000000000000000000000000004680000000000000000000000000000000000000000013ec000013441800,0x680000000000000000080000000000000000012c00000000000000000000000000000000000000000000000000000000000c000000000000000044bc00000000000000080000f7008000000000000]
def fare (i s:Cell):Int:=fares[((table[i.val]?.getD 0) >>> (10*s.val))%1024]?.getD 0
def incident (a:Nat):Bool:=(List.range 8).all fun j=>
 let i:Cell:=⟨(a+j)%64,by omega⟩
 (Prices.PhysicalRoom2.possible i).all fun s=>decide (fare i s=Prices.PhysicalRoom2.rent i+Prices.PhysicalRoom2.chair s-quickPay Prices.PhysicalRoom2.den Prices.PhysicalRoom2.wage i s)
theorem faresVerified:∀p:Fin 8,incident (p.val*8)=true:=by intro p;fin_cases p <;> decide +kernel
theorem concreteFares (i s:Cell)(hs:s∈Prices.PhysicalRoom2.possible i):fare i s=Prices.PhysicalRoom2.rent i+Prices.PhysicalRoom2.chair s-quickPay Prices.PhysicalRoom2.den Prices.PhysicalRoom2.wage i s:=by
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have h:=List.all_eq_true.mp (faresVerified j) (i.val%8) (List.mem_range.mpr (by omega))
 have e:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 dsimp only at h
 rw [e] at h
 exact of_decide_eq_true (List.all_eq_true.mp h s hs)
theorem noNegativeCost:∀i s:Cell,0≤fare i s:=by decide +kernel
end Grid.Sheet.Corner.Room2.ActualStandaloneFare
end
section
namespace Grid.Sheet.Corner.ActualRoom2ChairControl
def ranksR0:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR1:Array Nat:=#[0,0,0,8,0,0,0,0,0,0,0,0,0,8,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa]
def ranksR2:Array Nat:=#[0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaa2aaaaaaa,218,0,0,0,0,0,0,0,0]
def ranksR3:Array Nat:=#[0,8,0x377734777777777777777777,0x777777333377777733777337,0x777777777737777777777777,0x777777799333333797757777,0x333333336779999333793777,0x329337999333779999993333,0x999999913333333309933333,0x991777779991333333333379,0x111111993777989999999999,41265,93824992236885,93824992236885,93824992236885,93824992236885]
def ranksR4:Array Nat:=#[93824992236885,93824992236885,93824992236885,93824992236885,93823918495061,149,0xcccccccccccccccccccccccc,0xcccccc55555cccccccccccc5,0xcccccccccc5555555ccccccc,0x5555555cc5505555cc585ccc,0x55555553955cccc5565c5555,0x59c555ccc55555cccccc5555,0xccccccc555555555acc55555,0xcc511111ccc5555555555517,0x555555cc51117b5ccccccccc,54309]
def ranksR5:Array Nat:=#[0x999999999999999999999999,0x999999999929999999999995,0x999999999969222229999999,0x555555599999999599972999,0x444444498229999669299225,0x289429999222229999992224,0x999999922222222299942222,0x992222229992222222222229,0x222222990222999999999999,41266,0x699999999999999999999999,0x999999666699999966999669,0x999999999966999999999999,0x999999999666662999699999,0x66666666999aaaa6659a6999,0x66b666abb66699abbbab6666]
def ranksR6:Array Nat:=#[0xbbbbbbb6666666668bb66666,0xbb644444bbb6666666666641,0x666666bb6444007bbbbbbbbb,50022,0x924924924924924924,0x924924924924924924,0x924924924924924924,0x924924924924924924,0x924924924924924924,0x924924924924924924,0x924921924924924924,0x90b6db921924924924,0x2492644db924924924,2081,2203318222848,0xaaa002820280]
def ranksR7:Array Nat:=#[0xaaaaa000286a,0xaaaa8002a02a,44564993,8978629831168,0xaaa40000a800,0xa000a8000002,42960857770,192,0,0,0,0,0,0,0,0]
def ranksR8:Array Nat:=#[0,8,0x249249249249249249,0x249249249249249249,0x249249249249249249,0x249249249249249249,0x249249249249249249,0x26124c84924c91c249,0x924921249249321249,0x909249921249249249,0x249264249424924924,2633,0x6175da61851a618618618618618618618618,0x69a69a69a28b2cd45a69861a34d51a68d018,0x69a69a69a69a69a29345145145a68361a69a,0x69a69a69a6a080d2082044da81925845a81a]
def ranksR9:Array Nat:=#[0x34d34d34d34161146082080a28246049145a,0x28d80d2956e080d34a44e82082082034c34d,0x82082082060a1c71c71c728a76080d1c71ca,0x82029041041082080a1c71c71c71c71c741c,0x28a28a28a82028618f71f59e820820820820,8672071,0x877988398880999999999999,0x999999555899999988399889,0x999999999951999999999999,0x999999999241111999199999,0x222222258999999558991999,0x589256799225939999992222,0x999999951111115599921114,0x995999999995111111111199,0x555555995337996999999999,41505]
def ranksR10:Array Nat:=#[0,25165824,10752,10737451048,44564992,8978629831168,0xaaa80000a800,0xa000a8000002,42960857770,128,0x666866656666666686618666,0x188888666688811666888668,0x111111111166588888851111,0x888888888666666880468881,0x666666666338888436383355,0x368638888663338888886666]
def ranksR11:Array Nat:=#[0x888888543333333388863333,0x994333338884333333333338,0x444444996333888788299999,41828,0x924924924924924924,0x924924924924924924,0x92492492492482d924,0x924925b24924b2496c,0x924924925b6c925924,0x92c96db2492db6d924,0xb6db6c924924b6c924,0xb5c924b6b924924925,0x6db6ed324b6db6db6d,2723,0x888988578888888888888888,0x999999888889966988599888]
def ranksR12:Array Nat:=#[0x999999999985666669966999,0x999999999555555999286999,0x555555588669999368692617,0x689569999556649999995555,0x999999636666666699956664,0xaa3666669993666646666669,0x133333aa8246999999990aaa,46162,0x444444444444444444444444,0x444444444444444444444444,0x444444444444444444444444,0x444444444444444444444444,0x444444414204444444444444,0x444444444444244444444444,0x688888544444444444444444,0x884222228884000000000221]
def ranksR13:Array Nat:=#[0x444444884222134788888888,37956,0x666666666666666666666666,0x666666666666666666666666,0x666666666666666666666666,0x666666666666666666666666,0x666666636666666662666666,0x668666608666666666666666,0x888888866666666648866666,0x886111118886666666666613,0x666666886111357888888888,38502,0xb6db6db6db6db6db6d,0xb6db6db5db6db6db6d,0xb6db6db6d6db76db6d,0xb6db6db6db6db6d76d]
def ranksR14:Array Nat:=#[0x6db6ddaddb6db5dadd,0x76b76dadb6edb6d6db,0xb6db696db6dbb6b6db,0xb4a492b696db6db6dd,0x24926d892b6db6db6d,2585,0,0,0,0,0,0,0,0,0,0]
def ranksR15:Array Nat:=#[0x666766776666666777777777,0x777777666677777766777667,0x777777777766777777777777,0x777777777666666777607777,0x555566666777777666776777,0x667567777556777777775555,0x888888866666666671856666,0x886777778886444444436677,0x666666886777777888888888,38182,0x666666666666666666666666,0x666666666666666666666666,0x666666666666666666666666,0x666666666666666666666666,0x666666636666666662666666,0x667666666666666666666666]
def ranksR16:Array Nat:=#[0x777777766666666647766666,0x776111117776666666666613,0x666666776111350777777777,34406,0x666b664b66666666b63bbbbb,0xbbbbbb1116bbb00b664bb66b,0x911bbbbbbbb0bbb,0xbbbbbbbbb515515bb016bbb0,0x555555516bbbbbb116bb1bbb,0x16b518bbb55174bbbbbb5555,0xbbbbbbd111111111abb51111,0xdd122222cdd111111111112b,0x111111dd1222bb8ddddddddd,58705,0x739d4739d4739ce739cea39ce739ce,0x84012849ce73894a2610738d3a39c4]
def ranksR17:Array Nat:=#[0x4c0f0840f0841ce2108425294841f0,0x23e689ce34a39ce739d3a41ce25287,0x739ce739ce71094a56ae7389471084,0x73aad75035ab9ce212b5ad6b5739ce,0xad6b5ad6ae5294a18165a56a5739ce,0xb59c421084ad6ae5294a5294a52894,0x29485632d671084ad6b5ad6b5ad456,766405,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaaaaaa]
def ranksR18:Array Nat:=#[0xaaaa6aaaaaaa,202,0,0,0,0,0,0,0,0,0,0,93824992236885,93824992236885,93824992236885,93824992236885]
def ranksR19:Array Nat:=#[93825020024149,0x5d5fd55fff55,0xfffd55557d55,0xf555fd555555,93866879352831,213,0xa692aea69668a69a69a69b2cb2cb2cb2cb2c,0x8207a07a0a69a69aeeb802e0a6966dba9a6b,0x71d75d12081e820a58aebaebaeeba52607e0,0xb6db6db6d7eeb9861861862db823acaeeb9d,0x34d0d8617629a6492ebaeb958e992e3a4927,0x8e9b848eeaaeb8c32390fbaebaebae30134d,0xbaebae1b19958e38636e16e3baeb8d8e28ce,0xc7155a69a6a4c71c555965964458e38e392e,0x4d5515492bf1a4820abaebb0c71c71c71c71,12875280]
def ranksR20:Array Nat:=#[0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6d96db,0x6db6db4db6db6db6db,0x69b6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,2243,0x924924924924924924,0x924924924924924924,0x924924924924924924,0x924924924924922924,0x924924724924924924,0x8e4924924924924924]
def ranksR21:Array Nat:=#[0x924924924924924924,0x924924924924924924,0x924924324924924924,2308,0x999999999999999999999999,0x999999444449999944999994,0x999999999944444449999999,0x444444499444044499494999,0x444444429449999445494444,0x449444999444449999994444,0x999999944444444479944444,0x994111119994444444444416,0x444444994111684999999999,41796,0,0]
def ranksR22:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR23:Array Nat:=#[0,0,0xdb6db6db6db6db6db6,0xdb6db6db6db6db6db6,0xdb6db6db6db6db6db6,0xdb6db6db6db6db4db6,0xdb6db6bb6db6db6db6,0xd76db6db6db6db6db6,0xdb6db3db6db6db6db6,0xd9edb6db3db6db6db6,0x6db6f65b6db6db6db6,3595,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6d96db]
def ranksR24:Array Nat:=#[0x6db6db4db6db6db6db,0x69b6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,2243,0x777777777777777777777777,0x555555777757715577777775,0x114555155577111157775555,0x555155277777777775774771,0x777777777117777777177155,0x377737777167116777777777,0x777777773333131477733333,0x776111117777333333333317,0x444425087111777777777777,33140]
def ranksR25:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR26:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x5d249b5d72d15d75d75d75d75d75d75d75d7,0x6db6db6db5d75d75db6d041b5d72db6d75d7]
def ranksR27:Array Nat:=#[0x6db6db6db6db6db5c85d75d75db6d041b6db,0x6db6db6db6db6cb20820821b6d90975db6db,0x2cb2cb2c92d55d041b6db6c641441b090411,0x41780b41b4e080b2d04036db0207a02ca2cb,0x8208208207463cf3cf3cf41062080b3ce3c3,0x82018d34d34d8208063cf3cf08f3cf3cf356,0x1461861868205c104c59a71f820820820820,8417988,0x6e69ae6db7246dbaaaaaaaaaaaaaaaaaaaaa,0x7df75f75f5966dbaf1c4001f6db730c5b6eb,0x75f21d7df585a28a69af1c6301f79f,0xc30c0bb707b1c5b0565965b0c400aa2b1c40,0x6db6db6d96d66e1871c71c5059b8714218a5,0x59bc585b19f1c576d6851b31c71c716da6db,0xc71c71c718d0596516494486c71c47595590,0xc713c930c861c71c50016016416596596871]
def ranksR28:Array Nat:=#[0x1040c434ebb158c320c71c6fc71c71c71c71,12924612,0xdb6db6db6db6db6db6,0xdb6db6db6db6db6db6,0xdb6db6db6db6db6db6,0xdb6db6db6db6db4db6,0xdb6db6bb6db6db6db6,0xd76db6db6db6db6db6,0xdb6db1db6db6db6db6,0xd8edb6db1db6db6db6,0x2492767b6db6db6db6,3601,0,0,0,0]
def ranksR29:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR30:Array Nat:=#[93824992236885,93824992236885,93824992236885,93824992236885,93824992236885,93824992236885,93824992236885,93824992236885,93823918495061,149,0x522a556a55555555a55aa5aa,0xaaaaaa5555aaaaaa555aa55a,0xaaaaaaaaaa52aaaaaaaaaaaa,0xaaaaaaaaa522222aa825aaaa,0x44444055555aaaa5555a2aaa,0x55a45a7aa44556aaaaaa4344]
def ranksR31:Array Nat:=#[0xaaaaaaa511111155aaa41025,0xcc555555aaa511111111115a,0x555555cc5552aaa9bccccccc,54338,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6d96db,0x6db6db4db6db6db6db,0x69b6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,0x6db6db6db6db6db6db,2243,0x65451d659313659659659659659659659659,0x75d75d75d65965965d75145d65931d759659]
def ranksR32:Array Nat:=#[0x75d75d75d75d75d64965965965d75145d75d,0x75d75d75d75d74c24924925d75b09965d75d,0x30c30c30a31765145d75d74745645d091453,0x4597cc45d55f7cc31144375d75d01f30b30c,0x7df7df7df48641041041045169f7cc40f403,0x7df18e38e38e7df7c6410410090410410398,0x1461861867df64104d61c7de7df7df7df7df,8422148,0,0,0,0,0,0,0,0]
def ranksR33:Array Nat:=#[0,0,0x249249249249249249,0x492489243692248648,0x4924924890000db492,955004372947162,0x2492492036d9243200,0x2592db64901b6db249,0x6db6d92492496d9249,0x9880006d9249249243,0x24926e2006db6db6db,3145,0x5ad6f5adef5ad6b5ad6b7bdef7bdef,0x7bdef7bd4a5286f7bdef52def7ad68,0x7bdef7bdef7bd4b18c631bdef7bdef,0x421084210f7a94a5ad687bd691bdef]
def ranksR34:Array Nat:=#[0x294a5294a750c6f7bdea5186f58c68,0x181e51adef7908318def7bdef21085,0x7bdef7bde318c6318c636bde518c63,0x7bc61084217bde318c6318c6318c2c,0x18c6318def504216396f7bdef7bdef,526499,0x8c6318c6318c6318c6318c6318c631,0x5ad6b1be318c4d39856b8c6329c626,0x2c2b5ac4b5ae31318c634e735ad4b,0x318c80c9d39c6318c6329ae3134e68,0x8c6318c631898d39ceb18c4d3898c6,0x6c6b08ce75ac63131895ad6b58c631,0xad6b5ad6b14a46d624a79d6a76b5ad,0xad626318c6ad6b14a5294a5294a4d3,0x318076b695898c6ad6b5ad6b5ad6b5,701990]
def ranksR35:Array Nat:=#[0x888888888888888888888888,0x888888888888888888888888,0x8888888888888888888c8888,0x8888888cc8888888c8868cc8,0x88888885788cccc8848c8888,0x87c880ccc88888cccccc8888,0xccccccc888888888acc88888,0xcc822222ccc8888888888829,0x888888cc82229b8ccccccccc,53560,0xbb6b76bb6db6db6db6,0xdb6dadb76db6b76d6e,0xdb6db6daedb6db6db6,0xdb6db6d6db6edb4db6,0xb6db6d1b6db5b76bb6,0xb75bb6d6ddb6db6b6d]
def ranksR36:Array Nat:=#[0xdb6db5b6db6ddb5b6d,0xdaedb6db5b6db6db76,0xb6db767b6db6db6db6,3669,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR37:Array Nat:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def ranksR38:Array Nat:=#[0,0,0x444444444444444444444444,0x444444444444444444444444,0x444444444444444444444444,0x444444457444444444424444,0x444444443447777444474444,0x437444777444447777774444,0x777777744444444447744444,0x774444447774444444444447,0x444444771444767777777777,33796,0x84216842108421084210b4216b42d0,0x5294a52a10842f9c988a842d8cc217,0x11c68420e842210109b3be73222009,0xbdef3add19cc21084217ca210be722]
def ranksR39:Array Nat:=#[0x7bdef7bdf080859ce7308405980a31,0x7c32f7e739cb1ef10a99ce7397bdef,0xce739ce4ae73def03c0fce72f7bdef,0xdec6210842ce76e739ce739ce73859,0x18c631af5b80842ce721def7bdef7b,896483,0xa07a2ba28767a28a28a2aaaaaaaaaaaaaaaa,0x8207e07e0a28a28aabacf3e0a2876bae8a2a,0x451451451541820a1caaaaaaaabae53e0820,0xaebad4aeb82badc71c71c72bad05aa4ebad1,0x9c71c71b728a2596baebad992896b5a5967,0x928ada92ba6bac8224957aebaebaeb208208,0xaeb0eebae9999248a47a2792aebad5923916,0xbae655246965baeb998450245a492492496b,0x30d34d618b2ea0e2e4aebaedbaebaebaebae,12076810]
def ranksA:Array (Array Nat):=#[ranksR0,ranksR1,ranksR2,ranksR3,ranksR4,ranksR5,ranksR6,ranksR7,ranksR8,ranksR9,ranksR10,ranksR11,ranksR12,ranksR13,ranksR14,ranksR15,ranksR16,ranksR17,ranksR18,ranksR19,ranksR20,ranksR21,ranksR22,ranksR23,ranksR24,ranksR25,ranksR26,ranksR27,ranksR28,ranksR29,ranksR30,ranksR31,ranksR32,ranksR33,ranksR34,ranksR35,ranksR36,ranksR37,ranksR38,ranksR39]
def ranks (j:Nat):Nat:=(((ranksA[j/16]?).getD #[])[j%16]?).getD 0
def codeR0:Array Nat:=#[0,1,2,1,3,4,5,6,7,2,3,8,9,10,11,12]
def codeR1:Array Nat:=#[13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]
def codeR2:Array Nat:=#[29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44]
def codeR3:Array Nat:=#[45,46,47,48,22,49,50,51,52,53,54,55,56,57,35,58]
def codeR4:Array Nat:=#[2,59,60,3,61,62,63,64,2,3,65,47,48,66,67,68]
def codeR5:Array Nat:=#[69,48,70,62,71,72,73,74,75,76,77,78,79,80,81,82]
def codeR6:Array Nat:=#[83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98]
def codeR7:Array Nat:=#[99,100,101,102,103,104,71,105,106,107,108,109,110,2,6,3]
def codeR8:Array Nat:=#[111,112,113,62,85,114,115,116,117,118,119,120,121,122,123,124]
def codeR9:Array Nat:=#[3,125,62,71,126,85,115,127,128,129,130,131,132,133,134,135]
def codeR10:Array Nat:=#[136,137,138,139,140,141,142,143,144,145,52,146,147,148,53,57]
def codeR11:Array Nat:=#[35,149,150,151,152,59,3,153,154,155,156,157,158,159,160,161]
def codeR12:Array Nat:=#[38,162,22,144,145,52,146,147,148,56,163,164,22,165,166,167]
def codeR13:Array Nat:=#[71,168,169,170,171,172,173,174,175,176,177,102,178,179,180,181]
def codeR14:Array Nat:=#[71,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196]
def codeR15:Array Nat:=#[197,198,6,199,122,7,200,4,6,201,7,202,111,203,204,177]
def codeR16:Array Nat:=#[205,206,207,208,61,102,62,209,210,211,212,213,71,214,215,216]
def codeR17:Array Nat:=#[217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232]
def codeR18:Array Nat:=#[233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248]
def codeR19:Array Nat:=#[38,18,249,250,251,252,253,22,144,52,146,148,254,55,255,256]
def codeR20:Array Nat:=#[56,35,257,258,38,249,250,259,251,252,253,260,246,247,248,38]
def codeR21:Array Nat:=#[18,261,262,179,263,184,264,265,266,267,268,269,270,143,271,76]
def codeR22:Array Nat:=#[272,273,274,275,276,277,278,279,280,281,282,283,284,285,88,286]
def codeR23:Array Nat:=#[287,288,289,290,291,292,293,294,89,295,296,99,297,100,177,102]
def codeR24:Array Nat:=#[62,298,211,71,299,300,301,232,302,303,184,304,305,306,307,308]
def codeR25:Array Nat:=#[309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324]
def codeR26:Array Nat:=#[325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340]
def codeR27:Array Nat:=#[6,341,249,250,251,252,253,7,342,343,344,345,346,203,347,208]
def codeR28:Array Nat:=#[348,349,350,71,351,352,353,354,355,356,89,246,247,248,38,18]
def codeR29:Array Nat:=#[47,271,76,272,357,358,359,275,360,277,278,279,280,281,282,283]
def codeR30:Array Nat:=#[284,285,361,88,286,287,288,289,290,291,292,293,294,89,362,295]
def codeR31:Array Nat:=#[100,363,202,261,179,364,365,366,367,368,144,146,148,369,370,371]
def codeR32:Array Nat:=#[372,373,374,375,27,29,32,33,34,35,202,261,376,177,262,179]
def codeR33:Array Nat:=#[180,181,184,185,377,378,186,187,379,380,188,189,381,382,366,367]
def codeR34:Array Nat:=#[22,383,23,24,371,25,374,375,27,29,32,33,34,384,368,6]
def codeR35:Array Nat:=#[385,386,251,252,253,387,388,389,390,249,250,251,252,253,391,392]
def codeR36:Array Nat:=#[393,387,202,203,261,262,206,61,62,394,395,396,397,179,398,399]
def codeR37:Array Nat:=#[263,400,401,402,403,404,405,406,407,408,409,410,411,412,112,177]
def codeR38:Array Nat:=#[413,206,207,414,415,102,209,416,417,71,418,216,85,419,420,356]
def codeR39:Array Nat:=#[421,239,241,184,422,308,423,424,425,426,427,428,429,430,431,432]
def codeR40:Array Nat:=#[433,434,323,324,325,435,436,437,331,438,336,439,339]
def codeA:Array (Array Nat):=#[codeR0,codeR1,codeR2,codeR3,codeR4,codeR5,codeR6,codeR7,codeR8,codeR9,codeR10,codeR11,codeR12,codeR13,codeR14,codeR15,codeR16,codeR17,codeR18,codeR19,codeR20,codeR21,codeR22,codeR23,codeR24,codeR25,codeR26,codeR27,codeR28,codeR29,codeR30,codeR31,codeR32,codeR33,codeR34,codeR35,codeR36,codeR37,codeR38,codeR39,codeR40]
def code (j:Nat):Nat:=(((codeA[j/16]?).getD #[])[j%16]?).getD 0
def seatMasksR0:Array Nat:=#[471334912,26543503441920,66125924401152,6821809940600832,6755409138292736,6755675392710656,6755684016199680,0x3c664242663c00,512,1048,131096,132120,4202496,4326424,4333592,4334616]
def seatMasksR1:Array Nat:=#[4335112,4335128,0x187e42c3c3427e18,0x8240242241800,0x8244242241800,0x83c66663c1800,562949953421312,0x1824428181422618,0x1860428181422618,0x1864428101422618,0x1864428181422418,0x1864428181422618,0x1866428081422618,0x1866428101422618,0x1866428181420618,0x1866428181422218]
def seatMasksR2:Array Nat:=#[0x1866428181422418,0x1866428181422608,0x1866428181422618,0x1866428181426618,274877906944,0x24420000020000,0x24420000422400,0x30420000422400,0x34420000422400,0x3c420000422400,0x3c420200422400,0x3c424200420400,0x3c424200422000,0x3c424200422400,0x183c424343423e18,16384]
def seatMasksR3:Array Nat:=#[2147483648,0x1800008101000218,0x1802008101000218,0x1840008001000218,0x1840008101000218,0x1840008181004218,0x1842008101000018,0x1842008101000218,0x1842008181000218,0x1842008181004218,57312582828032,6821535062693888,6821800243369984,8388608,0x800000000000,0x800000800000]
def seatMasksR4:Array Nat:=#[0x3c42818180810024,16,2147483664,2147500048,0x1040008081804238,16777264,4294967296,0x400000000000000,0x104201808001020c,0x180201818101023c,0x184000800001020c,0x184000808001020c,0x184000818101023c,0x184001800001020c,0x184001808001020c,0x1842018080010208]
def seatMasksR5:Array Nat:=#[0x184201808001020c,0x184201818101023c,0x1c0200818101023c,0x1c0201818101023c,0x1c4201818101023c,0x2000000000000000,0x384000818101023c,0x384201818101023c,0x3c4001818181023c,0x3c4081818181023c,0x3c4200818101023c,0x3c4201818101023c,0x3c42018181810218,0x3c4201818181023c,0x3c4280818181023c,0x3c4281810181023c]
def seatMasksR6:Array Nat:=#[0x3c4281818181003c,0x3c4281818181021c,0x3c4281818181022c,0x3c4281818181023c,0x3c4281818181423c,4311744512,1099511627776,564049465049088,564053776793600,0x400010000000000,0x400010101000000,0x402000101000000,0x402010000000000,0x402010101000000,0x3c42010101010200,4]
def seatMasksR7:Array Nat:=#[36,8454144,0x2000000000000024,0x2000800000000000,0x2000800000000004,0x2000800000000024,0x2000800000810024,0x3c0081818181033e,26388279066624,6795146783627264,6795266437158912,6795283685709824,6795421661534208,1099511660544,0x400800000000000,0x2400000000000000]
def seatMasksR8:Array Nat:=#[0x2400000000800000,0x2400800000000000,0x2400800000800000,0x2400810000808000,0x2400810000808020,24,549755813912,551903297536,551903297544,551903297560,551903297596,0x800000800024,0x80808080001c,0x80808080003c,0x4080808080423c,562949953437696]
def seatMasksR9:Array Nat:=#[0x1800008181000218,0x1840008081000218,0x1840008181000018,0x1840008181000208,0x1840008181000218,6781951567992832,6782227519641600,6786625566414848,6786625568512000,0x200000000000000,8192,2199023387648,0x4000000000000,0x4000000400000,9077567998918656,9077568003112960]
def seatMasksR10:Array Nat:=#[0x24400000400000,0x24400000402000,0x187c42c3c3423e18,0x3c66c38181c3663c,66048,0x40000000000000,0x40000000010200,0x42000000010200,0x402000000000000,0x402000000010200,0x440000000010200,0x442000000000000,0x442000000010000,0x442000000010200,0x2000010000000004,0x2442010000010204]
def seatMasksR11:Array Nat:=#[0x2442810000814224,256,0x800000000004,0x80000000000000,0x80000000000100,0x80000000000102,0x400000000000002,0x480000000000100,0x4000000000000000,0x4000000000000002,0x4000000000000100,0x4000000000000102,0x4080000000000002,0x4080000000000102,0x4400000000000000,0x4400000000000002]
def seatMasksR12:Array Nat:=#[0x4400000000000100,0x4400000000000102,0x4480000000000100,0x4480000000000102,0x4480010000000102,0x4480810000000106,0x6480810000018166,6794991559251968,0x8000000000000000,0x24660000662400,2,32,34,258,32832,65536]
def seatMasksR13:Array Nat:=#[65572,0x80000000010000,0x80000000010004,0x80000000010126,0x80010000010124,0x80800000010126,0x400800000010126,0x480000000010126,0x480800000010124,0x480800000010126,0x2000000000010024,0x2080800000010106,0x2080800000010126,0x2080810000010126,0x2400000000010024,0x2400000000010124]
def seatMasksR14:Array Nat:=#[0x2400010000010004,0x2400010000010006,0x2400810000810026,0x2400810000810124,0x2400810000810126,0x2480000000010026,0x2480000000010106,0x2480000000010126,0x2480010000010124,0x2480010000010126,0x2480010000018166,0x2480010000810124,0x2480010000810126,0x2480800000010126,0x2480800000810126,0x2480810000010124]
def seatMasksR15:Array Nat:=#[0x2480810000010126,0x2480810000810124,0x2480810000810126,0x2480810000818126,0x2480810000818146,0x2480810000818166,9079767026508800,0x24420000420400,0x24420000422000,0x38424242423c00,0x3c420242423c00,0x3c424242421c00,0x3c424242423800,0x3c424242423c00,0x1842008081000218,0x1842008181000018]
def seatMasksR16:Array Nat:=#[0x1842008181000208,281474976710656,1007681536,0x3c424202423c00,0x183c42c3c3423e18,64,32768,0x80000000008000,0x4000000000008000,0x4080000000000000,0x4080000000008000,0x4080000000008040,18186502144,72057594037927936,52479131648,0x180001818101023c]
def seatMasksR17:Array Nat:=#[0x184001818101023c,0x184080818101023c,0x1c4001818101023c,0x1c4081818101023c,0x384001808101003c,0x384080818101023c,0x384081818101021c,0x3840818181010238,0x384081818101023c,0x3c0000818101023c,0x3c0001818101023c,0x3c4000818101021c,0x3c4000818101023c,0x3c4001818101023c,0x3c4080818101023c,0x3c4080818181023c]
def seatMasksR18:Array Nat:=#[0x3c4081808101023c,0x3c4081810101023c,0x3c4081810181023c,0x3c4081818101023c,0x3c4081818181003c,0x3c40818181810218,0x3c4081818181022c,0x3c4081818181423c,0x3c4201818101423c,0x3c4281818181421c,0x80000000010124,0x2080000000018126,0x2080010000018126,0x2400810000810166,0x2480810000018164,0x2480810000810164]
def seatMasksR19:Array Nat:=#[0x4000000000010126,0x4000000000018126,0x4080000000010126,0x4080000000018126,0x4080010000010124,0x6000000000010124,0x6000010000010102,0x6080000000018026,0x6080000000018106,0x6080000000018126,0x6080010000010126,0x6080010000018026,0x6080010000018106,0x6080010000018122,0x6080010000018126,0x6080810000018126]
def seatMasksR20:Array Nat:=#[0x6400810000818066,0x6400810000818164,0x6400810000818166,0x6480000000010124,0x6480010000010124,0x6480010000018164,0x6480010000018166,0x6480010000818126,0x6480010000818164,0x6480800000018126,0x6480800000818166,0x6480810000010124,0x6480810000010164,0x6480810000018126,0x6480810000018164,0x6480810000810166]
def seatMasksR21:Array Nat:=#[0x6480810000818124,0x6480810000818126,0x6480810000818146,0x6480810000818164,0x6480810000818166,6757883039587328,121064390656,128,6794991559249920,6795266437156864,6821809940598784,65540,1099511693312,1099511693316,1099511693348,0x400000000010024]
def seatMasksR22:Array Nat:=#[0x400010000010000,0x400010000010004,0x400010000010024,0x2000800000800000,0x2400810000810024,0x184080808001023c,0x1c4001808001023c,0x1c4081808001023c,0x204001808001003c,0x3c4001818101423c,0x3c4081818181421c,258234908672,0x80000000000042,0x4000000000008100,0x4080000000008102,0x4080000000008142]
def seatMasksR23:Array Nat:=#[1024,0x1840408181000218,0x1860408181000218,0x1864428081422618,0x1864428101422218,0x1864428181402218,0x1864428181420618,0x1864428181422218,66,0x4000000000000040,0x4000000000000042,0x4000000000000140,0x4000000000000142,0x4080000000000140,0x4080000000000142,0x1824428181422418]
def seatMasksR24:Array Nat:=#[0x186642c1c1426618,0x38424242423800,0x3c420242423800,0x183c42c3c3423c18,9053791059968,1,26628797235200,0x1800000101000018,0x183c424343423c08,0x183c424343423c18,0x800000000040,0x800000008040,0x800000008042,0x800000008046,0x80000000000002,0x80000000000040]
def seatMasksR25:Array Nat:=#[0x80000000008002,0x80000000008006,0x80000000008040,0x80000000008046,0x80800000000040,0x80800000000046,0x80800000008000,0x80800000008006,0x80800000008040,0x80800000008044,0x80800000008046,0x80800000808026,0x80800000808066,292,65792,65828]
def seatMasksR26:Array Nat:=#[0x80010000000000,0x80800000010124,0x480000000010124,0x2400010000010024,0x2400810000810000,0x2480000000010124,0x4080000000010124,0x4400800000010124,0x4480800000010124,0x6080800000010024,0x6080800000010104,0x6080800000010124,0x6080810000010124,0x6400000000010124,0x6400810000810024,0x6400810000810124]
def seatMasksR27:Array Nat:=#[0x6480000000000000,0x6480000000010024,0x6480000000010104,0x6480010000810124,0x6480800000010124,0x6480800000810124,0x6480810000810124,0x6480810000818144]
def seatMasksA:Array (Array Nat):=#[seatMasksR0,seatMasksR1,seatMasksR2,seatMasksR3,seatMasksR4,seatMasksR5,seatMasksR6,seatMasksR7,seatMasksR8,seatMasksR9,seatMasksR10,seatMasksR11,seatMasksR12,seatMasksR13,seatMasksR14,seatMasksR15,seatMasksR16,seatMasksR17,seatMasksR18,seatMasksR19,seatMasksR20,seatMasksR21,seatMasksR22,seatMasksR23,seatMasksR24,seatMasksR25,seatMasksR26,seatMasksR27]
def seatMasks (j:Nat):Nat:=(((seatMasksA[j/16]?).getD #[])[j%16]?).getD 0
def wordsR0:Array Nat:=#[1,1,1,2,1,4,2,4,4,4,3,2,1,3,6,4]
def wordsR1:Array Nat:=#[2,4,3,4,4,4,3,1,4,4,4,5,2,1,2,6]
def wordsR2:Array Nat:=#[3,3,4,1,1,3,3,4,1,1,1,6,6,3,1,1]
def wordsR3:Array Nat:=#[2,4,3,6,1,3,5,5,4,3,1,1,1,4,5,6]
def wordsA:Array (Array Nat):=#[wordsR0,wordsR1,wordsR2,wordsR3]
def words (j:Nat):Nat:=(((wordsA[j/16]?).getD #[])[j%16]?).getD 0
def iBaseR0:Array Nat:=#[0,1,3,5,9,11,22,25,39,50,63,68,72,74,80,114]
def iBaseR1:Array Nat:=#[125,128,139,145,157,167,177,183,184,194,203,218,242,246,247,251]
def iBaseR2:Array Nat:=#[301,306,311,322,323,324,332,337,346,347,348,349,382,432,440,441]
def iBaseR3:Array Nat:=#[442,445,459,464,497,498,505,522,544,558,566,567,568,569,578,606]
def iBaseA:Array (Array Nat):=#[iBaseR0,iBaseR1,iBaseR2,iBaseR3]
def iBase (j:Nat):Nat:=(((iBaseA[j/16]?).getD #[])[j%16]?).getD 0
def position (n i:Nat):Nat:=
 let w:=words i
 let j:=(ranks (10*i+n/24) >>> (w*(n%24)))%2^w
 seatMasks (code (iBase i+j))
end Grid.Sheet.Corner.ActualRoom2ChairControl
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.Sectioned
open Grid
open Room2.ActualStandaloneFare
abbrev fastBook:Tariff:=⟨Prices.PhysicalRoom2.den,Prices.PhysicalRoom2.wage,Prices.PhysicalRoom2.rent,Prices.PhysicalRoom2.chair,Prices.PhysicalRoom2.income,fare,Prices.PhysicalRoom2.possible,fun h i=>ActualRoom2ChairControl.position h i.val⟩
theorem fastGrounded:Grounded fastBook:=
 financialConstructor Prices.PhysicalRoom2.den Prices.PhysicalRoom2.wage Prices.PhysicalRoom2.rent Prices.PhysicalRoom2.chair Prices.PhysicalRoom2.income fare Prices.PhysicalRoom2.possible (fun h i=>ActualRoom2ChairControl.position h i.val) (by decide +kernel) noNegativeCost concreteFares Prices.PhysicalRoom2.allRawBanks
theorem everyOriginalBoardLivesAtThePhysicalEntrance (q:Board)(orig:∀i,q i∈fastBook.domain i):PackedOwnership.fits q (fastBook.menu 219):=by
 have all:(List.finRange 64).all (fun i=>(fastBook.domain i).all fun s=>(fastBook.menu 219 i).testBit s.val)=true:=by decide +kernel
 intro i;exact List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange _)) (q i) (orig i)
end Grid.Sheet.Corner.Room2.Sectioned
end
section
namespace Grid.Sheet.Corner.Room2.NumberedGridCouponPay0
open Grid FiveClaims CompactInvoice Room2.Sectioned
abbrev bank0_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 6
abbrev tree0_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 311
theorem audit0_0:inspect fastBook.domain (fastBook.wage 6) 6 bank0_0 tree0_0=true:=by decide +kernel
theorem claims0_0:checked (fastBook.menu 4) bank0_0 6 (fastBook.den*weight 6) 1492 tree0_0=true:=by decide +kernel
theorem income0_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 4)): 1492 ≤ realBill q (fastBook.wage 6) (rows fastBook.domain 6) (fastBook.den*weight 6):=
 FiveClaims.whole fastBook.domain (fastBook.wage 6) 6 bank0_0 tree0_0 q (fastBook.menu 4) (fastBook.den*weight 6) 1492 orig f audit0_0 claims0_0
def pricedBoard0:ActualTicket:=⟨4,[(17,1)],[(47,2)],[⟨6,1492,actualTree 6 1 0⟩]⟩
theorem entirePhysicalBoard0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 4)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard0 ((liveFromBits fastBook q 4).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard0, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income0_0 q orig fit
abbrev bank1_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 27
abbrev tree1_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 312
theorem audit1_0:inspect fastBook.domain (fastBook.wage 27) 27 bank1_0 tree1_0=true:=by decide +kernel
theorem claims1_0:checked (fastBook.menu 5) bank1_0 27 (fastBook.den*weight 27) 6695 tree1_0=true:=by decide +kernel
theorem income1_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 5)): 6695 ≤ realBill q (fastBook.wage 27) (rows fastBook.domain 27) (fastBook.den*weight 27):=
 FiveClaims.whole fastBook.domain (fastBook.wage 27) 27 bank1_0 tree1_0 q (fastBook.menu 5) (fastBook.den*weight 27) 6695 orig f audit1_0 claims1_0
def pricedBoard1:ActualTicket:=⟨5,[],[],[⟨27,6695,actualTree 27 1 25⟩]⟩
theorem entirePhysicalBoard1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 5)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard1 ((liveFromBits fastBook q 5).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard1, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income1_0 q orig fit
abbrev bank2_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 16
abbrev tree2_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 7 344
theorem audit2_0:inspect fastBook.domain (fastBook.wage 16) 16 bank2_0 tree2_0=true:=by decide +kernel
theorem claims2_0:checked (fastBook.menu 12) bank2_0 16 (fastBook.den*weight 16) 48268 tree2_0=true:=by decide +kernel
theorem income2_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 12)): 48268 ≤ realBill q (fastBook.wage 16) (rows fastBook.domain 16) (fastBook.den*weight 16):=
 FiveClaims.whole fastBook.domain (fastBook.wage 16) 16 bank2_0 tree2_0 q (fastBook.menu 12) (fastBook.den*weight 16) 48268 orig f audit2_0 claims2_0
def pricedBoard2:ActualTicket:=⟨12,[(15,5)],[(40,1)],[⟨16,48268,actualTree 16 7 390⟩]⟩
theorem entirePhysicalBoard2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 12)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard2 ((liveFromBits fastBook q 12).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard2, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income2_0 q orig fit
abbrev bank3_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 6
abbrev tree3_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 2 309
theorem audit3_0:inspect fastBook.domain (fastBook.wage 6) 6 bank3_0 tree3_0=true:=by decide +kernel
theorem claims3_0:checked (fastBook.menu 16) bank3_0 6 (fastBook.den*weight 6) 1493 tree3_0=true:=by decide +kernel
theorem income3_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 16)): 1493 ≤ realBill q (fastBook.wage 6) (rows fastBook.domain 6) (fastBook.den*weight 6):=
 FiveClaims.whole fastBook.domain (fastBook.wage 6) 6 bank3_0 tree3_0 q (fastBook.menu 16) (fastBook.den*weight 6) 1493 orig f audit3_0 claims3_0
def pricedBoard3:ActualTicket:=⟨16,[(11,1),(17,1)],[],[⟨6,1493,actualTree 6 2 234⟩]⟩
theorem entirePhysicalBoard3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 16)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard3 ((liveFromBits fastBook q 16).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard3, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income3_0 q orig fit
abbrev bank4_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 25
abbrev tree4_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 278
theorem audit4_0:inspect fastBook.domain (fastBook.wage 25) 25 bank4_0 tree4_0=true:=by decide +kernel
theorem claims4_0:checked (fastBook.menu 17) bank4_0 25 (fastBook.den*weight 25) 2736 tree4_0=true:=by decide +kernel
theorem income4_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 17)): 2736 ≤ realBill q (fastBook.wage 25) (rows fastBook.domain 25) (fastBook.den*weight 25):=
 FiveClaims.whole fastBook.domain (fastBook.wage 25) 25 bank4_0 tree4_0 q (fastBook.menu 17) (fastBook.den*weight 25) 2736 orig f audit4_0 claims4_0
abbrev bank4_1:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 10
abbrev tree4_1:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 281
theorem audit4_1:inspect fastBook.domain (fastBook.wage 10) 10 bank4_1 tree4_1=true:=by decide +kernel
theorem claims4_1:checked (fastBook.menu 17) bank4_1 10 (fastBook.den*weight 10) (-2885) tree4_1=true:=by decide +kernel
theorem income4_1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 17)): (-2885) ≤ realBill q (fastBook.wage 10) (rows fastBook.domain 10) (fastBook.den*weight 10):=
 FiveClaims.whole fastBook.domain (fastBook.wage 10) 10 bank4_1 tree4_1 q (fastBook.menu 17) (fastBook.den*weight 10) (-2885) orig f audit4_1 claims4_1
def pricedBoard4:ActualTicket:=⟨17,[(19,2),(49,831)],[],[⟨25,2736,actualTree 25 1 0⟩,⟨10,(-2885),actualTree 10 1 2⟩]⟩
theorem entirePhysicalBoard4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 17)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard4 ((liveFromBits fastBook q 17).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard4, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e
 · subst g;exact income4_0 q orig fit
 · subst g;exact income4_1 q orig fit
abbrev bank5_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 6
abbrev tree5_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 359
theorem audit5_0:inspect fastBook.domain (fastBook.wage 6) 6 bank5_0 tree5_0=true:=by decide +kernel
theorem claims5_0:checked (fastBook.menu 18) bank5_0 6 (fastBook.den*weight 6) 1493 tree5_0=true:=by decide +kernel
theorem income5_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 18)): 1493 ≤ realBill q (fastBook.wage 6) (rows fastBook.domain 6) (fastBook.den*weight 6):=
 FiveClaims.whole fastBook.domain (fastBook.wage 6) 6 bank5_0 tree5_0 q (fastBook.menu 18) (fastBook.den*weight 6) 1493 orig f audit5_0 claims5_0
def pricedBoard5:ActualTicket:=⟨18,[(5,1)],[(40,1)],[⟨6,1493,actualTree 6 1 2⟩]⟩
theorem entirePhysicalBoard5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 18)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard5 ((liveFromBits fastBook q 18).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard5, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income5_0 q orig fit
theorem allWholeBoardsOfThisPage (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 462896:=by
 have b0:BitProgram.excluded fastBook.menu q (2^4):=by
  intro j hj
  have he:j=4:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard0 q orig fit)
 have b1:BitProgram.excluded fastBook.menu q (2^5):=by
  intro j hj
  have he:j=5:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard1 q orig fit)
 have b2:BitProgram.excluded fastBook.menu q (2^12):=by
  intro j hj
  have he:j=12:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard2 q orig fit)
 have b3:BitProgram.excluded fastBook.menu q (2^16):=by
  intro j hj
  have he:j=16:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard3 q orig fit)
 have b4:BitProgram.excluded fastBook.menu q (2^17):=by
  intro j hj
  have he:j=17:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard4 q orig fit)
 have b5:BitProgram.excluded fastBook.menu q (2^18):=by
  intro j hj
  have he:j=18:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard5 q orig fit)
 have p0:=b0
 have p1:=combinePaid fastBook q _ _ p0 b1
 have p2:=combinePaid fastBook q _ _ p1 b2
 have p3:=combinePaid fastBook q _ _ p2 b3
 have p4:=combinePaid fastBook q _ _ p3 b4
 have p5:=combinePaid fastBook q _ _ p4 b5
 exact p5
end Grid.Sheet.Corner.Room2.NumberedGridCouponPay0
end
section
namespace Grid.Sheet.Corner.Room2.NumberedGridCouponPay1
open Grid FiveClaims CompactInvoice Room2.Sectioned
abbrev bank0_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 32
abbrev tree0_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 2 315
theorem audit0_0:inspect fastBook.domain (fastBook.wage 32) 32 bank0_0 tree0_0=true:=by decide +kernel
theorem claims0_0:checked (fastBook.menu 21) bank0_0 32 (fastBook.den*weight 32) (-26890) tree0_0=true:=by decide +kernel
theorem income0_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 21)): (-26890) ≤ realBill q (fastBook.wage 32) (rows fastBook.domain 32) (fastBook.den*weight 32):=
 FiveClaims.whole fastBook.domain (fastBook.wage 32) 32 bank0_0 tree0_0 q (fastBook.menu 21) (fastBook.den*weight 32) (-26890) orig f audit0_0 claims0_0
def pricedBoard0:ActualTicket:=⟨21,[(31,1)],[],[⟨32,(-26890),actualTree 32 2 133⟩]⟩
theorem entirePhysicalBoard0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 21)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard0 ((liveFromBits fastBook q 21).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard0, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income0_0 q orig fit
abbrev bank1_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 32
abbrev tree1_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 2 318
theorem audit1_0:inspect fastBook.domain (fastBook.wage 32) 32 bank1_0 tree1_0=true:=by decide +kernel
theorem claims1_0:checked (fastBook.menu 22) bank1_0 32 (fastBook.den*weight 32) (-26889) tree1_0=true:=by decide +kernel
theorem income1_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 22)): (-26889) ≤ realBill q (fastBook.wage 32) (rows fastBook.domain 32) (fastBook.den*weight 32):=
 FiveClaims.whole fastBook.domain (fastBook.wage 32) 32 bank1_0 tree1_0 q (fastBook.menu 22) (fastBook.den*weight 32) (-26889) orig f audit1_0 claims1_0
def pricedBoard1:ActualTicket:=⟨22,[],[],[⟨32,(-26889),actualTree 32 2 401⟩]⟩
theorem entirePhysicalBoard1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 22)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard1 ((liveFromBits fastBook q 22).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard1, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income1_0 q orig fit
abbrev bank2_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 15
abbrev tree2_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 4 374
theorem audit2_0:inspect fastBook.domain (fastBook.wage 15) 15 bank2_0 tree2_0=true:=by decide +kernel
theorem claims2_0:checked (fastBook.menu 25) bank2_0 15 (fastBook.den*weight 15) 5178 tree2_0=true:=by decide +kernel
theorem income2_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 25)): 5178 ≤ realBill q (fastBook.wage 15) (rows fastBook.domain 15) (fastBook.den*weight 15):=
 FiveClaims.whole fastBook.domain (fastBook.wage 15) 15 bank2_0 tree2_0 q (fastBook.menu 25) (fastBook.den*weight 15) 5178 orig f audit2_0 claims2_0
def pricedBoard2:ActualTicket:=⟨25,[(14,9)],[(40,1),(54,24)],[⟨15,5178,actualTree 15 4 372⟩]⟩
theorem entirePhysicalBoard2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 25)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard2 ((liveFromBits fastBook q 25).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard2, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income2_0 q orig fit
abbrev bank3_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 28
abbrev tree3_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 310
theorem audit3_0:inspect fastBook.domain (fastBook.wage 28) 28 bank3_0 tree3_0=true:=by decide +kernel
theorem claims3_0:checked (fastBook.menu 29) bank3_0 28 (fastBook.den*weight 28) 4098 tree3_0=true:=by decide +kernel
theorem income3_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 29)): 4098 ≤ realBill q (fastBook.wage 28) (rows fastBook.domain 28) (fastBook.den*weight 28):=
 FiveClaims.whole fastBook.domain (fastBook.wage 28) 28 bank3_0 tree3_0 q (fastBook.menu 29) (fastBook.den*weight 28) 4098 orig f audit3_0 claims3_0
def pricedBoard3:ActualTicket:=⟨29,[(19,2),(27,617)],[(55,2)],[⟨28,4098,actualTree 28 1 0⟩]⟩
theorem entirePhysicalBoard3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 29)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard3 ((liveFromBits fastBook q 29).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard3, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income3_0 q orig fit
abbrev bank4_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 18
abbrev tree4_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 688
theorem audit4_0:inspect fastBook.domain (fastBook.wage 18) 18 bank4_0 tree4_0=true:=by decide +kernel
theorem claims4_0:checked (fastBook.menu 32) bank4_0 18 (fastBook.den*weight 18) 13530 tree4_0=true:=by decide +kernel
theorem income4_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 32)): 13530 ≤ realBill q (fastBook.wage 18) (rows fastBook.domain 18) (fastBook.den*weight 18):=
 FiveClaims.whole fastBook.domain (fastBook.wage 18) 18 bank4_0 tree4_0 q (fastBook.menu 32) (fastBook.den*weight 18) 13530 orig f audit4_0 claims4_0
def pricedBoard4:ActualTicket:=⟨32,[(27,1),(53,1),(55,1)],[(6,1),(8,6)],[⟨18,13530,actualTree 18 1 0⟩]⟩
theorem entirePhysicalBoard4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 32)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard4 ((liveFromBits fastBook q 32).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard4, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income4_0 q orig fit
abbrev bank5_0:Catalog:=FiveClaims.OriginalCashRegister.Room2.actual 9
abbrev tree5_0:Tree:=FiveClaims.OriginalCashRegister.Room2.decode 1 708
theorem audit5_0:inspect fastBook.domain (fastBook.wage 9) 9 bank5_0 tree5_0=true:=by decide +kernel
theorem claims5_0:checked (fastBook.menu 33) bank5_0 9 (fastBook.den*weight 9) 3455 tree5_0=true:=by decide +kernel
theorem income5_0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(f:PackedOwnership.fits q (fastBook.menu 33)): 3455 ≤ realBill q (fastBook.wage 9) (rows fastBook.domain 9) (fastBook.den*weight 9):=
 FiveClaims.whole fastBook.domain (fastBook.wage 9) 9 bank5_0 tree5_0 q (fastBook.menu 33) (fastBook.den*weight 9) 3455 orig f audit5_0 claims5_0
def pricedBoard5:ActualTicket:=⟨33,[(17,1),(27,1),(31,2),(44,6),(53,1),(55,1)],[(6,1)],[⟨9,3455,actualTree 9 1 0⟩]⟩
theorem entirePhysicalBoard5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:PackedOwnership.fits q (fastBook.menu 33)):Del8.original q ≤ 550468:=by
 apply settlesUsingIndependentIncome fastBook fastGrounded q orig pricedBoard5 ((liveFromBits fastBook q 33).mp fit) _ (by decide +kernel)
 intro g mem
 simp only [pricedBoard5, List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e
 · subst g;exact income5_0 q orig fit
theorem allWholeBoardsOfThisPage (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 13461618688:=by
 have b0:BitProgram.excluded fastBook.menu q (2^21):=by
  intro j hj
  have he:j=21:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard0 q orig fit)
 have b1:BitProgram.excluded fastBook.menu q (2^22):=by
  intro j hj
  have he:j=22:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard1 q orig fit)
 have b2:BitProgram.excluded fastBook.menu q (2^25):=by
  intro j hj
  have he:j=25:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard2 q orig fit)
 have b3:BitProgram.excluded fastBook.menu q (2^29):=by
  intro j hj
  have he:j=29:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard3 q orig fit)
 have b4:BitProgram.excluded fastBook.menu q (2^32):=by
  intro j hj
  have he:j=32:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard4 q orig fit)
 have b5:BitProgram.excluded fastBook.menu q (2^33):=by
  intro j hj
  have he:j=33:=by symm;simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hj
  subst j;intro fit;exact (not_le_of_gt high) (entirePhysicalBoard5 q orig fit)
 have p0:=b0
 have p1:=combinePaid fastBook q _ _ p0 b1
 have p2:=combinePaid fastBook q _ _ p1 b2
 have p3:=combinePaid fastBook q _ _ p2 b3
 have p4:=combinePaid fastBook q _ _ p3 b4
 have p5:=combinePaid fastBook q _ _ p4 b5
 exact p5
end Grid.Sheet.Corner.Room2.NumberedGridCouponPay1
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix2:List ActualTicket:=[⟨34,[(17,1),(27,1),(31,90),(44,6),(53,1),(55,403),(62,2111)],[],[⟨14,2378,actualTree 14 1 0⟩]⟩,⟨36,[(16,1527)],[],[⟨17,3202,actualTree 17 1 15⟩]⟩,⟨43,[(27,1),(53,1)],[(6,1)],[⟨28,4716,actualTree 28 1 0⟩]⟩,⟨45,[(27,193),(53,1),(55,1)],[(6,1)],[⟨28,4523,actualTree 28 2 242⟩]⟩,⟨49,[(17,1),(27,1),(53,1),(55,3),(62,2039)],[(6,2),(8,6),(47,1)],[⟨14,2937,actualTree 14 1 65⟩]⟩,⟨51,[(11,1),(17,1),(27,1),(31,3),(44,6),(53,1),(55,1)],[(6,1)],[⟨9,3453,actualTree 9 1 0⟩]⟩]
theorem paidPage2 : directSix2.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix2):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix2 paidPage2
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix3:List ActualTicket:=[⟨52,[(14,1769),(17,1)],[],[⟨15,3442,actualTree 15 2 159⟩]⟩,⟨54,[(18,1440)],[(12,1),(52,2)],[⟨19,(-420),actualTree 19 3 132⟩]⟩,⟨59,[(17,1),(53,3),(62,1)],[(47,2)],[⟨18,13533,actualTree 18 1 0⟩]⟩,⟨60,[(15,1),(19,2),(44,6)],[(1,1)],[⟨9,3458,actualTree 9 2 158⟩]⟩,⟨62,[(17,1),(27,1),(53,1),(55,1)],[(6,1),(8,6),(47,1)],[⟨27,6683,actualTree 27 1 0⟩]⟩,⟨64,[(17,1),(27,1),(53,1),(55,1),(63,746)],[(6,1),(40,1),(47,1)],[⟨32,(-27642),actualTree 32 1 49⟩]⟩]
theorem paidPage3 : directSix3.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix3):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix3 paidPage3
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix4:List ActualTicket:=[⟨65,[(17,1),(27,1),(53,1),(55,1),(62,1),(63,442)],[(8,6),(40,1),(47,1)],[⟨14,4096,actualTree 14 2 196⟩,⟨32,(-29344),actualTree 32 3 199⟩,⟨28,1872,actualTree 28 2 197⟩]⟩,⟨67,[(17,1),(27,1),(31,358),(53,1),(55,1)],[(6,1),(47,1)],[⟨32,(-27253),actualTree 32 2 113⟩]⟩,⟨69,[(17,1),(27,1),(44,6),(53,1),(55,403)],[(47,1)],[⟨9,3055,actualTree 9 1 0⟩]⟩,⟨71,[(17,1),(27,1),(44,6),(53,1),(55,1),(62,1)],[(47,1)],[⟨9,3456,actualTree 9 1 0⟩]⟩,⟨72,[(17,1),(27,1),(44,6),(53,1),(55,3),(62,1)],[(47,1)],[⟨9,3454,actualTree 9 1 0⟩]⟩,⟨75,[(44,2),(53,3)],[],[⟨20,19133,actualTree 20 1 0⟩]⟩]
theorem paidPage4 : directSix4.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix4):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix4 paidPage4
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix5:List ActualTicket:=[⟨76,[(24,824)],[],[⟨25,3952,actualTree 25 1 6⟩]⟩,⟨77,[(15,1),(17,1067),(44,928)],[(1,1)],[⟨18,11006,actualTree 18 1 0⟩,⟨9,777,actualTree 9 1 0⟩,⟨15,2698,actualTree 15 1 40⟩]⟩,⟨78,[(17,1),(27,1),(31,2),(44,6),(49,1),(53,1),(55,1)],[(6,1),(47,1)],[⟨9,3452,actualTree 9 1 6⟩,⟨18,10670,actualTree 18 1 0⟩]⟩,⟨81,[(9,940),(15,1),(19,2),(26,365)],[(9,2)],[⟨27,4193,actualTree 27 1 0⟩,⟨10,(-2900),actualTree 10 3 195⟩]⟩,⟨82,[(14,3),(15,1),(19,2)],[(54,24)],[⟨15,4522,actualTree 15 2 396⟩,⟨10,(-3432),actualTree 10 6 395⟩]⟩,⟨83,[(15,1),(19,2),(26,365),(34,2422)],[],[⟨27,3905,actualTree 27 1 0⟩]⟩]
theorem paidPage5 : directSix5.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix5):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix5 paidPage5
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix6:List ActualTicket:=[⟨84,[(7,2420),(15,1),(19,2),(26,365)],[],[⟨27,3907,actualTree 27 1 0⟩]⟩,⟨85,[(15,89),(19,2),(44,337)],[(1,1)],[⟨9,3039,actualTree 9 5 376⟩]⟩,⟨88,[(61,2556)],[],[⟨31,445,actualTree 31 3 129⟩]⟩,⟨89,[(27,1),(39,116),(53,3)],[(6,1)],[⟨14,4096,actualTree 14 3 312⟩,⟨6,(-926),actualTree 6 5 164⟩,⟨28,2048,actualTree 28 4 315⟩,⟨10,(-3968),actualTree 10 4 310⟩]⟩,⟨91,[(53,3),(55,403)],[(8,6)],[⟨14,4096,actualTree 14 1 26⟩,⟨6,(-926),actualTree 6 5 164⟩,⟨28,1881,actualTree 28 2 160⟩]⟩,⟨92,[(44,2),(53,3),(55,3),(62,1)],[(8,4)],[⟨28,4706,actualTree 28 1 2⟩]⟩]
theorem paidPage6 : directSix6.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix6):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix6 paidPage6
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix7:List ActualTicket:=[⟨94,[(27,1),(53,3)],[(6,1),(55,2)],[⟨28,4712,actualTree 28 1 2⟩]⟩,⟨96,[(11,1),(17,1),(53,3)],[(6,1)],[⟨18,13534,actualTree 18 1 0⟩]⟩,⟨97,[(17,1),(19,2),(53,3)],[(6,1)],[⟨18,13533,actualTree 18 1 0⟩]⟩,⟨99,[(14,2197),(15,1)],[(54,24)],[⟨6,(-727),actualTree 6 1 1⟩]⟩,⟨102,[(7,2),(14,937)],[(40,1),(54,24)],[⟨15,4248,actualTree 15 2 114⟩]⟩,⟨108,[(30,1610)],[],[⟨31,1391,actualTree 31 8 173⟩]⟩]
theorem paidPage7 : directSix7.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix7):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix7 paidPage7
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix8:List ActualTicket:=[⟨109,[(53,3),(62,1)],[],[⟨21,23392,actualTree 21 1 0⟩]⟩,⟨111,[(5,1),(57,1328)],[(40,1)],[⟨29,1461,actualTree 29 1 72⟩,⟨6,(-1166),actualTree 6 3 403⟩]⟩,⟨112,[(14,219),(15,1)],[(54,24)],[⟨15,4968,actualTree 15 2 377⟩]⟩,⟨114,[(19,2),(26,365),(49,619)],[(40,1)],[⟨10,(-3198),actualTree 10 1 1⟩,⟨25,2526,actualTree 25 1 0⟩,⟨27,4193,actualTree 27 1 0⟩]⟩,⟨117,[(19,2),(26,365),(31,2)],[(40,1)],[⟨27,4193,actualTree 27 1 0⟩,⟨16,47535,actualTree 16 2 118⟩]⟩,⟨119,[(19,2),(26,365)],[(40,1)],[⟨27,4193,actualTree 27 1 0⟩,⟨16,47537,actualTree 16 2 179⟩]⟩]
theorem paidPage8 : directSix8.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix8):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix8 paidPage8
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix9:List ActualTicket:=[⟨122,[(19,2),(26,365),(49,1),(63,2)],[],[⟨27,4193,actualTree 27 1 0⟩,⟨32,(-27628),actualTree 32 1 6⟩]⟩,⟨125,[(13,276),(51,2255)],[],[⟨26,(-301),actualTree 26 1 0⟩]⟩,⟨127,[(43,2116)],[],[⟨22,243,actualTree 22 1 69⟩]⟩,⟨129,[(55,657),(62,1)],[(8,6)],[⟨14,4327,actualTree 14 1 52⟩]⟩,⟨130,[(19,3),(49,831),(53,3),(62,1)],[],[⟨25,2736,actualTree 25 1 0⟩,⟨18,10671,actualTree 18 1 0⟩,⟨27,3825,actualTree 27 1 0⟩,⟨10,(-2893),actualTree 10 1 2⟩]⟩,⟨131,[(53,3),(62,1)],[],[⟨27,6691,actualTree 27 1 0⟩]⟩]
theorem paidPage9 : directSix9.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix9):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix9 paidPage9
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix10:List ActualTicket:=[⟨133,[(19,2),(26,365),(31,2),(63,2)],[(40,1)],[⟨27,4193,actualTree 27 1 0⟩,⟨10,(-2638),actualTree 10 2 345⟩,⟨8,676,actualTree 8 8 363⟩]⟩,⟨136,[(21,1801)],[],[⟨22,558,actualTree 22 2 368⟩]⟩,⟨137,[(27,404)],[(55,1)],[⟨28,4314,actualTree 28 1 6⟩]⟩,⟨138,[(15,1),(56,2256)],[],[⟨19,(-1234),actualTree 19 5 330⟩]⟩,⟨140,[(19,2),(26,365),(31,358),(55,1)],[(40,1)],[⟨27,4193,actualTree 27 1 0⟩,⟨16,47178,actualTree 16 1 30⟩]⟩,⟨142,[(5,9),(54,2415)],[(40,1)],[⟨6,(-930),actualTree 6 3 233⟩]⟩]
theorem paidPage10 : directSix10.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix10):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix10 paidPage10
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix11:List ActualTicket:=[⟨144,[(15,89),(19,3)],[(40,1)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨16,47943,actualTree 16 5 178⟩]⟩,⟨146,[(15,1),(49,619)],[],[⟨25,2526,actualTree 25 1 0⟩,⟨6,(-1138),actualTree 6 1 0⟩,⟨10,(-2700),actualTree 10 4 117⟩]⟩,⟨148,[(19,2),(26,365),(63,442)],[(40,1)],[⟨27,4193,actualTree 27 1 0⟩,⟨32,(-28068),actualTree 32 2 337⟩]⟩,⟨150,[(24,1063)],[],[⟨25,3713,actualTree 25 1 37⟩]⟩,⟨151,[(5,2819)],[],[⟨6,(-1324),actualTree 6 4 248⟩]⟩,⟨152,[(15,1)],[],[⟨20,19137,actualTree 20 1 0⟩]⟩]
theorem paidPage11 : directSix11.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix11):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix11 paidPage11
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix12:List ActualTicket:=[⟨153,[(15,1),(27,1),(55,203),(62,2039)],[(8,6)],[⟨6,(-755),actualTree 6 1 1⟩]⟩,⟨154,[(15,1),(27,193),(55,1)],[(55,2)],[⟨28,4522,actualTree 28 1 0⟩]⟩,⟨155,[(15,1),(62,2039)],[],[⟨6,(-626),actualTree 6 1 8⟩,⟨9,678,actualTree 9 2 235⟩]⟩,⟨157,[(15,1),(27,1)],[(55,2)],[⟨28,4715,actualTree 28 1 0⟩]⟩,⟨161,[(11,1),(17,1),(62,2266)],[],[⟨6,(-773),actualTree 6 3 344⟩]⟩,⟨163,[(31,1774)],[],[⟨16,46500,actualTree 16 1 59⟩]⟩]
theorem paidPage12 : directSix12.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix12):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix12 paidPage12
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix13:List ActualTicket:=[⟨165,[(63,1810)],[(40,1)],[⟨16,46463,actualTree 16 1 59⟩]⟩,⟨167,[(20,1912)],[],[⟨21,21484,actualTree 21 5 127⟩]⟩,⟨168,[(9,1409)],[],[⟨10,(-2630),actualTree 10 4 226⟩]⟩,⟨170,[(15,1),(27,1),(55,1)],[(8,6),(55,2)],[⟨21,23385,actualTree 21 1 0⟩]⟩,⟨172,[(15,1),(27,1),(55,1)],[(8,6),(55,2)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨25,4527,actualTree 25 1 6⟩]⟩,⟨174,[(15,1),(27,1),(31,90),(55,1)],[(8,6),(55,2)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨16,47935,actualTree 16 1 9⟩]⟩]
theorem paidPage13 : directSix13.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix13):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix13 paidPage13
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix14:List ActualTicket:=[⟨175,[(15,1),(19,3),(27,1),(55,1)],[(8,6),(55,2)],[⟨6,(-1080),actualTree 6 1 1⟩,⟨10,(-2897),actualTree 10 6 140⟩,⟨8,844,actualTree 8 7 157⟩,⟨16,45925,actualTree 16 2 141⟩]⟩,⟨177,[(15,1),(27,1),(44,6),(55,1)],[(55,116)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨9,3105,actualTree 9 2 200⟩]⟩,⟨178,[(15,1),(27,1),(55,1),(63,4)],[(8,6),(55,116)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨32,(-27256),actualTree 32 1 5⟩]⟩,⟨179,[(15,1),(27,1),(44,6),(55,1)],[(55,2)],[⟨6,(-1138),actualTree 6 1 0⟩,⟨9,3219,actualTree 9 2 200⟩]⟩,⟨183,[(26,1646)],[],[⟨27,5049,actualTree 27 3 166⟩]⟩,⟨186,[(14,2),(53,3),(62,1)],[(40,1)],[⟨9,3461,actualTree 9 1 0⟩]⟩]
theorem paidPage14 : directSix14.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix14):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix14 paidPage14
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix15:List ActualTicket:=[⟨187,[(14,2),(53,3),(62,1)],[],[⟨9,3462,actualTree 9 1 0⟩]⟩,⟨188,[(14,2),(44,6),(53,3),(62,1),(63,442)],[(40,1)],[⟨18,10671,actualTree 18 1 0⟩,⟨27,3825,actualTree 27 1 0⟩,⟨21,20526,actualTree 21 1 0⟩,⟨32,(-27348),actualTree 32 2 174⟩]⟩,⟨191,[(53,1601)],[(6,1)],[⟨18,11938,actualTree 18 7 241⟩]⟩,⟨193,[(27,2529)],[(55,1)],[⟨28,2189,actualTree 28 2 112⟩]⟩,⟨195,[(19,1119)],[],[⟨10,(-2513),actualTree 10 6 208⟩,⟨20,16440,actualTree 20 2 209⟩]⟩,⟨197,[(17,1776)],[(47,1)],[⟨18,11763,actualTree 18 4 244⟩]⟩]
theorem paidPage15 : directSix15.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix15):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix15 paidPage15
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix16:List ActualTicket:=[⟨199,[(49,993)],[],[⟨10,(-3101),actualTree 10 4 399⟩,⟨25,2792,actualTree 25 2 400⟩]⟩,⟨200,[(62,1857)],[],[⟨21,21539,actualTree 21 4 307⟩]⟩,⟨201,[(15,1),(25,2077)],[],[⟨26,152,actualTree 26 3 135⟩]⟩,⟨202,[(9,1270),(13,454)],[],[⟨10,(-3034),actualTree 10 2 316⟩,⟨14,2209,actualTree 14 6 342⟩]⟩,⟨203,[(9,1270),(13,276)],[],[⟨10,(-3034),actualTree 10 2 316⟩,⟨14,2387,actualTree 14 4 322⟩]⟩,⟨204,[(14,2),(31,1),(53,3),(62,1)],[],[⟨18,10671,actualTree 18 1 0⟩,⟨27,3825,actualTree 27 1 0⟩,⟨21,20526,actualTree 21 1 0⟩,⟨32,(-26900),actualTree 32 2 227⟩]⟩]
theorem paidPage16 : directSix16.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix16):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix16 paidPage16
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix17:List ActualTicket:=[⟨205,[(14,2),(19,3),(53,3),(62,1)],[(40,1)],[⟨9,3458,actualTree 9 1 0⟩]⟩,⟨206,[(14,2),(53,3),(62,1)],[(40,1)],[⟨9,3461,actualTree 9 1 0⟩]⟩,⟨207,[(8,2620),(15,1)],[],[⟨9,847,actualTree 9 4 367⟩]⟩,⟨209,[(39,1559),(53,1)],[],[⟨20,17578,actualTree 20 1 73⟩]⟩,⟨210,[(15,1),(17,1067),(27,1),(62,725)],[(47,2)],[⟨9,1672,actualTree 9 1 0⟩]⟩,⟨211,[(15,1),(17,1067),(27,1),(39,116)],[(47,2)],[⟨18,11006,actualTree 18 1 0⟩,⟨10,(-2745),actualTree 10 4 231⟩]⟩]
theorem paidPage17 : directSix17.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix17):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix17 paidPage17
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def directSix18:List ActualTicket:=[⟨213,[(15,1),(17,1067),(44,6),(55,1)],[(47,2)],[⟨18,11006,actualTree 18 1 0⟩,⟨14,3577,actualTree 14 1 13⟩]⟩,⟨215,[(15,1),(17,1067),(19,2)],[],[⟨18,11006,actualTree 18 1 0⟩,⟨10,(-2628),actualTree 10 1 8⟩]⟩,⟨216,[(15,1),(17,1067)],[(47,2)],[⟨20,18068,actualTree 20 1 0⟩]⟩,⟨217,[(19,2),(24,599),(26,365)],[(40,1)],[⟨25,3809,actualTree 25 1 0⟩]⟩]
theorem paidPage18 : directSix18.all (CompactInvoice.trueTicket fastBook)=true:=by decide +kernel
theorem sixPhysicalTickets18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q) : BitProgram.excluded fastBook.menu q (seedTickets directSix18):=CompactInvoice.fromActualSparsePay fastBook fastGrounded q orig high directSix18 paidPage18
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid
open Room2.Sectioned
theorem boughtLiteral0 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 462896:=by
 exact Room2.NumberedGridCouponPay0.allWholeBoardsOfThisPage q orig high
theorem boughtLiteral1 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 13461618688:=by
 exact Room2.NumberedGridCouponPay1.allWholeBoardsOfThisPage q orig high
theorem boughtLiteral2 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 2858816131563520:=by
 have all:=sixPhysicalTickets2 q orig high
 have eqMask:seedTickets directSix2=2858816131563520:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral3 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 24810330347184062464:=by
 have all:=sixPhysicalTickets3 q orig high
 have eqMask:seedTickets directSix3=24810330347184062464:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral4 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 45637244838357430697984:=by
 have all:=sixPhysicalTickets4 q orig high
 have eqMask:seedTickets directSix4=45637244838357430697984:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral5 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 17453866520686208709820416:=by
 have all:=sixPhysicalTickets5 q orig high
 have eqMask:seedTickets directSix5=17453866520686208709820416:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral6 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 8414123704517819055954984960:=by
 have all:=sixPhysicalTickets6 q orig high
 have eqMask:seedTickets directSix6=8414123704517819055954984960:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral7 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 330480472887625118187070202839040:=by
 have all:=sixPhysicalTickets7 q orig high
 have eqMask:seedTickets directSix7=330480472887625118187070202839040:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral8 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 859974167194830825975363454527078400:=by
 have all:=sixPhysicalTickets8 q orig high
 have eqMask:seedTickets directSix8=859974167194830825975363454527078400:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral9 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 4981946528201864691643468861930731470848:=by
 have all:=sixPhysicalTickets9 q orig high
 have eqMask:seedTickets directSix9=4981946528201864691643468861930731470848:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral10 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 7589657911804611489087107244158158188314624:=by
 have all:=sixPhysicalTickets10 q orig high
 have eqMask:seedTickets directSix10=7589657911804611489087107244158158188314624:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral11 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 10459049498110862253380251869872081546304815104:=by
 have all:=sixPhysicalTickets11 q orig high
 have eqMask:seedTickets directSix11=10459049498110862253380251869872081546304815104:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral12 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 14877629948766925800151572945541537301653750808576:=by
 have all:=sixPhysicalTickets12 q orig high
 have eqMask:seedTickets directSix12=14877629948766925800151572945541537301653750808576:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral13 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 32036115890293391967024771533140923790858041342033920:=by
 have all:=sixPhysicalTickets13 q orig high
 have eqMask:seedTickets directSix13=32036115890293391967024771533140923790858041342033920:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral14 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 111728503026253709579688237948177228918203699126698246144:=by
 have all:=sixPhysicalTickets14 q orig high
 have eqMask:seedTickets directSix14=111728503026253709579688237948177228918203699126698246144:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral15 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 267365302041626433784630655744751541410859702212639970033664:=by
 have all:=sixPhysicalTickets15 q orig high
 have eqMask:seedTickets directSix15=267365302041626433784630655744751541410859702212639970033664:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral16 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 50618548394158193679571805908746621979449394304157974311993344:=by
 have all:=sixPhysicalTickets16 q orig high
 have eqMask:seedTickets directSix16=50618548394158193679571805908746621979449394304157974311993344:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral17 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 6119220072538234969263791647635147190404549000324875116827639808:=by
 have all:=sixPhysicalTickets17 q orig high
 have eqMask:seedTickets directSix17=6119220072538234969263791647635147190404549000324875116827639808:=by decide +kernel
 rwa [eqMask] at all
theorem boughtLiteral18 (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 381757057298519801779952850353305317155994720826990528296877293568:=by
 have all:=sixPhysicalTickets18 q orig high
 have eqMask:seedTickets directSix18=381757057298519801779952850353305317155994720826990528296877293568:=by decide +kernel
 rwa [eqMask] at all
theorem paidInput (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.excluded fastBook.menu q 387927163396514790599570594314915518314036817769628817808605777968:=by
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
 exact p18
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
open Finset
namespace Grid.Sheet.Corner
open Grid
structure PhysicalDual where
 row : Array Int
 column : Array Int
 gap : Int
end Grid.Sheet.Corner
end
section
namespace Grid.Sheet.Corner
open Grid
def thirtyTwoGenuineTileAndChairPayRows : Array (Array Int) := #[#[0,0,0,104,2,2,0,85,1,83,2,88,2,359,88,86,0,87,(-1),88,83,83,2,2869,1,83,86,95,1,2869,1,85,1,1,83,2869,0,1,1,97,0,2869,0,83,94,3,0,2869,0,86,1,83,0,96,83,95,83,0,0,2869,0,0,97,85],#[(-2869),(-94),(-86),(-83),(-83),(-83),(-96),(-2869),(-95),(-86),(-2),(-1),1,(-1),(-359),(-97),(-83),(-1),0,0,0,(-2),(-1),(-88),(-83),(-3),0,0,0,(-2),(-104),(-83),(-85),0,0,0,0,(-2),(-1),(-83),(-85),(-1),0,0,0,(-2),(-1),(-87),(-2869),(-86),(-1),0,1,(-1),(-88),(-95),(-2869),(-2869),(-88),(-83),(-83),(-85),(-97),(-2869)],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-701),(-4),(-696),(-4),(-1971),(-696),(-698),(-10),(-697),(-14),(-696),(-701),(-701),0,899,(-690),(-701),(-698),(-689),(-12),899,(-12),(-699),(-690),(-690),(-699),899,0,(-690),(-690),(-687),0,899,0,(-701),(-690),(-10),0,899,(-10),(-698),(-690),(-701),0,(-688),(-699),(-689),(-699),(-13),0,899,0,(-13),(-687),(-699)],#[(-899),690,698,701,699,701,688,(-899),689,698,690,12,14,690,1971,687,701,690,10,0,0,4,690,696,699,10,0,0,0,0,(-91),701,699,10,0,0,0,4,12,701,699,690,10,0,0,4,690,697,(-899),698,690,13,14,690,696,689,(-899),(-899),696,701,699,699,687,(-899)],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-698),(-4),(-693),(-4),1716,(-693),(-695),(-10),(-694),(-14),(-693),(-698),(-698),0,1716,(-690),(-698),(-695),(-686),(-12),1716,(-12),(-696),(-690),(-690),(-699),1716,0,(-690),(-690),(-687),0,1716,0,(-698),(-687),(-10),0,1716,(-10),(-695),(-690),(-698),0,1719,(-699),(-684),(-697),(-13),0,1716,0,(-13),(-687),(-696)],#[(-1716),(-1716),695,698,699,698,688,(-1716),684,695,690,12,14,690,(-1716),687,698,690,10,0,0,4,690,693,697,10,0,0,0,0,(-91),698,699,10,0,0,0,4,12,698,696,690,10,0,0,4,690,694,(-1716),695,690,13,14,690,693,686,(-1716),(-1716),693,698,699,696,687,(-1716)],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-698),(-4),1419,(-4),1419,(-693),(-695),(-10),(-694),(-14),(-693),(-698),(-698),0,1419,(-690),(-698),(-695),1419,(-12),1419,(-12),(-696),(-690),(-690),(-699),1419,0,(-690),(-690),(-687),0,1419,0,(-698),(-687),(-10),0,1419,(-10),(-695),(-690),(-698),0,1422,(-699),1419,(-697),(-13),0,1419,0,(-13),(-687),(-696)],#[(-1419),(-1419),695,698,699,698,688,(-1419),(-1419),695,690,12,14,690,(-1419),687,698,690,10,0,0,4,690,(-1419),697,10,0,0,0,0,(-91),698,699,10,0,0,0,4,12,698,696,690,10,0,0,4,690,694,(-1419),695,690,13,14,690,693,(-1419),(-1419),(-1419),693,698,699,696,687,(-1419)],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-701),(-4),965,(-4),965,(-699),(-701),(-10),(-700),(-14),(-698),(-701),(-701),0,965,(-690),(-701),(-701),965,(-12),965,(-12),(-701),(-690),(-690),(-699),965,0,(-690),(-690),965,0,965,0,(-701),(-1144),(-10),0,965,(-10),(-701),(-690),(-701),0,968,(-699),965,(-699),(-13),0,965,0,(-13),(-1145),(-702)],#[(-965),(-965),701,701,699,701,1146,(-965),(-965),701,690,12,14,690,(-965),(-965),701,690,10,0,0,4,690,(-965),699,10,0,0,0,0,(-91),701,699,10,0,0,0,4,12,701,702,690,10,0,0,4,690,700,(-965),701,690,13,14,690,699,(-965),(-965),(-965),698,701,699,701,1144,(-965)],#[0,0,0,104,2,2,0,85,1,83,2,2062,2,2062,90,87,0,2062,(-1),89,84,83,2,2062,1,83,2062,2062,1,2062,1,86,1,1,83,2062,0,1,1,2062,0,2062,0,84,95,3,0,2062,0,87,1,84,0,2065,83,2062,83,0,0,2062,0,0,2063,86],#[(-2062),(-2062),(-87),(-83),(-83),(-84),(-2062),(-2062),(-2062),(-88),(-2),(-1),1,(-1),(-2062),(-2062),(-84),(-1),0,0,0,(-2),(-1),(-2062),(-83),(-3),0,0,0,(-2),(-104),(-84),(-85),0,0,0,0,(-2),(-1),(-83),(-86),(-1),0,0,0,(-2),(-1),(-2062),(-2062),(-87),(-1),0,1,(-1),(-2062),(-2062),(-2062),(-2062),(-89),(-83),(-83),(-86),(-95),(-2062)],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-701),(-4),2165,(-4),2165,(-699),(-701),(-10),365,(-14),(-699),(-701),(-701),0,2165,(-690),(-701),(-701),(-704),(-12),2165,(-12),(-702),(-690),(-690),(-699),2165,0,(-690),(-690),(-705),0,2165,0,(-702),(-705),(-10),0,2165,(-10),(-701),(-690),(-702),0,2165,(-699),(-704),(-699),(-13),0,2165,0,(-13),(-705),(-702)],#[(-2165),705,701,701,699,702,(-2165),(-2165),704,701,690,12,14,690,(-2165),705,702,690,10,0,0,4,690,(-2165),699,10,0,0,0,0,(-91),701,699,10,0,0,0,4,12,701,702,690,10,0,0,4,690,(-365),(-2165),701,690,13,14,690,699,704,(-2165),(-2165),699,701,699,702,705,(-2165)],#[0,0,0,104,2,2,0,85,1,83,2,2866,2,2866,85,90,0,1156,(-1),92,87,87,2,2866,1,87,457,99,1,2866,1,89,1,1,83,2866,0,1,1,215,0,2866,0,87,98,3,0,2866,0,90,1,87,0,2866,83,99,83,0,0,2866,0,0,824,89],#[(-2866),(-98),(-90),(-87),(-83),(-87),(-2866),(-2866),(-99),(-83),(-2),(-1),1,(-1),(-2866),(-824),(-87),(-1),0,0,0,(-2),(-1),(-2866),(-83),(-3),0,0,0,(-2),(-104),(-87),(-85),0,0,0,0,(-2),(-1),(-87),(-89),(-1),0,0,0,(-2),(-1),(-1156),(-2866),(-457),(-1),0,1,(-1),(-85),(-99),(-2866),(-2866),(-92),(-87),(-83),(-89),(-215),(-2866)],#[0,0,0,0,0,(-1),0,(-1),(-1),(-1),0,(-2117),0,(-1),(-1),1,0,(-1),(-1),1,(-1),(-1),0,(-1),(-1),(-1),(-1),(-1),0,(-1),0,1,(-1),(-1),(-1),(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),(-1),0,0,(-1),0,1,(-1),(-1),0,(-1),(-1),(-1),(-1),0,0,(-1),0,0,(-1),1],#[1,1,(-1),1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,0,0,0,0,1,2117,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,1,1,1,(-1),1,1,(-1),1,1],#[0,0,0,0,0,(-1),0,(-1),(-1),(-1),0,(-1461),0,(-1),(-1),1,0,1066,(-1),1,(-1),(-1),0,(-1),(-1),(-1),(-1),(-1),0,(-1),0,1,(-1),(-1),(-1),(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),(-1),0,0,(-1),0,1,(-1),(-1),0,(-1),(-1),(-1),(-1),0,0,(-1),0,0,(-1),1],#[1,1,(-1),1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,0,0,0,0,1,1461,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,1,1,1,1,(-1),1,1,1,1,1],#[0,0,0,104,2,105,0,98,1,96,2,1459,2,1459,98,515,0,2526,(-1),426,100,100,2,1459,1,100,1459,1143,1,1459,1,426,1,1,96,1459,0,1,1,1259,0,1459,0,125,1142,3,0,1459,0,515,1,422,0,1459,96,1143,96,0,0,1459,0,0,1459,426],#[(-1459),(-1142),(-515),(-100),(-96),(-424),(-1459),(-1459),(-1143),(-96),(-105),(-1),1,(-1),(-1459),(-1459),(-422),(-1),0,0,0,(-2),(-1),(-1459),(-96),(-3),0,0,0,(-2),(-104),(-125),(-98),0,0,0,0,(-2),(-1),(-100),(-514),(-1),0,0,0,(-2),(-1),(-424),(-1459),(-1459),(-1),0,1,(-1),(-98),(-1143),(-1459),(-1459),(-426),(-100),(-96),(-1459),(-1259),(-1459)],#[0,0,0,104,2,105,0,98,1,96,2,1412,2,1412,98,515,0,2479,(-1),426,100,100,2,1412,1,100,1412,1143,1,1412,1,426,1,1,96,1412,0,1,1,1259,0,1412,0,125,1142,3,0,1412,0,515,1,422,0,1412,96,1143,96,0,0,1412,0,0,1412,426],#[(-1412),(-1142),(-515),(-100),(-96),(-424),(-1412),(-1412),(-1143),(-96),(-105),(-1),1,(-1),(-1412),(-1412),(-422),(-1),0,0,0,(-2),(-1),(-1412),(-96),(-3),0,0,0,(-2),(-104),(-125),(-98),0,0,0,0,(-2),(-1),(-100),(-514),(-1),0,0,0,(-2),(-1),(-424),(-1412),(-1412),(-1),0,1,(-1),(-98),(-1143),(-1412),(-1412),(-426),(-100),(-96),(-1412),(-1259),(-1412)],#[0,0,0,0,0,(-1),0,(-1),(-1),(-1),0,(-2139),0,(-1),(-1),(-1),0,2,(-1),4,(-1),(-1),0,(-1),(-1),(-1),364,(-1),0,(-1),0,1,(-1),(-1),(-1),(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),(-1),0,0,(-1),0,0,(-1),(-1),0,(-1),(-1),(-1),(-1),0,0,(-1),0,0,(-1),1],#[1,1,(-1),1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,0,0,0,0,1,2139,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,1,(-2),1,1,1,0,1,1,1,1,1,1,1,1,1,(-1),1,1],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-698),(-4),1420,(-4),1420,(-696),870,(-10),1421,(-14),1423,(-696),(-697),0,1420,(-690),(-697),1785,868,(-12),1420,(-12),870,(-690),(-690),(-699),1420,0,(-690),(-690),984,0,1420,0,(-672),867,(-10),0,1420,(-10),870,(-690),(-375),0,1420,(-699),868,(-697),(-13),0,1420,0,(-13),1421,870],#[(-1420),(-867),(-870),696,699,375,(-1420),(-1420),(-868),698,690,12,14,690,(-1420),(-1421),(-866),690,10,0,0,4,690,(-1420),697,10,0,0,0,0,(-91),672,699,10,0,0,0,4,12,697,(-869),690,10,0,0,4,690,(-1421),(-1420),(-870),690,13,14,690,696,(-868),(-1420),(-1420),(-1420),697,699,(-1420),(-984),(-1420)],#[0,0,0,0,0,(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),(-1),(-1),0,0,(-1),2,(-1),(-1),0,(-1),(-1),(-1),364,337,0,(-1),0,1652,(-1),(-1),(-1),(-1),0,(-1),(-1),(-1),0,(-1),0,(-1),336,0,0,(-1),0,(-1),(-1),(-1),0,(-1),(-1),330,(-1),0,0,(-1),0,0,2375,1652],#[1,(-336),1,1,1,1,1,1,(-330),1,1,0,1,1,1,1,(-1648),1,0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,1,0,1,1,1,0,1,1,1,(-1650),1,1,1,1,1,1,(-336),1],#[0,0,0,91,(-4),(-690),(-10),(-699),(-690),(-701),(-4),(-705),(-4),2054,(-701),(-694),(-10),(-424),(-14),(-704),(-701),(-701),0,2054,(-690),(-701),(-701),(-795),(-12),2054,(-12),(-704),(-690),(-690),(-699),2054,0,(-690),(-690),(-796),0,2054,0,(-705),(-796),(-10),0,2054,(-10),(-533),(-690),(-705),0,2055,(-699),(-793),(-699),(-13),0,2054,0,(-13),(-796),(-704)],#[(-2054),794,425,701,699,705,797,(-2054),802,701,690,12,14,690,(-2054),796,705,690,10,0,0,4,690,705,699,10,0,0,0,0,(-91),701,699,10,0,0,0,4,12,701,534,690,10,0,0,4,690,706,(-2054),694,690,13,14,690,701,(-2054),(-2054),(-2054),704,701,699,704,796,(-2054)]]
def wageAt (n k : Nat) : Int := (((thirtyTwoGenuineTileAndChairPayRows[n]?).getD #[])[k]?).getD 0
end Grid.Sheet.Corner
end
section
open Finset
namespace Grid.Sheet.Corner.CompactInvoice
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
end Grid.Sheet.Corner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.Corner.CompactInvoice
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
end Grid.Sheet.Corner.CompactInvoice
end
section
namespace Grid.Sheet.Corner.SparseChairBytes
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
end Grid.Sheet.Corner.SparseChairBytes
end
section
open Finset
namespace Grid.Sheet.Corner.CompactInvoice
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
end Grid.Sheet.Corner.CompactInvoice
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep219
open Grid CompactInvoice Room2.Sectioned
def payments:List DirectPayroll:=[directPayroll 0 1 2869,directPayroll 2 3 2869]
theorem receipt:auditedWages fastBook 219 208 [] payments=true:=by decide +kernel
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 219 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 208 i:=
 noActualOccupiedChairLost fastBook fastGrounded q orig 219 208 fit high [] payments receipt (by simp)
end Grid.Sheet.Corner.Room2.NarrowSweep219
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep28
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨6,(-926),actualTree 6 5 164⟩,⟨18,10670,actualTree 18 1 5⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 4 5 2414]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 28 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 80 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 28 80 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep28
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep24
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨6,(-628),actualTree 6 4 223⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 6 7 2117]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 24 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 37 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 24 37 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep24
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep56
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨6,(-626),actualTree 6 4 223⟩,⟨18,10671,actualTree 18 1 5⟩,⟨27,3825,actualTree 27 1 7⟩,⟨26,(-640),actualTree 26 12 220⟩,⟨21,20526,actualTree 21 3 211⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 8 9 2110]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 56 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 57 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 56 57 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep56

open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep86
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨27,4185,actualTree 27 1 0⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 24 25 2137]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 86 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 113 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 86 113 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep86
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep160
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨18,11006,actualTree 18 1 0⟩,⟨9,645,actualTree 9 5 295⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 22 23 1412]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 160 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 180 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 160 180 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep160

open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep169
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨18,10671,actualTree 18 1 0⟩,⟨27,3825,actualTree 27 1 0⟩,⟨21,20526,actualTree 21 1 0⟩,⟨6,(-626),actualTree 6 2 221⟩,⟨9,644,actualTree 9 7 289⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 10 11 2062]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 169 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 184 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 169 184 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep169
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep1
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 12 13 2869]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 1 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 0 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 1 0 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep1
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep6
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 14 15 2866]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 6 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 8 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 6 8 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep6
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep103
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨6,(-626),actualTree 6 1 8⟩,⟨26,(-640),actualTree 26 11 193⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 16 17 2115]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 103 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 132 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 103 132 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep103

open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep104
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨18,11006,actualTree 18 1 0⟩,⟨32,(-29759),actualTree 32 7 304⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 18 19 1459,CompactInvoice.directPayroll 20 21 1459]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 104 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 160 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 104 160 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep104
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep120
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨27,4193,actualTree 27 1 0⟩,⟨32,(-29754),actualTree 32 3 281⟩,⟨26,(-640),actualTree 26 12 279⟩,⟨22,(-511),actualTree 22 12 270⟩,⟨10,(-4091),actualTree 10 8 256⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 26 27 2118]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 120 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 121 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 120 121 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep120

open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep134
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[⟨27,4193,actualTree 27 1 0⟩,⟨9,939,actualTree 9 4 336⟩,⟨32,(-29755),actualTree 32 3 332⟩]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 28 29 (-598)]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 134 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 218 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 134 218 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep134
end
section
open Finset
namespace Grid.Sheet.Corner.Room2.NarrowSweep47
open Grid CompactInvoice Room2.Sectioned
def earnings:List Earned:=[]
def payments:List CompactInvoice.DirectPayroll:=[CompactInvoice.directPayroll 30 31 2855]
theorem pass (q:Board)(orig:∀i,q i∈fastBook.domain i)(fit:∀i,q i∈live fastBook 47 i)(high:550468 < Del8.original q):
 ∀i,q i∈live fastBook 48 i:=
 CompactInvoice.honestSweep fastBook fastGrounded q orig 47 48 fit high earnings payments (by decide +kernel)
end Grid.Sheet.Corner.Room2.NarrowSweep47
end
section
namespace Grid.Sheet.Corner.Room2
open Grid
def permitted: List (Nat × Nat) := [(219,208),(28,80),(24,37),(56,57),(169,184),(1,0),(6,8),(103,132),(104,160),(160,180),(86,113),(120,121),(134,218),(47,48)]
end Grid.Sheet.Corner.Room2
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid
open Room2.Sectioned
theorem sweepsSound (q:Board)(orig:∀i,q i∈fastBook.domain i)(high:550468 < Del8.original q):BitProgram.usable fastBook.menu q permitted:=by
 intro n m mem fit
 simp only [permitted,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with p|p|p|p|p|p|p|p|p|p|p|p|p|p
 · cases p
   exact (liveFromBits fastBook q 208).mpr (Room2.NarrowSweep219.pass q orig ((liveFromBits fastBook q 219).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 80).mpr (Room2.NarrowSweep28.pass q orig ((liveFromBits fastBook q 28).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 37).mpr (Room2.NarrowSweep24.pass q orig ((liveFromBits fastBook q 24).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 57).mpr (Room2.NarrowSweep56.pass q orig ((liveFromBits fastBook q 56).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 184).mpr (Room2.NarrowSweep169.pass q orig ((liveFromBits fastBook q 169).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 0).mpr (Room2.NarrowSweep1.pass q orig ((liveFromBits fastBook q 1).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 8).mpr (Room2.NarrowSweep6.pass q orig ((liveFromBits fastBook q 6).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 132).mpr (Room2.NarrowSweep103.pass q orig ((liveFromBits fastBook q 103).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 160).mpr (Room2.NarrowSweep104.pass q orig ((liveFromBits fastBook q 104).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 180).mpr (Room2.NarrowSweep160.pass q orig ((liveFromBits fastBook q 160).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 113).mpr (Room2.NarrowSweep86.pass q orig ((liveFromBits fastBook q 86).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 121).mpr (Room2.NarrowSweep120.pass q orig ((liveFromBits fastBook q 120).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 218).mpr (Room2.NarrowSweep134.pass q orig ((liveFromBits fastBook q 134).mp fit) high)
 · cases p
   exact (liveFromBits fastBook q 48).mpr (Room2.NarrowSweep47.pass q orig ((liveFromBits fastBook q 47).mp fit) high)
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order0:List BitProgram.Step:=[.fork ⟨185,63,[⟨.window 65828 true,[(44,62)],.next 186⟩,⟨.window 36029896530591744 true,[(44,62)],.next 187⟩,⟨.window 288230376151711744 true,[(63,58),(19,61),(44,62)],.next 205⟩,⟨.window 2305843009213693952 true,[(63,61),(19,58),(44,62)],.next 206⟩,⟨.window 4611686018427387904 true,[(63,62)],.next 188⟩,⟨.window 7241789300323451172 false,[],.empty 63⟩]⟩,.fork ⟨184,31,[⟨.window 256 true,[(31,8),(27,55)],.empty 55⟩,⟨.window 1099511627776 true,[(31,40)],.next 204⟩,⟨.window 36028797018963968 true,[(31,55),(27,8)],.empty 55⟩,⟨.window 36029896530592000 false,[],.next 185⟩]⟩,.sweep 169 184]
theorem physicalChecks0:BitProgram.honest fastBook.menu permitted order0 387927163396514790599570594314915518314036817769628817808605777968=true:=by decide +kernel
theorem advance0 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163396514790599570594314915518314036817769628817808605777968):BitProgram.excluded fastBook.menu q 387927163470075324849971572938410295903886009320234359510880686128:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order0 387927163396514790599570594314915518314036817769628817808605777968 done physicalChecks0
 have exactMask:BitProgram.roll order0 387927163396514790599570594314915518314036817769628817808605777968=387927163470075324849971572938410295903886009320234359510880686128:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order1:List BitProgram.Step:=[.fork ⟨110,26,[⟨.window 288793326105199104 true,[],.next 131⟩,⟨.window 288793326105199104 false,[(26,54)],.next 169⟩]⟩,.fork ⟨101,20,[⟨.window 24 true,[],.next 109⟩,⟨.window 24 false,[],.next 110⟩]⟩,.fork ⟨98,49,[⟨.window 288230376151711744 true,[(49,58),(19,61)],.next 130⟩,⟨.window 288230376151711744 false,[],.next 101⟩]⟩]
theorem physicalChecks1:BitProgram.honest fastBook.menu permitted order1 387927163470075324849971572938410295903886009320234359510880686128=true:=by decide +kernel
theorem advance1 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470075324849971572938410295903886009320234359510880686128):BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493540657645502545203248:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order1 387927163470075324849971572938410295903886009320234359510880686128 done physicalChecks1
 have exactMask:BitProgram.roll order1 387927163470075324849971572938410295903886009320234359510880686128=387927163470075324849971572938411596830314493540657645502545203248:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order2:List BitProgram.Step:=[.fork ⟨58,17,[⟨.window 2305843009213693988 true,[],.next 59⟩,⟨.window 2305843009213693988 false,[(17,47)],.next 98⟩]⟩,.fork ⟨57,62,[⟨.window 36028797018963968 true,[(62,55),(27,8)],.empty 55⟩,⟨.window 36028797018963968 false,[(62,6)],.next 58⟩]⟩,.sweep 56 57]
theorem physicalChecks2:BitProgram.honest fastBook.menu permitted order2 387927163470075324849971572938411596830314493540657645502545203248=true:=by decide +kernel
theorem advance2 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493540657645502545203248):BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493541162048660810698800:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order2 387927163470075324849971572938411596830314493540657645502545203248 done physicalChecks2
 have exactMask:BitProgram.roll order2 387927163470075324849971572938411596830314493540657645502545203248=387927163470075324849971572938411596830314493541162048660810698800:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order3:List BitProgram.Step:=[.fork ⟨55,39,[⟨.window 4611686018427387904 true,[(39,62)],.next 75⟩,⟨.window 4611686018427387904 false,[(39,15)],.next 56⟩]⟩,.fork ⟨37,19,[⟨.window 140737488355328 true,[(19,47)],.next 97⟩,⟨.window 140737488355328 false,[],.next 55⟩]⟩,.sweep 24 37]
theorem physicalChecks3:BitProgram.honest fastBook.menu permitted order3 387927163470075324849971572938411596830314493541162048660810698800=true:=by decide +kernel
theorem advance3 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493541162048660810698800):BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493541198077595285393456:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order3 387927163470075324849971572938411596830314493541162048660810698800 done physicalChecks3
 have exactMask:BitProgram.roll order3 387927163470075324849971572938411596830314493541162048660810698800=387927163470075324849971572938411596830314493541198077595285393456:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order4:List BitProgram.Step:=[.fork ⟨95,11,[⟨.window 140737488355328 true,[(11,47)],.next 96⟩,⟨.window 140737488355328 false,[(11,23)],.next 24⟩]⟩,.fork ⟨93,27,[⟨.window 4899916394579099648 true,[],.next 94⟩,⟨.window 4899916394579099648 false,[],.next 95⟩]⟩,.fork ⟨90,55,[⟨.window 64 true,[(55,6)],.next 91⟩,⟨.window 4611686018427387904 true,[(55,62),(39,15)],.next 92⟩,⟨.window 4611686018427387968 false,[],.next 93⟩]⟩]
theorem physicalChecks4:BitProgram.honest fastBook.menu permitted order4 387927163470075324849971572938411596830314493541198077595285393456=true:=by decide +kernel
theorem advance4 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596830314493541198077595285393456):BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596881070035151898668866149486640:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order4 387927163470075324849971572938411596830314493541198077595285393456 done physicalChecks4
 have exactMask:BitProgram.roll order4 387927163470075324849971572938411596830314493541198077595285393456=387927163470075324849971572938411596881070035151898668866149486640:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order5:List BitProgram.Step:=[.fork ⟨80,39,[⟨.window 36028797018963968 true,[(39,55)],.next 89⟩,⟨.window 36028797018963968 false,[],.next 90⟩]⟩,.sweep 28 80,.fork ⟨176,63,[⟨.window 36 true,[(44,8)],.next 177⟩,⟨.window 65792 true,[],.next 178⟩,⟨.window 7241788200811757568 true,[(44,8)],.next 179⟩,⟨.window 7241788200811823396 false,[],.empty 63⟩]⟩]
theorem physicalChecks5:BitProgram.honest fastBook.menu permitted order5 387927163470075324849971572938411596881070035151898668866149486640=true:=by decide +kernel
theorem advance5 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470075324849971572938411596881070035151898668866149486640):BitProgram.excluded fastBook.menu q 387927163470171105821275690992058993570268138401694454690729103408:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order5 387927163470075324849971572938411596881070035151898668866149486640 done physicalChecks5
 have exactMask:BitProgram.roll order5 387927163470075324849971572938411596881070035151898668866149486640=387927163470171105821275690992058993570268138401694454690729103408:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order6:List BitProgram.Step:=[.fork ⟨173,31,[⟨.window 258 true,[],.next 174⟩,⟨.window 36028797018963968 true,[(31,55),(39,15)],.empty 62⟩,⟨.window 288230376151711744 true,[(31,58),(19,61)],.next 175⟩,⟨.window 324259173170675970 false,[],.next 176⟩]⟩,.fork ⟨171,24,[⟨.window 1125899911036928 true,[],.next 172⟩,⟨.window 1125899911036928 false,[],.next 173⟩]⟩,.fork ⟨159,20,[⟨.window 551903297536 true,[],.next 170⟩,⟨.window 551903297536 false,[],.next 171⟩]⟩]
theorem physicalChecks6:BitProgram.honest fastBook.menu permitted order6 387927163470171105821275690992058993570268138401694454690729103408=true:=by decide +kernel
theorem advance6 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470171105821275690992058993570268138401694454690729103408):BitProgram.excluded fastBook.menu q 387927163470186072328792778103392858404797569497957241267935449136:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order6 387927163470171105821275690992058993570268138401694454690729103408 done physicalChecks6
 have exactMask:BitProgram.roll order6 387927163470171105821275690992058993570268138401694454690729103408=387927163470186072328792778103392858404797569497957241267935449136:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order7:List BitProgram.Step:=[.fork ⟨158,62,[⟨.window 2 true,[(62,1),(27,62)],.empty 55⟩,⟨.window 2 false,[],.next 159⟩]⟩,.fork ⟨156,55,[⟨.window 256 true,[(55,8)],.next 157⟩,⟨.window 256 false,[],.next 158⟩]⟩,.fork ⟨147,27,[⟨.window 256 true,[(27,8)],.next 154⟩,⟨.window 36028797018963968 true,[(27,55),(39,15),(62,1)],.next 155⟩,⟨.window 36028797018964224 false,[],.next 156⟩]⟩]
theorem physicalChecks7:BitProgram.honest fastBook.menu permitted order7 387927163470186072328792778103392858404797569497957241267935449136=true:=by decide +kernel
theorem advance7 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470186072328792778103392858404797569497957241267935449136):BitProgram.excluded fastBook.menu q 387927163470186072785690445730888265328581365467976871802462212144:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order7 387927163470186072328792778103392858404797569497957241267935449136 done physicalChecks7
 have exactMask:BitProgram.roll order7 387927163470186072328792778103392858404797569497957241267935449136=387927163470186072785690445730888265328581365467976871802462212144:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order8:List BitProgram.Step:=[.fork ⟨145,49,[⟨.window 32 true,[(49,5)],.next 146⟩,⟨.window 32 false,[],.next 147⟩]⟩,.fork ⟨143,15,[⟨.window 288230376151711744 true,[(15,58),(19,61)],.next 144⟩,⟨.window 288230376151711744 false,[(15,40)],.next 145⟩]⟩,.fork ⟨139,55,[⟨.window 36028797018963968 true,[(55,55),(39,15),(62,1)],.next 153⟩,⟨.window 36028797018963968 false,[],.next 143⟩]⟩]
theorem physicalChecks8:BitProgram.honest fastBook.menu permitted order8 387927163470186072785690445730888265328581365467976871802462212144=true:=by decide +kernel
theorem advance8 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470186072785690445730888265328581365467976871802462212144):BitProgram.excluded fastBook.menu q 387927163470186072785746894492172045968408377754854512967524225072:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order8 387927163470186072785690445730888265328581365467976871802462212144 done physicalChecks8
 have exactMask:BitProgram.roll order8 387927163470186072785690445730888265328581365467976871802462212144=387927163470186072785746894492172045968408377754854512967524225072:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order9:List BitProgram.Step:=[.fork ⟨132,39,[⟨.window 4611686018427387904 true,[(39,62)],.next 152⟩,⟨.window 4611686018427387904 false,[],.next 139⟩]⟩,.sweep 103 132,.fork ⟨214,19,[⟨.window 140737488355328 true,[(19,47)],.next 215⟩,⟨.window 288230376151711744 true,[(19,58),(15,40)],.next 216⟩,⟨.window 288371113640067072 false,[],.empty 19⟩]⟩]
theorem physicalChecks9:BitProgram.honest fastBook.menu permitted order9 387927163470186072785746894492172045968408377754854512967524225072=true:=by decide +kernel
theorem advance9 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 387927163470186072785746894492172045968408377754854512967524225072):BitProgram.excluded fastBook.menu q 414255236387325369460226406857607534924352368844820721663018995760:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order9 387927163470186072785746894492172045968408377754854512967524225072 done physicalChecks9
 have exactMask:BitProgram.roll order9 387927163470186072785746894492172045968408377754854512967524225072=414255236387325369460226406857607534924352368844820721663018995760:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order10:List BitProgram.Step:=[.fork ⟨212,55,[⟨.window 2 true,[(55,1)],.next 213⟩,⟨.window 2 false,[],.next 214⟩]⟩,.fork ⟨189,39,[⟨.window 36028797018963968 true,[(39,55)],.next 211⟩,⟨.window 36028797018963968 false,[(39,62)],.next 212⟩]⟩,.fork ⟨180,62,[⟨.window 36028797018963968 true,[(62,55)],.next 210⟩,⟨.window 36028797018963968 false,[(62,15)],.next 189⟩]⟩]
theorem physicalChecks10:BitProgram.honest fastBook.menu permitted order10 414255236387325369460226406857607534924352368844820721663018995760=true:=by decide +kernel
theorem advance10 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 414255236387325369460226406857607534924352368844820721663018995760):BitProgram.excluded fastBook.menu q 420837255402780406093047267925668961872391923503768210796601348144:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order10 414255236387325369460226406857607534924352368844820721663018995760 done physicalChecks10
 have exactMask:BitProgram.roll order10 414255236387325369460226406857607534924352368844820721663018995760=420837255402780406093047267925668961872391923503768210796601348144:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order11:List BitProgram.Step:=[.sweep 160 180,.sweep 104 160,.fork ⟨61,17,[⟨.pin 47,[],.next 103⟩,⟨.pin 61,[],.next 104⟩]⟩]
theorem physicalChecks11:BitProgram.honest fastBook.menu permitted order11 420837255402780406093047267925668961872391923503768210796601348144=true:=by decide +kernel
theorem advance11 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 420837255402780406093047267925668961872391923503768210796601348144):BitProgram.excluded fastBook.menu q 420837255402780407554548905256571900358486359874027497408998871088:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order11 420837255402780406093047267925668961872391923503768210796601348144 done physicalChecks11
 have exactMask:BitProgram.roll order11 420837255402780406093047267925668961872391923503768210796601348144=420837255402780407554548905256571900358486359874027497408998871088:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order12:List BitProgram.Step:=[.fork ⟨41,8,[⟨.window 274877906944 true,[(8,38)],.next 207⟩,⟨.window 274877906944 false,[],.next 61⟩]⟩,.fork ⟨40,14,[⟨.window 2147483648 true,[(14,31)],.next 112⟩,⟨.window 2147483648 false,[],.next 41⟩]⟩,.fork ⟨39,44,[⟨.window 1099511627776 true,[(44,40),(15,58)],.next 85⟩,⟨.window 1099511627776 false,[],.next 40⟩]⟩]
theorem physicalChecks12:BitProgram.honest fastBook.menu permitted order12 420837255402780407554548905256571900358486359874027497408998871088=true:=by decide +kernel
theorem advance12 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 420837255402780407554548905256571900358486359874027497408998871088):BitProgram.excluded fastBook.menu q 420837255402780407554548905256571900358486359874027501257289568304:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order12 420837255402780407554548905256571900358486359874027497408998871088 done physicalChecks12
 have exactMask:BitProgram.roll order12 420837255402780407554548905256571900358486359874027497408998871088=420837255402780407554548905256571900358486359874027501257289568304:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order13:List BitProgram.Step:=[.fork ⟨218,0,[⟨.window 18446744073709551615 true,[(19,61),(31,16)],.empty 63⟩]⟩,.sweep 134 218,.fork ⟨123,39,[⟨.window 4647714815446351872 true,[],.next 133⟩,⟨.window 4647714815446351872 false,[(39,15)],.next 134⟩]⟩]
theorem physicalChecks13:BitProgram.honest fastBook.menu permitted order13 420837255402780407554548905256571900358486359874027501257289568304=true:=by decide +kernel
theorem advance13 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 420837255402780407554548905256571900358486359874027501257289568304):BitProgram.excluded fastBook.menu q 842086422077009154346221037779958936540407730115429278389941768240:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order13 420837255402780407554548905256571900358486359874027501257289568304 done physicalChecks13
 have exactMask:BitProgram.roll order13 420837255402780407554548905256571900358486359874027501257289568304=842086422077009154346221037779958936540407730115429278389941768240:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order14:List BitProgram.Step:=[.fork ⟨121,31,[⟨.window 4 true,[(31,2)],.next 122⟩,⟨.window 4 false,[],.next 123⟩]⟩,.sweep 120 121,.fork ⟨118,63,[⟨.window 292 true,[],.next 119⟩,⟨.window 140737488355328 true,[(63,47),(17,61)],.empty 19⟩,⟨.window 2305843009213693952 true,[(63,61),(17,47)],.empty 19⟩,⟨.window 4611686018427387904 true,[(63,62)],.next 148⟩,⟨.window 6917669765129437476 false,[],.next 120⟩]⟩]
theorem physicalChecks14:BitProgram.honest fastBook.menu permitted order14 842086422077009154346221037779958936540407730115429278389941768240=true:=by decide +kernel
theorem advance14 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037779958936540407730115429278389941768240):BitProgram.excluded fastBook.menu q 842086422077009154346221037784278927526708706702366651335852888112:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order14 842086422077009154346221037779958936540407730115429278389941768240 done physicalChecks14
 have exactMask:BitProgram.roll order14 842086422077009154346221037779958936540407730115429278389941768240=842086422077009154346221037784278927526708706702366651335852888112:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order15:List BitProgram.Step:=[.fork ⟨116,31,[⟨.window 34 true,[],.next 117⟩,⟨.window 256 true,[(31,8)],.next 140⟩,⟨.window 140737488355328 true,[(31,47),(17,61)],.empty 19⟩,⟨.window 2305843009213693952 true,[(31,61),(17,47)],.empty 19⟩,⟨.window 2305983746702049570 false,[],.next 118⟩]⟩,.fork ⟨115,24,[⟨.window 1125899906842624 true,[(24,50)],.next 217⟩,⟨.window 1125899906842624 false,[],.next 116⟩]⟩,.fork ⟨113,49,[⟨.window 32 true,[(49,5)],.next 114⟩,⟨.window 32 false,[],.next 115⟩]⟩]
theorem physicalChecks15:BitProgram.honest fastBook.menu permitted order15 842086422077009154346221037784278927526708706702366651335852888112=true:=by decide +kernel
theorem advance15 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784278927526708706702366651335852888112):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245030612220708444240412610608:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order15 842086422077009154346221037784278927526708706702366651335852888112 done physicalChecks15
 have exactMask:BitProgram.roll order15 842086422077009154346221037784278927526708706702366651335852888112=842086422077009154346221037784413927245030612220708444240412610608:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order16:List BitProgram.Step:=[.sweep 86 113,.fork ⟨38,26,[⟨.pin 49,[],.next 39⟩,⟨.pin 58,[],.next 86⟩]⟩,.fork ⟨31,7,[⟨.window 562949953421312 true,[(7,49),(26,58),(15,40)],.next 84⟩,⟨.window 562949953421312 false,[],.next 38⟩]⟩]
theorem physicalChecks16:BitProgram.honest fastBook.menu permitted order16 842086422077009154346221037784413927245030612220708444240412610608=true:=by decide +kernel
theorem advance16 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245030612220708444240412610608):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780784619196464:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order16 842086422077009154346221037784413927245030612220708444240412610608 done physicalChecks16
 have exactMask:BitProgram.roll order16 842086422077009154346221037784413927245030612220708444240412610608=842086422077009154346221037784413927245107983473163780784619196464:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order17:List BitProgram.Step:=[.fork ⟨30,54,[⟨.window 1024 true,[(54,10)],.next 142⟩,⟨.window 1024 false,[],.next 31⟩]⟩,.fork ⟨26,34,[⟨.window 562949953421312 true,[(34,49),(26,58),(15,40)],.next 83⟩,⟨.window 562949953421312 false,[],.next 30⟩]⟩,.fork ⟨23,14,[⟨.window 16777264 true,[],.next 25⟩,⟨.window 4294967296 true,[(14,32)],.next 102⟩,⟨.window 288230376151711744 true,[(14,58),(26,49),(15,40)],.next 82⟩,⟨.window 2305843009213693952 true,[(14,61),(17,47),(19,58),(26,49),(15,40)],.next 99⟩,⟨.window 2594073389677150256 false,[],.next 26⟩]⟩]
theorem physicalChecks17:BitProgram.honest fastBook.menu permitted order17 842086422077009154346221037784413927245107983473163780784619196464=true:=by decide +kernel
theorem advance17 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780784619196464):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785768435760:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order17 842086422077009154346221037784413927245107983473163780784619196464 done physicalChecks17
 have exactMask:BitProgram.roll order17 842086422077009154346221037784413927245107983473163780784619196464=842086422077009154346221037784413927245107983473163780785768435760:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order18:List BitProgram.Step:=[.fork ⟨19,9,[⟨.window 562949953421312 true,[(9,49),(26,58),(15,40)],.next 81⟩,⟨.window 562949953421312 false,[],.next 23⟩]⟩,.fork ⟨15,5,[⟨.window 4202496 true,[],.next 18⟩,⟨.window 4202496 false,[],.next 19⟩]⟩,.fork ⟨14,57,[⟨.window 1024 true,[(57,10)],.next 111⟩,⟨.window 1024 false,[],.next 15⟩]⟩]
theorem physicalChecks18:BitProgram.honest fastBook.menu permitted order18 842086422077009154346221037784413927245107983473163780785768435760=true:=by decide +kernel
theorem advance18 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785768435760):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769009200:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order18 842086422077009154346221037784413927245107983473163780785768435760 done physicalChecks18
 have exactMask:BitProgram.roll order18 842086422077009154346221037784413927245107983473163780785768435760=842086422077009154346221037784413927245107983473163780785769009200:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order19:List BitProgram.Step:=[.fork ⟨13,44,[⟨.window 140737488355328 true,[(44,47),(17,61),(19,58),(26,49),(15,40)],.next 77⟩,⟨.window 288230376151711744 true,[(44,58),(26,49),(15,40)],.next 60⟩,⟨.window 288371113640067072 false,[],.next 14⟩]⟩,.fork ⟨11,15,[⟨.window 4311744512 true,[],.next 12⟩,⟨.window 4311744512 false,[],.next 13⟩]⟩,.fork ⟨10,63,[⟨.window 1099511627776 true,[(63,40)],.next 22⟩,⟨.window 1099511627776 false,[],.next 11⟩]⟩]
theorem physicalChecks19:BitProgram.honest fastBook.menu permitted order19 842086422077009154346221037784413927245107983473163780785769009200=true:=by decide +kernel
theorem advance19 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769009200):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769020464:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order19 842086422077009154346221037784413927245107983473163780785769009200 done physicalChecks19
 have exactMask:BitProgram.roll order19 842086422077009154346221037784413927245107983473163780785769009200=842086422077009154346221037784413927245107983473163780785769020464:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order20:List BitProgram.Step:=[.fork ⟨9,31,[⟨.window 1099511627776 true,[(31,40)],.next 21⟩,⟨.window 1099511627776 false,[],.next 10⟩]⟩,.fork ⟨8,24,[⟨.window 8192 true,[(24,13)],.next 76⟩,⟨.window 8192 false,[],.next 9⟩]⟩,.sweep 6 8]
theorem physicalChecks20:BitProgram.honest fastBook.menu permitted order20 842086422077009154346221037784413927245107983473163780785769020464=true:=by decide +kernel
theorem advance20 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769020464):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769021296:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order20 842086422077009154346221037784413927245107983473163780785769020464 done physicalChecks20
 have exactMask:BitProgram.roll order20 842086422077009154346221037784413927245107983473163780785769020464=842086422077009154346221037784413927245107983473163780785769021296:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order21:List BitProgram.Step:=[.fork ⟨2,26,[⟨.window 18014398509548032 true,[],.next 5⟩,⟨.window 18014398509548032 false,[],.next 6⟩]⟩,.fork ⟨0,49,[⟨.window 288230376151711744 true,[(49,58)],.next 17⟩,⟨.window 288230376151711744 false,[],.next 2⟩]⟩,.sweep 1 0]
theorem physicalChecks21:BitProgram.honest fastBook.menu permitted order21 842086422077009154346221037784413927245107983473163780785769021296=true:=by decide +kernel
theorem advance21 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769021296):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769021303:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order21 842086422077009154346221037784413927245107983473163780785769021296 done physicalChecks21
 have exactMask:BitProgram.roll order21 842086422077009154346221037784413927245107983473163780785769021296=842086422077009154346221037784413927245107983473163780785769021303:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order22:List BitProgram.Step:=[.fork ⟨3,17,[⟨.window 36 true,[],.next 4⟩,⟨.window 36 false,[],.next 1⟩]⟩,.fork ⟨7,27,[⟨.window 288230376151711744 true,[(27,58)],.next 29⟩,⟨.window 288230376151711744 false,[],.next 3⟩]⟩,.fork ⟨20,11,[⟨.window 140737488355328 true,[(11,47)],.next 16⟩,⟨.window 140737488355328 false,[(11,23)],.next 7⟩]⟩]
theorem physicalChecks22:BitProgram.honest fastBook.menu permitted order22 842086422077009154346221037784413927245107983473163780785769021303=true:=by decide +kernel
theorem advance22 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785769021303):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785770070015:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order22 842086422077009154346221037784413927245107983473163780785769021303 done physicalChecks22
 have exactMask:BitProgram.roll order22 842086422077009154346221037784413927245107983473163780785769021303=842086422077009154346221037784413927245107983473163780785770070015:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order23:List BitProgram.Step:=[.fork ⟨70,55,[⟨.window 2 true,[(55,1),(62,6),(27,62)],.next 71⟩,⟨.window 64 true,[(55,6),(62,47),(11,23),(27,62),(31,1)],.next 34⟩,⟨.window 4611686018427387904 true,[(55,62),(62,6)],.next 72⟩,⟨.window 4611686018427387970 false,[],.empty 55⟩]⟩,.fork ⟨68,39,[⟨.window 4611686018427387904 true,[(39,62),(62,15),(55,6)],.next 69⟩,⟨.window 4611686018427387904 false,[(39,15)],.next 70⟩]⟩,.fork ⟨66,31,[⟨.window 32 true,[(31,5),(17,2),(44,8)],.next 78⟩,⟨.window 256 true,[(31,8)],.next 67⟩,⟨.window 8388608 true,[(31,23),(11,47),(44,8)],.next 51⟩,⟨.window 140737488355328 true,[(31,47),(11,23),(44,8)],.next 33⟩,⟨.window 140737496744224 false,[(44,8)],.next 68⟩]⟩]
theorem physicalChecks23:BitProgram.honest fastBook.menu permitted order23 842086422077009154346221037784413927245107983473163780785770070015=true:=by decide +kernel
theorem advance23 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107983473163780785770070015):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985022690282977372405759:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order23 842086422077009154346221037784413927245107983473163780785770070015 done physicalChecks23
 have exactMask:BitProgram.roll order23 842086422077009154346221037784413927245107983473163780785770070015=842086422077009154346221037784413927245107985022690282977372405759:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order24:List BitProgram.Step:=[.fork ⟨63,63,[⟨.window 256 true,[(63,8)],.next 64⟩,⟨.window 4611686018427387904 true,[(63,62),(39,15)],.next 65⟩,⟨.window 4611686018427388160 false,[],.next 66⟩]⟩,.fork ⟨50,26,[⟨.window 306807724614615040 true,[],.next 62⟩,⟨.window 306807724614615040 false,[],.next 63⟩]⟩,.fork ⟨48,62,[⟨.window 2 true,[(62,1)],.next 49⟩,⟨.window 2 false,[],.next 50⟩]⟩]
theorem physicalChecks24:BitProgram.honest fastBook.menu permitted order24 842086422077009154346221037784413927245107985022690282977372405759=true:=by decide +kernel
theorem advance24 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985022690282977372405759):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915062389110734847:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order24 842086422077009154346221037784413927245107985022690282977372405759 done physicalChecks24
 have exactMask:BitProgram.roll order24 842086422077009154346221037784413927245107985022690282977372405759=842086422077009154346221037784413927245107985031915062389110734847:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order25:List BitProgram.Step:=[.sweep 47 48,.fork ⟨46,17,[⟨.window 2305983746702049280 true,[],.next 32⟩,⟨.window 2305983746702049280 false,[],.next 47⟩]⟩,.fork ⟨44,27,[⟨.window 256 true,[(27,8)],.next 45⟩,⟨.window 256 false,[],.next 46⟩]⟩]
theorem physicalChecks25:BitProgram.honest fastBook.menu permitted order25 842086422077009154346221037784413927245107985031915062389110734847=true:=by decide +kernel
theorem advance25 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915062389110734847):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915291087529312255:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order25 842086422077009154346221037784413927245107985031915062389110734847 done physicalChecks25
 have exactMask:BitProgram.roll order25 842086422077009154346221037784413927245107985031915062389110734847=842086422077009154346221037784413927245107985031915291087529312255:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order26:List BitProgram.Step:=[.fork ⟨42,55,[⟨.window 256 true,[(55,8)],.next 43⟩,⟨.window 256 false,[],.next 44⟩]⟩,.fork ⟨27,53,[⟨.pin 1,[],.next 28⟩,⟨.pin 6,[],.next 20⟩,⟨.pin 55,[],.next 42⟩]⟩,.fork ⟨35,16,[⟨.window 6755684016199680 true,[],.next 36⟩,⟨.window 6755684016199680 false,[],.next 27⟩]⟩]
theorem physicalChecks26:BitProgram.honest fastBook.menu permitted order26 842086422077009154346221037784413927245107985031915291087529312255=true:=by decide +kernel
theorem advance26 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915291087529312255):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915295520069779455:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order26 842086422077009154346221037784413927245107985031915291087529312255 done physicalChecks26
 have exactMask:BitProgram.roll order26 842086422077009154346221037784413927245107985031915291087529312255=842086422077009154346221037784413927245107985031915295520069779455:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order27:List BitProgram.Step:=[.fork ⟨53,18,[⟨.window 26388279066624 true,[],.next 54⟩,⟨.window 26388279066624 false,[],.next 35⟩]⟩,.fork ⟨74,56,[⟨.window 562949953421312 true,[(56,49)],.next 138⟩,⟨.window 562949953421312 false,[],.next 53⟩]⟩,.fork ⟨73,14,[⟨.window 140737488355328 true,[(14,47),(11,23)],.next 52⟩,⟨.window 140737488355328 false,[],.next 74⟩]⟩]
theorem physicalChecks27:BitProgram.honest fastBook.menu permitted order27 842086422077009154346221037784413927245107985031915295520069779455=true:=by decide +kernel
theorem advance27 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245107985031915295520069779455):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245108013366123199937195802623:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order27 842086422077009154346221037784413927245107985031915295520069779455 done physicalChecks27
 have exactMask:BitProgram.roll order27 842086422077009154346221037784413927245107985031915295520069779455=842086422077009154346221037784413927245108013366123199937195802623:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order28:List BitProgram.Step:=[.fork ⟨79,5,[⟨.window 512 true,[(5,9)],.next 151⟩,⟨.window 512 false,[],.next 73⟩]⟩,.fork ⟨87,61,[⟨.window 1729382261222015000 true,[],.next 88⟩,⟨.window 1729382261222015000 false,[],.next 79⟩]⟩,.fork ⟨100,9,[⟨.window 2147483648 true,[(9,31)],.next 168⟩,⟨.window 2147483648 false,[],.next 87⟩]⟩]
theorem physicalChecks28:BitProgram.honest fastBook.menu permitted order28 842086422077009154346221037784413927245108013366123199937195802623=true:=by decide +kernel
theorem advance28 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413927245108013366123199937195802623):BitProgram.excluded fastBook.menu q 842086422077009154346221037784413928512913960562173081282848751615:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order28 842086422077009154346221037784413927245108013366123199937195802623 done physicalChecks28
 have exactMask:BitProgram.roll order28 842086422077009154346221037784413927245108013366123199937195802623=842086422077009154346221037784413928512913960562173081282848751615:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order29:List BitProgram.Step:=[.fork ⟨107,30,[⟨.window 10245249354310656 true,[],.next 108⟩,⟨.window 10245249354310656 false,[],.next 100⟩]⟩,.fork ⟨106,27,[⟨.window 1099511627776 true,[(27,40)],.next 137⟩,⟨.window 1099511627776 false,[],.next 107⟩]⟩,.fork ⟨105,55,[⟨.window 32768 true,[(55,15)],.next 129⟩,⟨.window 32768 false,[],.next 106⟩]⟩]
theorem physicalChecks29:BitProgram.honest fastBook.menu permitted order29 842086422077009154346221037784413928512913960562173081282848751615=true:=by decide +kernel
theorem advance29 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784413928512913960562173081282848751615):BitProgram.excluded fastBook.menu q 842086422077009154346221037784414212466648411685559016544366755839:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order29 842086422077009154346221037784413928512913960562173081282848751615 done physicalChecks29
 have exactMask:BitProgram.roll order29 842086422077009154346221037784413928512913960562173081282848751615=842086422077009154346221037784414212466648411685559016544366755839:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order30:List BitProgram.Step:=[.fork ⟨128,13,[⟨.window 16 true,[(13,4),(9,14)],.next 202⟩,⟨.window 2147483648 true,[(13,31),(9,14)],.next 203⟩,⟨.window 2147483664 false,[(13,14)],.next 105⟩]⟩,.fork ⟨126,43,[⟨.window 562949953437696 true,[],.next 127⟩,⟨.window 562949953437696 false,[],.next 128⟩]⟩,.fork ⟨124,51,[⟨.window 16384 true,[(51,14)],.next 125⟩,⟨.window 16384 false,[],.next 126⟩]⟩]
theorem physicalChecks30:BitProgram.honest fastBook.menu permitted order30 842086422077009154346221037784414212466648411685559016544366755839=true:=by decide +kernel
theorem advance30 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221037784414212466648411685559016544366755839):BitProgram.excluded fastBook.menu q 842086422077009154346221038231034819050380144981238188798562533375:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order30 842086422077009154346221037784414212466648411685559016544366755839 done physicalChecks30
 have exactMask:BitProgram.roll order30 842086422077009154346221037784414212466648411685559016544366755839=842086422077009154346221038231034819050380144981238188798562533375:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order31:List BitProgram.Step:=[.fork ⟨135,21,[⟨.window 562949953437696 true,[],.next 136⟩,⟨.window 562949953437696 false,[],.next 124⟩]⟩,.fork ⟨141,25,[⟨.window 562949953421312 true,[(25,49)],.next 201⟩,⟨.window 562949953421312 false,[],.next 135⟩]⟩,.fork ⟨149,24,[⟨.window 2199023387648 true,[],.next 150⟩,⟨.window 2199023387648 false,[],.next 141⟩]⟩]
theorem physicalChecks31:BitProgram.honest fastBook.menu permitted order31 842086422077009154346221038231034819050380144981238188798562533375=true:=by decide +kernel
theorem advance31 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346221038231034819050380144981238188798562533375):BitProgram.excluded fastBook.menu q 842086422077009154346937493226680581198925303242696768678273220607:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order31 842086422077009154346221038231034819050380144981238188798562533375 done physicalChecks31
 have exactMask:BitProgram.roll order31 842086422077009154346221038231034819050380144981238188798562533375=842086422077009154346937493226680581198925303242696768678273220607:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order32:List BitProgram.Step:=[.fork ⟨166,20,[⟨.window 140737496743972 true,[],.next 167⟩,⟨.window 140737496743972 false,[],.next 149⟩]⟩,.fork ⟨164,63,[⟨.window 32832 true,[],.next 165⟩,⟨.window 32832 false,[],.next 166⟩]⟩,.fork ⟨162,31,[⟨.window 32832 true,[],.next 163⟩,⟨.window 32832 false,[],.next 164⟩]⟩]
theorem physicalChecks32:BitProgram.honest fastBook.menu permitted order32 842086422077009154346937493226680581198925303242696768678273220607=true:=by decide +kernel
theorem advance32 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009154346937493226680581198925303242696768678273220607):BitProgram.excluded fastBook.menu q 842086422077009277113075029022525710308451251410470419776606830591:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order32 842086422077009154346937493226680581198925303242696768678273220607 done physicalChecks32
 have exactMask:BitProgram.roll order32 842086422077009154346937493226680581198925303242696768678273220607=842086422077009277113075029022525710308451251410470419776606830591:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order33:List BitProgram.Step:=[.fork ⟨182,26,[⟨.window 2305844108725321732 true,[],.next 183⟩,⟨.window 2305844108725321732 false,[],.next 162⟩]⟩,.fork ⟨181,62,[⟨.window 32 true,[(62,5)],.next 200⟩,⟨.window 8388608 true,[(62,23),(11,47)],.next 161⟩,⟨.window 8388640 false,[],.next 182⟩]⟩,.fork ⟨198,49,[⟨.window 2305983746710437888 true,[],.next 199⟩,⟨.window 2305983746710437888 false,[],.next 181⟩]⟩]
theorem physicalChecks33:BitProgram.honest fastBook.menu permitted order33 842086422077009277113075029022525710308451251410470419776606830591=true:=by decide +kernel
theorem advance33 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086422077009277113075029022525710308451251410470419776606830591):BitProgram.excluded fastBook.menu q 842086823820715315105839247663198877762003737062931300207917268991:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order33 842086422077009277113075029022525710308451251410470419776606830591 done physicalChecks33
 have exactMask:BitProgram.roll order33 842086422077009277113075029022525710308451251410470419776606830591=842086823820715315105839247663198877762003737062931300207917268991:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order34:List BitProgram.Step:=[.fork ⟨196,17,[⟨.window 8454144 true,[],.next 197⟩,⟨.window 8454144 false,[],.next 198⟩]⟩,.fork ⟨194,19,[⟨.window 1099511660544 true,[],.next 195⟩,⟨.window 1099511660544 false,[],.next 196⟩]⟩,.fork ⟨192,27,[⟨.window 140737488355332 true,[],.next 193⟩,⟨.window 140737488355332 false,[],.next 194⟩]⟩]
theorem physicalChecks34:BitProgram.honest fastBook.menu permitted order34 842086823820715315105839247663198877762003737062931300207917268991=true:=by decide +kernel
theorem advance34 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086823820715315105839247663198877762003737062931300207917268991):BitProgram.excluded fastBook.menu q 842086955639851758226135288214776765122998475212395633952642039807:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order34 842086823820715315105839247663198877762003737062931300207917268991 done physicalChecks34
 have exactMask:BitProgram.roll order34 842086823820715315105839247663198877762003737062931300207917268991=842086955639851758226135288214776765122998475212395633952642039807:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment

namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid Room2.Sectioned
def order35:List BitProgram.Step:=[.fork ⟨190,53,[⟨.window 4611686018427420928 true,[],.next 191⟩,⟨.window 4611686018427420928 false,[],.next 192⟩]⟩,.fork ⟨208,39,[⟨.window 64 true,[(39,6)],.next 209⟩,⟨.window 64 false,[],.next 190⟩]⟩,.sweep 219 208]
theorem physicalChecks35:BitProgram.honest fastBook.menu permitted order35 842086955639851758226135288214776765122998475212395633952642039807=true:=by decide +kernel
theorem advance35 (q:Board)(sw:BitProgram.usable fastBook.menu q permitted)(done:BitProgram.excluded fastBook.menu q 842086955639851758226135288214776765122998475212395633952642039807):BitProgram.excluded fastBook.menu q 1684996666696914987166688442938726917102321526408785780068975640575:=by
 have go:=BitProgram.integrate fastBook.menu q permitted sw order35 842086955639851758226135288214776765122998475212395633952642039807 done physicalChecks35
 have exactMask:BitProgram.roll order35 842086955639851758226135288214776765122998475212395633952642039807=1684996666696914987166688442938726917102321526408785780068975640575:=by decide +kernel
 rwa [exactMask] at go
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Grid.Sheet.Corner.Room2.SectionedPayment
open Grid
open Room2.Sectioned
theorem wholeOriginalBoard (q:Board)(orig:∀i,q i∈fastBook.domain i):Del8.original q ≤ 550468:=by
 by_contra exceeded
 have high:550468 < Del8.original q:=lt_of_not_ge exceeded
 have sw:=sweepsSound q orig high
 have d0:=paidInput q orig high
 have d1:=advance0 q sw d0
 have d2:=advance1 q sw d1
 have d3:=advance2 q sw d2
 have d4:=advance3 q sw d3
 have d5:=advance4 q sw d4
 have d6:=advance5 q sw d5
 have d7:=advance6 q sw d6
 have d8:=advance7 q sw d7
 have d9:=advance8 q sw d8
 have d10:=advance9 q sw d9
 have d11:=advance10 q sw d10
 have d12:=advance11 q sw d11
 have d13:=advance12 q sw d12
 have d14:=advance13 q sw d13
 have d15:=advance14 q sw d14
 have d16:=advance15 q sw d15
 have d17:=advance16 q sw d16
 have d18:=advance17 q sw d17
 have d19:=advance18 q sw d18
 have d20:=advance19 q sw d19
 have d21:=advance20 q sw d20
 have d22:=advance21 q sw d21
 have d23:=advance22 q sw d22
 have d24:=advance23 q sw d23
 have d25:=advance24 q sw d24
 have d26:=advance25 q sw d25
 have d27:=advance26 q sw d26
 have d28:=advance27 q sw d27
 have d29:=advance28 q sw d28
 have d30:=advance29 q sw d29
 have d31:=advance30 q sw d30
 have d32:=advance31 q sw d31
 have d33:=advance32 q sw d32
 have d34:=advance33 q sw d33
 have d35:=advance34 q sw d34
 have d36:=advance35 q sw d35
 exact d36 219 (by decide) (everyOriginalBoardLivesAtThePhysicalEntrance q orig)
end Grid.Sheet.Corner.Room2.SectionedPayment
end
section
namespace Landmarks
open Grid Grid.Sheet Grid.Sheet.Corner
theorem actualLeaf2 : H2 := by
 intro q fit _rank high p36
 let baseRows : Array Nat:=#[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
 let paid (i s:Fin 64):Bool:=((baseRows[i.val]?).getD 0).testBit s.val
 change ∀i,paid i (q i)=true at fit
 change 550468 < Del8.original q at high
 have two : ∀s:Fin 64,paid 23 s=true → s=48 ∨ s=57 := by decide +kernel
 have p24:q 23=57:=by
  rcases two _ (fit 23) with e|e
  · exact ((by decide : (23:Fin 64)≠35) (q.injective (e.trans p36.symm))).elim
  · exact e
 have audit : ∀i:Fin 64,(List.finRange 64).all (fun s=>decide (paid i s=true → (i=35 ↔ s=48) → (i=23 ↔ s=57) → s∈Room2.Sectioned.fastBook.domain i))=true:=by
  intro i;fin_cases i <;> decide +kernel
 have good:∀i,q i∈Room2.Sectioned.fastBook.domain i:=by
  intro i
  have b35 : i=35 ↔ q i=48 := ⟨fun e=>e ▸ p36,fun e=>q.injective (e.trans p36.symm)⟩
  have b23 : i=23 ↔ q i=57 := ⟨fun e=>e ▸ p24,fun e=>q.injective (e.trans p24.symm)⟩
  exact (of_decide_eq_true (List.all_eq_true.mp (audit i) (q i) (List.mem_finRange _))) (fit i) b35 b23
 exact (not_le_of_gt high) (Room2.SectionedPayment.wholeOriginalBoard q good)
end Landmarks
end
end WholeLandmarkOnTheActualGrid2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := WholeLandmarkOnTheActualGrid2.Landmarks.actualLeaf2
