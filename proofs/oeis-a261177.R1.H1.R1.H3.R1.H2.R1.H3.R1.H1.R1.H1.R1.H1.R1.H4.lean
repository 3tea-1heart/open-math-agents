import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! On all remaining high boards, tiles 54, 40 and 56 occupy chairs 8, 15 and 57 and tile 12 occupies 47 or 61.
Registered fourth-corner split: @sbkoth; centered divisor formulation: @thehalvo. Earlier computational Delacorte work: Pavlovsky. -/
namespace WholeLandmarkOnTheActualGrid4
section
open Finset
open scoped BigOperators
namespace Landmarks
/-- On all remaining high boards, tiles 54, 40 and 56 occupy chairs 8, 15 and 57 and tile 12 occupies 47 or 61. -/
def H4 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 31 < q 63 → q 35=62 → q 53≠1 → q 53≠6 → 550468 < score q → q 53=8 ∧ q 39=15 ∧ q 55=57 ∧ (q 11=47 ∨ q 11=61)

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
end Entry52
end Grid.Sheet
end
section
namespace Grid.Sheet.Entry52
open Grid
end Grid.Sheet.Entry52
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
namespace Grid.Sheet.Entry52
open Grid Prices
def realRoomData:Array (Array Nat):=#[#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,81,341,378,341,74,254,342,286,317,352,265,254,347,355,371,356,150,75,341,357,329,345,170,254,150,358,127,286,127,278,295,361,0,362,295,98,217],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,310,164,286,344,367,262,136,227,35,341,378,341,30,254,342,286,346,352,265,254,327,355,371,356,150,31,341,357,329,345,170,254,150,358,122,286,122,278,295,361,0,362,295,70,196],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,372,262,136,227,27,341,378,341,20,254,342,286,366,352,265,254,324,355,371,356,150,21,341,357,329,345,170,254,150,358,119,286,119,278,295,361,0,362,295,47,191],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,25,341,378,341,17,254,342,286,370,352,265,254,322,355,371,356,150,18,341,357,329,345,170,254,150,358,117,286,117,278,295,361,0,362,295,46,189],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,134,344,309,164,286,344,366,262,136,227,194,341,378,341,190,254,342,286,372,352,265,254,324,355,371,356,150,191,341,357,329,345,170,254,150,358,1,286,319,278,295,361,0,362,295,201,302],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,84,341,378,341,79,254,342,286,372,352,265,254,348,355,371,356,150,80,341,357,329,345,170,254,150,358,317,286,130,278,295,361,0,362,295,98,220],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,366,262,136,227,96,341,378,341,93,254,342,286,372,352,265,254,317,355,371,356,150,94,341,357,329,345,170,254,150,358,330,286,132,278,295,361,0,362,295,98,236],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,174,344,312,164,286,344,366,262,136,227,214,341,378,341,206,254,342,286,372,352,265,254,346,355,371,356,150,207,341,357,329,345,170,254,150,358,330,286,1,278,295,361,0,362,295,216,305],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,366,262,136,227,104,341,378,341,101,254,342,286,372,352,265,254,346,355,371,356,150,102,341,357,329,345,170,254,150,358,330,286,317,278,295,361,0,362,295,106,239],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,366,262,136,227,64,341,378,341,54,254,342,286,372,352,265,254,346,355,371,356,150,55,341,357,329,345,170,254,150,358,330,286,370,278,295,361,0,362,295,69,209],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,366,262,136,227,62,341,378,341,51,254,342,286,372,352,265,254,346,355,371,356,150,52,341,357,329,345,170,254,150,358,330,286,377,278,295,361,0,362,295,70,206],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,366,262,136,227,45,341,378,341,41,254,342,286,372,352,265,254,370,355,371,356,150,42,341,357,329,345,170,254,150,358,330,286,126,278,295,361,0,362,295,46,200],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,366,262,136,227,44,341,378,341,39,254,342,286,372,352,265,254,377,355,371,356,150,40,341,357,329,345,170,254,150,358,330,286,125,278,295,361,0,362,295,47,199],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,312,164,286,344,366,262,136,227,36,341,378,341,32,254,342,286,372,352,265,254,328,355,371,356,150,33,341,357,329,345,170,254,150,358,346,286,123,278,295,361,0,362,295,70,197],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,28,341,378,341,22,254,342,286,372,352,265,254,325,355,371,356,150,23,341,357,329,345,170,254,150,358,370,286,120,278,295,361,0,362,295,46,192],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,26,341,378,341,19,254,342,286,372,352,265,254,323,355,371,356,150,20,341,357,329,345,170,254,150,358,377,286,118,278,295,361,0,362,295,47,190],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,134,344,308,164,286,344,367,262,136,227,193,341,378,341,186,254,342,286,377,352,265,254,320,355,371,356,150,187,341,357,329,345,170,254,150,358,1,286,318,278,295,361,0,362,295,201,301],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,134,344,310,164,286,344,367,262,136,227,225,341,378,341,221,254,342,286,377,352,265,254,346,355,371,356,150,222,341,357,329,345,170,254,150,358,317,286,1,278,295,361,0,362,295,240,306],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,310,164,286,344,367,262,136,227,103,341,378,341,99,254,342,286,377,352,265,254,346,355,371,356,150,100,341,357,329,345,170,254,150,358,317,286,330,278,295,361,0,362,295,106,238],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,312,164,286,344,372,262,136,227,90,341,378,341,87,254,342,286,377,352,265,254,346,355,371,356,150,88,341,357,329,345,170,254,150,358,317,286,366,278,295,361,0,362,295,106,224],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,310,164,286,344,367,262,136,227,89,341,378,341,85,254,342,286,377,352,265,254,346,355,371,356,150,86,341,357,329,345,170,254,150,358,317,286,370,278,295,361,0,362,295,105,223],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,312,164,286,344,366,262,136,227,90,341,378,341,87,254,342,286,377,352,265,254,346,355,371,356,150,88,341,357,329,345,170,254,150,358,317,286,372,278,295,361,0,362,295,106,224],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,372,262,136,227,83,341,378,341,78,254,342,286,377,352,265,254,366,355,371,356,150,79,341,357,329,345,170,254,150,358,317,286,129,278,295,361,0,362,295,98,219],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,82,341,378,341,76,254,342,286,377,352,265,254,370,355,371,356,150,77,341,357,329,345,170,254,150,358,317,286,128,278,295,361,0,362,295,97,218],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,83,341,378,341,78,254,342,286,377,352,265,254,372,355,371,356,150,79,341,357,329,345,170,254,150,358,317,286,129,278,295,361,0,362,295,98,219],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,308,164,286,344,367,262,136,227,95,341,378,341,91,254,342,286,377,352,265,254,317,355,371,356,150,92,341,357,329,345,170,254,150,358,330,286,131,278,295,361,0,362,295,98,235],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,174,344,310,164,286,344,367,262,136,227,212,341,378,341,202,254,342,286,377,352,265,254,346,355,371,356,150,203,341,357,329,345,170,254,150,358,330,286,1,278,295,361,0,362,295,216,303],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,310,164,286,344,367,262,136,227,103,341,378,341,99,254,342,286,377,352,265,254,346,355,371,356,150,100,341,357,329,345,170,254,150,358,330,286,317,278,295,361,0,362,295,106,238],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,372,262,136,227,62,341,378,341,51,254,342,286,377,352,265,254,346,355,371,356,150,52,341,357,329,345,170,254,150,358,330,286,366,278,295,361,0,362,295,70,206],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,310,164,286,344,367,262,136,227,60,341,378,341,48,254,342,286,377,352,265,254,346,355,371,356,150,49,341,357,329,345,170,254,150,358,330,286,370,278,295,361,0,362,295,69,204],#[351,350,344,341,344,254,343,286,274,286,344,133,344,246,244,332,344,111,344,312,250,286,344,366,262,243,307,114,341,378,341,112,254,342,286,377,352,265,254,346,355,371,356,244,113,341,357,329,345,252,254,244,358,330,286,372,278,295,361,0,362,295,115,304],#[351,350,344,341,344,254,343,286,274,286,344,300,344,293,183,332,344,15,344,354,184,286,344,366,262,182,242,109,341,378,341,107,254,342,286,377,352,265,254,346,355,371,356,183,108,341,357,329,345,185,254,183,358,330,286,372,278,295,361,0,362,295,110,241],#[351,350,344,341,344,254,343,286,274,286,344,349,344,246,162,340,344,14,344,312,164,286,344,366,262,148,234,72,341,378,341,67,254,342,286,377,352,265,254,346,355,371,356,162,68,341,357,329,345,181,254,162,358,330,286,372,278,295,361,0,362,295,70,215],#[351,350,344,341,344,254,343,286,274,286,344,353,344,251,161,332,344,13,344,316,168,286,344,366,262,147,233,62,341,378,341,61,254,342,286,377,352,265,254,346,355,371,356,161,62,341,357,329,345,180,254,161,358,330,286,372,278,295,361,0,362,295,73,213],#[351,350,344,341,344,260,343,292,274,292,344,359,344,249,160,332,344,12,344,312,167,292,344,366,271,146,227,62,341,378,341,51,260,342,292,377,352,272,260,346,355,371,356,160,52,341,357,329,345,179,260,160,358,330,292,372,284,299,361,0,362,299,70,206],#[351,350,344,341,344,259,343,291,276,291,344,360,344,246,159,339,344,11,344,312,164,291,344,366,269,145,227,62,341,378,341,51,259,342,291,377,352,270,259,346,355,371,356,159,52,341,357,329,345,178,259,159,358,330,291,372,283,298,361,0,362,298,70,206],#[351,350,344,341,344,258,343,290,274,290,344,363,344,248,158,332,344,10,344,312,166,290,344,366,267,144,227,62,341,378,341,51,258,342,290,377,352,268,258,346,355,371,356,158,52,341,357,329,345,177,258,158,358,330,290,372,282,297,361,0,362,297,70,206],#[351,350,344,341,344,254,343,286,274,286,344,364,344,246,157,338,344,9,344,315,164,286,344,366,262,143,232,66,341,378,341,58,254,342,286,377,352,265,254,346,355,371,356,157,59,341,357,329,345,176,254,157,358,330,286,372,278,295,361,0,362,295,70,211],#[351,350,344,341,344,254,343,286,274,286,344,365,344,246,156,332,344,8,344,314,165,286,344,366,262,142,231,65,341,378,341,56,254,342,286,377,352,265,254,346,355,371,356,156,57,341,357,329,345,175,254,156,358,330,286,372,278,295,361,0,362,295,71,210],#[351,350,344,341,344,257,343,289,274,289,344,368,344,246,155,337,344,4,344,312,164,289,344,366,262,141,230,62,341,378,341,51,257,342,289,377,352,265,257,346,355,371,356,155,52,341,357,329,345,170,257,155,358,330,289,372,281,295,361,0,362,295,70,206],#[351,350,344,341,344,256,343,288,274,288,344,369,344,247,154,336,344,4,344,312,163,288,344,366,265,140,229,62,341,378,341,51,256,342,288,377,352,265,256,346,355,371,356,154,52,341,357,329,345,174,256,154,358,330,288,372,280,295,361,0,362,295,70,206],#[351,350,344,341,344,254,343,286,274,286,344,373,344,246,153,335,344,7,344,313,164,286,344,366,262,139,228,63,341,378,341,50,254,342,286,377,352,265,254,346,355,371,356,153,53,341,357,329,345,173,254,153,358,330,286,372,278,295,361,0,362,295,70,208],#[351,350,344,341,344,255,343,287,275,287,344,374,344,246,152,334,344,6,344,312,164,287,344,366,263,138,227,62,341,378,341,51,255,342,287,377,352,266,255,346,355,371,356,152,52,341,357,329,345,172,255,152,358,330,287,372,279,296,361,0,362,296,70,206],#[351,350,344,341,344,253,343,285,273,285,344,375,344,245,151,333,344,5,344,312,164,285,344,366,261,137,227,62,341,378,341,51,253,342,285,377,352,264,253,346,355,371,356,151,52,341,357,329,345,171,253,151,358,330,285,372,277,294,361,0,362,294,70,206],#[351,350,344,341,344,254,343,286,274,286,344,376,344,246,149,331,344,3,344,311,164,286,344,366,262,135,226,61,341,378,341,50,254,342,286,377,352,265,254,346,355,371,356,149,51,341,357,329,345,169,254,149,358,330,286,372,278,295,361,0,362,295,70,205],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,372,262,136,227,44,341,378,341,39,254,342,286,377,352,265,254,366,355,371,356,150,40,341,357,329,345,170,254,150,358,330,286,125,278,295,361,0,362,295,47,199],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,308,164,286,344,367,262,136,227,43,341,378,341,37,254,342,286,377,352,265,254,370,355,371,356,150,38,341,357,329,345,170,254,150,358,330,286,124,278,295,361,0,362,295,46,198],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,366,262,136,227,44,341,378,341,39,254,342,286,377,352,265,254,372,355,371,356,150,40,341,357,329,345,170,254,150,358,330,286,125,278,295,361,0,362,295,47,199],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,310,164,286,344,367,262,136,227,34,341,378,341,29,254,342,286,377,352,265,254,326,355,371,356,150,30,341,357,329,345,170,254,150,358,346,286,121,278,295,361,0,362,295,70,195],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,372,262,136,227,26,341,378,341,19,254,342,286,377,352,265,254,323,355,371,356,150,20,341,357,329,345,170,254,150,358,366,286,118,278,295,361,0,362,295,47,190],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,24,341,378,341,16,254,342,286,377,352,265,254,321,355,371,356,150,17,341,357,329,345,170,254,150,358,370,286,116,278,295,361,0,362,295,46,188],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,26,341,378,341,19,254,342,286,377,352,265,254,323,355,371,356,150,20,341,357,329,345,170,254,150,358,372,286,118,278,295,361,0,362,295,47,190]]
def roomDomain (n:Nat):Menu := readNumberedRows (realRoomData[n]?.getD #[])
end Grid.Sheet.Entry52
end
section
namespace ActualEightGridRoomGeometry
open Grid.Sheet.Entry52
abbrev Cell := Fin 64
abbrev Board := Equiv.Perm Cell
def baseRows : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
def base (i s:Cell):Bool:=((baseRows[i.val]?).getD 0).testBit s.val
def routePins:Array (List (Cell × Cell)) := #[[(35,6)],[(35,15)],[(35,48),(23,57)],[(35,55)],[(35,57),(53,1),(23,48)],[(35,57),(53,6),(23,48)],[(35,57),(53,8),(39,6),(23,48)],[(35,57),(53,8),(39,15),(55,1),(23,48)],[(35,57),(53,8),(39,15),(55,6),(23,48)],[(35,57),(53,8),(39,15),(55,55),(23,48)],[(35,57),(53,8),(39,15),(55,62),(23,48)],[(35,57),(53,8),(39,55),(23,48)],[(35,57),(53,8),(39,62),(23,48)],[(35,57),(53,15),(23,48)],[(35,57),(53,55),(23,48)],[(35,57),(53,62),(23,48)],[(35,62),(53,1)],[(35,62),(53,6),(39,15),(55,1)],[(35,62),(53,6),(39,15),(55,8)],[(35,62),(53,6),(39,15),(55,48),(23,57)],[(35,62),(53,6),(39,15),(55,55)],[(35,62),(53,6),(39,15),(55,57),(23,48)],[(35,62),(53,6),(39,48),(23,57)],[(35,62),(53,6),(39,55)],[(35,62),(53,6),(39,57),(23,48)],[(35,62),(53,8),(39,6)],[(35,62),(53,8),(39,15),(55,1)],[(35,62),(53,8),(39,15),(55,6)],[(35,62),(53,8),(39,15),(55,48),(23,57)],[(35,62),(53,8),(39,15),(55,55)],[(35,62),(53,8),(39,15),(55,57),(11,2),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,5),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,16),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,23),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,31),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,32),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,39),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,40),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,47),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,49),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,54),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,58),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,59),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,60),(23,48)],[(35,62),(53,8),(39,15),(55,57),(11,61),(23,48)],[(35,62),(53,8),(39,48),(23,57)],[(35,62),(53,8),(39,55)],[(35,62),(53,8),(39,57),(23,48)],[(35,62),(53,15)],[(35,62),(53,48),(23,57)],[(35,62),(53,55)],[(35,62),(53,57),(23,48)]]
def pinsAt (n:Nat):List (Cell×Cell):=(routePins[n]?).getD []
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
def tileSeatMatch (n:Nat)(i:Cell):Bool:=(List.finRange 64).all (fun s => decide ((ranked (pinsAt n) i s=true) ↔ (s∈roomDomain n i)))
def actualCandidateChairs (i:Cell):List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,15,23,40,47,57,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48,57],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,8,15,16,40,47,48,55,57,58,61,62],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[6,15,48,55,57,62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[6,15,48,55,57,62],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[29,34,35,36,37],[1,6,8,15,48,55,57,62],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[1,6,8,15,48,55,57,62],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,15,23,47,55],[2,5,6,8,15,16,23,40,47,48,55,57,58,61,62]]:Array (List Cell))[i.val]?.getD []
theorem coversCandidates : ∀ i s:Cell, base i s=true → s∈actualCandidateChairs i := by decide +kernel
def coversActualChairs (n:Nat) (menu:Cell→List Cell) (i:Cell):Bool :=
 (actualCandidateChairs i).all fun s=>decide (s∈ menu i) || !(ranked (pinsAt n) i s)
theorem enoughToPay (n:Nat)(menu:Cell→List Cell)
 (checked:∀ i,coversActualChairs n menu i=true)(q:Board)(b:∀i,base i (q i)=true)
 (pins:∀e∈pinsAt n,q e.1=e.2)(ord:q 31<q 63) (i:Cell) : q i∈menu i := by
 have hit:=canonicalPairPreserves q b _ pins ord i
 have good:=List.all_eq_true.mp (checked i) (q i) (coversCandidates i (q i) (b i))
 simp only [hit, Bool.not_true, Bool.or_false, decide_eq_true_eq] at good
 exact good
theorem paidEntry (q:Board)(n:Nat)(eqv:∀i,tileSeatMatch n i=true)(b:∀i,base i (q i)=true)
 (pins:∀e∈pinsAt n,q e.1=e.2)(rank:q 31<q 63)(i:Cell) : q i∈roomDomain n i:=by
 have a:=List.all_eq_true.mp (eqv i) (q i) (List.mem_finRange _)
 exact (of_decide_eq_true a).mp (canonicalPairPreserves q b _ pins rank i)
end ActualEightGridRoomGeometry
end
section
namespace ActualEightGridRoomGeometry
def actualRoutes : Array (List (Cell×Cell)) := #[[(35,6)],[(35,15)],[(35,48)],[(35,55)],[(35,57),(53,1)],[(35,57),(53,6)],[(35,57),(53,8),(39,6)],[(35,57),(53,8),(39,15),(55,1)],[(35,57),(53,8),(39,15),(55,6)],[(35,57),(53,8),(39,15),(55,55)],[(35,57),(53,8),(39,15),(55,62)],[(35,57),(53,8),(39,55)],[(35,57),(53,8),(39,62)],[(35,57),(53,15)],[(35,57),(53,55)],[(35,57),(53,62)],[(35,62),(53,1)],[(35,62),(53,6),(39,15),(55,1)],[(35,62),(53,6),(39,15),(55,8)],[(35,62),(53,6),(39,15),(55,48)],[(35,62),(53,6),(39,15),(55,55)],[(35,62),(53,6),(39,15),(55,57)],[(35,62),(53,6),(39,48)],[(35,62),(53,6),(39,55)],[(35,62),(53,6),(39,57)],[(35,62),(53,8),(39,6)],[(35,62),(53,8),(39,15),(55,1)],[(35,62),(53,8),(39,15),(55,6)],[(35,62),(53,8),(39,15),(55,48)],[(35,62),(53,8),(39,15),(55,55)],[(35,62),(53,8),(39,15),(55,57),(11,2)],[(35,62),(53,8),(39,15),(55,57),(11,5)],[(35,62),(53,8),(39,15),(55,57),(11,16)],[(35,62),(53,8),(39,15),(55,57),(11,23)],[(35,62),(53,8),(39,15),(55,57),(11,31)],[(35,62),(53,8),(39,15),(55,57),(11,32)],[(35,62),(53,8),(39,15),(55,57),(11,39)],[(35,62),(53,8),(39,15),(55,57),(11,40)],[(35,62),(53,8),(39,15),(55,57),(11,47)],[(35,62),(53,8),(39,15),(55,57),(11,49)],[(35,62),(53,8),(39,15),(55,57),(11,54)],[(35,62),(53,8),(39,15),(55,57),(11,58)],[(35,62),(53,8),(39,15),(55,57),(11,59)],[(35,62),(53,8),(39,15),(55,57),(11,60)],[(35,62),(53,8),(39,15),(55,57),(11,61)],[(35,62),(53,8),(39,48)],[(35,62),(53,8),(39,55)],[(35,62),(53,8),(39,57)],[(35,62),(53,15)],[(35,62),(53,48)],[(35,62),(53,55)],[(35,62),(53,57)]]
def route (n:Nat):List (Cell×Cell):=(actualRoutes[n]?).getD []
def nodeAllows (ps:List (Cell×Cell))(i s:Cell):Bool:=physical ps i s && (List.finRange 64).any (fun v=>physical ((i,s)::ps) 23 v)
theorem nextFits (q:Board)(b:∀i,base i (q i)=true)(ps:List (Cell×Cell))(atP:∀e∈ps,q e.1=e.2)(i:Cell):nodeAllows ps i (q i)=true:=by
 apply Bool.and_eq_true_iff.mpr
 refine ⟨placementRemains q b ps atP i,List.any_eq_true.mpr ⟨q 23,List.mem_finRange _,?_⟩⟩
 apply placementRemains q b _
 intro e he
 rcases List.mem_cons.mp he with h|h
 · subst e; rfl
 · exact atP e h
def hasPath (q:Board):Prop:=∃n:Fin 27,∀e∈route (n.val+25),q e.1=e.2
theorem branch_62_8_15_57_32 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=32):hasPath q:=by
 refine ⟨10,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,32)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_47 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=47):hasPath q:=by
 refine ⟨13,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,47)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_59 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=59):hasPath q:=by
 refine ⟨17,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,59)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_16 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=16):hasPath q:=by
 refine ⟨7,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,16)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_31 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=31):hasPath q:=by
 refine ⟨9,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,31)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_40 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=40):hasPath q:=by
 refine ⟨12,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,40)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_49 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=49):hasPath q:=by
 refine ⟨14,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,49)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_61 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=61):hasPath q:=by
 refine ⟨19,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,61)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_58 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=58):hasPath q:=by
 refine ⟨16,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,58)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_39 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=39):hasPath q:=by
 refine ⟨11,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,39)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_54 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=54):hasPath q:=by
 refine ⟨15,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,54)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_2 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=2):hasPath q:=by
 refine ⟨5,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,2)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_60 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=60):hasPath q:=by
 refine ⟨18,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,60)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_5 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=5):hasPath q:=by
 refine ⟨6,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,5)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_23 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=23):hasPath q:=by
 refine ⟨8,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,23)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=55):hasPath q:=by
 refine ⟨4,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=6):hasPath q:=by
 refine ⟨2,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=48):hasPath q:=by
 refine ⟨3,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62),(53,8),(39,15),(55,57)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62),(53,8),(39,15),(55,57)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  all_goals first | exact h35 | exact h53 | exact h39 | exact h55
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 11 u=true → u ∈ ([2,5,16,23,31,32,39,40,47,49,54,58,59,60,61]:List Cell)))=true:=by decide +kernel
 have pick:q 11 ∈ ([2,5,16,23,31,32,39,40,47,49,54,58,59,60,61]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 11) (List.mem_finRange _))) (nextFits q b ps pre 11)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v|v|v|v|v|v|v|v|v|v|v
 · exact branch_62_8_15_57_2 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_5 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_16 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_23 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_31 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_32 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_39 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_40 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_47 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_49 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_54 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_58 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_59 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_60 q b h35 h53 h39 h55 v
 · exact branch_62_8_15_57_61 q b h35 h53 h39 h55 v
theorem branch_62_8_15_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=1):hasPath q:=by
 refine ⟨1,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=48):hasPath q:=by
 refine ⟨20,?_⟩
 change ∀e∈([(35,62),(53,8),(39,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=57):hasPath q:=by
 refine ⟨22,?_⟩
 change ∀e∈([(35,62),(53,8),(39,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=55):hasPath q:=by
 refine ⟨21,?_⟩
 change ∀e∈([(35,62),(53,8),(39,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=6):hasPath q:=by
 refine ⟨0,?_⟩
 change ∀e∈([(35,62),(53,8),(39,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62),(53,8),(39,15)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62),(53,8),(39,15)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals first | exact h35 | exact h53 | exact h39
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 55 u=true → u ∈ ([1,6,48,55,57]:List Cell)))=true:=by decide +kernel
 have pick:q 55 ∈ ([1,6,48,55,57]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 55) (List.mem_finRange _))) (nextFits q b ps pre 55)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v
 · exact branch_62_8_15_1 q b h35 h53 h39 v
 · exact branch_62_8_15_6 q b h35 h53 h39 v
 · exact branch_62_8_15_48 q b h35 h53 h39 v
 · exact branch_62_8_15_55 q b h35 h53 h39 v
 · exact branch_62_8_15_57 q b h35 h53 h39 v
theorem branch_62_8 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62),(53,8)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62),(53,8)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  all_goals first | exact h35 | exact h53
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 39 u=true → u ∈ ([6,15,48,55,57]:List Cell)))=true:=by decide +kernel
 have pick:q 39 ∈ ([6,15,48,55,57]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 39) (List.mem_finRange _))) (nextFits q b ps pre 39)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v
 · exact branch_62_8_6 q b h35 h53 v
 · exact branch_62_8_15 q b h35 h53 v
 · exact branch_62_8_48 q b h35 h53 v
 · exact branch_62_8_55 q b h35 h53 v
 · exact branch_62_8_57 q b h35 h53 v
theorem branch_62_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=55):hasPath q:=by
 refine ⟨25,?_⟩
 change ∀e∈([(35,62),(53,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=15):hasPath q:=by
 refine ⟨23,?_⟩
 change ∀e∈([(35,62),(53,15)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=48):hasPath q:=by
 refine ⟨24,?_⟩
 change ∀e∈([(35,62),(53,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=57):hasPath q:=by
 refine ⟨26,?_⟩
 change ∀e∈([(35,62),(53,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(exc1:q 53≠1)(exc6:q 53≠6):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  all_goals first | exact h35
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 53 u=true → u ∈ ([1,6,8,15,48,55,57]:List Cell)))=true:=by decide +kernel
 have pick:q 53 ∈ ([1,6,8,15,48,55,57]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 53) (List.mem_finRange _))) (nextFits q b ps pre 53)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v|v|v
 · exact (exc1 v).elim
 · exact (exc6 v).elim
 · exact branch_62_8 q b h35 v
 · exact branch_62_15 q b h35 v
 · exact branch_62_48 q b h35 v
 · exact branch_62_55 q b h35 v
 · exact branch_62_57 q b h35 v
theorem compelsOtherPins (q:Board)(n:Fin 27)(b:∀i,base i (q i)=true)(raw:∀e∈route (n.val+25),q e.1=e.2) : ∀e∈pinsAt (n.val+25),q e.1=e.2:=by
 have check:∀j:Fin 27,(pinsAt (j.val+25)).all (fun e=>decide (e∈route (j.val+25)) || (List.finRange 64).all (fun v=>decide (physical (route (j.val+25)) e.1 v=true → v=e.2)))=true:=by intro j;fin_cases j <;> decide +kernel
 intro e he
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (check n) e he) with h|h
 · exact raw e (of_decide_eq_true h)
 · exact (of_decide_eq_true (List.all_eq_true.mp h (q e.1) (List.mem_finRange _))) (placementRemains q b _ raw _)
end ActualEightGridRoomGeometry
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom25
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,308,164,286,344,367,262,136,227,95,341,378,341,91,254,342,286,377,352,265,254,317,355,371,356,150,92,341,357,329,345,170,254,150,358,330,286,131,278,295,361,0,362,295,98,235]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 9 => (-439)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 2 0 4407385 #[0,-8923,-8448,-7643] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-6912,0] s.val) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 4497505320966 #[0,-43008,-42240,-39936,-28672,-8192,-6144,2304,16384] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 3 0 5792 #[0,-1536,-768,8448,41472] ((possible i).idxOf s)) | _ => (pr 3 2 157354057 #[6144,0,3840,4608,8192] (slash s)))
  | 15 => (match i.val with | 14 => (pr 3 0 0x4909B249661849 #[4096,0,292,2048,3840] ((possible i).idxOf s)) | 44 => (pr 3 0 37122885537 #[16384,-4096,-3840,-292,0,2048,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 1 51623637009 #[14336,-10240,-8192,-2048,0,6144,12288] (back s)) | 47 => 0 | 63 => (pr 3 1 51623637009 #[8192,-16384,-14336,-8192,-6144,0,6144] (back s)) | _ => (pr 3 7 18049 #[0,-10240,-6144,-4096,-2048] (back s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 58368 #[0,24576,36864,49152] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 8454404 #[0,12288,16384] (slash s)) | _ => (pr 2 2 4398583382081 #[0,-4096,-475] (close s)))
  | 22 => (match i.val with | 43 => (pr 2 0 86978660628 #[0,2560,4096] ((possible i).idxOf s)) | _ => (pr 1 3 2048 #[0,3072] s.val))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x15401060104015400A #[6144,0,5632] s.val))
  | 25 => (match i.val with | 49 => 0 | _ => (pr 2 3 0x154040108020802040101A4000 #[0,-8192,-4096] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 3288537 #[0,-262144,-131072,-65536] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 3 0 1291 #[-2011,-46738,-13421,0,4133] ((possible i).idxOf s)) | _ => (pr 4 0 7089137463300 #[0,-12288,-5083,-3072,8338,11410,32439,41655,44727,47799] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x8102008000000001008042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 2299019219110 #[0,-20480,-16896,-16859,-12617,-10715,-8192,-6619,-2048,3621,4096] ((possible i).idxOf s)) | _ => (pr 4 0 1526635727447 #[-15360,-18432,-15214,-11264,-9070,-8192,-4974,0,1536,5266,5632] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,123904,99987,149504,41216,283904,38912,168704,207104,226011,38912,342235,45824,381659,239104,143104,36352,499529,98304,149504,192365,372480,49152,1743616,55808,341869,115200,89088,143104,1276525,8192,102144,110848,1212416,8192,1705984,8192,248283,362716,80384,8192,1818880,45824,285403,110848,255707,8192,1206017,130304,521838,123904,106496,8192,2220288,8192,115200,410368,334080]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,718995,486693,388096,388096,487168,0,0,0,388096,224256,150528,150528,224256,391936,713728,486693,224256,90112,32768,32768,90112,224256,486693,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,486693,224256,90112,32768,32768,90112,224256,487973,722359,388389,224256,150528,150528,224256,394240,714021,0,715447,486693,388096,388096,498981,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,0,329,0,1280,-987,0,6144,2048,2048,2048,31488,2304,74752,19968,2560,3584,2048,-3072,0,4608,1061,0,0,6144,-11593]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom25
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room25
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 25 Grid.Sheet.Prices.PhysicalRoom25.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 25,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom25.whole q (ActualEightGridRoomGeometry.enoughToPay 25 _ enough q b pins ord)
end Landmarks.Room25
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom26
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,174,344,310,164,286,344,367,262,136,227,212,341,378,341,202,254,342,286,377,352,265,254,346,355,371,356,150,203,341,357,329,345,170,254,150,358,330,286,1,278,295,361,0,362,295,216,303]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-187)*Del8.x s+(-173)*Del8.y s
  | 5 => 124*Del8.x s+172*Del8.y s
  | 6 => (match i.val with | 5 => (pr 3 0 342391 #[-148,0,148,296,444,592,740,888] (s.val/8)) | 11 => (pr 3 0 342342 #[0,148,296,444,592,740,1036] (s.val/8)) | 17 => (pr 3 0 42798 #[0,296,444,592,740,888,1036] (s.val/8)) | 23 => (pr 1 48 1 #[-148,0] s.val) | _ => 0)
  | 8 => 815*Del8.x s+512*Del8.y s
  | 9 => (-254)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 5 0 0x102231C69230AD4394B7C5B0 #[-90,-150,-60,-30,0,120,210,300,330,420,450,540,630,750,780,810,840,900] ((possible i).idxOf s)) | 19 => (pr 3 0 78694 #[-420,-360,-150,-60,0,270,420] ((possible i).idxOf s)) | 49 => (pr 4 0 0x345128496B7DEABCF #[-180,-150,-120,-90,0,90,120,240,510,630,660,750,840,870,900,930] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 3 0 49396320345 #[0,-3828,-2672,-1576,-1152,-760,8192] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-4363,0] s.val) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 51264 #[0,3046,6118,8192] (slash s)) | 27 => (pr 2 0 18492 #[0,3173,8192,131072] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 0x40D0000BB9E05 #[0,150,898,1104,2044,2048,4096,4543] ((possible i).idxOf s)) | 44 => (pr 3 0 205552879 #[0,-4543,-1882,-1104,-150,4,1150,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 573721149750 #[0,-38464,-36640,-32896,-22752,-20480,-11040,2048,4096,6144] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 447904949524 #[8192,-5504,-3680,-840,0,20480,32768,34816,36864,40960] ((possible i).idxOf s)) | _ => (pr 3 2 0x180000140000A00519 #[2048,-16384,-846,-230,-152,0,4096] (close s)))
  | 18 => (match i.val with | 17 => (pr 2 0 4366271490 #[0,-16384,-8192] ((possible i).idxOf s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 804 #[0,-65536,-32768,-8192] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 2 8451 #[0,-14320,-12288,-2032] (close s)) | _ => (pr 3 0 245907459 #[0,-1696,-1287,-1190,-382,2032,2048] ((possible i).idxOf s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0xEC5D093EAE671E40B82 #[0,-2544,-2248,-1828,-386,-256,16,128,310,376,576,912,2298,2936,4096] ((possible i).idxOf s)) | _ => (pr 4 0 0x59BB6BB8271BBABB143 #[-5566,-8192,-7944,-7809,-7554,-6168,-6000,-5777,-5272,-4096,-2074,0] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x600000040208020000005 #[0,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 4 0 0x88381588882684887 #[-9597,-9536,-8704,-8560,-8192,-7968,-7176,-7080,0] ((possible i).idxOf s)) | _ => (pr 4 0 0x1AD41609C00BF03852E7000 #[0,-8704,-8192,-7960,-7576,-7368,-7168,-6336,-6240,-4360,-4168,-4112,-4096,-3824,-2584,-2392] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 4 0 0xCC5CC03CAC871C46B92 #[-3072,-5991,-5696,-5277,-4096,-3664,-3444,-3316,-2404,-2112,-1784,-1512,0] ((possible i).idxOf s)) | _ => (pr 4 0 0x84BD8F1E9FA9261F71F1511C31F #[5696,0,244,608,1536,2048,2304,2560,2624,2920,3316,3448,3664,4096,5992,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 3800701025 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 753869385 #[147456,0,27648,36864,73728,101376,135168,144384] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 2 10 0x4202004000000001004041 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x4101008000000001004042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 212105201065 #[19600,-5120,-4096,-1024,0,18070,28056,32152,39168,40448,44288] ((possible i).idxOf s)) | _ => (pr 4 0 90835470725 #[-20480,-24576,-22528,-19456,-12552,0,1530,19600,20992,24720] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7960,28440,34840,63332,39560,120052,45592,127821,98822,150731,40984,292723,38680,170512,207581,229991,38680,322442,45592,345655,240529,136720,36120,505744,98784,151312,195904,517196,48912,1745688,55568,329203,114960,88848,143577,1275276,7960,101904,110608,1212233,7960,1705984,7960,248726,362209,80152,7960,1816857,45592,278734,110608,252699,7960,1204722,130777,1234741,125711,102160,7960,2220736,7960,114960,396359,381732]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,0,485833,386671,386927,487048,715219,0,0,386289,224496,150768,150768,224496,392406,0,485482,224496,90344,33000,33000,90352,224496,485736,386295,150768,33000,232,232,33000,150768,388703,386543,150768,33000,232,232,33000,150768,389208,485074,224496,90352,33000,33000,90352,224496,485327,716911,388484,224496,150768,150768,224496,391626,717495,0,714334,485247,388319,388915,484969,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,1924,768,-606,514,900,1280,6656,0,9291,2048,3025,2048,9984,2304,17408,7680,-5256,3584,2048,-10817,0,4608,150528,0,0,6144,19600]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom26
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room26
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 26 Grid.Sheet.Prices.PhysicalRoom26.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 26,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom26.whole q (ActualEightGridRoomGeometry.enoughToPay 26 _ enough q b pins ord)
end Landmarks.Room26
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom27
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,310,164,286,344,367,262,136,227,103,341,378,341,99,254,342,286,377,352,265,254,346,355,371,356,150,100,341,357,329,345,170,254,150,358,330,286,317,278,295,361,0,362,295,106,238]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => 1536*Del8.x s+(-1536)*Del8.y s
  | 9 => (-37)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 2 3 0x900020000000000000208000 #[0,2048,8192] s.val) | 19 => (pr 2 0 416 #[0,8192,32768] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 2 0 818102361 #[0,-8704,-8558,-7973] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-7460,0] s.val) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 0 4128 #[0,4096,8192] (s.val/8)) | 27 => (pr 3 0 428216969 #[3072,0,1536,4096,65536] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 0x4866224990984C #[4096,0,1536,1900,2048] ((possible i).idxOf s)) | 44 => (pr 2 0 0x800000000004 #[0,-1900,512] s.val) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 638129959254 #[-5193,-41472,-39278,-35182,-31305,-21504,-17700,-10240,-4608,0] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 589638866469 #[-17701,-34670,-34084,-28672,-24430,-12288,-3364,0,2240,6144] ((possible i).idxOf s)) | _ => (pr 2 2 32832 #[0,-2560,-1829] (slash s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 3 0 22737 #[0,-131072,-65536,-49152,-32768,-8192] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 2 9 #[-12288,0] (back s)) | _ => (pr 1 2 6 #[0,6144] (back s)))
  | 22 => (match i.val with | 43 => (pr 3 0 0x604021000240401 #[0,-2560,-2414,-2048,-1829] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x154010601040154000 #[6144,0,5632] s.val))
  | 25 => (match i.val with | 49 => (pr 3 0 0x482332484C521 #[-7168,-7680,-7534,-6949,0] ((possible i).idxOf s)) | _ => (pr 2 3 0x2F808020C030403080202D8000 #[0,-8192,-6144,-2048] s.val))
  | 26 => (match i.val with | 51 => (pr 3 0 0x804019000240401 #[0,-3584,-3438,-3072,-2853] ((possible i).idxOf s)) | _ => (pr 3 0 0x4B24904824904C24984A #[3072,0,2341,2926,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 3800667729 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 626383721 #[-32768,-131072,-98304,-65536,-2048,0] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 26 65538 #[0,-6144,-2048] (rad s)) | _ => (pr 2 10 0x8202004000000001004082 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[0,-2048,4096] (rad s)) | _ => (pr 2 10 0x8201004000000002008042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 143402439813 #[27648,-6144,-2048,0,12580,32768,46446,50542,64950,65390] ((possible i).idxOf s)) | _ => (pr 4 0 99726477925 #[-32330,-37303,-33646,-32768,-18798,0,4096,15067,19163,31744,33792] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,138240,97977,151552,41216,285952,38912,170752,209153,240640,38912,345599,45824,345893,247296,145152,36352,514597,100352,151552,197154,371017,49152,1743616,55808,323730,115200,89088,145152,1278535,8192,102144,110848,1193984,8192,1705984,8192,247552,361731,80384,8192,1797376,45824,279552,110848,253952,8192,1203203,132352,1222400,125952,100352,8192,2220288,8192,113152,398703,361984]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716362,484864,386048,386048,485010,0,0,0,386048,224256,150528,150528,224256,386048,0,484864,224256,90112,32768,32768,90112,224256,484864,386048,150528,32768,0,0,32768,150528,386048,386048,150528,32768,0,0,32768,150528,386048,484864,224256,90112,32768,32768,90112,224256,485595,725723,389120,224256,150528,150528,224256,391461,717824,0,718263,485595,386048,386048,485595,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,-4096,731,1024,1280,-1317,0,3072,2048,-35182,2048,31488,2304,17408,13824,0,3584,2048,-8704,-512,4608,0,-2048,0,4096,31743]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom27
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room27
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 27 Grid.Sheet.Prices.PhysicalRoom27.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 27,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom27.whole q (ActualEightGridRoomGeometry.enoughToPay 27 _ enough q b pins ord)
end Landmarks.Room27
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom28
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,372,262,136,227,62,341,378,341,51,254,342,286,377,352,265,254,346,355,371,356,150,52,341,357,329,345,170,254,150,358,330,286,366,278,295,361,0,362,295,70,206]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (-512)*Del8.x s+512*Del8.y s
  | 9 => (-512)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 1 50 1 #[0,2048] (rad s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 33792 #[0,1536,8192] (slash s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 2 0 91558839701 #[2048,0,4096] ((possible i).idxOf s)) | 44 => (pr 1 0 0x480810000010046 #[4096,0] s.val) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 22701155175 #[20480,-34816,-32768,-28672,-16384,-14336,-6144,0,6144,24576] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 35778556470 #[2048,-28672,-24576,-22528,-10240,-8192,0,12288,26624,30720] ((possible i).idxOf s)) | _ => (pr 2 0 696224 #[-16384,-32768,0,2048] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 521 #[-12288,-8192,0] (back s)) | _ => (pr 1 0 8454148 #[0,-2048] (close s)))
  | 22 => (match i.val with | 43 => (pr 3 0 0xD88806DB0210D8 #[0,512,1024,3072,4096] ((possible i).idxOf s)) | _ => (match s.val with | 14 => 1536 | 54 => 2048 | _ => 0))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 70331482122 #[5632,0,6144] (close s)))
  | 26 => (match i.val with | 51 => (pr 2 0 279793654897 #[4096,0,1536,3072] ((possible i).idxOf s)) | _ => (pr 2 2 0x8300000800200000000C00310000C3 #[0,1536,3072,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 3285457 #[0,-262144,-131072,-65536] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 2623680 #[0,3072,30720,64512,73728] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x4102004000000001004081 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 10034427780 #[2048,-23552,-19456,-8192,0,6144,10240,17408,21504,25600] ((possible i).idxOf s)) | _ => (pr 4 0 23111825475 #[-19456,-23552,-8192,-4096,0,6144,10240,17408,21504,25600] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,130048,100352,151552,41216,295168,38912,170752,209152,225280,38912,342784,45824,347136,241152,145152,36352,492800,106496,151552,198144,446208,49152,1743616,55808,343040,115200,89088,145152,1276160,8192,102144,110848,1218560,8192,1705984,8192,250624,365568,80384,8192,1826048,45824,287744,110848,258048,8192,1206528,132352,1234688,125952,106496,8192,2220288,8192,115200,400640,349184]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716800,484352,386048,386048,486400,716800,0,0,386048,224256,150528,150528,224256,387584,0,484352,224256,90112,32768,32768,90112,224256,484352,386048,150528,32768,0,0,32768,150528,386048,386048,150528,32768,0,0,32768,150528,386048,484352,224256,90112,32768,32768,90112,224256,484352,0,386048,224256,150528,150528,224256,388096,710656,0,722944,484352,386048,386048,484352,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,0,256,0,1280,14848,0,7680,2048,2048,2048,31488,2304,17408,7680,2560,3584,2048,0,3072,4608,79872,0,0,6144,2048]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom28
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room28
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 28 Grid.Sheet.Prices.PhysicalRoom28.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 28,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom28.whole q (ActualEightGridRoomGeometry.enoughToPay 28 _ enough q b pins ord)
end Landmarks.Room28
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom29
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,310,164,286,344,367,262,136,227,60,341,378,341,48,254,342,286,377,352,265,254,346,355,371,356,150,49,341,357,329,345,170,254,150,358,330,286,370,278,295,361,0,362,295,69,204]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 4 2 78187493530 #[-1024,-512,0,512,1024,1536,2048,2560,3072,3584,4096] (slash s)) | 11 => (pr 3 2 174197639 #[0,512,1024,1536,2560,3584,4096,5120] (slash s)) | 17 => (pr 4 1 1249835767416 #[-5120,-4608,-4096,-3584,-1536,-1024,-512,0,512] (slash s)) | 23 => (pr 1 48 1 #[0,1024] s.val) | _ => 0)
  | 8 => (-451)*Del8.x s+(-902)*Del8.y s
  | 9 => (-37)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 3 0 31142708833 #[0,-5120,-3584,-1536,-1390,8192] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 19584 #[0,2706,4096,5778] (slash s)) | 27 => (pr 2 1 3588 #[0,2706,16384,65536] s.val) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 0x4B8C2249029A48 #[2048,0,1536,1900,1902,5778] ((possible i).idxOf s)) | 44 => (pr 3 0 167938435 #[0,-5778,-2048,-1902,-1900,512,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 7511048706 #[0,-2024,2048,4096,18432,22528,23552,24576] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 3 0 784479314 #[22528,-2023,0,4096,18432,23552,24576] ((possible i).idxOf s)) | _ => (pr 3 0 890783370 #[0,-16384,-6412,-5510,-4096,2560,4096] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 1 58 1 #[-8192,0] (rad s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 0 66 #[0,-12288] s.val) | _ => (pr 2 2 4398583382017 #[0,-4096,-1536] (close s)))
  | 22 => (match i.val with | 43 => (pr 2 0 88052402196 #[0,2560,4096] ((possible i).idxOf s)) | _ => (match s.val with | 54 => 2560 | 14 => 4096 | _ => 0))
  | 23 => (match i.val with | 45 => (pr 2 10 0x1400C20100410040C30014 #[0,-2048,1536,8192] s.val) | _ => (pr 2 11 0xB000000C030C03010000B #[0,2048,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 1 0 549755813888 #[0,4096] s.val) | _ => (pr 2 3 0x2F808020C030C01080202F8000 #[0,-8192,-6656,-2560] s.val))
  | 26 => (match i.val with | 51 => (pr 2 0 88589273364 #[0,3072,4096] ((possible i).idxOf s)) | _ => (pr 2 2 0x820000080020000000040010000041 #[0,3072,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (match s.val with | 9 => -262144 | 49 => -131072 | _ => 0))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 4317285 #[0,33792,36864,64512,98304,107520,110592] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 2 10 0x4201004000000002008082 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[0,-2560,3584] (rad s)) | _ => (pr 2 10 0x8202008000000002008041 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 279797328535 #[-10816,-21820,-21504,-17528,-17408,-9008,-1804,0,6704,6900,10996] ((possible i).idxOf s)) | _ => (pr 4 0 78442310005 #[-17408,-21821,-20723,-17529,-9008,-4096,-1804,0,6704,6900,10996] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,123136,45824,132205,97977,151040,41216,294144,38912,170240,208640,228194,38912,341503,45824,346112,240640,144640,36352,510245,99840,151040,199495,479927,49152,1743616,55808,351976,115200,89088,144640,1278535,8192,102144,110848,1208357,8192,1705984,8192,249600,361219,80384,8192,1815723,45824,286720,110848,257024,8192,1203203,131840,1232263,125440,102400,8192,2220288,8192,112640,398192,351977]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716873,485376,386560,386560,487570,716507,0,0,386560,224256,150528,150528,224256,392338,0,485376,224256,90112,32768,32768,90112,224256,485376,386560,150528,32768,0,0,32768,150528,386560,386560,150528,32768,0,0,32768,150528,386560,485376,224256,90112,32768,32768,90112,224256,485376,716800,388462,224256,150528,150528,224256,389120,0,0,712996,485376,386560,386560,485376,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2048,768,-780,731,0,1280,6656,0,5778,2048,26088,2048,31488,2304,17408,7680,2560,3584,2048,-1536,3072,4608,113664,0,0,3584,-10825]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom29
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room29
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 29 Grid.Sheet.Prices.PhysicalRoom29.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 29,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom29.whole q (ActualEightGridRoomGeometry.enoughToPay 29 _ enough q b pins ord)
end Landmarks.Room29
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom30
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,133,344,246,244,332,344,111,344,312,250,286,344,366,262,243,307,114,341,378,341,112,254,342,286,377,352,265,254,346,355,371,356,244,113,341,357,329,345,252,254,244,358,330,286,372,278,295,361,0,362,295,115,304]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with | 7 => (pr 4 2 77364266616 #[-9216,-8192,-7168,-5120,-4096,-3072,-1024,0,1024] (back s)) | 15 => (pr 3 7 5316 #[0,1024,2048,3072,5120] (back s)) | 31 => (pr 3 1 16855077 #[-6144,-3072,0,1024,4096,5120] (back s)) | 63 => (pr 3 1 16855077 #[-3072,0,3072,4096,7168,8192] (back s)) | _ => 0)
  | 9 => (-512)*Del8.y s
  | 14 => (match i.val with | 13 => (pr 2 2 51264 #[0,4608,7680,8192] (slash s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 2 0 22654842213 #[3584,0,2048,4096] ((possible i).idxOf s)) | 44 => (pr 2 0 8969 #[0,-3584,4096,8192] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 11546206 #[0,-59392,-57344,-53248,-38912,-36864,-28672,-22528] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 3 0 61399296 #[0,22528,24576,30720,38912,53248,57344] ((possible i).idxOf s)) | _ => (pr 3 0 294798976 #[-16384,-4096,-2560,-1536,0] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 21 => (match i.val with | 62 => (pr 2 1 521 #[-12288,-4096,0] (back s)) | _ => 0)
  | 22 => (match i.val with | 43 => (pr 2 0 69814199312 #[0,-2560,-2048] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 2 10 0x820000000000810000 #[0,3584,8192] s.val) | _ => (pr 2 11 0xE001000C030C02000000A #[0,2048,5632,6144] s.val))
  | 26 => (match i.val with | 51 => (pr 2 0 69814199312 #[0,-3584,-2048] ((possible i).idxOf s)) | _ => (pr 2 3 0x4000020008000000010008000010 #[0,3072,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 475087626 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 1 0 64 #[0,-65536] (back s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0x1F404010C030C03040101F4008 #[-2048,-6144,-4096,0] s.val) | _ => (pr 2 10 0x4102004000000001008081 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 3 0 4332782 #[0,-23552,-19456,-8192,4096,19456,23552] ((possible i).idxOf s)) | _ => (pr 3 0 5002145 #[-19456,0,8192,12288,23552,27648,32768] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,123904,100352,149504,41216,779520,38912,168704,207104,225792,38912,342272,45824,344576,240640,143104,36352,499456,106496,149504,192512,368896,49152,1743616,55808,318976,115200,89088,143104,1276160,8192,102144,110848,1212416,8192,1705984,8192,245504,363008,82432,8192,1818880,45824,285184,110848,251904,8192,1206528,130304,1240832,123904,106496,8192,2220288,8192,109056,401664,375296]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,715776,0,388096,388096,486912,720384,0,0,388096,224256,150528,150528,224256,395776,0,486912,224256,90112,32768,32768,90112,224256,488448,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,486912,224256,90112,32768,32768,90112,224256,486912,722432,388608,224256,150528,150528,224256,393728,713216,0,0,486912,388096,388096,486912,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,1024,256,0,1280,27136,0,10752,2048,4096,2048,31488,2304,17408,7680,0,5632,2048,0,-512,4608,0,0,0,0,4096]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom30
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room30
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 30 Grid.Sheet.Prices.PhysicalRoom30.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 30,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom30.whole q (ActualEightGridRoomGeometry.enoughToPay 30 _ enough q b pins ord)
end Landmarks.Room30
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom31
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,300,344,293,183,332,344,15,344,354,184,286,344,366,262,182,242,109,341,378,341,107,254,342,286,377,352,265,254,346,355,371,356,183,108,341,357,329,345,185,254,183,358,330,286,372,278,295,361,0,362,295,110,241]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => 89*Del8.x s+(-89)*Del8.y s
  | 5 => (-59)*Del8.x s+59*Del8.y s
  | 8 => (match i.val with | 7 => (pr 5 0 0x15482058370A4689E705A5ED #[-2244,-4430,-3682,-3544,-3406,-3268,-2796,-886,-334,0,690,1024,1576,2934,3486,3958,4096,4234,4372,5120] ((possible i).idxOf s)) | 15 => (pr 4 0 503486432905 #[-1220,-4568,-4430,-4292,-3682,-3268,-2796,-2244,-1910,0,690] ((possible i).idxOf s)) | 31 => (pr 4 0 9765861456 #[0,-5454,-5178,-2796,828,1024,1714,4372,5120] ((possible i).idxOf s)) | 63 => (pr 4 0 610366341 #[-3130,-6478,-6202,-3820,-196,0,690,3348,4096] ((possible i).idxOf s)) | _ => 0)
  | 9 => (-570)*Del8.y s
  | 14 => (match i.val with | 13 => (pr 3 0 76569690 #[-1476,-1122,-768,-412,0,7680,10338] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 0x920C2CA349249 #[2267,0,650,768,2816,4096] ((possible i).idxOf s)) | 44 => (pr 3 0 75617569 #[4096,-2267,-768,-650,0,8192] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 9379944 #[0,-12288,-10240,-7008,-4960,-2496,4096] ((possible i).idxOf s)) | 63 => (pr 3 0 67985925 #[0,-7580,-7008,-4962,-4508,-2496,4096] ((possible i).idxOf s)) | _ => 0)
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 1 0 1 #[0,-32768] (s.val%8)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 34410102801 #[768,0,12288,13056,16384] (slash s)) | _ => (pr 2 2 983076 #[0,5376,5632,6144] (slash s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0x652844185858394874 #[-709,-1477,-1064,-708,0,1536,1851,3072,4096,8192] ((possible i).idxOf s)) | _ => (pr 4 0 0x1899299626097999354 #[-7482,-8192,-7600,-7128,-6774,-6418,-6006,-4096,-1912,0] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 2 11 0x600000040208020000005 #[0,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 3 0 0xDA62F6DAADB1 #[-8192,-8448,-7972,-7856,-7440,-4470,0] ((possible i).idxOf s)) | _ => 0)
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 475087625 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 2 0 8208 #[0,27648,76800] s.val))
  | 29 => (match i.val with | 57 => (pr 3 0 0x80630000008A00C0 #[0,-6144,-4982,-4980,-4976] ((possible i).idxOf s)) | _ => (pr 3 0 0x4C44C24984C84B #[4980,0,4982,6144,8192] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 4 0 0x51AA1139AA56AA0424AA387 #[-4272,-7168,-7030,-7028,-7024,-4384,-4096,-3560,-3208,-2792,0] ((possible i).idxOf s)) | _ => (pr 2 10 0xC10300C00000000300C082 #[0,7024,7168,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 3 0 6987035 #[4430,-2048,-276,0,610,3820,6596] ((possible i).idxOf s)) | _ => (pr 3 0 7692769 #[4096,0,1320,3210,3486,7306,12288,32768] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7981,28455,34855,62779,38931,120218,45606,128087,101308,151150,40998,778630,38695,169228,208754,227950,38695,338479,45606,346875,245772,137622,36135,503512,107629,151621,194284,425984,48933,1743616,55590,348416,115866,89754,144750,1276048,7981,102810,111514,1212056,7981,1705984,7981,249889,364587,82214,7981,1817634,45606,279154,111514,258790,7981,1206934,131950,1241900,126021,102181,7981,2220288,7981,108837,414096,343902]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,715922,484735,386805,387160,0,739028,0,0,386450,223594,150747,150747,223595,397911,0,484735,223590,90330,32985,32985,90449,223595,489062,386096,150747,32985,211,211,32985,150748,387573,385979,150747,32985,211,211,32985,150748,387573,484500,223594,90331,32985,32985,90331,223595,484735,719444,385979,224107,150747,150748,223595,391666,711350,0,0,484913,385979,386096,484734,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,512,768,-2440,198,0,1280,20992,0,13410,2048,-2915,2048,31488,2304,17408,26112,-4923,5632,2048,-3328,0,4608,76800,0,0,0,7916]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom31
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room31
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 31 Grid.Sheet.Prices.PhysicalRoom31.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 31,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom31.whole q (ActualEightGridRoomGeometry.enoughToPay 31 _ enough q b pins ord)
end Landmarks.Room31
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom32
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,349,344,246,162,340,344,14,344,312,164,286,344,366,262,148,234,72,341,378,341,67,254,342,286,377,352,265,254,346,355,371,356,162,68,341,357,329,345,181,254,162,358,330,286,372,278,295,361,0,362,295,70,215]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 9 => (-1536)*Del8.y s
  | 14 => (match i.val with | 13 => (pr 2 2 19584 #[0,7680,8192,10752] (slash s)) | 27 => (pr 1 0 32 #[0,-1536] s.val) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 1 0 8388644 #[0,2048] s.val) | 44 => (pr 2 0 0xC00000000810 #[0,2048,4096,16384] s.val) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 11542174 #[0,-48128,-44032,-39424,-37888,-35840,-34304,-32768] ((possible i).idxOf s)) | 63 => (pr 3 0 78438402 #[0,11776,16384,22016,39424,44032,48128] ((possible i).idxOf s)) | _ => 0)
  | 18 => (match i.val with | 17 => (pr 2 0 71581705 #[0,-16384,-9216] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 2236441 #[0,-31744,-16384,-15360,-5632] (close s)) | _ => (pr 2 2 8796629893186 #[0,-4096,-1536] (close s)))
  | 22 => (match i.val with | 43 => (pr 2 0 69814194305 #[0,-2560,-1536] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 2 10 0x1400C20100410040C30014 #[0,-2048,1536,8192] s.val) | _ => (pr 2 11 0xB0000008030802010000A #[0,2048,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 2 0 4367320193 #[0,-7680,-6656] ((possible i).idxOf s)) | _ => (pr 2 3 0x16404010802040204010164000 #[0,-8192,-4096] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 475088993 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 297169 #[-131072,-65536,-32768,-3072,0] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 3 0 4299179 #[0,-8704,-4608,16384,39424,39936,49152] ((possible i).idxOf s)) | _ => (pr 4 0 605579091 #[-39936,-39424,-20992,-4096,-1536,0,512,5120,8704] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,123904,105472,149504,41216,779520,38912,168704,207104,226304,38912,317696,45824,344576,239104,143104,36352,499456,98304,149504,190464,361216,49152,1743616,55808,305152,115200,89088,143104,1271040,8192,102144,110848,1212416,8192,1705984,8192,245504,370176,80384,8192,1818880,45824,277504,110848,255488,8192,1213696,130304,1240832,123904,106496,8192,2220288,8192,115200,385792,384000]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,717312,486912,388096,388096,487936,728064,0,0,388096,224256,150528,150528,224256,398848,0,0,224256,90112,32768,32768,90112,224256,486912,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,486912,224256,90112,32768,32768,90112,224256,486912,722432,388608,224256,150528,150528,224256,390656,698880,0,0,486912,388096,388096,486912,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,512,768,0,-768,0,1280,27136,0,13824,2048,4096,2048,9984,2304,17408,-11776,0,3584,2048,-10752,0,4608,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom32
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room32
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 32 Grid.Sheet.Prices.PhysicalRoom32.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 32,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom32.whole q (ActualEightGridRoomGeometry.enoughToPay 32 _ enough q b pins ord)
end Landmarks.Room32
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom33
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,353,344,251,161,332,344,13,344,316,168,286,344,366,262,147,233,62,341,378,341,61,254,342,286,377,352,265,254,346,355,371,356,161,62,341,357,329,345,180,254,161,358,330,286,372,278,295,361,0,362,295,73,213]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 2 3 0xAB908020802080208020AA8000 #[-1024,-512,0,512] s.val) | 17 => (pr 4 0 853246910481696 #[0,-17408,-13824,-12288,-8192,-6144,-5120,-3584,-2048] ((possible i).idxOf s)) | _ => 0)
  | 8 => (match i.val with | 7 => (pr 4 2 77364266616 #[-9216,-8192,-7168,-5120,-4096,-3072,-1024,0,1024] (back s)) | 15 => (pr 3 7 5316 #[0,1024,2048,3072,5120] (back s)) | 31 => (pr 3 1 16855077 #[-6144,-3072,0,1024,4096,5120] (back s)) | 63 => (pr 3 1 16855077 #[-7168,-4096,-1024,0,3072,4096] (back s)) | _ => 0)
  | 9 => (-512)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 2 3 0x900000000000000000208000 #[0,512,8192] s.val) | 19 => (pr 1 2 9 #[32768,0] (close s)) | 49 => (pr 1 0 512 #[0,4096] s.val) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 1 3 2048 #[0,2560] s.val) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 2 0 23728575958 #[3584,0,2048,4096] ((possible i).idxOf s)) | 44 => (pr 2 0 8193 #[0,-3584,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 1988432436 #[59392,-12288,-5632,-2048,0,14336,31744,33792,54272] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 3 0 16447627 #[-6144,-66560,-65536,-40960,-39936,-22528,-20480,0] ((possible i).idxOf s)) | _ => (pr 3 0 481744065 #[-3072,-5632,-4096,-2560,-1536,0] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 153201014 #[-8192,0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 1 2 9 #[-32768,0] (close s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 264 #[0,12288,16384] (back s)) | _ => (pr 2 2 536870913 #[0,-4096,-1536] (close s)))
  | 22 => (match i.val with | 43 => (pr 1 2 0x900204000004001 #[0,-2560] s.val) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 2 11 0x600000040108020000006 #[0,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 2 0 2684981288 #[0,5120,6144] ((possible i).idxOf s)) | _ => (pr 2 2 348502 #[8192,0,5120] (slash s)))
  | 26 => (match i.val with | 51 => (pr 2 0 69814194305 #[0,-3584,-1024] ((possible i).idxOf s)) | _ => (pr 2 2 0xC10000080000000000000020000082 #[0,512,3072,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 475076193 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 2365649 #[-131072,-65536,-32768,-2048,0] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 2 3 67714 #[0,4096,8192] (slash s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0xA4000008020802040000A4000 #[0,1536,7680] s.val) | _ => (pr 2 10 0x4202004000000002008042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 3 0 2726844 #[3072,0,11264,15360,32768,36864,54272,58368] ((possible i).idxOf s)) | _ => (pr 4 0 588547941 #[-53248,-47616,-36352,-32256,-10752,0,1536,4608,16384] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,126976,100352,152576,41216,779520,38912,171776,210176,228864,38912,325376,45824,347648,242176,146176,36352,502528,106496,152576,195584,366336,49152,1743616,55808,348160,115200,89088,146176,1276160,8192,102144,110848,1212416,8192,1705984,8192,248576,366080,82432,8192,1818880,45824,288256,110848,254976,8192,1206528,133376,1240832,126976,102400,8192,2220288,8192,116736,417024,340480]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,712704,483840,385024,385024,486400,722944,0,0,385024,224256,150528,150528,224256,387584,0,483840,224256,90112,32768,32768,90112,224256,0,385024,150528,32768,0,0,32768,150528,385024,385024,150528,32768,0,0,32768,150528,385024,483840,224256,90112,32768,32768,90112,224256,483840,719360,385536,224256,150528,150528,224256,390656,710144,0,0,483840,385024,385024,483840,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-16384,768,-3072,256,512,1280,12800,0,5632,2048,-4096,2048,31488,2304,17408,19968,0,5632,2048,5120,-512,4608,0,0,0,7680,4608]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom33
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room33
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 33 Grid.Sheet.Prices.PhysicalRoom33.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 33,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom33.whole q (ActualEightGridRoomGeometry.enoughToPay 33 _ enough q b pins ord)
end Landmarks.Room33
end
section
open Finset
namespace Grid.Sheet.DirectEntrance34
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[31],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,39,54,60],[2,3,4,5,9,14,16,23,24,32,39,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,39,47,54],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,32,39,40,47,49,54,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,32,39,41,46,49,50,53,54,59,60],[57],[3,4,9,10,13,14,17,22,24,30,32,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => 256*Del8.x s+(-265)*Del8.y s
  | 5 => (-123)*Del8.x s+192*Del8.y s
  | 6 => (match i.val with  | 5 => (match s.val with  | 49 => -1024  | 32 => -722  | 24 => -640  | 59 => -472  | 60 => -88  | 39 => 1024  | 33 | 38 | 51 => 4096 | _ => 0)  | 17 => (match s.val with  | 5 => -2048  | 23 => 512 | _ => 0) | _ => 0)
  | 8 => (-427)*Del8.x s+512*Del8.y s
  | 9 => (-251)*Del8.y s
  | 10 => (match i.val with  | 9 => (match s.val with  | 14 => -220  | 22 => -56  | 13 => 0  | 39 => 52  | 4 => 56  | 46 => 436  | 54 => 600  | 10 => 660  | 53 => 820  | 9 => 880  | 17 => 1044  | 60 => 1204  | 59 => 1424  | 24 => 1428  | 50 => 1480  | 41 => 1536  | 32 => 1592  | 49 => 1700 | _ => 276)  | 19 => (match s.val with  | 23 => -492  | 47 => 0  | 61 => 768  | 58 => 1428  | 40 => 1540 | _ => -380)  | 49 => (match s.val with  | 23 => -552  | 5 => -440  | 39 => -224  | 4 => -220  | 47 => -60  | 3 => 0  | 54 => 324  | 9 => 604  | 61 => 708  | 60 => 928  | 16 => 988  | 59 => 1148  | 24 => 1152  | 32 => 1316  | 58 => 1368  | 40 => 1480 | _ => 220) | _ => 0)
  | 14 => (match i.val with  | 13 => (match s.val with  | 9 => -32768  | 24 => -1892  | 60 => -1344  | 5 => 1307  | 14 => 4379  | 23 => 5120 | _ => 0)  | 27 => (match s.val with  | 5 => -4608 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 14 => (match s.val with  | 5 => -3072  | 23 => -1460  | 47 => -722  | 2 => -492  | 54 | 61 => 728  | 16 => 960  | 58 => 2048 | _ => 0)  | 44 => (match s.val with  | 1 => -728  | 47 => 1088  | 2 | 23 => 2048  | 61 => 2540  | 16 => 2770  | 40 => 3508  | 58 => 5120 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 5 => -11464  | 23 => -7748  | 1 => 5750  | 47 => 14400  | 55 => 18080  | 16 => 21719  | 40 => 43867  | 58 => 45120 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 6 => -32768  | 5 => -30720  | 23 => -29468  | 47 => -7319  | 55 => -3639  | 16 => 0  | 61 => 14400  | 40 => 22148  | 58 => 25864 | _ => -9824) | _ => (match s.val with  | 9 | 16 => -16384  | 61 => -8192  | 40 => -1179  | 60 => -55  | 58 => 73  | 49 => 453 | _ => 0))
  | 18 => (match i.val with  | 17 => (match s.val with  | 1 => 3072  | 9 => 9216  | 2 | 47 => 12288  | 3 | 39 => 18432  | 4 | 5 | 23 => 21504 | _ => 0) | _ => 0)
  | 20 => (match i.val with  | 19 => (match s.val with  | 40 => -32768 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 => -12288  | 55 => -10732  | 23 => 1554  | 47 => 4096 | _ => 0) | _ => (match s.val with  | 5 => -1554  | 2 => -457  | 3 | 4 => 5120  | 39 => 6144 | _ => 0))
  | 22 => (match i.val with  | 43 => (match s.val with  | 40 => -8192  | 16 => -5120  | 58 => -5064  | 61 => -4570  | 49 => -4096  | 2 => -3227  | 5 => -2816  | 47 => -2678  | 32 => -1288  | 23 => -1142  | 59 => -984  | 24 => -694  | 60 => -72 | _ => 0) | _ => (match s.val with  | 32 => -8914  | 49 => -8912  | 24 => -8832  | 59 => -8664  | 60 => -8280  | 54 => -8192  | 9 => -7954  | 3 => -6939  | 4 => -6446  | 39 => -6336  | 14 => -2560 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 25 | 33 | 38 | 52 => 5632  | 11 | 12 | 30 | 51 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 5 => -12416  | 23 => -11024  | 2 => -10824  | 47 => -10776  | 16 | 61 => -10240  | 40 => -9893  | 58 => -8502 | _ => 0) | _ => (match s.val with  | 13 | 33 => -8192  | 22 => -8052  | 46 => -7314  | 53 => -6912  | 10 => -6764  | 17 => -6132  | 50 => -5532  | 41 => -5394  | 30 => -3712  | 38 => -3464  | 12 => -3436  | 11 => -3052  | 52 => -2204  | 51 => -1820  | 25 => -1792 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 2 | 9 | 16 => -262144  | 5 | 40 | 49 => -131072  | 58 => -65536  | 61 => -16384 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 40 | 58 | 61 => -131072  | 2 => -32768  | 5 => -3072  | 6 => 0 | _ => -65536))
  | 29 => (match i.val with  | 57 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096 | _ => 0) | _ => (match s.val with  | 10 | 17 | 46 | 50 => 4096  | 13 | 22 | 41 | 53 => 8192 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 32 => -4818  | 24 => -4736  | 59 => -4568  | 60 => -4184  | 3 => -4096  | 4 => -2349  | 39 => -2240  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0 | _ => -6144) | _ => (match s.val with  | 10 | 13 | 17 | 22 | 50 | 53 => 6144  | 41 | 46 => 8192 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 58 => -49860  | 40 => -47396  | 61 => -40974  | 16 => -26276  | 55 => -25216  | 47 => -21120  | 2 => -18316 | _ => 0) | _ => (match s.val with  | 16 => 21120  | 55 => 22180  | 47 => 26276  | 1 => 36878  | 2 => 40974  | 6 => 45764  | 23 => 47396  | 5 => 49860 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,64045,39857,119552,45824,125652,99047,152398,41216,669889,38912,169499,208571,227435,38912,347361,45824,350662,245440,136960,36352,502187,99773,152273,199138,362937,49152,1744099,55808,391267,115200,89088,144571,1277932,8192,102144,110848,1216959,8192,1705984,8192,249097,368048,82432,8192,1821806,45824,280122,110848,263175,8192,1204701,131771,1238400,126673,102400,8192,2219868,8192,109056,403949,322151]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,712189,481655,387301,387795,480558,723226,0,0,386286,224256,150528,150528,224256,391680,0,481846,224256,90112,32768,32768,90112,224256,482114,385409,150528,32768,0,0,32768,150528,0,385327,150528,32768,0,0,32768,150528,387906,481848,224256,90112,32768,32768,90112,224256,482114,717117,385328,224256,150528,150528,224256,388407,710732,0,0,483404,385576,385960,482307,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,-18,0,512,768,0,517,2908,1280,8704,0,7451,2048,18948,2048,31488,2304,17408,13824,-8951,5632,2048,-12828,0,4608,0,0,0,0,0]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance34
end
section
open Finset
namespace Grid.Sheet.DirectEntrance34
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance34
end
section
namespace Landmarks.Room34
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 34 Grid.Sheet.DirectEntrance34.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 34,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance34.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 34 _ enough q b pins ord)
end Landmarks.Room34
end
section
open Finset
namespace Grid.Sheet.DirectEntrance35
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[32],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,39,40,47,49,54,58,59,60,61],[9,16,24,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,39,40,47,49,54,58,59,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,33,38,39,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,39,40,47,49,54,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,39,41,46,49,50,53,54,59,60],[57],[3,4,9,10,13,14,17,22,24,30,31,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with  | 7 => (match s.val with  | 49 => -9216  | 41 | 50 | 59 => -8192  | 24 | 60 => -7168  | 17 | 53 => -5120  | 9 | 54 => -4096  | 10 | 46 => -3072  | 3 | 39 => -1024  | 14 => 1024 | _ => 0)  | 15 => (match s.val with  | 59 => 1024  | 24 | 60 => 2048  | 16 | 61 => 3072  | 9 | 54 => 5120 | _ => 0)  | 31 => (match s.val with  | 40 | 58 => -6144  | 16 => -3072  | 2 | 47 => 1024  | 5 | 23 => 4096  | 6 => 5120 | _ => 0)  | 63 => (match s.val with  | 40 | 58 => -7168  | 16 | 61 => -4096  | 55 => -1024  | 5 | 23 => 3072  | 6 => 4096 | _ => 0) | _ => 0)
  | 9 => (-146)*Del8.y s
  | 14 => (match i.val with  | 13 => (match s.val with  | 5 | 23 => 6144  | 14 => 9216 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 44 => (match s.val with  | 1 | 55 => -2048 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 2 | 47 => 4096  | 55 => 8192  | 1 => 10240  | 16 => 16384  | 40 => 32768  | 58 => 33792 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 5 => -34304  | 6 => -32768  | 23 => -32000  | 47 => -17408  | 2 => -16384  | 55 => -12288  | 61 => -5120  | 16 => -4096 | _ => 0) | _ => (match s.val with  | 16 | 61 => -4096  | 40 | 58 => -1024  | 24 | 60 => 0  | 59 => 1024  | 49 => 2048 | _ => -8192))
  | 18 => (match i.val with  | 17 => (match s.val with  | 16 | 40 | 58 => -16384  | 2 => -8192 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 | 55 => -12288  | 6 => -8192 | _ => 0) | _ => (match s.val with  | 2 => -6144  | 5 | 47 => -5120  | 23 => -4096 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 11 | 33 | 52 => 5632  | 12 | 25 | 30 | 38 | 51 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 54 => 8192 | _ => 0) | _ => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096  | 3 | 4 | 24 | 39 | 54 | 59 | 60 => 4096 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 2 | 9 | 16 => -262144  | 40 | 49 => -131072  | 58 => -65536 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 1 | 55 => -65536 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 40 => -2048  | 58 => -1024  | 61 => 1024  | 55 => 5120  | 47 => 9216  | 23 => 22016  | 5 => 23040  | 6 => 24576 | _ => 0) | _ => (match s.val with  | 58 => -18432  | 40 => -17408  | 16 => -4096  | 55 => 292  | 2 => 3364  | 47 => 4388  | 5 => 5412  | 23 => 6656  | 6 => 8192 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,123904,98522,149504,41216,672000,38912,168704,207104,228352,38912,325450,45824,348160,239104,143104,36352,508161,102400,149504,199974,370725,49152,1743616,55808,357669,115200,89088,143104,1277990,8192,102144,110848,1212416,8192,1705984,8192,251648,364034,82432,8192,1818880,45824,288768,110848,259072,8192,1203966,130304,1240832,123904,106496,8192,2220288,8192,115200,401154,339968]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,714459,483328,388096,388096,483328,718555,0,0,388096,224256,150528,150528,224256,397312,0,483328,224256,90112,32768,32768,90112,226304,484791,388096,150528,32768,0,0,32768,150528,388096,0,150528,32768,0,0,32768,150528,388096,483328,224256,90112,32768,32768,90112,224256,483328,713727,388096,224256,150528,150528,224256,388096,712704,0,0,483328,388096,388096,483328,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2048,768,-3072,622,0,1280,20992,0,12288,0,5120,2048,9984,2304,17408,7680,0,5632,2048,1024,0,4608,0,0,0,0,4388]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance35
end
section
open Finset
namespace Grid.Sheet.DirectEntrance35
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance35
end
section
namespace Landmarks.Room35
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 35 Grid.Sheet.DirectEntrance35.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 35,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance35.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 35 _ enough q b pins ord)
end Landmarks.Room35
end
section
open Finset
namespace Grid.Sheet.DirectEntrance36
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[39],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,54,60],[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,47,54],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,41,46,49,50,53,54,59,60],[57],[3,4,9,10,13,14,17,22,24,30,31,32,38,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,41,46,50,51,52,53,59,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => 85*Del8.x s+(-246)*Del8.y s
  | 5 => (-66)*Del8.x s+171*Del8.y s
  | 6 => (match i.val with  | 5 => (match s.val with  | 13 | 41 | 46 | 50 | 53 | 54 => -8192  | 32 | 49 => -7608  | 24 => -7552  | 10 | 17 | 22 => -7168  | 59 => -7058  | 60 => -6716  | 9 => -6656  | 3 => -6128  | 4 => -5788  | 14 => -4924  | 31 => -4784 | _ => 0)  | 17 => (match s.val with  | 5 => -17807  | 47 => -16384  | 23 => -15759  | 2 => -12288  | 4 => -1887 | _ => 0) | _ => 0)
  | 8 => (-184)*Del8.x s+512*Del8.y s
  | 9 => (-422)*Del8.y s
  | 10 => (match i.val with  | 9 => (match s.val with  | 31 => -684  | 14 => -608  | 22 => -532  | 13 => -380  | 46 => -304  | 4 | 54 => -228  | 10 | 60 => 304  | 9 | 59 => 532  | 17 => 608  | 50 => 684  | 41 => 836  | 24 | 49 => 912  | 32 => 988 | _ => 0)  | 19 => (match s.val with  | 23 => -304  | 47 => -76  | 61 => 532  | 58 => 1216  | 40 => 1520 | _ => 0)  | 49 => (match s.val with  | 23 => -532  | 31 => -456  | 47 => -304  | 5 => -228  | 3 => 228  | 61 => 304  | 2 => 456  | 60 => 532  | 9 | 59 => 760  | 58 => 988  | 16 => 1064  | 24 => 1140  | 32 => 1216  | 40 => 1292 | _ => 0) | _ => 0)
  | 14 => (match i.val with  | 13 => (match s.val with  | 24 => -896  | 60 => -62  | 14 => 1732 | _ => 0)  | 27 => (match s.val with  | 5 => -1536 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 14 => (match s.val with  | 5 => -2048  | 23 => -776  | 47 => -380  | 32 => 75  | 9 => 289  | 54 | 61 => 384  | 16 => 2048  | 40 => 2560 | _ => 0)  | 44 => (match s.val with  | 1 => 0  | 55 => 95  | 23 => 309  | 6 => 1024  | 2 => 2048  | 16 => 2812  | 5 => 3072  | 40 => 3208  | 58 => 4608 | _ => 4096) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 47 => 21964  | 2 => 22272  | 55 => 24266  | 1 => 27852  | 16 => 42442  | 40 | 58 => 61130 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 2 => 16384  | 47 => 18688  | 55 => 20991  | 61 => 38858  | 16 => 39167  | 40 | 58 => 61130 | _ => 0) | _ => (match s.val with  | 32 | 59 => 8192  | 58 => 11723  | 40 => 12033  | 49 => 12288 | _ => 0))
  | 18 => (match i.val with  | 17 => (match s.val with  | 1 => 3072  | 9 => 9216  | 2 | 47 => 12288  | 3 => 18432  | 4 | 5 | 23 | 31 => 21504 | _ => 0) | _ => 0)
  | 20 => (match i.val with  | 19 => (match s.val with  | 40 => -32768 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 => -13634  | 55 => -12288  | 6 => -8192 | _ => 0) | _ => (match s.val with  | 5 => -1024  | 3 => 4798  | 4 => 5120  | 31 => 6144 | _ => 0))
  | 22 => (match i.val with  | 43 => (match s.val with  | 16 => -4096  | 40 => -2272  | 58 => -1264  | 61 => -928  | 2 => -340  | 5 | 9 | 24 => 0  | 47 => 492  | 23 => 548  | 32 | 49 => 1024  | 59 | 60 => 2048  | 4 => 2560 | _ => 4096) | _ => (match s.val with  | 49 => -8633  | 32 => -8632  | 24 => -8576  | 59 => -8084  | 60 => -7742  | 9 => -7680  | 3 => -7154  | 4 => -6812  | 14 => -6144  | 31 => -5808  | 54 => -4964 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 12 | 38 => 5632  | 11 | 25 | 30 | 33 | 51 | 52 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 5 => -1496  | 23 => -1248  | 47 => -1080  | 61 => -834  | 2 => -16  | 58 => 188  | 40 => 398  | 24 | 31 | 32 | 60 => 8192 | _ => 0) | _ => (match s.val with  | 11 | 30 | 33 | 38 => -8192  | 22 => -7938  | 13 => -7728  | 46 => -7541  | 53 => -7168  | 10 => -6704  | 17 => -6232  | 41 => -6144  | 50 => -6044  | 12 => -3292  | 52 => -2630  | 51 => -2288  | 25 => -2000 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 5 | 40 | 49 => -131072  | 14 | 58 => -65536  | 61 => -16384  | 23 | 47 | 54 => 0 | _ => -262144))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 40 | 58 | 61 => -131072  | 2 => -32768  | 5 => -3072  | 6 => 0 | _ => -65536))
  | 29 => (match i.val with  | 57 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096 | _ => 0) | _ => (match s.val with  | 10 | 41 | 46 | 50 => 4096  | 13 | 17 | 22 | 53 => 8192 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 32 => -4536  | 24 => -4480  | 59 => -3988  | 60 => -3644  | 3 => -3056  | 4 => -2716  | 31 => -1712  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0 | _ => -6144) | _ => (match s.val with  | 10 | 22 | 41 | 50 => 6144  | 13 | 17 | 46 | 53 => 8192 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 58 => -40488  | 40 => -40176  | 61 => -20944  | 16 => -18808  | 55 => -6232  | 47 => -2136  | 6 => 12170  | 23 => 15956  | 5 => 16266 | _ => 0) | _ => (match s.val with  | 58 => -33120  | 40 => -32808  | 16 => -14712  | 55 => -2136  | 47 => 1954  | 2 => 4096  | 6 => 19540  | 23 => 23328  | 5 => 23636 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[8125,28603,35003,63539,39553,112314,45754,125461,99831,151649,41146,670363,38843,170169,208340,239187,38843,329296,45754,349311,244842,136889,36283,504852,99541,151922,197343,365468,49082,1744351,55738,374266,115129,89018,144339,1275975,8125,102073,110777,1216300,8125,1705984,8125,251293,367718,82362,8125,1821435,45754,289000,110777,260985,8125,1205898,131539,1238809,126322,102330,8125,2220680,8125,108986,401829,366894]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,713815,483488,387158,387499,482351,721987,0,0,386631,224327,150598,150598,224327,388364,0,483394,224327,90182,32837,32837,90182,224327,482711,385737,150598,32837,67,67,32837,150598,388503,385680,150769,32837,67,67,32837,150598,0,483392,224327,90182,32837,32837,90182,224327,482711,714679,385678,224327,150598,150598,224327,389348,710098,0,0,483752,386229,386570,482617,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-22415,768,0,346,2128,1280,6656,0,4804,2432,77514,2048,31488,2304,17408,12478,-5524,5632,2048,-2421,0,4608,0,0,0,0,-16855]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance36
end
section
open Finset
namespace Grid.Sheet.DirectEntrance36
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance36
end
section
namespace Landmarks.Room36
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 36 Grid.Sheet.DirectEntrance36.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 36,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance36.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 36 _ enough q b pins ord)
end Landmarks.Room36
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom37
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,364,344,246,157,338,344,9,344,315,164,286,344,366,262,143,232,66,341,378,341,58,254,342,286,377,352,265,254,346,355,371,356,157,59,341,357,329,345,176,254,157,358,330,286,372,278,295,361,0,362,295,70,211]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with | 7 => (pr 4 2 77364266616 #[-9216,-8192,-7168,-5120,-4096,-3072,-1024,0,1024] (back s)) | 15 => (-512)*Del8.x s+512*Del8.y s | 31 => (pr 3 1 16855077 #[-6144,-3072,0,1024,4096,5120] (back s)) | 63 => (pr 3 1 16855077 #[-7168,-4096,-1024,0,3072,4096] (back s)) | _ => 0)
  | 9 => (-512)*Del8.y s
  | 14 => (match i.val with | 13 => (pr 2 2 51264 #[0,4608,7680,8192] (slash s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 1 2 0x910A00000004000 #[0,2048] s.val) | 44 => (pr 2 0 917569 #[0,-2048,2048,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 16405148 #[57344,-26624,-24576,-6144,0,14336,18432,20480] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 2271498531 #[24576,-39936,-38912,-16384,-8192,0,4096,6144,43008] ((possible i).idxOf s)) | _ => (pr 2 0 525061 #[0,-32768,-16384,4096] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 33793 #[0,-12288,-10240] (close s)) | _ => (pr 2 2 4398583382145 #[0,-4096,-1536] (close s)))
  | 22 => (match i.val with | 43 => (pr 1 50 1 #[-2560,0] (rad s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x60000008010401000000A #[0,5632,6144] s.val))
  | 26 => (match i.val with | 51 => (pr 2 0 69944236353 #[3072,0,4096] ((possible i).idxOf s)) | _ => (pr 2 2 0x410100080000000000000010000042 #[0,3072,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 819473 #[0,-262144,-131072,-65536] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x8101004000000002004042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 3 0 2738548 #[-24576,-39936,-12288,-8192,0,27648,31744] ((possible i).idxOf s)) | _ => (pr 4 0 306411621 #[-52224,-24576,-20480,-12288,-5120,0,4096,15360,19456] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,124928,100352,150528,41216,779520,38912,169728,208128,224256,38912,343296,45824,345600,240128,144128,36352,472832,106496,150528,196096,378112,49152,1743616,55808,344576,115200,89088,144128,1276160,8192,102144,110848,1212416,8192,1705984,8192,246528,364032,80384,8192,1818880,45824,286208,110848,256512,8192,1206528,131328,1240832,124928,106496,8192,2220288,8192,115200,401152,341504]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716288,485888,387072,387072,485888,711168,0,0,387072,224256,150528,150528,224256,394752,0,485888,224256,90112,32768,32768,90112,224256,485888,387072,150528,32768,0,0,32768,150528,387072,387072,150528,32768,0,0,32768,150528,387072,0,224256,90112,32768,32768,90112,224256,485888,749056,389120,224256,150528,150528,224256,390144,712192,0,0,485888,387072,387072,485888,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2560,768,-8192,256,0,1280,20992,0,10752,2048,26624,2048,31488,2304,17408,7680,0,3584,2048,0,3072,4608,0,0,0,6144,-20480]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom37
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room37
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 37 Grid.Sheet.Prices.PhysicalRoom37.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 37,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom37.whole q (ActualEightGridRoomGeometry.enoughToPay 37 _ enough q b pins ord)
end Landmarks.Room37
end
section
open Finset
namespace Grid.Sheet.DirectEntrance39
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[49],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,54,58,59,60,61],[9,16,24,32,40,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,54,58,59,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,54,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,50,53,54,59,60],[57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with  | 7 => (match s.val with  | 32 | 41 | 50 | 59 => -8192  | 24 | 60 => -7168  | 17 | 53 => -5120  | 9 | 54 => -4096  | 10 | 46 => -3072  | 3 | 39 => -1024  | 14 => 1024 | _ => 0)  | 15 => (-512)*Del8.x s+512*Del8.y s  | 31 => (match s.val with  | 40 | 58 => -6144  | 16 => -3072  | 2 | 47 => 1024  | 5 | 23 => 4096  | 6 => 5120 | _ => 0)  | 63 => (match s.val with  | 40 | 58 => -7168  | 16 | 61 => -4096  | 55 => -1024  | 5 | 23 => 3072  | 6 => 4096 | _ => 0) | _ => 0)
  | 9 => (-219)*Del8.y s
  | 14 => (match i.val with  | 13 => (match s.val with  | 5 | 23 => 8192  | 14 => 10752 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 14 => (match s.val with  | 5 | 23 | 47 | 54 | 58 | 61 => 2048 | _ => 0)  | 44 => (match s.val with  | 1 => -2048  | 23 | 47 | 61 => 2048 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 47 => 14336  | 2 => 15799  | 16 => 18432  | 55 => 20480  | 1 => 21943  | 40 | 58 => 36864 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 5 | 23 => -18432  | 6 => -16384  | 61 => 2633  | 16 => 4096  | 55 => 6144  | 40 | 58 => 18432 | _ => 0) | _ => (match s.val with  | 54 => -585  | 32 | 40 | 58 | 59 => 0 | _ => -8192))
  | 18 => (match i.val with  | 17 => (match s.val with  | 1 => 3072  | 9 => 9216  | 2 | 47 => 12288  | 3 | 39 => 18432  | 4 | 5 | 23 | 31 => 21504 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 => -13456  | 55 => -12288  | 6 => -6144  | 2 => -1168 | _ => 0) | _ => (match s.val with  | 2 | 23 => -4096  | 5 | 47 => -3072 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => -2048  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 11 | 25 | 33 | 51 => 5632  | 12 | 30 | 38 | 52 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 31 => 8192 | _ => 0) | _ => (match s.val with  | 33 => -8192  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -7168  | 11 | 12 | 25 | 30 | 38 | 51 | 52 => -3072 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 2 | 9 | 16 => -262144  | 5 | 40 => -131072  | 58 => -65536  | 61 => -16384 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 40 | 58 | 61 => -131072  | 2 => -32768  | 5 => -2048  | 6 => 0 | _ => -65536))
  | 32 => (match i.val with  | 63 => (match s.val with  | 40 | 58 => -11264  | 55 => -4096  | 61 => 1462  | 6 => 11264  | 5 | 23 => 15360 | _ => 0) | _ => (match s.val with  | 40 | 58 => -15360  | 2 => -1462  | 16 | 47 => 0  | 6 => 7168  | 5 | 23 => 11264 | _ => -4096))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,124928,98887,150528,41216,672000,38912,169728,208128,223232,38912,345711,45824,347136,240128,144128,36352,506118,99328,150528,197123,367946,49152,1743616,55808,362497,115200,89088,144128,1277625,8192,102144,110848,1212416,8192,1705984,8192,250624,363523,80384,8192,1818880,45824,287744,110848,258048,8192,1204477,131328,1240832,124928,106496,8192,2220288,8192,115200,398595,347136]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716214,484352,387072,387072,484352,721334,0,0,387072,224256,150528,150528,224256,397824,0,484352,224256,90112,32768,32768,90112,224256,484352,387072,150528,32768,0,0,32768,150528,387072,387072,150528,32768,0,0,32768,150528,387072,484352,224256,90112,32768,32768,90112,224256,484352,715770,0,224256,150528,150528,224256,390583,714752,0,0,484352,387072,387072,484352,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2560,768,-8192,549,0,1280,14848,0,13824,2048,26624,2048,31488,2304,17408,6510,0,3584,2048,-2048,0,4608,0,0,0,0,0]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance39
end
section
open Finset
namespace Grid.Sheet.DirectEntrance39
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance39
end
section
namespace Landmarks.Room39
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 39 Grid.Sheet.DirectEntrance39.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 39,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance39.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 39 _ enough q b pins ord)
end Landmarks.Room39
end
section
open Finset
namespace Grid.Sheet.DirectEntrance40
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[54],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[9,16,24,32,40,49,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,39,47],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,58,59,60,61],[2,5,9,14,16,23,40,47,49,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,59,60],[57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with  | 7 => (match s.val with  | 49 => -9216  | 32 | 41 | 50 | 59 => -8192  | 24 | 60 => -7168  | 17 | 53 => -5120  | 9 => -4096  | 10 | 46 => -3072  | 3 | 39 => -1024  | 14 => 1024 | _ => 0)  | 15 => (match s.val with  | 32 | 59 => 1024  | 24 | 60 => 2048  | 16 | 61 => 3072  | 9 => 5120 | _ => 0)  | 31 => (match s.val with  | 40 | 58 => -6144  | 16 => -3072  | 2 | 47 => 1024  | 5 | 23 => 4096  | 6 => 5120 | _ => 0)  | 63 => (match s.val with  | 40 | 58 => -7168  | 16 | 61 => -4096  | 55 => -1024  | 5 | 23 => 3072  | 6 => 4096 | _ => 0) | _ => 0)
  | 9 => 597*Del8.x s+(-597)*Del8.y s
  | 14 => (match i.val with  | 13 => (match s.val with  | 5 | 23 => 7680  | 14 => 10752 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 6 => -5973  | 5 => 0  | 23 => 171  | 2 => 5120  | 47 => 18603  | 55 => 20651  | 16 => 21504  | 58 => 35328  | 40 => 39936 | _ => 7168)  | 47 => 0  | 63 => (match s.val with  | 6 => -22784  | 23 => -21333  | 5 => -16725  | 47 => -2901  | 55 => -853  | 16 => 0  | 61 => 13483  | 40 => 18432  | 58 => 18603 | _ => -8192) | _ => (match s.val with  | 9 => -16384  | 16 => -8192  | 61 => -2048  | 32 | 59 => 1024  | 49 | 58 => 2048  | 40 => 2560 | _ => 0))
  | 18 => (match i.val with  | 17 => (match s.val with  | 1 => 3072  | 9 => 9216  | 2 | 47 => 12288  | 3 | 39 => 18432  | 4 | 5 | 23 | 31 => 21504 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 47 => 12288  | 2 | 5 | 23 => 16384 | _ => 0) | _ => (match s.val with  | 5 | 23 => -4096  | 2 => -1536 | _ => 0))
  | 22 => (match i.val with  | 43 => (match s.val with  | 2 | 5 | 16 | 23 | 40 | 58 | 61 => -2560 | _ => 0) | _ => 0)
  | 23 => (match i.val with  | 45 => (match s.val with  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 12 | 33 | 38 => 5632  | 11 | 25 | 30 | 51 | 52 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 2 | 5 | 16 | 23 | 40 | 58 | 61 => -7680  | 47 => -1024 | _ => 0) | _ => 0)
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 23 => 46080  | 61 => 96768  | 47 => 115200 | _ => 0))
  | 29 => (match i.val with  | 57 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096 | _ => 0) | _ => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 8192 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 2048 | _ => 0) | _ => (match s.val with  | 50 => 6144  | 10 | 13 | 17 | 22 | 41 | 46 | 53 => 8192 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 58 => -20992  | 40 => -20821  | 61 => -18944  | 55 => -10752  | 16 => -5461  | 2 => -1365  | 5 => 4096  | 23 => 8704 | _ => 0) | _ => (match s.val with  | 40 => -23552  | 58 => -18944  | 55 => -13483  | 1 => 0  | 6 => 2048  | 2 => 4096  | 23 => 5973  | 5 => 6144 | _ => -8192))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,123904,102568,149504,41216,672000,38912,168704,207104,228352,38912,337838,45824,344576,239104,143104,36352,498269,106496,149504,302252,382037,49152,1743616,55808,354816,115200,89088,143104,1279914,8192,102144,110848,1212416,8192,1705984,8192,245504,365401,82432,8192,1818880,45824,277504,110848,255488,8192,1204138,130304,1240832,123904,102400,8192,2220288,8192,111104,412761,335019]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,713216,486912,388096,388096,486912,707243,0,0,388096,224256,150528,150528,224256,398848,0,486912,224256,90112,32768,32768,90112,224256,486912,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,486912,224256,90112,32768,32768,90112,224256,493568,723619,388096,224256,150528,150528,224256,0,713216,0,0,486912,388096,388096,486912,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,-3072,-426,0,1280,4608,0,13824,0,24747,2048,31488,2304,17408,19968,0,5632,2048,-2560,0,119808,0,0,0,2048,-14848]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance40
end
section
open Finset
namespace Grid.Sheet.DirectEntrance40
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance40
end
section
namespace Landmarks.Room40
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 40 Grid.Sheet.DirectEntrance40.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 40,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance40.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 40 _ enough q b pins ord)
end Landmarks.Room40
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom41
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,373,344,246,153,335,344,7,344,313,164,286,344,366,262,139,228,63,341,378,341,50,254,342,286,377,352,265,254,346,355,371,356,153,53,341,357,329,345,173,254,153,358,330,286,372,278,295,361,0,362,295,70,208]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-144)*Del8.x s+(-144)*Del8.y s
  | 8 => (match i.val with | 7 => (pr 5 0 0x198A289A48866381E4F4A1CB #[-640,-3392,-3264,-2944,-2816,-2240,-1664,-1472,-1024,0,832,1472,1856,2304,2496,3072,3648,3776,4096,4224] ((possible i).idxOf s)) | 15 => (pr 4 0 36124566615 #[1408,-2816,-2368,-2240,-1920,-1472,-640,0,384,2880] ((possible i).idxOf s)) | 31 => (pr 4 0 1367504451 #[2432,-4288,-2944,-1024,0,2880,3072,4096,4224] ((possible i).idxOf s)) | 63 => (pr 4 0 1159210851 #[-64,-4288,-2944,0,2432,2880,3072,4096,4224] ((possible i).idxOf s)) | _ => 0)
  | 9 => (-635)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 4 0 0x51378291C2D4C56BD8A #[-384,-960,-768,-576,-192,0,384,576,960,1152,1344,1536,1728,1920] ((possible i).idxOf s)) | 19 => (pr 3 0 787 #[-1344,-1728,-1152,0,960] ((possible i).idxOf s)) | 49 => (pr 4 0 0x452192A0B3CB678A #[0,-384,-192,192,384,768,1344,1728,2112,2304,2496,2688,2880] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 1 3 2048 #[0,2560] s.val) | 27 => (pr 1 0 64 #[0,1536] s.val) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 4791200478700105 #[3287,0,192,992,2048,2240] ((possible i).idxOf s)) | 44 => (pr 3 0 38718673 #[32768,-3095,0,192,1248,4096,8192] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 0 5820444 #[0,-6880,-2048,30720,40960,55296,60128] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 3 0 7019228 #[32768,-6880,-2048,0,30720,55296,60128] ((possible i).idxOf s)) | _ => (pr 2 0 3969 #[0,-8192,544,1280] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 1 0 4 #[0,49152] (close s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 264 #[0,12288,16384] (back s)) | _ => (pr 3 2 0x10000040000000604 #[0,-6144,-4096,-1920,-1248] (close s)))
  | 22 => (match i.val with | 43 => (pr 3 0 0x36D48D34022119 #[0,-192,2272,2304,2560,3072,4096] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 2 11 0x600000040108020000009 #[0,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 3 0 0x9203146000D8 #[0,-480,4096,6144,8192] ((possible i).idxOf s)) | _ => (pr 2 3 0xC0000000000200004000000000 #[0,480,4096,8192] s.val))
  | 26 => (match i.val with | 51 => (pr 3 0 0x2490A8E34A34D9 #[8192,-192,0,3072,4096] ((possible i).idxOf s)) | _ => (pr 3 0 0x1128984C24A664249249 #[32768,0,192,3072,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 139737 #[0,-262144,-131072,-65536] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 4759834 #[0,-131072,-65536,-32768,-3072] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x10404010000000008010104000 #[0,-4096,-3616] s.val) | _ => (pr 2 10 0x4202008000000002004081 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 3 0 0xCC84972372044C85B #[-4448,-6144,-5664,-4640,0] ((possible i).idxOf s)) | _ => (pr 2 10 0x820300400000000300C083 #[0,5664,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 3 0 9757699 #[0,-52768,-49088,-27840,-2048,2048,5728] ((possible i).idxOf s)) | _ => (pr 3 0 96962768 #[0,-3680,16384,22048,34336,47040,51136,54816] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,63328,38912,120096,45824,129856,100967,153824,41216,778944,38912,171296,209696,227936,38912,344879,45824,349088,241696,145696,36352,487072,106496,152096,196835,367328,49152,1743616,55808,400293,115200,89088,145696,1273817,8192,102144,110848,1212128,8192,1705984,8192,251616,367043,82432,8192,1818880,45824,289984,110848,259040,8192,1207389,132896,1240544,126496,102400,8192,2222304,8192,109056,417498,351200]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,712845,484608,385504,385504,483936,723776,0,0,385696,224256,150528,150528,224256,388064,0,484992,224256,90112,32768,32768,90112,224736,482784,385696,150528,32768,0,0,32768,150528,385504,385504,150528,32768,0,0,32768,150528,385504,483936,224256,90112,32768,32768,90112,224256,481728,735104,385504,224256,150528,150528,224256,388791,708320,0,0,0,385504,385696,528768,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2560,768,768,133,2496,1280,12800,0,7168,2240,58624,2048,31488,2304,66560,19968,2272,5632,2048,5120,3072,4608,0,0,0,0,2048]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom41
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room41
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 41 Grid.Sheet.Prices.PhysicalRoom41.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 41,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom41.whole q (ActualEightGridRoomGeometry.enoughToPay 41 _ enough q b pins ord)
end Landmarks.Room41
end
section
open Finset
namespace Grid.Sheet.DirectEntrance42
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[59],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,60,61],[9,16,24,32,40,49,54,58,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,60,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,60],[57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,60],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (match i.val with  | 7 => (match s.val with  | 49 => -9216  | 32 | 41 | 50 => -8192  | 24 | 60 => -7168  | 17 | 53 => -5120  | 9 | 54 => -4096  | 10 | 46 => -3072  | 3 | 39 => -1024  | 14 => 1024 | _ => 0)  | 15 => (match s.val with  | 32 => 1024  | 24 | 60 => 2048  | 16 | 61 => 3072  | 9 | 54 => 5120 | _ => 0)  | 31 => (match s.val with  | 40 | 58 => -6144  | 16 => -3072  | 2 | 47 => 1024  | 5 | 23 => 4096  | 6 => 5120 | _ => 0)  | 63 => (match s.val with  | 40 | 58 => -7168  | 16 | 61 => -4096  | 55 => -1024  | 5 | 23 => 3072  | 6 => 4096 | _ => 0) | _ => 0)
  | 9 => (-146)*Del8.y s
  | 14 => (match i.val with  | 13 => (match s.val with  | 5 | 23 => 6144  | 14 => 9216 | _ => 0)  | 27 => (match s.val with  | 5 => -69339  | 6 => -67803  | 2 => -65536 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 44 => (match s.val with  | 1 | 55 => -2048 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 23 => 1024  | 47 => 6144  | 55 => 11264  | 2 => 17701  | 1 => 24576  | 16 => 41984  | 58 => 48128  | 40 => 49152 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 23 => -1024  | 47 => 6144  | 55 => 11264  | 2 => 18432  | 61 => 30427  | 16 => 41984  | 40 => 47104  | 58 => 48128 | _ => 0) | _ => (match s.val with  | 40 | 58 => 3072  | 24 => 4096  | 32 => 5120  | 49 => 6144 | _ => 0))
  | 18 => (match i.val with  | 17 => (match s.val with  | 16 | 40 | 58 => -16384  | 2 => -8192 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 | 55 => -12288  | 6 => -4096 | _ => 0) | _ => (match s.val with  | 5 | 23 | 47 => -6144  | 2 => -5120 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => -2048  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 52 => 5632  | 11 | 12 | 25 | 30 | 33 | 38 | 51 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 3 | 24 | 31 | 32 | 39 | 60 => 8192 | _ => 0) | _ => (match s.val with  | 9 | 54 => 5120 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 2 | 9 | 16 => -262144  | 5 | 40 | 49 => -131072  | 58 => -65536  | 61 => -16384 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 16 | 55 => -98304  | 1 => -76800  | 47 => -73728  | 2 => -32768  | 5 => -3072  | 6 => 0 | _ => -131072))
  | 29 => (match i.val with  | 57 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 4096 | _ => 0) | _ => (match s.val with  | 10 | 13 | 17 | 41 | 50 | 53 => 4096  | 22 | 46 => 8192 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 6144 | _ => 0) | _ => (match s.val with  | 10 | 13 | 17 | 41 | 46 | 50 => 6144  | 22 | 53 => 8192 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 58 => -37888  | 40 => -36864  | 16 => -34816  | 61 => -23259  | 2 => -16384  | 55 => -7168  | 47 => -3072  | 23 => 1024 | _ => 0) | _ => (match s.val with  | 40 => -38912  | 58 => -37888  | 16 => -34816  | 1 => -18725  | 2 => -14629  | 55 => -7168  | 47 => -3072  | 23 => -1024 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,120137,45824,126537,98522,152137,41216,672000,38912,171337,209737,235081,38912,328083,45824,350793,241737,145737,36352,509038,106496,152137,201291,300654,49152,1743616,55808,354889,115200,89088,145737,1277990,8192,102144,110848,1212416,8192,1705984,8192,254281,366666,80384,8192,1818880,45824,291401,110848,261705,8192,1203966,132937,1240832,126537,106496,8192,2220288,8192,115200,403786,353865]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,711826,480695,385463,385463,480695,720823,0,0,385463,224256,150528,150528,224256,394679,0,480695,224256,90112,32768,32768,90112,224256,480695,385463,150528,32768,0,0,32768,150528,385463,385463,150528,32768,0,0,32768,150528,385463,480695,224256,90112,32768,32768,90112,224256,480695,712850,385463,224256,150528,150528,224256,386780,710072,0,0,480695,0,385463,480695,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,-3072,622,0,1280,8704,0,-55515,0,58368,2048,9984,2304,17408,7680,0,3584,2048,5120,0,4608,0,4096,0,6144,-37888]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance42
end
section
open Finset
namespace Grid.Sheet.DirectEntrance42
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance42
end
section
namespace Landmarks.Room42
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 42 Grid.Sheet.DirectEntrance42.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 42,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance42.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 42 _ enough q b pins ord)
end Landmarks.Room42
end
section
open Finset
namespace Grid.Sheet.DirectEntrance43
open Grid
open Grid.Sheet
def den:Int := 1
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,61],[9,16,24,32,40,49,54,58,59,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,16,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,16,23,40,47,55,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,61],[1,2,5,6,16,23,40,47,55,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59],[57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59],[1,2,5,6,23,47,55],[2,5,6,16,23,40,47,55,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-171)*Del8.x s
  | 6 => (match i.val with  | 5 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -2048  | 54 => 146  | 14 => 1024  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 5120 | _ => 0)  | 17 => (match s.val with  | 23 => -24577  | 5 => -24186  | 2 => -17115  | 47 => -16385  | 4 => -8631  | 31 => -8193  | 3 => -5705  | 39 => -5121  | 16 => -4095  | 61 => -3365  | 9 => 3219  | 40 => 4097  | 58 => 5413  | 24 => 12289  | 32 => 15361  | 59 => 15799 | _ => 0) | _ => 0)
  | 8 => (match i.val with  | 7 => (match s.val with  | 49 => -7506  | 32 => -7166  | 41 => -6824  | 24 => -6484  | 50 => -6482  | 59 => -6140  | 17 => -4778  | 9 => -4096  | 53 => -3410  | 10 => -3072  | 54 => -2386  | 46 => -1704  | 4 => -342  | 13 => 0  | 39 => 2  | 22 => 342  | 31 => 684  | 14 => 1024 | _ => -1366)  | 15 => (match s.val with  | 40 => -3752  | 49 => -3410  | 32 => -3070  | 58 => -3068  | 24 => -2388  | 59 => -2044  | 16 => -1706  | 61 => 4  | 54 => 1710 | _ => 0)  | 31 => (match s.val with  | 40 => -4434  | 58 => -3750  | 16 => -2388  | 2 => 1024  | 55 => 2052  | 47 => 2734  | 5 => 4096  | 23 => 4780  | 6 => 5120 | _ => 0)  | 63 => (match s.val with  | 40 => -5458  | 58 => -4774  | 16 => -3412  | 61 => -1702  | 55 => 1028  | 47 => 1710  | 5 => 3072  | 23 => 3756  | 6 => 4096 | _ => 0) | _ => 0)
  | 9 => (-73)*Del8.y s
  | 14 => (match i.val with  | 13 => (match s.val with  | 14 => 1024  | 23 => 4096 | _ => 0)  | 27 => (match s.val with  | 5 => -4608 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 14 => (match s.val with  | 2 | 40 | 47 => -1024 | _ => 0)  | 44 => (match s.val with  | 1 | 55 => -2048  | 16 | 23 | 61 => 1024 | _ => 0) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 5 => -49152  | 23 => -48128  | 6 => -32768  | 2 => -30720  | 47 => -29696  | 1 => -24576  | 55 => -23552  | 16 => -18432 | _ => 0)  | 47 => 0  | 63 => (match s.val with  | 2 => 5120  | 47 => 18432  | 55 => 24576  | 16 => 29696  | 61 => 30720  | 40 => 48128  | 58 => 49152 | _ => 0) | _ => (match s.val with  | 61 => -8192  | 40 => -3072  | 58 => -2048  | 24 => -1024  | 32 | 59 => 0  | 49 => 1024 | _ => -16384))
  | 18 => (match i.val with  | 17 => (match s.val with  | 40 | 58 => -30720  | 32 | 59 => -24576  | 16 | 24 | 61 => -21504  | 1 => -18432  | 9 => -12288  | 2 | 47 => -9216  | 3 | 39 => -3072 | _ => 0) | _ => 0)
  | 20 => (match i.val with  | 19 => (match s.val with  | 5 => -131072  | 23 => -65536  | 58 | 61 => 0 | _ => -32768) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 | 6 | 55 => 0 | _ => 12288) | _ => (match s.val with  | 2 | 5 | 23 | 47 => -6144 | _ => 0))
  | 22 => (match i.val with  | 43 => (match s.val with  | 2 => -2048  | 3 | 5 | 16 | 23 | 40 | 47 | 58 | 61 => 0 | _ => 4096) | _ => (match s.val with  | 53 => 2048 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => -2048  | 18 | 21 | 42 | 45 => 8192 | _ => 0) | _ => (match s.val with  | 30 => 5632  | 11 | 12 | 25 | 33 | 38 | 51 | 52 => 6144 | _ => 0))
  | 25 => (match i.val with  | 49 => (match s.val with  | 2 | 40 | 47 => -12288  | 16 | 23 | 58 | 61 => -11264  | 5 => -10581 | _ => 0) | _ => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 2 | 9 => -262144  | 40 | 49 => -131072 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 40 | 58 | 61 => -131072  | 2 => -32768  | 5 => -3072  | 6 => 0 | _ => -65536))
  | 29 => (match i.val with  | 57 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -4096 | _ => 0) | _ => (match s.val with  | 10 => 4096  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 8192 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 3 | 4 | 31 => -4096  | 24 | 32 | 39 | 59 => -2048  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0 | _ => -6144) | _ => (match s.val with  | 10 => 6144  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 8192 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 40 | 58 => -33792  | 61 => -18432  | 16 => -17408  | 55 => -15360  | 47 => -11264  | 5 => 4096  | 23 => 5120 | _ => 0) | _ => (match s.val with  | 40 => -19456  | 58 => -18432  | 16 => -3072  | 55 => -1024  | 47 => 3072  | 2 => 4096  | 6 => 15360  | 23 => 19456  | 5 => 20480 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,63319,38912,117504,45824,124759,98157,149504,41216,670803,38912,168704,207104,223063,38912,300800,45824,346963,239104,143105,36352,503211,102400,149504,200193,363267,49152,1743616,55808,324781,115200,89088,143104,1277158,8192,102144,110848,1213271,8192,1705984,8192,252163,364545,80384,8192,1820077,45824,277504,110848,261293,8192,1203455,130304,1239635,123904,102400,8192,2221485,8192,109056,413953,357550]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,713581,482304,388096,388096,484011,727210,0,0,388096,224256,150528,150528,224256,389120,0,483328,224256,90112,32768,32768,90112,224256,483328,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,482304,224256,90112,32768,32768,90112,224256,482304,717822,388096,224256,150528,150528,224256,388242,712704,0,0,483328,388096,0,483328,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-25210,768,-4088,695,0,1280,6656,0,4096,0,4608,2048,9984,2304,17408,19968,2560,3584,2048,-11264,0,4608,0,0,0,0,-14336]:Array Int)[i]?.getD 0
end Grid.Sheet.DirectEntrance43
end
section
open Finset
namespace Grid.Sheet.DirectEntrance43
open Grid
open Grid.Sheet
theorem wholeAlone (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end Grid.Sheet.DirectEntrance43
end
section
namespace Landmarks.Room43
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 43 Grid.Sheet.DirectEntrance43.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 43,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.DirectEntrance43.wholeAlone q (ActualEightGridRoomGeometry.enoughToPay 43 _ enough q b pins ord)
end Landmarks.Room43
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom45
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,372,262,136,227,44,341,378,341,39,254,342,286,377,352,265,254,366,355,371,356,150,40,341,357,329,345,170,254,150,358,330,286,125,278,295,361,0,362,295,47,199]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (-336)*Del8.x s+336*Del8.y s
  | 9 => 1107*Del8.x s+(-1424)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 1 50 1 #[0,2048] (rad s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 3 0 212199050 #[6598,0,1536,3072,14278,32768,65536] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 1 0 2 #[0,-12742] s.val) | _ => (pr 2 2 379029 #[9670,0,1536,8192] (slash s)))
  | 15 => (match i.val with | 14 => (pr 2 0 89226810645 #[2048,0,4096,8192] ((possible i).idxOf s)) | 44 => (pr 2 0 8587585 #[0,-2048,4096,16384] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 1 84029457 #[36864,-30720,-24576,-6144,0,18432] (back s)) | 47 => 0 | 63 => (pr 3 1 84029457 #[61440,-6144,0,18432,24576,43008] (back s)) | _ => (pr 3 7 18049 #[0,-30720,-18432,-12288,-6144] (back s)))
  | 18 => (match i.val with | 17 => (pr 3 2 153201014 #[-8192,0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 57 #[0,-65536,-24576,-8192] (s.val/8)) | _ => 0)
  | 21 => (match i.val with | 62 => (pr 2 1 8585480 #[0,12288,16384,32768] (slash s)) | _ => 0)
  | 22 => (match i.val with | 43 => (pr 2 0 283585302593 #[0,-2560,-1024,-388] ((possible i).idxOf s)) | _ => 0)
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 3800701025 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 2 1 268437507 #[15840,-634,0,30346] s.val) | _ => (pr 4 0 494597644900 #[4346,-65536,0,1274,15780,24576,32768,34692,35328] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 4 0 82720085616 #[0,-14879,-14244,4954,16384,19199,19834,23930,32768] ((possible i).idxOf s)) | _ => (pr 4 0 228021594196 #[-34078,-33443,-19198,-14240,-12480,0,635,4096,4731] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8086,28563,34963,62354,38803,119441,45714,126479,107488,149390,41106,292494,38803,168590,206990,220782,38803,331673,45714,344461,240526,142990,36243,400201,106385,149390,189335,399890,49042,1743616,55698,342351,115089,88978,142990,1279349,8086,102033,110737,1208384,8086,1705984,8086,245390,370430,82322,8086,1823584,45714,285070,110737,255374,8086,1207377,130190,552403,123793,106385,8086,2220288,8086,115089,419840,386126]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,706706,487027,388210,388210,487026,692462,0,0,388210,224367,150638,150638,224369,389746,691827,487027,224367,90222,32877,32877,90222,224369,487026,388210,150638,32877,106,106,32877,150638,388210,388210,150638,32877,106,106,32877,150638,388210,489198,225004,90222,32877,32877,90222,224369,487029,0,390258,224367,150638,150638,224369,397880,704945,0,817655,488563,388210,388210,487029,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,0,-1763,0,1280,14848,0,3072,2048,40960,2048,31488,2304,25600,19968,0,0,2048,0,0,4608,37764,0,0,0,-10148]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom45
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room45
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 45 Grid.Sheet.Prices.PhysicalRoom45.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 45,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom45.whole q (ActualEightGridRoomGeometry.enoughToPay 45 _ enough q b pins ord)
end Landmarks.Room45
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
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
def den:Int := 128
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,15,23,40,47,57,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48,57],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,6,15,16,40,47,48,57,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,6,15,16,23,40,47,48,57,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[55],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,6,15,16,23,40,47,48,57,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[29,34,35,36,37],[8],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[1,6,15,48,57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,6,15,23,47],[2,5,6,15,16,23,40,47,48,57,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with  | 5 => (match s.val with  | 24 | 60 => -655360  | 32 | 59 => -622592  | 17 | 53 => -589696  | 3 => -573440  | 39 => -573312  | 41 | 50 => -557056  | 4 | 10 | 13 | 22 | 46 => -540672  | 31 => -540544  | 49 => -510720  | 9 => -493696  | 14 => -418560  | 54 => -215808  | 12 | 30 => -16384 | _ => 0)  | 11 => (match s.val with  | 40 | 58 => -214272  | 47 => -112512  | 5 | 23 => -65408  | 61 => -46976  | 16 => -32768  | 31 | 39 | 54 => 262144 | _ => 0)  | 17 => (match s.val with  | 5 => -594816  | 23 => -576256  | 2 => -262144 | _ => 0)  | 23 => (match s.val with  | 57 => 131072 | _ => 0) | _ => 0)
  | 8 => (match i.val with  | 7 => (match s.val with  | 17 => 85  | 10 => 171 | _ => 0)  | 15 => (match s.val with  | 58 => -256  | 40 | 49 => -171 | _ => 0)  | 31 => (match s.val with  | 23 => 85  | 2 | 5 | 16 => 171 | _ => 0)  | 63 => (match s.val with  | 47 | 58 | 61 => -171  | 23 => 85 | _ => 0) | _ => 0)
  | 9 => (match i.val with  | 8 => (match s.val with  | 4 | 13 | 22 => -462848  | 3 | 12 | 30 => -347136  | 11 | 38 => -231424  | 10 | 46 => -115712  | 9 => 0  | 17 | 53 => 115712  | 25 | 52 => 231424  | 41 | 50 => 314624  | 32 | 59 => 462848 | _ => 347136)  | 17 => (match s.val with  | 23 => -726784  | 5 => -708224  | 4 | 31 => -462848  | 3 | 39 => -347136  | 1 => -115712  | 9 => 0  | 16 | 61 => 231424  | 24 | 60 => 347136  | 59 => 462848  | 32 => 541312  | 40 | 58 => 578560 | _ => -231424)  | 26 => (match s.val with  | 2 | 47 => -231424  | 54 => -225152  | 9 => 0  | 16 | 61 => 231424  | 40 | 49 => 578560  | 58 => 580096 | _ => -578560)  | 44 => (match s.val with  | 15 => -772736  | 6 => -715392  | 5 | 23 => -578560  | 1 => -115712  | 16 | 61 => 231424  | 40 | 58 => 578560  | 48 | 57 => 694272 | _ => -231424)  | 62 => (match s.val with  | 6 | 15 => -680320  | 5 | 23 => -578560  | 1 => -115712 | _ => -231424) | _ => 115712)
  | 10 => (match i.val with  | 9 => (match s.val with  | 60 => -1332096  | 59 => -1135488  | 49 => -793856  | 39 => -610944  | 54 => -597376  | 31 => -505984  | 32 => -463232  | 53 => -217728  | 50 => -217600  | 24 => -196608  | 14 => -68096  | 4 => -26368  | 3 | 9 => -128 | _ => 0)  | 19 => (match s.val with  | 58 | 61 => -697984  | 47 => -296192  | 40 | 57 => 0  | 23 => 524288 | _ => 1048576)  | 49 => (match s.val with  | 58 | 61 => -1572864  | 47 => -1310720  | 40 => -1085696  | 54 | 59 | 60 => -1048576  | 39 => -589824  | 23 => -523392  | 32 => -416128  | 31 => -343168  | 24 => -94976  | 16 => -78592  | 2 | 5 => 0 | _ => 262144) | _ => 0)
  | 12 => (match i.val with  | 11 => (match s.val with  | 2 => -218880  | 16 => -202496  | 5 | 23 => -186240  | 40 | 58 => 0  | 47 | 61 => 16384  | 49 | 54 => 524288 | _ => 262144)  | 23 => (-237216)*Del8.x s+(-169440)*Del8.y s | _ => 0)
  | 14 => (match i.val with  | 27 => (match s.val with  | 57 => -4327936  | 48 => -4046848  | 40 => -3991552  | 58 => -3981312  | 61 => -2883584  | 47 => -1703936  | 16 => -1048576  | 6 => -271104  | 15 => -18304 | _ => 0)  | 41 => 0  | 55 => (match s.val with  | 48 => -4103424  | 57 => -4056832  | 15 => -40960  | 6 => 0 | _ => -1589248) | _ => (match s.val with  | 60 => -1486976  | 24 => -1088000  | 9 => -817152  | 54 => -654336  | 39 => -296064  | 3 => -294912  | 31 => -1152  | 4 => 0  | 14 => 305664 | _ => 524288))
  | 15 => (match i.val with  | 14 => (match s.val with  | 24 => -21248  | 3 => 131072  | 39 => 207616  | 4 | 31 => 248832  | 14 | 16 => 262144  | 2 => 393216  | 49 => 502656  | 5 | 47 => 524288  | 23 => 609280  | 40 | 58 => 655360  | 54 | 61 => 786432 | _ => 0)  | 44 => (match s.val with  | 1 => -420096  | 6 | 15 => -288768  | 40 | 58 => -34944  | 57 => 0  | 16 => 65536  | 61 => 131072  | 5 | 23 => 524288  | 47 => 540032 | _ => 262144) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 5 => 0  | 23 => 171  | 47 => 838827  | 2 => 867328  | 1 => 1129387  | 16 => 2077184  | 40 => 2890624  | 58 => 2890752  | 57 => 3193344  | 48 => 3394347 | _ => -302549)  | 47 => 0  | 63 => (match s.val with  | 15 => -3193344  | 6 => -3179776  | 5 => -2890752  | 23 => -2890624  | 47 => -2077184  | 61 => -867328  | 16 => -838827  | 40 => -171  | 58 => 0  | 57 => 302549  | 48 => 524288 | _ => -1048576) | _ => (match s.val with  | 9 => -668800  | 16 => -111744  | 54 => -72320  | 59 => 131072  | 32 => 157952  | 40 | 49 => 447104  | 58 => 447189 | _ => 0))
  | 17 => (match i.val with  | 50 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -262144 | _ => 0) | _ => 0)
  | 18 => (match i.val with  | 17 => (match s.val with  | 40 | 58 => -917504  | 16 => -262144  | 61 => -131072  | 2 | 47 => 786432  | 9 => 1048576  | 3 | 39 => 1572864  | 5 | 23 => 1841152  | 4 | 31 => 2097152 | _ => 0) | _ => 0)
  | 19 => (match i.val with  | 37 => (match s.val with  | 30 | 38 | 51 | 52 => 262144  | 31 | 39 | 59 | 60 => 524288 | _ => 0)  | 56 => (match s.val with  | 9 => -131072 | _ => 0) | _ => (match s.val with  | 29 | 37 | 43 | 44 => 262144 | _ => 0))
  | 20 => (match i.val with  | 19 => (match s.val with  | 15 => -3538944  | 5 => -2621440  | 23 => -2097152  | 40 => -873344  | 47 => -725248  | 57 => -466944 | _ => 0) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 6 => -2052864  | 2 => -173568  | 47 => -61696  | 5 | 23 => 0 | _ => -2052992) | _ => (match s.val with  | 2 | 5 => -491648  | 23 => -491520  | 9 => -393344  | 47 => -379776  | 14 => -238464  | 54 => -52096 | _ => -128))
  | 22 => (match i.val with  | 43 => (match s.val with  | 2 | 5 | 16 | 23 => -327680  | 9 => -227456  | 40 | 47 | 58 | 61 => -215936  | 54 => 262144 | _ => 0) | _ => (match s.val with  | 9 => -219776  | 54 => 262144 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0  | 18 | 21 | 42 | 45 => 786432 | _ => -43648) | _ => (match s.val with  | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 0  | 18 | 21 | 42 | 45 => 131072 | _ => 786432))
  | 25 => (match i.val with  | 49 => (match s.val with  | 2 | 5 => -954496  | 16 => -902016  | 23 => -605696  | 3 | 4 | 9 => -524288  | 24 => -279424  | 31 => -114176  | 40 => -81792  | 32 => -65280 | _ => 0) | _ => (match s.val with  | 10 => -754304  | 13 => -609920  | 17 => -525056  | 11 => -518272  | 12 => -488576  | 22 => -435968  | 9 => -230016  | 41 => -174208  | 25 => -157824  | 3 => -157696  | 4 => -128000  | 30 => -84224  | 33 => -59520  | 46 => -26240  | 50 | 53 => -128  | 60 => 262144  | 54 | 59 => 524288 | _ => 0))
  | 26 => (match i.val with  | 51 => (match s.val with  | 2 | 5 | 16 | 23 => -436864  | 40 | 47 | 58 | 61 => -314112  | 9 => -227456  | 3 | 4 | 24 | 31 => -10880  | 54 => 262144 | _ => 0) | _ => (match s.val with  | 9 => -843264  | 3 | 4 | 24 | 31 => -615808  | 32 | 39 | 59 | 60 => -593920  | 49 => -526208  | 14 => -505728  | 54 => -160896 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 16 => -1000448  | 14 | 58 => 8388608  | 23 => 12582912  | 61 => 16777216  | 54 => 18035968  | 47 => 18217216 | _ => 0))
  | 28 => (match i.val with  | 55 => (match s.val with  | 15 => -16384  | 6 => 0  | 57 => 5907200  | 48 => 6572544 | _ => 1769472) | _ => (match s.val with  | 1 => -4194304  | 2 => -3145728  | 15 => -926848  | 6 => -467712  | 47 => 2097152  | 61 => 3538944  | 58 => 5046272  | 40 => 5062656  | 57 => 5439488  | 48 => 5701632 | _ => 0))
  | 29 => (match i.val with  | 57 => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -819200  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0 | _ => -425984) | _ => (match s.val with  | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 1048576 | _ => 0))
  | 31 => (match i.val with  | 61 => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 983040 | _ => 0) | _ => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => -1048576  | 18 | 21 | 42 | 45 => -851968 | _ => 0))
  | 32 => (match i.val with  | 63 => (match s.val with  | 57 => 524160  | 48 => 524288  | 16 => 650368  | 61 => 867328  | 47 => 2011648  | 15 => 2112341  | 6 => 2149504  | 23 => 2667008  | 5 => 2667136 | _ => 0) | _ => (match s.val with  | 58 => -2667136  | 40 => -2636629  | 57 => -2149504  | 16 => -2011648  | 48 => -1841664  | 1 => -1391616  | 2 => -867328  | 47 => -650368  | 15 => -524288  | 6 => -524160 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[1046144,3667584,4486784,7992960,4978304,14956032,5863040,16151424,13026048,19428096,5273216,37526656,4978304,22046336,27049856,29451733,4978304,42084736,5863040,43511168,30896896,18609024,4650624,63311104,13825408,18834304,43255040,48131072,6289024,223182848,6092416,44463147,14939648,11597312,18609024,163791872,1046144,13268480,14382592,155189248,1046144,218365952,1046144,31716224,46653312,10548864,1046144,232816640,5863040,35840768,14120448,32557312,1046144,154092544,16970624,68268544,16151424,13104768,1046144,284196864,1046144,14939776,51043584,44208981]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,91065216,62033024,49384576,49384576,62033024,90557952,0,0,49384576,28510720,19270016,19270016,28510720,49529728,90500608,62033024,28510720,11536768,4196736,4196736,11536768,28510720,62033024,49384576,19270016,4196736,2432,2432,4196736,19270016,49384576,49384576,19270016,4196736,2432,2432,4196736,19270016,49384576,62221312,28510720,11536768,4196736,4196736,11536768,28510720,62155776,93090560,49638400,28510720,19270016,19270016,28510720,49922176,0,0,92408320,62221312,49384576,49384576,62221312,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,32768,0,0,-1116928,98304,-256,-390784,-567040,163840,868352,0,-3629056,476032,971307,0,3119104,294912,2228224,502784,0,720896,262144,-299264,-637568,18625792,5439488,0,0,-65536,0]:Array Int)[i]?.getD 0
theorem zeroBill (q : Board) (rs : List Row) (k : Int) (hk:0≤k) : 0≤realBill q (fun _ _=>0) rs k := by
  have h:payRows q (fun _ _=>0) rs=0 := by induction rs with | nil => rfl | cons a rs ih => simpa [payRows] using ih
  rw [realBill,h,add_zero]
  exact mul_nonneg hk (add_nonneg (sq_nonneg _) (sq_nonneg _))
end Grid.Sheet.PhysicalEntrance46
end
section
namespace Grid
theorem below_all_minima (a:Int) (ss:List Cell) (v:Cell→Int) (bound:a≤1000000000000000)
    (all:∀s∈ss,a≤v s) : a≤low ss v := by
  induction ss with
  | nil => exact bound
  | cons h t ih =>
    change a ≤ min (v h) (low t v)
    exact le_min (all h (List.mem_cons_self ..)) (ih (fun s hs=>all s (List.mem_cons_of_mem _ hs)))
def safeShift (m u v:Nat) (w:Cell→Cell→Int) (r:Row) (now nxt:Array Int) : Bool :=
  (List.range m).all fun g=>decide (lookup now g ≤ 1000000000000000) &&
    r.2.all (fun s=>decide (lookup now g ≤ w r.1 s+lookup nxt (step m u v g (row s) (col s))))
theorem compare_row (m u v:Nat) (hm:0 < m) (w:Cell→Cell→Int) (T:Array Int)
    (r:Row) (rs:List Row) (now nxt:Array Int) (test:safeShift m u v w r now nxt=true)
    (tail:∀ g < m,lookup nxt g≤lookup (table m u v w T rs) g) :
    ∀ g < m,lookup now g≤lookup (table m u v w T (r::rs)) g := by
  intro g hg
  rw [table,read_init _ _ _ hg]
  have h:=List.all_eq_true.mp test g (List.mem_range.mpr hg)
  obtain ⟨cap,edges⟩:=Bool.and_eq_true_iff.mp h
  apply below_all_minima _ _ _ (of_decide_eq_true cap)
  intro s hs
  exact le_trans (of_decide_eq_true (List.all_eq_true.mp edges s hs))
    (add_le_add_right (tail _ (Nat.mod_lt _ hm)) _)
end Grid
end
section
namespace Grid
def realMoves (u v:Nat) (w:Cell→Cell→Int) (r:Row) : List (Nat×Int) :=
  r.2.map fun s=>(u*row s+v*col s,w r.1 s)
def smallStep (m:Nat) (L:List (Nat×Int)) (now nxt:Array Int) : Bool :=
  (List.range m).all fun g=>decide (lookup now g≤1000000000000000) &&
    L.all (fun z=>decide (lookup now g≤z.2+lookup nxt ((g+z.1)%m)))
theorem funded_moves (m u v:Nat) (w:Cell→Cell→Int) (r:Row) (now nxt:Array Int)
    (L:List (Nat×Int)) (source:realMoves u v w r=L) (good:smallStep m L now nxt=true) :
    safeShift m u v w r now nxt=true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨cap,feasible⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp good g hg)
  apply Bool.and_eq_true_iff.mpr ⟨cap,?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  have move:(u*row s+v*col s,w r.1 s)∈L := by
    rw [←source];exact List.mem_map.mpr ⟨s,hs,rfl⟩
  have x:=List.all_eq_true.mp feasible _ move
  simpa only [step,Nat.add_assoc] using x
end Grid
end
section
namespace Grid
def paysList (w:Int) : List Int→List Int→Bool
| [],[] => true
| x::xs,y::ys => decide (x≤w+y) && paysList w xs ys
| _,_ => false
theorem pays_at (w:Int) (xs ys:List Int) (i:Nat) (a b:Int) (good:paysList w xs ys=true)
    (hx:xs[i]?=some a) (hy:ys[i]?=some b) : a≤w+b := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons u us ih =>
    cases ys with
    | nil => simp at hy
    | cons v vs =>
      obtain ⟨hd,tl⟩:=Bool.and_eq_true_iff.mp good
      cases i with
      | zero => simp at hx hy;subst a;subst b;exact of_decide_eq_true hd
      | succ i => exact ih _ i tl (by simpa using hx) (by simpa using hy)
def wholeScan (m:Nat) (L:List (Nat×Int)) (A B:Array Int) : Bool :=
  A.toList.all (fun s=>decide (s≤1000000000000000)) &&
    L.all (fun j=>paysList j.2 A.toList (B.toList.drop (j.1%m) ++ B.toList.take (j.1%m)))
theorem scan_pays (m:Nat) (hm:0 < m) (L:List (Nat×Int)) (A B:Array Int)
    (hA:A.size=m) (hB:B.size=m) (ok:wholeScan m L A B=true) : smallStep m L A B = true := by
  obtain ⟨caps,all⟩:=Bool.and_eq_true_iff.mp ok
  apply List.all_eq_true.mpr
  intro g hg
  have lg:g < m:=List.mem_range.mp hg
  have lA:g < A.size:=by omega
  have lookA:lookup A g=A[g]:=by simp [lookup,lA]
  have aa:A.toList[g]?=some (lookup A g):=by simp [lookA,lA]
  apply Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp caps _ (List.mem_iff_getElem?.mpr ⟨g,aa⟩),?_⟩
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  have scan:=List.all_eq_true.mp all j hj
  have rot : paysList j.2 A.toList (B.toList.rotate j.1)=true := by
    simpa only [List.rotate_eq_drop_append_take_mod,Array.length_toList,hB] using scan
  apply pays_at _ _ _ _ _ _ rot aa
  rw [List.getElem?_rotate (by simpa [hB] using lg)]
  simp only [Array.length_toList,hB,Array.getElem?_toList]
  have hi : (g+j.1)%m < B.size := by rw [hB];exact Nat.mod_lt _ hm
  simp [lookup,hi]
end Grid
end
section
namespace Grid
namespace CyclicSheet
def get (a : List Int) (g:Nat) : Int := a[g]?.getD 0
def roll (a:List Int) (s:Nat) : List Int := a.drop (s%a.length) ++ a.take (s%a.length)
theorem roll_eq (a:List Int) (s:Nat) : roll a s = a.rotate s := (List.rotate_eq_drop_append_take_mod ..).symm
theorem roll_len (a:List Int) (s:Nat) : (roll a s).length=a.length := by simp [roll_eq]
theorem roll_get (a:List Int) (s g:Nat) (hg:g<a.length) :
    get (roll a s) g = get a ((g+s)%a.length) := by
  simp only [get,roll_eq,List.getElem?_rotate hg]
def pointMin (k:Int) (a b:List Int) : List Int := List.zipWith (fun x y=>min x (k+y)) a b
theorem point_len (k:Int) (a b:List Int) (h:a.length=b.length) : (pointMin k a b).length=a.length := by simp [pointMin,h]
theorem point_get (k:Int) (a b:List Int) (h:a.length=b.length) (g:Nat) (hg:g<a.length) :
    get (pointMin k a b) g = min (get a g) (k+get b g) := by
  have gb:g<b.length:=by omega
  have gp:g<(pointMin k a b).length:=by rw [point_len _ _ _ h];exact hg
  simp [get, hg, gb, gp, pointMin]
def oneRow (b:List Int) : List (Nat×Int) → List Int
  | []=>List.replicate b.length 1000000000000000
  | h::ls=>pointMin h.2 (oneRow b ls) (roll b h.1)
theorem one_len (b:List Int) (ls: List (Nat×Int)) : (oneRow b ls).length=b.length := by
  induction ls with
  | nil=>simp [oneRow]
  | cons h t ih=>rw [oneRow,point_len,ih];rw [ih,roll_len]
theorem one_bounded (b:List Int) (ls:List (Nat×Int)) (g:Nat) (hg:g<b.length) :
    get (oneRow b ls) g ≤ 1000000000000000 ∧
      ∀ p∈ls, get (oneRow b ls) g ≤ p.2+ get b ((g+p.1)%b.length) := by
  induction ls with
  | nil=>simp [oneRow,get,hg]
  | cons h t ih=>
    have hlen : (oneRow b t).length=(roll b h.1).length := by rw [one_len,roll_len]
    have hpos:g<(oneRow b t).length:=by rw [one_len];exact hg
    rw [oneRow,point_get _ _ _ hlen _ hpos,roll_get _ _ _ hg]
    refine ⟨le_trans (min_le_left _ _) ih.1,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with he|ht
    · subst p; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (ih.2 p ht)
def fastBook (b:List Int) : List (List (Nat×Int))→List Int
  | []=>b
  | r::t=>oneRow (fastBook b t) r
theorem fast_len (b:List Int) (ll:List (List (Nat×Int))) : (fastBook b ll).length=b.length := by
  induction ll with
  | nil=>rfl
  | cons r ll ih=>rw [fastBook,one_len,ih]
theorem honestFloor (m u v:Nat) (hm: 0 < m) (w:Cell→Cell→Int) (T:Array Int) (hT:T.size=m)
    (rs:List Row) (g:Nat) (hg: g < m) :
    get (fastBook T.toList (rs.map (realMoves u v w))) g ≤ lookup (table m u v w T rs) g := by
  induction rs generalizing g with
  | nil=>simp [fastBook,table,get,lookup]
  | cons r rs ih=>
    let b:=fastBook T.toList (rs.map (realMoves u v w))
    have hb:b.length=m:=by dsimp [b]; rw [fast_len,Array.length_toList,hT]
    have v0:=one_bounded b (realMoves u v w r) g (by omega)
    rw [table,read_init _ _ _ hg]
    change get (oneRow b (realMoves u v w r)) g ≤ _
    apply below_all_minima _ _ _ v0.1
    intro s hs
    have e : (u*row s+v*col s,w r.1 s)∈realMoves u v w r := List.mem_map.mpr ⟨s,hs,rfl⟩
    have actual:=v0.2 _ e
    simp only [hb] at actual
    have i:=ih (step m u v g (row s) (col s)) (Nat.mod_lt _ hm)
    have ii : get b ((g+(u*row s+v*col s))%m) ≤ lookup (table m u v w T rs) ((g+(u*row s+v*col s))%m) := by
      simpa only [step,Nat.add_assoc] using i
    simpa only [step,Nat.add_assoc] using le_trans actual (add_le_add_right ii (w r.1 s))
end CyclicSheet
end Grid
end
section
namespace Grid
namespace CyclicSheet
def quickBook (w:Cell→Cell→Int) (k floor:Int) : SquareBook → List Row → Bool
  | .paid m u v h g T,rs =>
      (decide (0 < m) && decide (T.size=m)) && ceilingScan m u v rs k h g T &&
      decide (floor≤get (fastBook T.toList (rs.map (realMoves u v (carry w h g)))) 0)
  | .empty,rs=> rs.any (fun r=>r.2.isEmpty)
  | .apart i j s l r,rs => decide (i≠j) && quickBook w k floor l (cutRows rs i (missed s)) &&
      quickBook w k floor r (cutRows (cutRows rs i (kept s)) j (missed s))
theorem original_paid (w:Cell→Cell→Int) (k floor:Int) (p:SquareBook) (rs:List Row) :
    quickBook w k floor p rs=true → bookPay w k floor p rs=true := by
  induction p generalizing rs with
  | empty=>exact id
  | apart i j s l r il ir=>
    intro checked
    obtain ⟨le,ri⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨dj,ll⟩:=Bool.and_eq_true_iff.mp le
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dj,il _ ll⟩,ir _ ri⟩
  | paid m u v h g T=>
    intro checked
    obtain ⟨left,low⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨two,ends⟩:=Bool.and_eq_true_iff.mp left
    obtain ⟨positive,size⟩:=Bool.and_eq_true_iff.mp two
    have pay := honestFloor m u v (of_decide_eq_true positive) (carry w h g) T (of_decide_eq_true size) rs 0 (of_decide_eq_true positive)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨positive,ends⟩,decide_eq_true (le_trans (of_decide_eq_true low) pay)⟩
end CyclicSheet
end Grid
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank1 (q:Board) (hf:fits q (rows possible 1)) : (income 1)≤realBill q (wage 1) (rows possible 1) (den*weight 1) := by
  exact zeroBill q (rows possible 1) (den*weight 1) (by decide +kernel)
theorem bank2 (q:Board) (hf:fits q (rows possible 2)) : (income 2)≤realBill q (wage 2) (rows possible 2) (den*weight 2) := by
  exact zeroBill q (rows possible 2) (den*weight 2) (by decide +kernel)
theorem bank3 (q:Board) (hf:fits q (rows possible 3)) : (income 3)≤realBill q (wage 3) (rows possible 3) (den*weight 3) := by
  apply le_trans _ (original_box_paid (rows possible 3) q hf (wage 3) (den*weight 3) 0 0)
  decide +kernel
theorem bank4 (q:Board) (hf:fits q (rows possible 4)) : (income 4)≤realBill q (wage 4) (rows possible 4) (den*weight 4) := by
  exact zeroBill q (rows possible 4) (den*weight 4) (by decide +kernel)
end Grid.Sheet.PhysicalEntrance46
end
section
namespace Grid.Sheet.PhysicalEntrance46.RealSuffix8
open Grid
open Grid.SmallDonor

deriving instance DecidableEq for Offer
def ordered : List Row := [(39,possible 39),(47,possible 47),(23,possible 23),(55,possible 55),(15,possible 15),(31,possible 31),(63,possible 63),(7,possible 7)]
def cash : List (PhysicalWindow × List Offer) := [(⟨0,0,1,1⟩,[⟨55,5,7,0⟩]),(⟨5,7,1,1⟩,[⟨7,-7,7,0⟩]),(⟨-2,14,1,1⟩,[⟨48,5,-7,0⟩,⟨57,7,-5,0⟩]),(⟨3,7,2,2⟩,[⟨1,-7,-5,0⟩,⟨6,-7,5,0⟩,⟨15,-5,7,0⟩,⟨48,5,-7,0⟩,⟨57,7,-5,0⟩]),(⟨-4,0,9,9⟩,[⟨9,-5,-5,0⟩,⟨16,-3,-7,0⟩,⟨24,-1,-7,0⟩,⟨32,1,-7,0⟩,⟨40,3,-7,-171⟩,⟨49,5,-5,-171⟩,⟨54,5,5,0⟩,⟨58,7,-3,-256⟩,⟨59,7,-1,0⟩,⟨60,7,1,0⟩,⟨61,7,3,0⟩]),(⟨-9,-7,15,15⟩,[⟨1,-7,-5,0⟩,⟨2,-7,-3,171⟩,⟨5,-7,3,171⟩,⟨6,-7,5,0⟩,⟨15,-5,7,0⟩,⟨16,-3,-7,171⟩,⟨23,-3,7,85⟩,⟨40,3,-7,0⟩,⟨47,3,7,0⟩,⟨48,5,-7,0⟩,⟨57,7,-5,0⟩,⟨58,7,-3,0⟩]),(⟨-16,-14,22,22⟩,[⟨2,-7,-3,0⟩,⟨5,-7,3,0⟩,⟨6,-7,5,0⟩,⟨15,-5,7,0⟩,⟨16,-3,-7,0⟩,⟨23,-3,7,85⟩,⟨40,3,-7,0⟩,⟨47,3,7,-171⟩,⟨48,5,-7,0⟩,⟨57,7,-5,0⟩,⟨58,7,-3,-171⟩,⟨61,7,3,-171⟩]),(⟨-23,-21,29,29⟩,[⟨3,-7,-1,0⟩,⟨4,-7,1,0⟩,⟨9,-5,-5,0⟩,⟨10,-5,-3,171⟩,⟨13,-5,3,0⟩,⟨14,-5,5,0⟩,⟨17,-3,-5,85⟩,⟨22,-3,5,0⟩,⟨24,-1,-7,0⟩,⟨31,-1,7,0⟩,⟨32,1,-7,0⟩,⟨39,1,7,0⟩,⟨41,3,-5,0⟩,⟨46,3,5,0⟩,⟨49,5,-5,0⟩,⟨50,5,-3,0⟩,⟨53,5,3,0⟩,⟨54,5,5,0⟩,⟨59,7,-1,0⟩,⟨60,7,1,0⟩])]
theorem actualPaid (q:Board) (hf:fits q (rows possible 8)) : income 8 ≤ realBill q (wage 8) (rows possible 8) (den*weight 8) := by
  have p : ordered.Perm (rows possible 8) := by decide +kernel
  have equal : realBill q (wage 8) ordered (den*weight 8) = realBill q (wage 8) (rows possible 8) (den*weight 8) := by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←equal]
  apply cached_real_divisor q ordered (wage 8) (den*weight 8) (income 8) cash
  · decide +kernel
  · decide +kernel
  · intro r hr;exact hf r (p.mem_iff.mp hr)
  · decide +kernel
end Grid.Sheet.PhysicalEntrance46.RealSuffix8
end
section
namespace Grid.Sheet.PhysicalEntrance46.RealSuffix6
open Grid
open Grid.SmallDonor

deriving instance DecidableEq for Offer
def ordered : List Row := [(29,possible 29),(35,possible 35),(41,possible 41),(47,possible 47),(53,possible 53),(59,possible 59),(23,possible 23),(11,possible 11),(17,possible 17),(5,possible 5)]
def cash : List (PhysicalWindow × List Offer) := [(⟨0,0,1,1⟩,[⟨63,7,7,0⟩]),(⟨7,7,1,1⟩,[⟨62,7,5,0⟩]),(⟨14,12,1,1⟩,[⟨56,7,-7,0⟩]),(⟨21,5,1,1⟩,[⟨7,-7,7,0⟩]),(⟨14,12,1,1⟩,[⟨8,-5,-7,0⟩]),(⟨9,5,1,1⟩,[⟨0,-7,-7,0⟩]),(⟨2,-2,1,1⟩,[⟨48,5,-7,0⟩,⟨57,7,-5,131072⟩]),(⟨7,-9,2,2⟩,[⟨2,-7,-3,0⟩,⟨5,-7,3,-65408⟩,⟨16,-3,-7,-32768⟩,⟨23,-3,7,-65408⟩,⟨31,-1,7,262144⟩,⟨32,1,-7,0⟩,⟨39,1,7,262144⟩,⟨40,3,-7,-214272⟩,⟨47,3,7,-112512⟩,⟨49,5,-5,0⟩,⟨54,5,5,262144⟩,⟨58,7,-3,-214272⟩,⟨59,7,-1,0⟩,⟨60,7,1,0⟩,⟨61,7,3,-46976⟩]),(⟨0,-16,9,9⟩,[⟨1,-7,-5,0⟩,⟨2,-7,-3,-262144⟩,⟨3,-7,-1,0⟩,⟨4,-7,1,0⟩,⟨5,-7,3,-594816⟩,⟨9,-5,-5,0⟩,⟨16,-3,-7,0⟩,⟨23,-3,7,-576256⟩,⟨24,-1,-7,0⟩,⟨31,-1,7,0⟩,⟨32,1,-7,0⟩,⟨39,1,7,0⟩,⟨40,3,-7,0⟩,⟨47,3,7,0⟩,⟨58,7,-3,0⟩,⟨59,7,-1,0⟩,⟨60,7,1,0⟩,⟨61,7,3,0⟩]),(⟨-7,-23,16,16⟩,[⟨3,-7,-1,-573440⟩,⟨4,-7,1,-540672⟩,⟨9,-5,-5,-493696⟩,⟨10,-5,-3,-540672⟩,⟨11,-5,-1,0⟩,⟨12,-5,1,-16384⟩,⟨13,-5,3,-540672⟩,⟨14,-5,5,-418560⟩,⟨17,-3,-5,-589696⟩,⟨22,-3,5,-540672⟩,⟨24,-1,-7,-655360⟩,⟨25,-1,-5,0⟩,⟨30,-1,5,-16384⟩,⟨31,-1,7,-540544⟩,⟨32,1,-7,-622592⟩,⟨33,1,-5,0⟩,⟨38,1,5,0⟩,⟨39,1,7,-573312⟩,⟨41,3,-5,-557056⟩,⟨46,3,5,-540672⟩,⟨49,5,-5,-510720⟩,⟨50,5,-3,-557056⟩,⟨51,5,-1,0⟩,⟨52,5,1,0⟩,⟨53,5,3,-589696⟩,⟨54,5,5,-215808⟩,⟨59,7,-1,-622592⟩,⟨60,7,1,-655360⟩])]
theorem actualPaid (q:Board) (hf:fits q (rows possible 6)) : income 6 ≤ realBill q (wage 6) (rows possible 6) (den*weight 6) := by
  have p : ordered.Perm (rows possible 6) := by decide +kernel
  have equal : realBill q (wage 6) ordered (den*weight 6) = realBill q (wage 6) (rows possible 6) (den*weight 6) := by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←equal]
  apply cached_real_divisor q ordered (wage 6) (den*weight 6) (income 6) cash
  · decide +kernel
  · decide +kernel
  · intro r hr;exact hf r (p.mem_iff.mp hr)
  · decide +kernel
end Grid.Sheet.PhysicalEntrance46.RealSuffix6
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank5 (q:Board) (hf:fits q (rows possible 5)) : (income 5)≤realBill q (wage 5) (rows possible 5) (den*weight 5) := by
  exact zeroBill q (rows possible 5) (den*weight 5) (by decide +kernel)
theorem bank6 (q:Board) (hf:fits q (rows possible 6)) : income 6≤realBill q (wage 6) (rows possible 6) (den*weight 6) := RealSuffix6.actualPaid q hf
theorem bank7 (q:Board) (hf:fits q (rows possible 7)) : (income 7)≤realBill q (wage 7) (rows possible 7) (den*weight 7) := by
  apply le_trans _ (original_box_paid (rows possible 7) q hf (wage 7) (den*weight 7) 0 0)
  decide +kernel
theorem bank8 (q:Board) (hf:fits q (rows possible 8)) : income 8≤realBill q (wage 8) (rows possible 8) (den*weight 8) := RealSuffix8.actualPaid q hf
end Grid.Sheet.PhysicalEntrance46
end
section
namespace Grid.Sheet.PhysicalEntrance46.RealSuffix10
open Grid
open Grid.SmallDonor

deriving instance DecidableEq for Offer
def ordered : List Row := [(29,possible 29),(39,possible 39),(59,possible 59),(19,possible 19),(49,possible 49),(9,possible 9)]
def cash : List (PhysicalWindow × List Offer) := [(⟨0,0,1,1⟩,[⟨63,7,7,0⟩]),(⟨7,7,1,1⟩,[⟨55,5,7,0⟩]),(⟨12,14,1,1⟩,[⟨0,-7,-7,0⟩]),(⟨5,7,1,1⟩,[⟨5,-7,3,1048576⟩,⟨15,-5,7,1048576⟩,⟨23,-3,7,524288⟩,⟨40,3,-7,0⟩,⟨47,3,7,-296192⟩,⟨57,7,-5,0⟩,⟨58,7,-3,-697984⟩,⟨61,7,3,-697984⟩]),(⟨-2,0,8,8⟩,[⟨2,-7,-3,0⟩,⟨3,-7,-1,262144⟩,⟨4,-7,1,262144⟩,⟨5,-7,3,0⟩,⟨9,-5,-5,262144⟩,⟨16,-3,-7,-78592⟩,⟨23,-3,7,-523392⟩,⟨24,-1,-7,-94976⟩,⟨31,-1,7,-343168⟩,⟨32,1,-7,-416128⟩,⟨39,1,7,-589824⟩,⟨40,3,-7,-1085696⟩,⟨47,3,7,-1310720⟩,⟨54,5,5,-1048576⟩,⟨58,7,-3,-1572864⟩,⟨59,7,-1,-1048576⟩,⟨60,7,1,-1048576⟩,⟨61,7,3,-1572864⟩]),(⟨-9,-7,15,15⟩,[⟨3,-7,-1,-128⟩,⟨4,-7,1,-26368⟩,⟨9,-5,-5,-128⟩,⟨10,-5,-3,0⟩,⟨13,-5,3,0⟩,⟨14,-5,5,-68096⟩,⟨17,-3,-5,0⟩,⟨22,-3,5,0⟩,⟨24,-1,-7,-196608⟩,⟨31,-1,7,-505984⟩,⟨32,1,-7,-463232⟩,⟨39,1,7,-610944⟩,⟨41,3,-5,0⟩,⟨46,3,5,0⟩,⟨49,5,-5,-793856⟩,⟨50,5,-3,-217600⟩,⟨53,5,3,-217728⟩,⟨54,5,5,-597376⟩,⟨59,7,-1,-1135488⟩,⟨60,7,1,-1332096⟩])]
theorem actualPaid (q:Board) (hf:fits q (rows possible 10)) : income 10 ≤ realBill q (wage 10) (rows possible 10) (den*weight 10) := by
  have p : ordered.Perm (rows possible 10) := by decide +kernel
  have equal : realBill q (wage 10) ordered (den*weight 10) = realBill q (wage 10) (rows possible 10) (den*weight 10) := by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←equal]
  apply cached_real_divisor q ordered (wage 10) (den*weight 10) (income 10) cash
  · decide +kernel
  · decide +kernel
  · intro r hr;exact hf r (p.mem_iff.mp hr)
  · decide +kernel
end Grid.Sheet.PhysicalEntrance46.RealSuffix10
end
section
namespace Grid.Sheet.PhysicalEntrance46.RealSuffix9
open Grid
open Grid.SmallDonor

deriving instance DecidableEq for Offer
def ordered : List Row := [(35,possible 35),(53,possible 53),(62,possible 62),(26,possible 26),(44,possible 44),(17,possible 17),(8,possible 8)]
def cash : List (PhysicalWindow × List Offer) := [(⟨0,0,1,1⟩,[⟨62,7,5,115712⟩]),(⟨7,5,1,1⟩,[⟨8,-5,-7,115712⟩]),(⟨2,-2,1,1⟩,[⟨1,-7,-5,-115712⟩,⟨2,-7,-3,-231424⟩,⟨5,-7,3,-578560⟩,⟨6,-7,5,-680320⟩,⟨15,-5,7,-680320⟩,⟨23,-3,7,-578560⟩,⟨47,3,7,-231424⟩]),(⟨-5,-7,6,7⟩,[⟨2,-7,-3,-231424⟩,⟨5,-7,3,-578560⟩,⟨9,-5,-5,0⟩,⟨14,-5,5,-578560⟩,⟨16,-3,-7,231424⟩,⟨23,-3,7,-578560⟩,⟨40,3,-7,578560⟩,⟨47,3,7,-231424⟩,⟨49,5,-5,578560⟩,⟨54,5,5,-225152⟩,⟨58,7,-3,580096⟩,⟨61,7,3,231424⟩]),(⟨-12,-14,13,14⟩,[⟨1,-7,-5,-115712⟩,⟨2,-7,-3,-231424⟩,⟨5,-7,3,-578560⟩,⟨6,-7,5,-715392⟩,⟨15,-5,7,-772736⟩,⟨16,-3,-7,231424⟩,⟨23,-3,7,-578560⟩,⟨40,3,-7,578560⟩,⟨47,3,7,-231424⟩,⟨48,5,-7,694272⟩,⟨57,7,-5,694272⟩,⟨58,7,-3,578560⟩,⟨61,7,3,231424⟩]),(⟨-19,-21,20,21⟩,[⟨1,-7,-5,-115712⟩,⟨2,-7,-3,-231424⟩,⟨3,-7,-1,-347136⟩,⟨4,-7,1,-462848⟩,⟨5,-7,3,-708224⟩,⟨9,-5,-5,0⟩,⟨16,-3,-7,231424⟩,⟨23,-3,7,-726784⟩,⟨24,-1,-7,347136⟩,⟨31,-1,7,-462848⟩,⟨32,1,-7,541312⟩,⟨39,1,7,-347136⟩,⟨40,3,-7,578560⟩,⟨47,3,7,-231424⟩,⟨58,7,-3,578560⟩,⟨59,7,-1,462848⟩,⟨60,7,1,347136⟩,⟨61,7,3,231424⟩]),(⟨-26,-28,27,28⟩,[⟨3,-7,-1,-347136⟩,⟨4,-7,1,-462848⟩,⟨9,-5,-5,0⟩,⟨10,-5,-3,-115712⟩,⟨11,-5,-1,-231424⟩,⟨12,-5,1,-347136⟩,⟨13,-5,3,-462848⟩,⟨17,-3,-5,115712⟩,⟨22,-3,5,-462848⟩,⟨24,-1,-7,347136⟩,⟨25,-1,-5,231424⟩,⟨30,-1,5,-347136⟩,⟨32,1,-7,462848⟩,⟨33,1,-5,347136⟩,⟨38,1,5,-231424⟩,⟨41,3,-5,314624⟩,⟨46,3,5,-115712⟩,⟨50,5,-3,314624⟩,⟨51,5,-1,347136⟩,⟨52,5,1,231424⟩,⟨53,5,3,115712⟩,⟨59,7,-1,462848⟩,⟨60,7,1,347136⟩])]
theorem actualPaid (q:Board) (hf:fits q (rows possible 9)) : income 9 ≤ realBill q (wage 9) (rows possible 9) (den*weight 9) := by
  have p : ordered.Perm (rows possible 9) := by decide +kernel
  have equal : realBill q (wage 9) ordered (den*weight 9) = realBill q (wage 9) (rows possible 9) (den*weight 9) := by
    unfold realBill RowSum ColSum payRows
    rw [p.length_eq,(p.map _).sum_eq,(p.map _).sum_eq,(p.map _).sum_eq]
  rw [←equal]
  apply cached_real_divisor q ordered (wage 9) (den*weight 9) (income 9) cash
  · decide +kernel
  · decide +kernel
  · intro r hr;exact hf r (p.mem_iff.mp hr)
  · decide +kernel
end Grid.Sheet.PhysicalEntrance46.RealSuffix9
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank9 (q:Board) (hf:fits q (rows possible 9)) : income 9≤realBill q (wage 9) (rows possible 9) (den*weight 9) := RealSuffix9.actualPaid q hf
theorem bank10 (q:Board) (hf:fits q (rows possible 10)) : income 10≤realBill q (wage 10) (rows possible 10) (den*weight 10) := RealSuffix10.actualPaid q hf
theorem bank11 (q:Board) (hf:fits q (rows possible 11)) : (income 11)≤realBill q (wage 11) (rows possible 11) (den*weight 11) := by
  apply le_trans _ (original_box_paid (rows possible 11) q hf (wage 11) (den*weight 11) 0 0)
  decide +kernel
theorem bank12 (q:Board) (hf:fits q (rows possible 12)) : (income 12)≤realBill q (wage 12) (rows possible 12) (den*weight 12) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank13 (q:Board) (hf:fits q (rows possible 13)) : (income 13)≤realBill q (wage 13) (rows possible 13) (den*weight 13) := by
  exact zeroBill q (rows possible 13) (den*weight 13) (by decide +kernel)
theorem bank14 (q:Board) (hf:fits q (rows possible 14)) : (income 14)≤realBill q (wage 14) (rows possible 14) (den*weight 14) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank15 (q:Board) (hf:fits q (rows possible 15)) : (income 15)≤realBill q (wage 15) (rows possible 15) (den*weight 15) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
def ticket16 : SquareBook := (.paid 53 1 15 (-143339) 148315 #[3778104,2968668,1944626,1444872,1469406,2018228,3091338,4688736,3047592,1499262,475220,-24534,0,548822,1621932,3219330,4507046,3483004,2983250,3007784,3249186,3798008,4871118,3013106,1464776,440734,-59020,-34486,514336,1587446,3184844,4689428,3141098,2117056,1617302,1641836,2190658,3263768,3502908,1954578,930536,430782,455316,1004138,2077248,3674646,3606366,2058036,1033994,534240,558774,1107596,2180706])
theorem bank16 (q:Board) (hf:fits q (rows possible 16)) : (income 16)≤realBill q (wage 16) (rows possible 16) (den*weight 16) := by
  apply book_real _ _ _ q ticket16 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank17 (q:Board) (hf:fits q (rows possible 17)) : (income 17)≤realBill q (wage 17) (rows possible 17) (den*weight 17) := by
  apply le_trans _ (original_box_paid (rows possible 17) q hf (wage 17) (den*weight 17) 0 0)
  decide +kernel
theorem bank18 (q:Board) (hf:fits q (rows possible 18)) : (income 18)≤realBill q (wage 18) (rows possible 18) (den*weight 18) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
def ticket19 : SquareBook := (.paid 61 1 13 (-13430) (-10744) #[11059474,13117938,8426206,4914122,2581686,1428898,1455758,2662266,5048422,7434578,7461438,8667946,11054102,14619906,11959778,7268046,3755962,1423526,270738,297598,1504106,3890262,7456066,12201518,13408026,15466490,13134054,11981266,7289534,3777450,1445014,292226,319086,1525594,3911750,7477554,12223006,14281470,10769386,8436950,7284162,7311022,4978586,2646150,1493362,1520222,2726730,5112886,8678690,13424142,10764014,7251930,4919494,3766706,3793566,5000074,5026934,3874146,3901006,5107514,7493670])
theorem bank19 (q:Board) (hf:fits q (rows possible 19)) : (income 19)≤realBill q (wage 19) (rows possible 19) (den*weight 19) := by
  apply book_real _ _ _ q ticket19 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
theorem bank20 (q:Board) (hf:fits q (rows possible 20)) : (income 20)≤realBill q (wage 20) (rows possible 20) (den*weight 20) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank21 (q:Board) (hf:fits q (rows possible 21)) : (income 21)≤realBill q (wage 21) (rows possible 21) (den*weight 21) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank22 (q:Board) (hf:fits q (rows possible 22)) : (income 22)≤realBill q (wage 22) (rows possible 22) (den*weight 22) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank23 (q:Board) (hf:fits q (rows possible 23)) : (income 23)≤realBill q (wage 23) (rows possible 23) (den*weight 23) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank24 (q:Board) (hf:fits q (rows possible 24)) : (income 24)≤realBill q (wage 24) (rows possible 24) (den*weight 24) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank25 (q:Board) (hf:fits q (rows possible 25)) : (income 25)≤realBill q (wage 25) (rows possible 25) (den*weight 25) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank26 (q:Board) (hf:fits q (rows possible 26)) : (income 26)≤realBill q (wage 26) (rows possible 26) (den*weight 26) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank27 (q:Board) (hf:fits q (rows possible 27)) : (income 27)≤realBill q (wage 27) (rows possible 27) (den*weight 27) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank28 (q:Board) (hf:fits q (rows possible 28)) : (income 28)≤realBill q (wage 28) (rows possible 28) (den*weight 28) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem bank29 (q:Board) (hf:fits q (rows possible 29)) : (income 29)≤realBill q (wage 29) (rows possible 29) (den*weight 29) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank30 (q:Board) (hf:fits q (rows possible 30)) : (income 30)≤realBill q (wage 30) (rows possible 30) (den*weight 30) := by
  exact zeroBill q (rows possible 30) (den*weight 30) (by decide +kernel)
theorem bank31 (q:Board) (hf:fits q (rows possible 31)) : (income 31)≤realBill q (wage 31) (rows possible 31) (den*weight 31) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
theorem bank32 (q:Board) (hf:fits q (rows possible 32)) : (income 32)≤realBill q (wage 32) (rows possible 32) (den*weight 32) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem salaries : ∀j:Fin 8,paySlice den wage possible rent chair (j.val*8)=true := by
  intro j
  fin_cases j <;> decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance46
open Grid
open Grid.Sheet
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply originalBound q possible fit den (by decide) wage rent chair income salaries
  · intro d hd
    obtain ⟨hl,hu⟩:=mem_Icc.mp hd
    have hf:=rowsFit q possible fit d
    interval_cases d
    · exact bank1 q hf
    · exact bank2 q hf
    · exact bank3 q hf
    · exact bank4 q hf
    · exact bank5 q hf
    · exact bank6 q hf
    · exact bank7 q hf
    · exact bank8 q hf
    · exact bank9 q hf
    · exact bank10 q hf
    · exact bank11 q hf
    · exact bank12 q hf
    · exact bank13 q hf
    · exact bank14 q hf
    · exact bank15 q hf
    · exact bank16 q hf
    · exact bank17 q hf
    · exact bank18 q hf
    · exact bank19 q hf
    · exact bank20 q hf
    · exact bank21 q hf
    · exact bank22 q hf
    · exact bank23 q hf
    · exact bank24 q hf
    · exact bank25 q hf
    · exact bank26 q hf
    · exact bank27 q hf
    · exact bank28 q hf
    · exact bank29 q hf
    · exact bank30 q hf
    · exact bank31 q hf
    · exact bank32 q hf
  · decide +kernel
end Grid.Sheet.PhysicalEntrance46
end
section
namespace Landmarks.Room46
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 46 Grid.Sheet.PhysicalEntrance46.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 46,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.PhysicalEntrance46.whole q (ActualEightGridRoomGeometry.enoughToPay 46 _ enough q b pins ord)
end Landmarks.Room46
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom47
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,309,164,286,344,366,262,136,227,44,341,378,341,39,254,342,286,377,352,265,254,372,355,371,356,150,40,341,357,329,345,170,254,150,358,330,286,125,278,295,361,0,362,295,47,199]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-1)*Del8.x s+(-5)*Del8.y s
  | 5 => 4*Del8.y s
  | 6 => (match i.val with | 5 => (pr 3 0 342391 #[-12,0,12,24,36,48,60,72] (s.val/8)) | 11 => (pr 3 0 342342 #[0,12,24,36,48,60,84] (s.val/8)) | 17 => (pr 3 0 42798 #[-84,-60,-48,-36,-24,-12,0] (s.val/8)) | _ => 0)
  | 8 => (-160)*Del8.x s+175*Del8.y s
  | 9 => 510*Del8.x s+(-561)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 3 0 30064772689 #[0,-16384,-8192,-4096,2048] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 3 0 384056064 #[0,-7126,-7099,-1484,48,1584,3688,16384] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 2 1 805308417 #[0,-3688,5563,5590] s.val) | _ => (pr 4 0 572597348675 #[-44,-4096,-76,-56,-52,0,1508,1536,6680,8192] ((possible i).idxOf s)))
  | 15 => (match i.val with | 14 => (pr 3 0 0x4C0E4251B09849 #[536,0,32,574,2048,2080] ((possible i).idxOf s)) | 44 => (pr 3 0 6133556083 #[2048,-574,-544,-536,-32,0,1512] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 505255371880 #[34090,-58,0,3020,3136,12254,12544,15332,15680,24972,34206] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 650053685830 #[24682,-58,0,3020,3136,12254,12544,15332,24972,34090,34206] ((possible i).idxOf s)) | _ => (pr 4 0 302822094130 #[-3368,-9582,-9292,-3078,-232,0,2904,3078,6040,6098,6156] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 2 71469 #[0,3072,9216,12288,18432,21504] (back s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 4105 #[0,-32768,-8192] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 33588993 #[16384,0,60,12288] (slash s)) | _ => (pr 3 0 135009708 #[0,-4096,-1600,-1596,-1588,-60,-52] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 2 11 0x60000008010802000000A #[0,5632,6144] s.val))
  | 25 => (match i.val with | 49 => (pr 4 0 0x88682788881583884 #[-7708,-7808,-7716,-7704,-7680,-7676,-7666,-7568,0] ((possible i).idxOf s)) | _ => (pr 4 0 0x4AB537098001C0162AB5000 #[0,-8192,-8176,-8171,-8163,-8140,-8132,-8030,-4096,-4075,-4060,-4052,-4034] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 3800700513 #[-16384,-262144,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 2 1 268437507 #[-3828,-16652,-16564,0] s.val) | _ => (pr 3 0 878621184 #[0,-65536,-8192,-4108,-3712,3072,15808,15894] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x10404020000000004010104000 #[0,-4096,-3994] s.val) | _ => (pr 2 3 67714 #[0,4096,8192] (back s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0xF0000108030C03000000F0000 #[0,102,6142,6144] s.val) | _ => (pr 3 0 0x4884C24A64C848 #[8192,0,2,6042,6144] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 3 0 195538364 #[-13952,-22320,-14160,-8160,-4096,-2840,0,4096] ((possible i).idxOf s)) | _ => (pr 4 0 301052950611 #[-22322,-22320,-14160,-8368,-8160,-4096,-2840,0,4096] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7949,28425,34825,62233,38677,119356,45572,124981,101769,149286,40964,292384,38665,168432,206889,229974,38665,338342,45572,344356,238829,142910,36105,402405,98089,149310,193494,375344,48900,1743644,55556,354487,114944,88832,142886,1279453,7949,101888,110592,1210419,7949,1705984,7949,247905,364521,82180,7949,1821197,45572,277286,110592,255329,7949,1204321,130086,523453,123710,102144,7949,2220302,7949,114944,412439,354488]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,713968,487138,388312,388319,487125,708358,0,0,388294,224512,150784,150784,224512,389881,708314,487109,224512,90364,33015,33015,90364,224512,487128,388291,150785,33015,243,243,33015,150784,388371,388290,150784,33015,243,243,33015,150784,388374,487216,224614,90364,33015,33015,90364,224512,487122,817488,388871,224512,150784,150784,224512,395051,713938,0,0,487133,388310,388327,487117,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,72,768,0,-303,0,1280,6656,0,1508,2048,47420,2048,31488,2304,17408,19968,0,5632,2048,-10730,0,4608,2314,-1,0,6144,-18228]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom47
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room47
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 47 Grid.Sheet.Prices.PhysicalRoom47.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 47,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom47.whole q (ActualEightGridRoomGeometry.enoughToPay 47 _ enough q b pins ord)
end Landmarks.Room47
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
def paidRowPool : Array (List Cell) := #[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[2,5,16,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,24,31,39,54,60],[2,3,4,5,9,14,16,24,31,32,39,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[1,2,3,4,5,8,9,16,24,31,32,39,40,47,58,59,60,61],[5,40,47,57,58,61],[2,3,4,5,9,14,31,39,47,54],[48,57],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,40,47,49,54,58,61],[1,2,5,6,8,16,40,47,48,55,57,58,61],[63],[1,2,5,6,8,16,40,47,48,55,57,58],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[6,48,55,57],[26,27,28,29,34],[56],[27,28,29,34,35],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,24,31,32,39,40,47,54,58,59,60,61],[29,34,35,36,37],[15],[1,6,8,48,55,57],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[23],[2,5,6,8,16,40,47,48,55,57,58,61],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,3,4,5,8,9,16,23,24,31,32,39,40,47,58,59,60,61],[5,23,40,47,57,58,61],[2,3,4,5,9,14,23,31,39,47,54],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,8,16,40,47,48,55,57,58,61],[1,2,5,8,16,23,40,47,48,55,57,58],[48,55,57],[1,2,5,8,16,23,40,47,48,55,57,58,61],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[6],[1,2,5,47,55],[2,5,8,16,23,40,47,48,55,57,58,61],[1,2,5,6,8,16,23,40,47,48,55,57,58],[1,2,5,6,8,16,23,40,47,48,55,57,58,61],[1,8,48,55,57],[1,2,5,6,47,55],[2,5,6,8,16,23,40,47,48,55,57,58,61]]
def readPaidRows (which:Array Nat)(i:Cell):List Cell:=(paidRowPool[which[i.val]?.getD 0]?).getD []
namespace Root48Ticket0
def dom : Cell→List Cell := readPaidRows #[0,1,2,3,2,4,5,6,7,6,2,8,2,9,10,11,2,12,2,13,14,6,2,15,16,17,18,19,3,20,3,21,4,22,6,23,24,25,4,26,27,28,29,10,19,3,30,31,32,33,4,10,34,35,6,36,37,38,39,40,41,38,42,43]
def wage (d:Nat)(i s:Cell):Int:=match d with
 | 2 => 0*Del8.x s + 0*Del8.y s
 | 3 => 0*Del8.x s + 0*Del8.y s
 | 4 => 0*Del8.x s + 0*Del8.y s
 | 5 => 0*Del8.x s + 0*Del8.y s
 | 6 => (-2887)*Del8.x s + (-1024)*Del8.y s
 | 7 => 0*Del8.x s + 0*Del8.y s
 | 8 => 0*Del8.x s + 0*Del8.y s
 | 9 => 134*Del8.x s + 0*Del8.y s
 | 10 => 0*Del8.x s + 0*Del8.y s
 | 11 => 0*Del8.x s + 0*Del8.y s
 | 12 => (match i.val with | 11 => (match s.val with | 2 => (-59392) | 5 => (-53248) | 32 => (-51200) | 40 => (-34346) | 16 => (-28773) | 31 | 59 => (-4096) | 58 => (-2048) | 39 | 47 | 60 | 61 => 4096 | 54 => 12288 | _ => 0) | 23 => (match s.val with | 48 => (-30720) | _ => 0) | _ => 0)
 | 13 => 0*Del8.x s + 0*Del8.y s
 | 14 => (match i.val with | 13 => (match s.val with | 60 => 895396 | 24 | 39 => 932260 | 54 => 938404 | 4 => 952035 | 3 => 958179 | 9 | 31 => 962980 | 5 => 970802 | 14 => 983090 | _ => 0) | 27 => (match s.val with | 57 => (-1059840) | 48 => (-1058161) | 58 => (-1030295) | 8 | 55 => (-1027441) | 61 => (-1022640) | 1 => (-1015153) | 47 => (-1007666) | 40 => (-997796) | 6 => (-995378) | 16 => (-959219) | 5 => (-957440) | 2 => (-933233) | _ => 0) | 55 => (match s.val with | 48 => 1679 | 8 | 55 => 32399 | 1 => 44687 | 6 => 64462 | _ => 0) | _ => 0)
 | 15 => (match i.val with | 14 => (match s.val with | 32 | 39 => (-357376) | 14 => (-340992) | 3 | 4 | 9 | 24 | 31 | 54 | 59 | 60 => (-332800) | 2 | 5 => (-316416) | 40 => (-316147) | 49 => (-311783) | 58 | 61 => (-299495) | 16 => (-293250) | 47 => (-292041) | _ => 0) | 44 => (match s.val with | 6 => 303591 | 1 | 2 | 5 | 8 | 40 | 47 | 55 | 58 | 61 => 324608 | 48 | 57 => 332800 | 16 => 349184 | _ => 0) | _ => 0)
 | 16 => (match i.val with | 15 => (match s.val with | 9 => 47205 | 16 => 71512 | 32 => 73661 | 54 | 61 => 73929 | 24 => 79704 | 60 => 82121 | 59 => 90313 | 40 => 98237 | 49 | 58 => 114889 | _ => 0) | 31 => (match s.val with | 6 => (-124760) | 5 => (-116568) | 2 => (-75608) | 1 => (-67685) | 8 => (-51301) | 55 => (-50495) | 47 => (-44452) | 16 => (-26725) | 58 => (-8192) | 48 => 16115 | _ => 0) | 63 => (match s.val with | 6 => (-131005) | 5 => (-122813) | 2 => (-82121) | 55 => (-79704) | 8 => (-73929) | 47 => (-73661) | 16 => (-55934) | 61 => (-55397) | 58 => (-14437) | 48 => 9871 | _ => 0) | _ => 0)
 | 17 => 0*Del8.x s + 0*Del8.y s
 | 18 => if i.val=17 then -(1536*((Del8.x s+2)^2+(Del8.y s+12)^2)) else 0
 | 19 => 0*Del8.x s + 0*Del8.y s
 | 20 => (match i.val with | 19 => (match s.val with | 5 => (-880640) | 40 => (-880371) | 58 | 61 => (-863719) | 57 => (-856400) | 47 => (-856265) | _ => 0) | 39 => (match s.val with | 6 => 761319 | 48 => 763736 | 57 => 786633 | 55 => 794087 | _ => 0) | _ => 0)
 | 21 => if i.val=20 then -(3072*((Del8.x s+4)^2+(Del8.y s+0)^2)) else 0
 | 22 => (match i.val with | 21 => (match s.val with | 46 => (-87040) | 3 | 4 | 9 | 24 | 31 | 32 | 39 | 54 | 59 | 60 => (-76800) | 14 => (-56689) | 49 => (-55783) | 13 | 17 | 22 | 41 => (-52224) | 10 | 50 | 53 => (-51955) | _ => 0) | 43 => (match s.val with | 14 => 55783 | 49 => 56689 | 2 | 5 | 40 | 47 | 58 | 61 => 66560 | 3 | 4 | 9 | 16 | 24 | 31 | 32 | 39 | 54 | 59 | 60 => 76800 | _ => 0) | _ => 0)
 | 23 => (match i.val with | 22 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 350208 | 18 | 21 | 42 | 45 => 358400 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 378880 | _ => 0) | 45 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-372736) | 13 | 17 | 22 | 41 | 46 => (-364544) | 10 | 50 | 53 => (-364275) | 18 | 21 | 42 | 45 => (-327680) | _ => 0) | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (match s.val with | 25 => (-32231) | 51 | 52 => (-24039) | 13 => (-20480) | 24 | 30 | 32 | 39 | 54 => (-11751) | 10 | 17 | 22 | 41 | 46 => (-3827) | 50 | 53 | 59 | 60 => (-3559) | 11 => 8461 | 31 => 8729 | 33 | 38 => 12557 | 9 => 16653 | 4 => 20480 | 3 => 28941 | _ => 0) | 49 => (match s.val with | 60 => (-28941) | 59 => (-20480) | 2 | 5 => (-16921) | 40 | 54 => (-16653) | 32 => (-8729) | 4 => 3559 | 16 => 6245 | 47 => 7453 | 3 | 9 | 24 | 31 | 39 => 11751 | _ => 0) | _ => 0)
 | 26 => (match i.val with | 25 => (match s.val with | 13 => (-119321) | 46 => (-114688) | 14 => (-107033) | 3 | 4 | 9 | 24 | 31 | 32 | 39 | 54 | 59 | 60 => (-102400) | 49 => (-81383) | 17 | 22 | 41 => (-69632) | 10 | 50 | 53 => (-69363) | 2 | 5 => (-49152) | 40 => (-48883) | 58 | 61 => (-32231) | 16 => (-25986) | 47 => (-24777) | _ => 0) | 51 => (match s.val with | 14 => 81383 | 2 | 5 | 40 | 47 | 61 => 90112 | 3 | 4 | 9 | 16 | 24 | 31 | 32 | 39 | 54 | 59 | 60 => 102400 | 49 | 58 => 107033 | _ => 0) | _ => 0)
 | 27 => if i.val=26 then -(4608*((Del8.x s+(-5))^2+(Del8.y s+7)^2)) else 0
 | 28 => (match i.val with | 27 => (match s.val with | 2 => (-36495) | 5 => (-12288) | 1 => 12389 | 16 => 12657 | 8 => 24945 | 40 => 28336 | 47 => 62313 | 55 => 64831 | 48 => 65200 | 61 => 69833 | 58 => 77488 | 57 => 89776 | _ => 0) | 55 => (match s.val with | 6 => (-89776) | 1 => (-82121) | 8 => (-64831) | 55 => (-24945) | 48 => (-24576) | _ => 0) | _ => 0)
 | 29 => (match i.val with | 28 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 299008 | 18 | 21 | 42 | 45 => 303104 | 13 | 17 | 22 | 41 | 46 => 348160 | 10 | 50 | 53 => 348429 | _ => 0) | 57 => (match s.val with | 10 => (-327680) | 13 | 17 | 22 | 41 | 46 => (-315392) | 50 | 53 => (-315123) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-299008) | 3 | 4 | 24 | 31 | 32 | 39 | 59 | 60 => (-282624) | _ => 0) | _ => 0)
 | 31 => (match i.val with | 30 => (match s.val with | 21 | 42 | 45 => (-30451) | 11 | 12 | 18 | 25 | 30 | 33 | 38 | 51 | 52 => (-24307) | 22 | 41 | 46 | 50 => 269 | 10 | 17 => 6413 | _ => 0) | 61 => (match s.val with | 46 | 53 => (-6413) | 13 | 17 | 22 | 41 => (-269) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 24307 | _ => 0) | _ => 0)
 | 32 => (match i.val with | 31 => (match s.val with | 48 => 717942 | 40 => 732983 | 57 => 750710 | 58 => 757827 | 8 => 769242 | 16 => 782605 | 1 => 791938 | 47 => 801540 | 2 => 808322 | 55 => 814903 | 5 => 849282 | 6 => 856400 | _ => 0) | 63 => (match s.val with | 48 => (-889168) | 40 => (-880371) | 57 => (-856400) | 58 => (-849282) | 8 => (-814903) | 61 => (-808322) | 16 => (-801540) | 2 => (-798519) | 47 => (-782605) | 55 => (-769242) | 5 => (-757827) | 6 => (-750710) | _ => 0) | _ => 0)
 | _=>0
def view : Nat→ActualInvoice
 | 1=>.zero
 | 2=>.box 0 0
 | 3=>.box 0 0
 | 4=>.box 0 0
 | 5=>.box 0 0
 | 6=>.box 2887 1024
 | 7=>.box 0 0
 | 8=>.box 0 0
 | 9=>.box (-134) 0
 | 10=>.box 0 0
 | 11=>.box 0 0
 | 13=>.box 0 0
 | 17=>.box 0 0
 | 19=>.box 0 0
 | _=>.small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,495446,183296,495616,391570,598016,164864,1132278,155648,1637796,495616,999088,155648,1239493,183296,495616,925696,495617,495616,1972831,422157,495616,764037,495616,495616,6947087,198925,2108970,460800,356352,572416,5090489,32768,408576,443392,2744857,32768,6810895,32768,1058816,1784162,(-43008),32768,7288561,183296,1121767,443392,1110016,32768,4818373,521216,2071888,495616,110592,32768,8908529,32768,460531,3533422,495616]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2858740,1949696,1552384,1552384,1949696,2866126,0,2859008,1552384,897293,602112,602112,897024,1572494,0,1972862,897024,360448,131072,131072,360448,897024,0,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1949965,897024,360448,131072,131072,360448,897024,1974071,2868543,1573401,897293,602112,602112,897293,1552384,2898894,0,2891440,1966617,1552384,1552384,1966617,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-3726),3072,0,2938,0,5120,0,0,0,0,(-1),8192,0,9216,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem checkout0 : paySlice 4 wage dom rent chair 0=true:=by decide +kernel
theorem deposit0 : blockFees view dom wage income 0=true:=by decide +kernel
theorem checkout1 : paySlice 4 wage dom rent chair 8=true:=by decide +kernel
theorem deposit1 : blockFees view dom wage income 4=true:=by decide +kernel
theorem checkout2 : paySlice 4 wage dom rent chair 16=true:=by decide +kernel
theorem deposit2 : blockFees view dom wage income 8=true:=by decide +kernel
theorem checkout3 : paySlice 4 wage dom rent chair 24=true:=by decide +kernel
theorem deposit3 : blockFees view dom wage income 12=true:=by decide +kernel
theorem checkout4 : paySlice 4 wage dom rent chair 32=true:=by decide +kernel
theorem deposit4 : blockFees view dom wage income 16=true:=by decide +kernel
theorem checkout5 : paySlice 4 wage dom rent chair 40=true:=by decide +kernel
theorem deposit5 : blockFees view dom wage income 20=true:=by decide +kernel
theorem checkout6 : paySlice 4 wage dom rent chair 48=true:=by decide +kernel
theorem deposit6 : blockFees view dom wage income 24=true:=by decide +kernel
theorem checkout7 : paySlice 4 wage dom rent chair 56=true:=by decide +kernel
theorem deposit7 : blockFees view dom wage income 28=true:=by decide +kernel
theorem ceiling(q:Board)(h:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply genuine q dom h wage rent chair income view
 · intro j;fin_cases j
   · exact checkout0
   · exact checkout1
   · exact checkout2
   · exact checkout3
   · exact checkout4
   · exact checkout5
   · exact checkout6
   · exact checkout7
 · intro j;fin_cases j
   · exact deposit0
   · exact deposit1
   · exact deposit2
   · exact deposit3
   · exact deposit4
   · exact deposit5
   · exact deposit6
   · exact deposit7
 · decide +kernel
end Root48Ticket0
namespace Root48Ticket0
def allow (i s:Cell):Prop:=((i=62 ↔ s=23))
instance (i s:Cell):Decidable (allow i s):=by unfold allow;infer_instance
private theorem realGeometry : ∀ i:Cell, (Grid.Sheet.Entry52.roomDomain 48 i).all (fun s=>decide (allow i s → s∈dom i))=true:=by decide +kernel
theorem fund(q:Board)(fit:∀i,q i∈Grid.Sheet.Entry52.roomDomain 48 i)(yes:∀i,allow i (q i)):Del8.original q≤550468:=by
 apply ceiling q
 intro i
 exact of_decide_eq_true (List.all_eq_true.mp (realGeometry i) (q i) (fit i)) (yes i)
end Root48Ticket0
namespace Root48Ticket1
def dom : Cell→List Cell := readPaidRows #[0,1,2,3,2,4,5,6,7,6,2,44,2,45,46,11,2,47,2,48,49,6,2,15,16,50,51,52,3,20,3,53,4,22,6,23,24,25,4,54,27,28,29,46,55,3,30,31,32,56,4,46,34,35,6,57,37,38,39,40,41,38,58,59]
def wage (d:Nat)(i s:Cell):Int:=match d with
 | 2 => 0*Del8.x s + 0*Del8.y s
 | 3 => 0*Del8.x s + 0*Del8.y s
 | 4 => 0*Del8.x s + 0*Del8.y s
 | 5 => 0*Del8.x s + 0*Del8.y s
 | 6 => (-1024)*Del8.x s + (-1024)*Del8.y s
 | 7 => 0*Del8.x s + 0*Del8.y s
 | 8 => 0*Del8.x s + 0*Del8.y s
 | 9 => 1707*Del8.x s + 2541*Del8.y s
 | 10 => 0*Del8.x s + 0*Del8.y s
 | 11 => 0*Del8.x s + 0*Del8.y s
 | 12 => (match i.val with | 11 => (match s.val with | 2 | 5 => (-59392) | 40 => (-53248) | 16 => (-51200) | 23 => (-44677) | 31 | 59 => (-28293) | 58 => (-26245) | 32 => (-22528) | 47 | 60 | 61 => (-20101) | 54 => (-11909) | 39 => (-8192) | _ => 0) | 23 => (match s.val with | 48 => (-6523) | _ => 0) | _ => 0)
 | 13 => 0*Del8.x s + 0*Del8.y s
 | 14 => (match i.val with | 13 => (match s.val with | 4 | 31 => 18432 | 23 => 24576 | 5 | 14 => 36864 | _ => 0) | 27 => (match s.val with | 57 => (-49152) | 58 => (-43008) | 40 => (-30720) | 48 => (-27003) | _ => 0) | _ => 0)
 | 15 => (match i.val with | 14 => (match s.val with | 31 => (-357376) | 23 => (-349184) | 49 => (-340992) | 3 | 4 | 9 | 24 | 32 | 39 | 54 | 59 | 60 => (-332800) | 2 | 40 | 47 | 58 | 61 => (-324608) | 5 => (-316416) | 14 => (-314368) | 16 => (-308224) | _ => 0) | 44 => (match s.val with | 57 => 308224 | 1 | 2 | 5 | 8 | 16 | 23 | 47 | 55 | 58 | 61 => 324608 | 48 => 340992 | 40 => 349184 | _ => 0) | _ => 0)
 | 16 => (match i.val with | 15 => (match s.val with | 9 => 66825 | 54 => 88974 | 16 => 95497 | 24 | 61 => 103689 | 32 | 59 | 60 => 111881 | 40 => 115977 | 58 => 134789 | 49 => 140857 | _ => 0) | 31 => (match s.val with | 23 => (-124169) | 5 => (-119770) | 1 => (-92843) | 2 => (-88671) | 47 => (-78810) | 8 => (-78127) | 55 => (-70618) | 16 => (-53551) | 40 => (-33071) | 58 => (-19039) | _ => 0) | 63 => (match s.val with | 23 => (-124169) | 5 => (-119770) | 2 => (-92843) | 47 => (-78810) | 8 => (-78127) | 55 => (-70618) | 16 => (-53551) | 61 => (-50138) | 40 => (-33071) | 58 => (-19039) | _ => 0) | _ => 0)
 | 17 => 0*Del8.x s + 0*Del8.y s
 | 18 => if i.val=17 then -(1536*((Del8.x s+2)^2+(Del8.y s+12)^2)) else 0
 | 19 => 0*Del8.x s + 0*Del8.y s
 | 20 => (match i.val with | 19 => (match s.val with | 57 => (-894597) | 5 | 40 => (-880640) | 23 => (-880261) | 47 | 58 | 61 => (-861829) | _ => 0) | 39 => (match s.val with | 48 => 759429 | 55 => 792197 | 57 => 810629 | _ => 0) | _ => 0)
 | 21 => (match i.val with | 20 => (match s.val with | 9 => (-583680) | 14 => (-509952) | 2 | 5 => (-464896) | 23 => (-464517) | 3 | 4 | 31 | 39 | 54 => (-460800) | 47 => (-446085) | _ => 0) | 62 => (match s.val with | 1 | 55 => 380928 | 2 | 5 | 47 => 430080 | _ => 0) | _ => 0)
 | 22 => (match i.val with | 21 => (match s.val with | 13 | 17 | 46 => (-10240) | 41 | 50 => (-2048) | 49 => 8192 | 10 | 22 => 24576 | _ => 0) | 43 => (match s.val with | 2 => (-10240) | 5 | 14 | 23 | 40 => (-8192) | _ => 0) | _ => 0)
 | 23 => (match i.val with | 22 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 350208 | 18 | 21 | 42 | 45 => 358400 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 378880 | _ => 0) | 45 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-372736) | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => (-364544) | 21 => (-358400) | 18 | 42 | 45 => (-327680) | _ => 0) | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (match s.val with | 12 => (-40960) | 51 => (-32768) | 4 | 11 | 30 | 39 => (-20480) | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 | 59 | 60 => (-12288) | 38 | 52 => 4096 | 54 => 8192 | 24 | 32 => 20480 | _ => 0) | 49 => (match s.val with | 31 | 39 => (-20480) | 2 | 5 | 9 | 23 | 40 | 47 => (-8192) | 3 | 4 | 24 | 59 => 20480 | _ => 0) | _ => 0)
 | 26 => (match i.val with | 25 => (match s.val with | 10 => (-114688) | 46 => (-110592) | 2 | 3 | 4 | 9 | 24 | 31 | 32 | 39 | 53 | 54 | 59 | 60 => (-102400) | 47 => (-98304) | 22 => (-96256) | 5 | 23 | 40 => (-90112) | 14 => (-83968) | 49 => (-73425) | 13 | 17 | 41 | 50 => (-69632) | 16 => (-40960) | 58 | 61 => (-30341) | _ => 0) | 51 => (match s.val with | 14 => 73425 | 49 => 83968 | 2 | 5 | 23 | 40 | 47 | 58 => 90112 | 16 => 98304 | 3 | 4 | 9 | 24 | 31 | 32 | 39 | 54 | 59 | 60 | 61 => 102400 | _ => 0) | _ => 0)
 | 27 => if i.val=26 then -(4608*((Del8.x s+(-5))^2+(Del8.y s+7)^2)) else 0
 | 28 => if i.val=27 then -(3072*((Del8.x s+(-7))^2+(Del8.y s+5)^2)) else 0
 | 29 => (match i.val with | 28 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 299008 | 18 | 21 | 42 | 45 => 303104 | 10 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 348160 | _ => 0) | 57 => (match s.val with | 53 => (-327680) | 10 | 13 | 17 | 22 | 41 | 46 | 50 => (-315392) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-299008) | 3 | 4 | 24 | 31 | 32 | 39 | 59 | 60 => (-282624) | _ => 0) | _ => 0)
 | 31 => (match i.val with | 30 => (match s.val with | 18 | 21 | 42 | 45 => (-30720) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-24576) | _ => 0) | 61 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 24576 | _ => 0) | _ => 0)
 | 32 => (match i.val with | 31 => (match s.val with | 40 => (-847569) | 58 => (-842790) | 48 => (-833536) | 57 => (-831109) | 8 => (-824737) | 16 => (-818897) | 1 => (-808353) | 2 => (-791969) | 47 => (-783019) | 55 => (-778923) | 5 => (-760870) | 23 => (-756091) | _ => 0) | 63 => (match s.val with | 2 => 697003 | 48 => 739707 | 57 => 744486 | 40 => 756091 | 58 => 760870 | 8 => 778923 | 16 => 783019 | 61 => 791969 | 47 => 818897 | 55 => 824737 | 5 => 842790 | 23 => 847569 | _ => 0) | _ => 0)
 | _=>0
def view : Nat→ActualInvoice
 | 1=>.zero
 | 2=>.box 0 0
 | 3=>.box 0 0
 | 4=>.box 0 0
 | 5=>.box 0 0
 | 6=>.box 1024 1024
 | 7=>.box 0 0
 | 8=>.box 0 0
 | 9=>.box (-1707) (-2541)
 | 10=>.box 0 0
 | 11=>.box 0 0
 | 13=>.box 0 0
 | 17=>.box 0 0
 | 19=>.box 0 0
 | _=>.small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,486400,183296,495616,408994,598016,164864,1119232,155648,693248,495616,1017098,155648,1226372,183296,495616,495616,572416,495616,1960582,413696,495616,751239,1391238,495616,6960128,198656,495617,460800,356352,572416,5127246,32768,408576,443392,2743563,32768,6823936,32768,982016,1772543,(-43008),32768,7275520,183296,1130496,443392,1110016,32768,4818980,521216,4963328,495616,110592,32768,8895488,32768,460800,2018305,2099277]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2846643,1949696,1552384,1552384,1949696,0,0,2844975,1552384,897024,602112,602112,897024,1570816,0,1957888,897024,360448,131072,131072,360448,897024,1950075,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1949696,897024,360448,131072,131072,360448,897024,1968507,2914303,1581359,897024,602112,602112,897024,1552384,2898298,0,2916730,1968507,1552384,1552384,1968507,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,0,3072,0,(-1176),0,5120,0,0,0,0,(-1),8192,0,9216,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem checkout0 : paySlice 4 wage dom rent chair 0=true:=by decide +kernel
theorem deposit0 : blockFees view dom wage income 0=true:=by decide +kernel
theorem checkout1 : paySlice 4 wage dom rent chair 8=true:=by decide +kernel
theorem deposit1 : blockFees view dom wage income 4=true:=by decide +kernel
theorem checkout2 : paySlice 4 wage dom rent chair 16=true:=by decide +kernel
theorem deposit2 : blockFees view dom wage income 8=true:=by decide +kernel
theorem checkout3 : paySlice 4 wage dom rent chair 24=true:=by decide +kernel
theorem deposit3 : blockFees view dom wage income 12=true:=by decide +kernel
theorem checkout4 : paySlice 4 wage dom rent chair 32=true:=by decide +kernel
theorem deposit4 : blockFees view dom wage income 16=true:=by decide +kernel
theorem checkout5 : paySlice 4 wage dom rent chair 40=true:=by decide +kernel
theorem deposit5 : blockFees view dom wage income 20=true:=by decide +kernel
theorem checkout6 : paySlice 4 wage dom rent chair 48=true:=by decide +kernel
theorem deposit6 : blockFees view dom wage income 24=true:=by decide +kernel
theorem checkout7 : paySlice 4 wage dom rent chair 56=true:=by decide +kernel
theorem deposit7 : blockFees view dom wage income 28=true:=by decide +kernel
theorem ceiling(q:Board)(h:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply genuine q dom h wage rent chair income view
 · intro j;fin_cases j
   · exact checkout0
   · exact checkout1
   · exact checkout2
   · exact checkout3
   · exact checkout4
   · exact checkout5
   · exact checkout6
   · exact checkout7
 · intro j;fin_cases j
   · exact deposit0
   · exact deposit1
   · exact deposit2
   · exact deposit3
   · exact deposit4
   · exact deposit5
   · exact deposit6
   · exact deposit7
 · decide +kernel
end Root48Ticket1
namespace Root48Ticket1
def allow (i s:Cell):Prop:=(i=62 → s≠23) ∧ ((i=55 ↔ s=6))
instance (i s:Cell):Decidable (allow i s):=by unfold allow;infer_instance
private theorem realGeometry : ∀ i:Cell, (Grid.Sheet.Entry52.roomDomain 48 i).all (fun s=>decide (allow i s → s∈dom i))=true:=by decide +kernel
theorem fund(q:Board)(fit:∀i,q i∈Grid.Sheet.Entry52.roomDomain 48 i)(yes:∀i,allow i (q i)):Del8.original q≤550468:=by
 apply ceiling q
 intro i
 exact of_decide_eq_true (List.all_eq_true.mp (realGeometry i) (q i) (fit i)) (yes i)
end Root48Ticket1
namespace Root48Ticket2
def dom : Cell→List Cell := readPaidRows #[0,1,2,3,2,4,5,6,7,6,2,44,2,45,46,11,2,47,2,48,49,6,2,15,16,50,51,19,3,20,3,60,4,22,6,23,24,25,4,26,27,28,29,46,61,3,30,31,32,56,4,46,34,35,6,62,37,38,39,40,41,38,63,64]
def wage (d:Nat)(i s:Cell):Int:=match d with
 | 2 => 0*Del8.x s + 0*Del8.y s
 | 3 => 0*Del8.x s + 0*Del8.y s
 | 4 => 0*Del8.x s + 0*Del8.y s
 | 5 => 0*Del8.x s + 0*Del8.y s
 | 6 => (-2508)*Del8.x s + (-1024)*Del8.y s
 | 7 => 0*Del8.x s + 0*Del8.y s
 | 8 => (-1755)*Del8.x s + 1254*Del8.y s
 | 9 => 585*Del8.x s + 0*Del8.y s
 | 10 => 0*Del8.x s + 0*Del8.y s
 | 11 => 0*Del8.x s + 0*Del8.y s
 | 12 => (match i.val with | 11 => (match s.val with | 2 | 40 => (-59392) | 5 => (-53248) | 23 => (-42799) | 59 => (-26415) | 58 => (-24283) | 47 | 60 => (-18223) | 61 => (-18139) | 16 => (-11076) | 54 => (-10031) | 32 => (-9613) | 31 => (-293) | 39 => 4723 | _ => 0) | 23 => (match s.val with | 48 => (-8401) | _ => 0) | _ => 0)
 | 13 => 0*Del8.x s + 0*Del8.y s
 | 14 => (match i.val with | 13 => (match s.val with | 24 => (-9320) | 3 => 18014 | 9 | 31 | 39 => 21400 | 4 => 22403 | 14 | 23 => 36739 | 5 => 53123 | _ => 0) | 27 => (match s.val with | 57 => (-295790) | 48 => (-258926) | 61 => (-211571) | 55 => (-205385) | 47 => (-199241) | 8 => (-76654) | 1 => (-53248) | 6 => (-49027) | 58 => (-27251) | 5 => (-21525) | 16 => (-6771) | _ => 0) | 55 => (match s.val with | 48 => 23239 | 55 => 27627 | 8 => 156359 | 1 => 168647 | _ => 0) | _ => 0)
 | 15 => (match i.val with | 14 => (match s.val with | 39 => (-357376) | 60 => (-340992) | 3 | 9 | 24 | 31 | 32 | 54 | 59 => (-332800) | 4 => (-331797) | 16 => (-324608) | 2 | 5 | 14 | 23 | 40 | 58 | 61 => (-317461) | 49 => (-312195) | 47 => (-311609) | _ => 0) | 44 => (match s.val with | 6 | 48 | 57 => 309269 | 58 => 323605 | 1 | 5 | 8 | 23 | 47 | 55 | 61 => 324608 | 40 => 326949 | 2 => 332800 | 16 => 349184 | _ => 0) | _ => 0)
 | 16 => (match i.val with | 15 => (match s.val with | 54 => 50197 | 61 => 52370 | 9 | 16 => 67082 | 60 => 74940 | 24 => 75274 | 32 => 80123 | 59 => 83132 | 40 => 86685 | 58 => 88691 | 49 => 103069 | _ => 0) | 31 => (match s.val with | 6 => (-105075) | 5 => (-96883) | 23 => (-94877) | 2 => (-60562) | 47 => (-55547) | 55 => (-50698) | 8 => (-35819) | 1 => (-33479) | 40 => (-24576) | 58 => (-22570) | 16 => (-15673) | _ => 0) | 63 => (match s.val with | 6 => (-105075) | 5 => (-96883) | 23 => (-94877) | 2 => (-60562) | 61 => (-58890) | 47 => (-55547) | 55 => (-50698) | 8 => (-35819) | 40 => (-24576) | 58 => (-22570) | 16 => (-15673) | _ => 0) | _ => 0)
 | 17 => 0*Del8.x s + 0*Del8.y s
 | 18 => if i.val=17 then -(1536*((Del8.x s+2)^2+(Del8.y s+12)^2)) else 0
 | 19 => 0*Del8.x s + 0*Del8.y s
 | 20 => (match i.val with | 19 => (match s.val with | 5 | 23 | 40 | 58 | 61 => (-881685) | 57 => (-876669) | 47 => (-875833) | _ => 0) | 39 => (match s.val with | 48 => 773433 | 6 => 779285 | 55 | 57 => 812053 | _ => 0) | _ => 0)
 | 21 => (match i.val with | 20 => (match s.val with | 2 | 5 | 23 => (-465941) | 3 | 9 | 31 | 39 | 54 => (-460800) | 47 => (-460089) | 4 => (-459797) | 14 => (-445461) | _ => 0) | 62 => (match s.val with | 1 | 6 | 55 => 380928 | 2 | 5 | 47 => 430080 | _ => 0) | _ => 0)
 | 22 => (match i.val with | 21 => (match s.val with | 17 => (-17095) | 59 => (-11243) | 3 | 9 | 10 | 13 | 22 | 24 | 31 | 32 | 39 | 41 | 53 | 54 | 60 => (-10240) | 4 => (-9237) | 46 | 50 => 14336 | _ => 0) | 43 => (match s.val with | 5 => 1003 | 47 => 6855 | 59 => 9237 | 3 | 9 | 24 | 31 | 32 | 39 | 54 | 60 => 10240 | 4 => 11243 | _ => 0) | _ => 0)
 | 23 => (match i.val with | 22 => (match s.val with | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 350208 | 18 | 21 | 42 | 45 => 358400 | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 378880 | _ => 0) | 45 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-372736) | 13 | 17 | 22 | 41 | 46 | 50 | 53 => (-364544) | 10 => (-361576) | 18 | 21 | 42 | 45 => (-327680) | _ => 0) | _ => 0)
 | 24 => if i.val=23 then -(2048*((Del8.x s+(-7))^2+(Del8.y s+7)^2)) else 0
 | 25 => (match i.val with | 24 => (match s.val with | 38 | 51 => (-40960) | 54 => (-29717) | 10 | 13 | 17 | 22 | 30 | 39 | 41 | 46 | 50 | 52 | 53 | 59 => (-20480) | 11 | 25 | 33 => (-8192) | 12 => (-7189) | 3 | 24 | 32 => 12288 | 4 => 13291 | _ => 0) | 49 => (match s.val with | 59 => (-13291) | 31 | 39 | 60 => (-12288) | 24 => 20480 | 9 => 29717 | 4 => 30720 | _ => 0) | _ => 0)
 | 26 => (match i.val with | 25 => (match s.val with | 3 | 9 | 24 | 31 | 32 | 39 | 53 | 54 | 59 | 60 => (-102400) | 4 => (-101397) | 41 => (-94083) | 14 => (-87061) | 49 => (-81795) | 13 | 17 | 22 | 46 | 50 => (-69632) | 10 => (-66664) | 2 | 5 | 23 | 40 | 58 | 61 => (-50197) | 47 => (-44345) | 16 => (-7816) | _ => 0) | 51 => (match s.val with | 14 => 81795 | 49 => 87061 | 58 => 89109 | 2 | 5 | 16 | 23 | 40 | 47 | 61 => 90112 | 59 => 101397 | 3 | 4 | 9 | 24 | 31 | 32 | 39 | 54 | 60 => 102400 | _ => 0) | _ => 0)
 | 27 => if i.val=26 then -(4608*((Del8.x s+(-5))^2+(Del8.y s+7)^2)) else 0
 | 28 => (match i.val with | 27 => (match s.val with | 48 => (-1201570) | 2 | 40 => (-970773) | 5 => (-949248) | 58 => (-943522) | 6 => (-936960) | 1 => (-933909) | 16 => (-921621) | 8 => (-909333) | 55 => (-766391) | 47 => (-765680) | 61 => (-759202) | 57 => (-694544) | _ => 0) | 55 => (match s.val with | 1 => 746914 | 8 => 766391 | 55 => 909333 | 48 => 912384 | 57 => 936960 | _ => 0) | _ => 0)
 | 29 => (match i.val with | 28 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 299008 | 18 | 21 | 42 | 45 => 303104 | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 348160 | 10 => 351128 | _ => 0) | 57 => (match s.val with | 10 | 17 | 24 => (-327680) | 13 | 22 | 41 | 46 | 50 | 53 => (-315392) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-299008) | 3 | 31 | 32 | 39 | 59 | 60 => (-282624) | 4 => (-281621) | _ => 0) | _ => 0)
 | 31 => (match i.val with | 30 => (match s.val with | 18 | 21 | 42 | 45 => (-30720) | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => (-24576) | _ => 0) | 61 => (match s.val with | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 24576 | _ => 0) | _ => 0)
 | 32 => (match i.val with | 31 => (match s.val with | 48 => 784468 | 57 => 785805 | 1 => 797884 | 40 | 58 => 800852 | 8 => 807414 | 2 => 814268 | 47 => 820120 | 16 => 823798 | 55 => 836504 | 5 | 23 => 843065 | 6 => 858112 | _ => 0) | 63 => (match s.val with | 48 => (-859449) | 57 => (-858112) | 40 | 58 => (-843065) | 8 => (-836504) | 2 => (-829649) | 47 => (-823798) | 16 => (-820120) | 61 => (-814268) | 55 => (-807414) | 5 | 23 => (-800852) | 6 => (-785805) | _ => 0) | _ => 0)
 | _=>0
def view : Nat→ActualInvoice
 | 1=>.zero
 | 2=>.box 0 0
 | 3=>.box 0 0
 | 4=>.box 0 0
 | 5=>.box 0 0
 | 6=>.box 2508 1024
 | 7=>.box 0 0
 | 8=>.box 1755 (-1254)
 | 9=>.box (-585) 0
 | 10=>.box 0 0
 | 11=>.box 0 0
 | 13=>.box 0 0
 | 17=>.box 0 0
 | 19=>.box 0 0
 | _=>.small
def rent (i:Cell):Int:=(#[32768,114688,140288,249856,155648,490852,183296,508153,394093,598016,164864,1130665,155648,696216,495616,974809,155648,1218834,183296,495616,495616,562176,495616,1977198,405504,495617,766704,495620,495616,6949740,198656,2139536,460800,356352,572416,5096299,32768,408576,443392,2771991,32768,6813548,32768,992256,1765398,(-43008),32768,7306971,183296,1139733,443392,1111061,32768,4814223,521216,3010562,495616,110592,32768,8905876,32768,460800,2011158,495620]:Array Int)[i.val]?.getD 0
def chair (i:Cell):Int:=(#[0,2874347,1948651,1552384,1553387,1948651,2875513,0,2875517,1552384,899992,602112,602112,897024,1567723,0,1991031,897024,360448,131072,131072,360448,897024,1948651,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1948651,897024,360448,131072,131072,360448,897024,1954503,2870836,1572989,897024,602112,602112,897024,1552384,2889729,0,2871171,1948651,1552384,1552384,1948651,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat):Int:=(#[0,0,0,1024,0,0,(-2968),3072,0,2487,0,5120,0,0,0,0,0,8192,0,9216,0,0,0,0,0,0,0,0,0,0,0,0,0]:Array Int)[i]?.getD 0
theorem checkout0 : paySlice 4 wage dom rent chair 0=true:=by decide +kernel
theorem deposit0 : blockFees view dom wage income 0=true:=by decide +kernel
theorem checkout1 : paySlice 4 wage dom rent chair 8=true:=by decide +kernel
theorem deposit1 : blockFees view dom wage income 4=true:=by decide +kernel
theorem checkout2 : paySlice 4 wage dom rent chair 16=true:=by decide +kernel
theorem deposit2 : blockFees view dom wage income 8=true:=by decide +kernel
theorem checkout3 : paySlice 4 wage dom rent chair 24=true:=by decide +kernel
theorem deposit3 : blockFees view dom wage income 12=true:=by decide +kernel
theorem checkout4 : paySlice 4 wage dom rent chair 32=true:=by decide +kernel
theorem deposit4 : blockFees view dom wage income 16=true:=by decide +kernel
theorem checkout5 : paySlice 4 wage dom rent chair 40=true:=by decide +kernel
theorem deposit5 : blockFees view dom wage income 20=true:=by decide +kernel
theorem checkout6 : paySlice 4 wage dom rent chair 48=true:=by decide +kernel
theorem deposit6 : blockFees view dom wage income 24=true:=by decide +kernel
theorem checkout7 : paySlice 4 wage dom rent chair 56=true:=by decide +kernel
theorem deposit7 : blockFees view dom wage income 28=true:=by decide +kernel
theorem ceiling(q:Board)(h:∀i,q i∈dom i):Del8.original q≤550468:=by
 apply genuine q dom h wage rent chair income view
 · intro j;fin_cases j
   · exact checkout0
   · exact checkout1
   · exact checkout2
   · exact checkout3
   · exact checkout4
   · exact checkout5
   · exact checkout6
   · exact checkout7
 · intro j;fin_cases j
   · exact deposit0
   · exact deposit1
   · exact deposit2
   · exact deposit3
   · exact deposit4
   · exact deposit5
   · exact deposit6
   · exact deposit7
 · decide +kernel
end Root48Ticket2
namespace Root48Ticket2
def allow (i s:Cell):Prop:=(i=62 → s≠23) ∧ (i=55 → s≠6)
instance (i s:Cell):Decidable (allow i s):=by unfold allow;infer_instance
private theorem realGeometry : ∀ i:Cell, (Grid.Sheet.Entry52.roomDomain 48 i).all (fun s=>decide (allow i s → s∈dom i))=true:=by decide +kernel
theorem fund(q:Board)(fit:∀i,q i∈Grid.Sheet.Entry52.roomDomain 48 i)(yes:∀i,allow i (q i)):Del8.original q≤550468:=by
 apply ceiling q
 intro i
 exact of_decide_eq_true (List.all_eq_true.mp (realGeometry i) (q i) (fit i)) (yes i)
end Root48Ticket2
theorem threeOriginalPayments(q:Board)(fit:∀i,q i∈Grid.Sheet.Entry52.roomDomain 48 i):Del8.original q≤550468:=by
 by_cases a:q 62=23
 · apply Root48Ticket0.fund q fit
   intro i
   change i=62 ↔ q i=23
   constructor
   · rintro rfl;exact a
   · exact fun h=>q.injective (h.trans a.symm)
 · by_cases b:q 55=6
   · apply Root48Ticket1.fund q fit
     intro i
     change (i=62 → q i≠23) ∧ (i=55 ↔ q i=6)
     refine ⟨?_,?_,?_⟩
     · rintro rfl;exact a
     · rintro rfl;exact b
     · exact fun h=>q.injective (h.trans b.symm)
   · apply Root48Ticket2.fund q fit
     intro i
     change (i=62 → q i≠23) ∧ (i=55 → q i≠6)
     constructor
     · rintro rfl;exact a
     · rintro rfl;exact b
end Grid.Sheet.ActualLocalDual
end
section
namespace Landmarks.Room48
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 48 (Grid.Sheet.Entry52.roomDomain 48) i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 48,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.ActualLocalDual.threeOriginalPayments q (ActualEightGridRoomGeometry.enoughToPay 48 _ enough q b pins ord)
end Landmarks.Room48
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom49
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,372,262,136,227,26,341,378,341,19,254,342,286,377,352,265,254,323,355,371,356,150,20,341,357,329,345,170,254,150,358,366,286,118,278,295,361,0,362,295,47,190]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 4 2 78187493530 #[-1024,-512,0,512,1024,1536,2048,2560,3072,3584,4096] (back s)) | 11 => (pr 4 2 78118934136 #[0,512,1024,1536,2560,3584,4096,4608,5120] (back s)) | 17 => (pr 4 2 78187493530 #[-1536,-1024,-512,0,512,1024,1536,2048,2560,3072,3584] (back s)) | _ => 0)
  | 9 => 492*Del8.x s+(-433)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 1 50 1 #[0,2048] (rad s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 3 0 1480772520 #[0,-35564,-32374,-3190,-3072,16384,65536] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 3 0 0x8000010C0010 #[-3190,-3072,0,32256,35328] s.val) | _ => (pr 2 2 50304 #[0,6026,7680,8192] (slash s)))
  | 16 => (match i.val with | 31 => (pr 4 0 8088398144616 #[7956,-15162,-15044,-13114,-12878,-6970,-6380,-4922,-4214,0,2048,8192] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 0xA75B3918246 #[1458,-15162,-15044,-13114,-12878,-6970,-6380,-4922,0,2048,7956,8192] ((possible i).idxOf s)) | _ => (pr 4 0 302822094130 #[-590,-4804,-4214,0,1576,2048,3742,4096,5908,6026,6144] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 3 0 0x80290004600028 #[0,-131072,-65536,-32768,-16384,-8192] ((possible i).idxOf s)) | _ => 0)
  | 20 => (match i.val with | 39 => (pr 1 6 1 #[0,-6260] s.val) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 33604609 #[0,-12288,-11067,-8192] (slash s)) | _ => (pr 1 2 8 #[0,-4096] (back s)))
  | 22 => (match i.val with | 43 => (pr 2 0 279256797313 #[0,-2560,-1024] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 2 11 0x154090401060154008 #[6144,0,5632] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 9510636 #[-65536,-262144,-131072,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 3 1 8796101443587 #[5120,-36588,-33396,0,5002] s.val) | _ => (pr 4 0 0xA8695172134 #[7050,-65536,-24576,-10240,0,1930,2048,5002,5120,40448,43638] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x1F804010C030C03040101F4000 #[0,-8192,-8074,-4096] s.val) | _ => (pr 2 10 16810114 #[0,4096,8192] (close s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0x1F804010C030C03040101F4000 #[0,-4096,-3978,2048] s.val) | _ => (pr 2 10 0xC20200C000000003008042 #[0,6026,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 2568830338964 #[-1458,-8192,-7956,-2048,0,4922,6971,8782,10496,12878,14592] ((possible i).idxOf s)) | _ => (pr 4 0 5985617021284 #[-16738,-18432,-10831,-8782,-6498,-3860,-2402,-1812,0,4096,5120] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8064,28542,34942,62329,38782,123001,45692,123769,101298,149367,41084,296052,38782,168567,206967,232193,38782,319469,45692,344437,238967,142967,36222,459262,106361,149367,189915,374783,49020,1743616,55676,335654,115065,88953,142967,1279999,8064,102009,110713,495988,8064,1705984,8064,245367,364030,82300,8064,1818880,45692,285045,110713,255349,8064,1208435,130167,526334,123769,98169,8064,2220288,8064,110969,399102,344437]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,714499,487053,388233,388233,488588,710169,0,716428,388233,224391,150663,150663,224391,394260,716431,487051,224391,90244,32898,32898,90244,224391,488588,388233,150663,32898,128,128,32898,150663,388233,388233,150663,32898,128,128,32898,150663,388233,487051,224391,90244,32898,32898,90244,224391,487052,0,388233,224509,150663,150663,224391,388233,716428,0,762626,487052,388233,388233,487052,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,11776,768,0,-157,0,1280,14848,0,2836,0,5200,2048,9984,2304,17408,7680,0,5632,2048,0,0,4608,10122,-4096,0,2048,-3860]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom49
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room49
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 49 Grid.Sheet.Prices.PhysicalRoom49.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 49,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom49.whole q (ActualEightGridRoomGeometry.enoughToPay 49 _ enough q b pins ord)
end Landmarks.Room49
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom50
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,24,341,378,341,16,254,342,286,377,352,265,254,321,355,371,356,150,17,341,357,329,345,170,254,150,358,370,286,116,278,295,361,0,362,295,46,188]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (-1024)*Del8.x s+(-704)*Del8.y s | 11 => (pr 4 0 0x346192A5B78DCE #[-7424,-6784,-6144,-6016,-4608,-4096,-3200,-2048,0,256,3712,5760,6912,9856,11136] ((possible i).idxOf s)) | 17 => (pr 5 0 0x43285044996773E2A63612 #[-14336,-13056,-12928,-11520,-11008,-10112,-8960,-6912,-3200,-1152,0,896,1408,2816,2944,3584,4224,4992,5632] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-3456,0] s.val) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 4 0 0xAA6A984A7A5231 #[-3840,-22400,-21120,-18176,-14976,-11264,-8064,-7808,-5120,-2304,0] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[9088,0] s.val) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 55066941032085 #[-16384,-30720,-29184,-27648,-24576,0,28160,32256,32768,65536] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 3 0 6819 #[-61952,-61440,-27648,-15360,0,1536] ((possible i).idxOf s)) | _ => (pr 2 2 33984 #[0,3072,4608,7680] (slash s)))
  | 16 => (match i.val with | 31 => (pr 3 1 60240834577 #[16384,-8192,-6144,0,2048,6144,8192,14336] (back s)) | 47 => 0 | 63 => (pr 3 1 51631894545 #[16384,-8192,-6144,0,6144,8192,14336] (back s)) | _ => (pr 3 7 18049 #[0,-10240,-6144,-4096,-2048] (back s)))
  | 18 => (match i.val with | 17 => (pr 2 1 98306 #[0,3072,12288] s.val) | _ => 0)
  | 20 => (match i.val with | 39 => (pr 2 0 8193 #[0,-8192,-5632] (s.val/8)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 536871937 #[0,-12288,-8192] s.val) | _ => (pr 1 2 6 #[0,2048] (back s)))
  | 22 => (match i.val with | 43 => (pr 1 50 1 #[-3072,0] (rad s)) | _ => 0)
  | 27 => (match i.val with | 53 => 0 | _ => (match s.val with | 54 => -262144 | 49 => -65536 | _ => 0))
  | 28 => (match i.val with | 55 => (pr 3 0 21771 #[63488,-4096,0,11264,23552,57344] ((possible i).idxOf s)) | _ => (pr 4 0 0x897564322212 #[49152,-32768,0,6144,14336,36864,60416,63488,64512,67584] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 3 0 12015920553 #[6144,0,2048,4096,14336,20480,24576] ((possible i).idxOf s)) | _ => (pr 3 0 549956515 #[0,6144,8192,10240,14336,16384,20480,24576] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,126784,45824,125312,97792,150912,41216,283264,38912,170112,208512,227712,38912,333952,45824,346496,242560,144512,36352,505472,106496,150912,201344,405632,49152,1743616,55808,360832,115200,89088,144512,1278720,8192,102144,110848,490368,8192,1705984,8192,246912,363392,82432,8192,1818880,45824,287104,110848,257408,8192,1202944,131712,520320,125312,106496,8192,2220288,8192,115200,398464,360832]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716416,484992,386688,386688,484992,716416,0,716416,387456,224256,150528,150528,224256,389760,722048,484992,224256,90112,32768,32768,90112,224256,484992,386688,150528,32768,0,0,32768,150528,386688,386688,150528,32768,0,0,32768,150528,386688,484992,224256,90112,32768,32768,90112,224256,484992,716416,386688,224256,150528,150528,224256,386688,0,0,722048,484992,386688,386688,484992,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,14784,768,0,768,0,1280,1536,0,-23040,0,12288,2048,40704,2304,17408,9728,-512,0,2048,0,0,4608,63488,0,0,0,20480]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom50
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room50
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 50 Grid.Sheet.Prices.PhysicalRoom50.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 50,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom50.whole q (ActualEightGridRoomGeometry.enoughToPay 50 _ enough q b pins ord)
end Landmarks.Room50
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom51
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,26,341,378,341,19,254,342,286,377,352,265,254,323,355,371,356,150,20,341,357,329,345,170,254,150,358,372,286,118,278,295,361,0,362,295,47,190]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 3 0 342391 #[-8192,-6144,-4096,-2048,0,2048,4096,6144] (s.val/8)) | 11 => (pr 3 0 342342 #[0,2048,4096,6144,8192,10240,14336] (s.val/8)) | 17 => (pr 3 0 42798 #[-14336,-10240,-8192,-6144,-4096,-2048,0] (s.val/8)) | _ => 0)
  | 9 => 812*Del8.x s
  | 12 => (match i.val with | 11 => (pr 3 0 4294968913 #[0,-16384,-12288,-6144,2048] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 1117234689411 #[0,-6144,-3355,3072,3425,8033,8192,9569,16384] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 2 1 805308417 #[0,3072,9852,12641] s.val) | _ => (pr 2 2 51264 #[0,4326,6497,8192] (slash s)))
  | 15 => (match i.val with | 14 => (pr 2 0 13304373378 #[0,1412,2048,4096] ((possible i).idxOf s)) | 44 => (pr 2 0 0x800000001030 #[0,-1412,636,8192] s.val) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 9325618205526 #[18788,-8192,-7556,-6144,-4872,0,2048,3180,5864,6780,9464,17516] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 0xB76A4928135 #[12644,-8192,-7556,-6144,-4872,0,3180,5864,6780,9464,17516,18788] ((possible i).idxOf s)) | _ => (pr 4 0 376390050865 #[496,-7416,-4236,-2684,0,2544,2684,4592,5368,6004,6640] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 1 0 24 #[0,3072] s.val) | _ => 0)
  | 20 => (match i.val with | 39 => (pr 1 6 1 #[0,-8192] s.val) | 59 => 0 | _ => (pr 3 0 65761 #[0,-16384,-8192,-2613,-494] (s.val/8)))
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 58 1 #[0,12288] (rad s)) | _ => (pr 1 2 6 #[0,6144] (back s)))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x15401040906015400A #[5632,0,6144] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 1095076004 #[-131072,-262144,-65536,-16384,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 3 1 8796101443587 #[12818,-8192,-2789,0,4696] s.val) | _ => (pr 4 0 0x97685451523 #[9746,-65536,-8192,-6144,-4096,0,5050,8122,12535,17938] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 4 0 2701958723750 #[-7415,-14901,-13559,-8192,-6848,-565,0,1024,4096,7486,8192] ((possible i).idxOf s)) | _ => (pr 4 0 6947439016052 #[-16384,-17514,-10240,-9462,-6708,-3178,-776,0,3531,4873,8192] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8138,28617,35017,62407,38857,123591,45768,123847,101795,149446,41160,296381,38857,168646,207047,230839,38857,316296,45768,341640,245190,143046,36297,408473,106439,149446,190089,375705,49095,1743616,55751,344255,115143,89031,143046,1284404,8138,102087,110791,493685,8138,1705984,8138,247741,362172,80328,8138,1818880,45768,284861,110791,255165,8138,1208628,130246,531953,123847,106439,8138,2220288,8138,115143,410945,346868]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,711952,487237,388154,388154,487236,710540,0,713576,388154,224313,150585,150585,224313,394651,718731,487236,224313,90168,32823,32823,90168,224313,487235,388154,150585,32823,54,54,32823,150585,388154,388154,150585,32823,54,54,32823,150585,388154,487235,224313,90168,32823,32823,90168,224313,487235,813415,389565,224313,150585,150585,224313,388154,721697,0,0,489849,388154,388154,489849,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,16384,768,0,-44,0,1280,6656,0,9569,2048,22744,2048,22272,2304,17408,26112,0,3584,2048,0,0,4608,12818,0,0,0,-10028]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom51
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room51
open Grid Grid.Sheet Grid.Sheet.Entry52
private theorem enough : ∀ i,ActualEightGridRoomGeometry.coversActualChairs 51 Grid.Sheet.Prices.PhysicalRoom51.possible i=true := by decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 51,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 Grid.Sheet.Prices.PhysicalRoom51.whole q (ActualEightGridRoomGeometry.enoughToPay 51 _ enough q b pins ord)
end Landmarks.Room51
end
section
namespace Landmarks
open ActualEightGridRoomGeometry
open Grid.Sheet.Entry52
theorem actualLeaf4 : H4 := by
 intro q b rank place exc1 exc6 high
 change 550468 < Del8.original q at high
 change ∀i,base i (q i)=true at b
 obtain ⟨n,raw⟩:=branch_62 q b place exc1 exc6
 have exactPins:=compelsOtherPins q n b raw
 fin_cases n
 · exact ((not_le_of_gt high) (Room25.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room26.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room27.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room28.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room29.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room30.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room31.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room32.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room33.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room34.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room35.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room36.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room37.low q b exactPins rank)).elim
 · exact ⟨raw (53,8) (by decide),raw (39,15) (by decide),raw (55,57) (by decide),Or.inl (raw (11,47) (by decide))⟩
 · exact ((not_le_of_gt high) (Room39.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room40.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room41.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room42.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room43.low q b exactPins rank)).elim
 · exact ⟨raw (53,8) (by decide),raw (39,15) (by decide),raw (55,57) (by decide),Or.inr (raw (11,61) (by decide))⟩
 · exact ((not_le_of_gt high) (Room45.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room46.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room47.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room48.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room49.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room50.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room51.low q b exactPins rank)).elim
end Landmarks
end
end WholeLandmarkOnTheActualGrid4

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := WholeLandmarkOnTheActualGrid4.Landmarks.actualLeaf4
