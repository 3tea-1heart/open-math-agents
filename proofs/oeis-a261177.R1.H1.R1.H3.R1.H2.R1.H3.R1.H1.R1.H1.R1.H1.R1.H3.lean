import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Once tile 36 occupies 62, tile 54 can occupy neither chair 1 nor chair 6.
Registered fourth-corner split: @sbkoth; centered divisor formulation: @thehalvo. Earlier computational Delacorte work: Pavlovsky. -/
namespace WholeLandmarkOnTheActualGrid3
section
open Finset
open scoped BigOperators
namespace Landmarks
/-- Normalize a high original board and place tile 36 at chair 48 or 62. -/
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
    ∃p, 550468 < score p ∧ fits p ∧ p 31 < p 63 ∧ (p 35=48 ∨ p 35=62)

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

/-- Once tile 36 occupies 62, tile 54 can occupy neither chair 1 nor chair 6. -/
def H3 : Prop :=
  let chairs : Array Nat := #[0x1c180000,0x3c24243c0000,0x183c66663c1800,0x3c664242663c00,0x183c66663c1800,0x187e42c3c3427e18,0x83c66663c1800,0x1866428181426618,0x183c424343423e18,0x1866428181426618,0x183c66663c1800,0x3c42818180810024,0x183c66663c1800,0x1040008081804238,0x3c4281818181423c,0x3c42010101010200,0x183c66663c1800,0x3c0081818181033e,0x183c66663c1800,0x2600810000808020,0x4080808080423c,0x1866428181426618,0x183c66663c1800,0x201000000000000,0x187c42c3c3423e18,0x3c66c38181c3663c,0x2442810000814224,0x6681810000018166,0x3c664242663c00,0x8000000000000000,0x3c664242663c00,0x2681810000818166,0x187e42c3c3427e18,0x3c424242423c00,0x1866428181426618,0x4281000000008040,0x3c100000,0x183c42c3c3423e18,0x187e42c3c3427e18,0x4281000000008040,0x43c000000,0x100000000000000,0xc38000000,0x3c4281818181423c,0x6681810000818166,0x3c664242663c00,0x1c30000000,0x80,0x183c66663c1000,0x3c4081818181023c,0x187e42c3c3427e18,0x3c4281818181423c,0x3c20000000,0x4281000000008142,0x1866428181426618,0x4281000000008142,0x186642c1c1426618,0x183c42c3c3423c18,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x80800000808066,0x6681810000818164]
  let fits (q:Equiv.Perm (Fin 64)) := ∀ i : Fin 64, ((chairs[i.val]?).getD 0).testBit (q i).val = true
  let x (s:Fin 64):ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s:Fin 64):ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let labels (d:ℕ):Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let score (q:Equiv.Perm (Fin 64)):ℤ :=
    (∑ i:Fin 64, (∑ d ∈ Icc 1 32, if i∈labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)*((x (q i))^2+(y (q i))^2))-
    (∑ d ∈ Icc 1 32,(d.totient:ℤ)*((∑ i∈labels d,x (q i))^2+(∑ i∈labels d,y (q i))^2))
  ∀q, fits q → q 31 < q 63 → q 35=62 → 550468 < score q → q 53≠1 ∧ q 53≠6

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
namespace Grid.Sheet
open Grid
abbrev Menu := Cell→List Cell
structure OriginalPost where
  den : Int
  wage : Del8.Wage
  col : Cell→Int
  base : Nat→Int
def fastForcing (P:OriginalPost) (A:Menu) (i s:Cell) : Int :=
  let fixed:=max (quickPay P.den P.wage i s-P.col s) (-1000000000000000)
  ((∑j,ownRent P.den P.wage A P.col j)+(∑u,P.col u))-ownRent P.den P.wage A P.col i+fixed
theorem fastForcing_eq (P:OriginalPost) (A:Menu) (i s:Cell) :
    forcedRentSum P.den P.wage A P.col i s=fastForcing P A i s := by
  let r:=ownRent P.den P.wage A P.col
  let v:=max (quickPay P.den P.wage i s-P.col s) (-1000000000000000)
  have same (j:Cell) : ownRent P.den P.wage (narrowOne A i s) P.col j=
      r j+(if i=j then v-r i else 0) := by
    by_cases h:i=j
    · subst j
      simp only [ite_true,add_sub_cancel]
      simp [ownRent,narrowOne,peak,r,v]
    · simp [ownRent,narrowOne,h,Ne.symm h,r]
  simp only [forcedRentSum,same,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change (∑j,r j)+(v-r i)+(∑u,P.col u)=((∑j,r j)+(∑u,P.col u))-r i+v
  ring
inductive March where
  | dead (i:Cell)
  | mark (cut:Nat→Option Int) (next:March)
  | split (i:Cell) (each:Cell→March)
def checkMarch (P:OriginalPost) (A:Menu) : March→Bool
  | .dead i=>(A i).isEmpty
  | .mark cut next=>checkMarch P (safeSeats A P.den P.wage P.col P.base cut) next
  | .split i each=>(A i).all fun s=>checkMarch P (physicalPin A i s) (each s)
theorem checkMarch_for_board (q:Board) (P:OriginalPost) (hp:0<P.den) (B:Menu)
    (raw:∀d∈Icc 1 32,P.base d≤realBill q (P.wage d) (rows B d) (P.den*weight d))
    (m:March) : ∀ A:Menu, (∀i,q i∈A i)→checkMarch P A m=true→Del8.original q ≤ 550468 := by
  induction m with
  | dead i=>
    intro A fit h
    have ne:=fit i
    have e:A i=[]:=List.isEmpty_iff.mp h
    rw [e] at ne
    exact False.elim (List.not_mem_nil ne)
  | mark cut next ih=>
    intro A fit pass
    by_contra h
    have f:=survivors_cover_original q A B fit P.den hp P.wage P.col P.base raw cut h
    exact h (ih _ f pass)
  | split i each ih=>
    intro A fit h
    have sub:=List.all_eq_true.mp h (q i) (fit i)
    exact ih (q i) _ (physicalPin_fit q A fit i (q i) rfl) sub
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
def allowedOwner (A:Menu) (s i:Cell) : Bool :=
  candidates.all fun j=>decide (j=i ∨ A j≠[s])
def differentOwner (A:Menu) (i t:Cell) : Bool :=
  candidates.any fun j=>decide (j≠i ∧ t∈A j)
def allowedOtherSeats (A:Menu) (i s:Cell) : Bool :=
  (A i).all fun t=>decide (t=s) || differentOwner A i t
def orderedSeat (A:Menu) (O:Cascade) (i s:Cell) : Bool :=
  O.all fun e=>(decide (e.1≠i) || (A e.2).any (fun t=>decide (s<t))) &&
               (decide (e.2≠i) || (A e.1).any (fun t=>decide (t<s)))
def tighten (A:Menu) (O:Cascade) (i:Cell) : List Cell :=
   (A i).filter fun s=>allowedOwner A s i && allowedOtherSeats A i s && orderedSeat A O i s
theorem tighten_original (q:Board) (A:Menu) (O:Cascade) (fit:∀i,q i∈A i) (sorted:∀e∈O,q e.1<q e.2) :
    ∀i,q i∈tighten A O i := by
  intro i
  apply List.mem_filter.mpr
  refine ⟨fit i,?_⟩
  apply Bool.and_eq_true_iff.mpr;constructor
  · apply Bool.and_eq_true_iff.mpr;constructor
    · apply List.all_eq_true.mpr
      intro j _
      apply decide_eq_true
      by_cases h:j=i
      · exact Or.inl h
      · refine Or.inr fun eq=>h (q.injective ?_)
        have t:=fit j
        simpa [eq] using t
    · apply List.all_eq_true.mpr
      intro t _
      by_cases e:t=q i
      · simp [e]
      · simp only [e,decide_false,Bool.false_or]
        obtain ⟨j,h⟩:=q.surjective t
        apply List.any_eq_true.mpr
        exact ⟨j,candid j,decide_eq_true ⟨fun ne=>e (h.symm.trans (congrArg q ne)),h ▸ fit j⟩⟩
  · apply List.all_eq_true.mpr
    intro e he
    have o:=sorted e he
    apply Bool.and_eq_true_iff.mpr;constructor
    · by_cases eq:e.1=i
      · rw [←eq];simp only [ne_self_iff_false,decide_false,Bool.false_or]
        exact List.any_eq_true.mpr ⟨_,fit e.2,decide_eq_true o⟩
      · simp [eq]
    · by_cases eq:e.2=i
      · rw [←eq];simp only [ne_self_iff_false,decide_false,Bool.false_or]
        exact List.any_eq_true.mpr ⟨_,fit e.1,decide_eq_true o⟩
      · simp [eq]
def repeats (O:Cascade) (A:Menu) : Nat→Menu
  | 0=>A
  | n+1=>tighten (repeats O A n) O
theorem repeat_original (q:Board) (A:Menu) (O:Cascade) (fit:∀i,q i∈A i) (sorted:∀e∈O,q e.1<q e.2) (n:Nat) :
    ∀i,q i∈repeats O A n i:=by
  induction n with
  | zero=>exact fit
  | succ n ih=>exact tighten_original q _ O ih sorted
end Entry52
end Grid.Sheet
end
section
namespace Grid.Sheet.Entry52
open Grid
def counter (A:Menu) (O:Cascade) (i s:Cell) (label:Nat) : Bool :=
  let j:Cell:=⟨label%64,by omega⟩
  match label/64 with
  | 0 => decide (j≠i ∧ A j=[s])
  | 1 => decide (j≠s) && candidates.all (fun h=>decide (h=i ∨ j∉A h))
  | 2 => decide ((i,j)∈O) && (A j).all (fun t=>decide (t ≤ s))
  | 3 => decide ((j,i)∈O) && (A j).all (fun t=>decide (s ≤ t))
  | _ => false
theorem feeContradictsNothingPhysical (q:Board) (A:Menu) (O:Cascade) (fit:∀i,q i∈A i) (sorted:∀e∈O,q e.1<q e.2)
    (i:Cell) (label:Nat) : counter A O i (q i) label ≠ true := by
 intro bad
 let j:Cell:=⟨label%64,by omega⟩
 unfold counter at bad
 split at bad
 · obtain ⟨ne,only⟩:=of_decide_eq_true bad
   apply ne;apply q.injective
   have x:=fit j
   simpa [j,only] using x
 · obtain ⟨ne,all⟩:=Bool.and_eq_true_iff.mp bad
   have n:j≠q i:=of_decide_eq_true ne
   obtain ⟨h,hh⟩:=q.surjective j
   have a:=of_decide_eq_true (List.all_eq_true.mp all h (candid h))
   rcases a with eq|no
   · exact n (hh.symm.trans (congrArg q eq))
   · have zh:j∈A h:=by rw [←hh];exact fit h
     exact no zh
 · obtain ⟨e,all⟩:=Bool.and_eq_true_iff.mp bad
   have gt:=sorted (i,j) (of_decide_eq_true e)
   have le:=of_decide_eq_true (List.all_eq_true.mp all (q j) (fit j))
   exact (not_lt_of_ge le) gt
 · obtain ⟨e,all⟩:=Bool.and_eq_true_iff.mp bad
   have gt:=sorted (j,i) (of_decide_eq_true e)
   have le:=of_decide_eq_true (List.all_eq_true.mp all (q j) (fit j))
   exact (not_lt_of_ge le) gt
 · contradiction
def auditMenus (A B:Menu) (O:Cascade) (keys:Cell→Cell→Nat) : Bool :=
 candidates.all fun i=>(A i).all fun s=>decide (s∈B i) || counter A O i s (keys i s)
theorem audit_preserves (q:Board) (A B:Menu) (O:Cascade) (keys:Cell→Cell→Nat)
    (fit:∀i,q i∈A i) (sorted:∀e∈O,q e.1<q e.2) (pass:auditMenus A B O keys=true) :
    ∀i,q i∈B i := by
 intro i
 have h:=List.all_eq_true.mp (List.all_eq_true.mp pass i (candid i)) (q i) (fit i)
 rcases Bool.or_eq_true_iff.mp h with yes|no
 · exact of_decide_eq_true yes
 · exact False.elim (feeContradictsNothingPhysical q A O fit sorted i _ no)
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
def literalOrders:Cascade := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
def extraPhysicalRows:Array (List Cell):=#[[19,20,26,27,28,29,34,35,36,37,43,44],[1,2,5,6,8,15,16,40,47,48,55,57,58,61,62],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[6,15,48,55,57,62],[1,6,8,15,48,55,57,62],[19,20,26,27,28,29,34,35,36,37,43],[1,2,5,6,8,15,16,23,40,47,48,55,57,58,61],[20,26,27,28,29,34,35,36,37,43],[20,26,27,28,29,34,35,36,37,43,44],[2,5,6,8,15,16,23,40,47,48,55,57,58,61,62],[19,20,26,27,28,29,34,35,36,37],[20,26,27,28,29,34,35,36,37],[26,27,28,29,34,35,36,37],[26,27,28,29,34,35,36,37,43],[26,27,28,29,34,35,36,37,43,44],[19,20,26,27,28,29,34,35,36],[20,26,27,28,29,34,35,36],[26,27,28,29,34,35,36],[27,28,29,34,35,36],[27,28,29,34,35,36,37],[27,28,29,34,35,36,37,43],[27,28,29,34,35,36,37,43,44],[19,20,26,27,28,29,34,35],[20,26,27,28,29,34,35],[26,27,28,29,34,35],[28,29,34,35,36,37],[28,29,34,35,36,37,43],[28,29,34,35,36,37,43,44],[19,20,26,27,28,29,34],[20,26,27,28,29,34],[29,34,35,36,37,43],[29,34,35,36,37,43,44],[19,20,26,27,28,29],[34,35,36,37,43,44],[1,2,5,6,8,15,16,40,47,48,55,57,58,61],[1,2,5,6,8,15,16,23,40,47,48,55,57,58],[1,6,8,15,48,55,57]]
def physicalRow (n:Nat):List Cell := if n<379 then numberedRoomRows[n]?.getD [] else extraPhysicalRows[n-379]?.getD []
def entrances:Array (Array Nat):=#[#[379,350,344,341,344,254,344,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,381,254,342,286,382,379,265,254,382,379,371,379,150,381,341,379,329,344,170,254,150,379,383,286,383,278,295,379,0,379,295,47,381],#[384,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,386,265,254,382,386,371,386,150,381,341,386,329,345,170,254,150,386,383,286,383,278,295,386,0,387,295,47,388],#[389,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,390,265,254,382,391,371,391,150,381,341,391,329,345,170,254,150,391,383,286,383,278,295,392,0,393,295,47,388],#[394,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,395,265,254,382,396,371,397,150,381,341,397,329,345,170,254,150,398,383,286,383,278,295,399,0,400,295,47,388],#[401,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,402,265,254,382,403,371,356,150,381,341,357,329,345,170,254,150,404,383,286,383,278,295,405,0,406,295,47,388],#[407,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,408,265,254,382,355,371,356,150,381,341,357,329,345,170,254,150,358,383,286,383,278,295,409,0,410,295,47,388],#[411,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,352,265,254,382,355,371,356,150,381,341,357,329,345,170,254,150,358,383,286,383,278,295,361,0,412,295,47,388],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,380,341,378,341,385,254,342,286,382,352,265,254,382,355,371,356,150,381,341,357,329,345,170,254,150,358,383,286,383,278,295,361,0,362,295,47,388],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,27,341,378,341,20,254,342,286,372,352,265,254,324,355,371,356,150,21,341,357,329,345,170,254,150,358,119,286,119,278,295,361,0,362,295,47,191],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,413,341,378,341,414,254,342,286,377,352,265,254,320,355,371,356,150,385,341,357,329,345,170,254,150,358,415,286,415,278,295,361,0,362,295,47,187],#[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,4,344,312,164,286,344,366,262,136,227,62,341,378,341,51,254,342,286,377,352,265,254,346,355,371,356,150,52,341,357,329,345,170,254,150,358,330,286,372,278,295,361,0,362,295,70,206]]
def entryBook (n:Nat) (i:Cell):List Cell := physicalRow (((entrances[n]?.getD #[])[i.val]?).getD 0)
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
def hasPath (q:Board):Prop:=∃n:Fin 52,∀e∈route n.val,q e.1=e.2
theorem branch_62_8_15_57_32 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=32):hasPath q:=by
 refine ⟨35,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,32)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_47 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=47):hasPath q:=by
 refine ⟨38,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,47)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_59 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=59):hasPath q:=by
 refine ⟨42,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,59)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_16 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=16):hasPath q:=by
 refine ⟨32,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,16)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_31 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=31):hasPath q:=by
 refine ⟨34,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,31)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_40 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=40):hasPath q:=by
 refine ⟨37,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,40)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_49 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=49):hasPath q:=by
 refine ⟨39,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,49)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_61 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=61):hasPath q:=by
 refine ⟨44,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,61)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_58 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=58):hasPath q:=by
 refine ⟨41,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,58)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_39 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=39):hasPath q:=by
 refine ⟨36,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,39)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_54 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=54):hasPath q:=by
 refine ⟨40,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,54)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_2 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=2):hasPath q:=by
 refine ⟨30,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,2)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_60 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=60):hasPath q:=by
 refine ⟨43,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,60)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_5 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=5):hasPath q:=by
 refine ⟨31,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,5)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_57_23 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=57)(h11:q 11=23):hasPath q:=by
 refine ⟨33,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,57),(11,23)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55 | exact h11
theorem branch_62_8_15_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=55):hasPath q:=by
 refine ⟨29,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_6_15_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15)(h55:q 55=1):hasPath q:=by
 refine ⟨17,?_⟩
 change ∀e∈([(35,62),(53,6),(39,15),(55,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=6):hasPath q:=by
 refine ⟨27,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_57_8_15_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=15)(h55:q 55=1):hasPath q:=by
 refine ⟨7,?_⟩
 change ∀e∈([(35,57),(53,8),(39,15),(55,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_57_8_15_62 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=15)(h55:q 55=62):hasPath q:=by
 refine ⟨10,?_⟩
 change ∀e∈([(35,57),(53,8),(39,15),(55,62)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=48):hasPath q:=by
 refine ⟨28,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_6_15_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15)(h55:q 55=55):hasPath q:=by
 refine ⟨20,?_⟩
 change ∀e∈([(35,62),(53,6),(39,15),(55,55)] : List (Cell×Cell)),q e.1=e.2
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
theorem branch_57_8_15_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=15)(h55:q 55=55):hasPath q:=by
 refine ⟨9,?_⟩
 change ∀e∈([(35,57),(53,8),(39,15),(55,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_57_8_15_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=15)(h55:q 55=6):hasPath q:=by
 refine ⟨8,?_⟩
 change ∀e∈([(35,57),(53,8),(39,15),(55,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_6_15_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15)(h55:q 55=48):hasPath q:=by
 refine ⟨19,?_⟩
 change ∀e∈([(35,62),(53,6),(39,15),(55,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_6_15_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15)(h55:q 55=57):hasPath q:=by
 refine ⟨21,?_⟩
 change ∀e∈([(35,62),(53,6),(39,15),(55,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_8_15_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=15)(h55:q 55=1):hasPath q:=by
 refine ⟨26,?_⟩
 change ∀e∈([(35,62),(53,8),(39,15),(55,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_62_6_15_8 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15)(h55:q 55=8):hasPath q:=by
 refine ⟨18,?_⟩
 change ∀e∈([(35,62),(53,6),(39,15),(55,8)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39 | exact h55
theorem branch_57_8_62 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=62):hasPath q:=by
 refine ⟨12,?_⟩
 change ∀e∈([(35,57),(53,8),(39,62)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=48):hasPath q:=by
 refine ⟨45,?_⟩
 change ∀e∈([(35,62),(53,8),(39,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=57):hasPath q:=by
 refine ⟨47,?_⟩
 change ∀e∈([(35,62),(53,8),(39,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_6_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=48):hasPath q:=by
 refine ⟨22,?_⟩
 change ∀e∈([(35,62),(53,6),(39,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_6_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=57):hasPath q:=by
 refine ⟨24,?_⟩
 change ∀e∈([(35,62),(53,6),(39,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_57_8_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=55):hasPath q:=by
 refine ⟨11,?_⟩
 change ∀e∈([(35,57),(53,8),(39,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_57_8_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=6):hasPath q:=by
 refine ⟨6,?_⟩
 change ∀e∈([(35,57),(53,8),(39,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_57_8_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8)(h39:q 39=15):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,57),(53,8),(39,15)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,57),(53,8),(39,15)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals first | exact h35 | exact h53 | exact h39
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 55 u=true → u ∈ ([1,6,55,62]:List Cell)))=true:=by decide +kernel
 have pick:q 55 ∈ ([1,6,55,62]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 55) (List.mem_finRange _))) (nextFits q b ps pre 55)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v
 · exact branch_57_8_15_1 q b h35 h53 h39 v
 · exact branch_57_8_15_6 q b h35 h53 h39 v
 · exact branch_57_8_15_55 q b h35 h53 h39 v
 · exact branch_57_8_15_62 q b h35 h53 h39 v
theorem branch_62_8_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=55):hasPath q:=by
 refine ⟨46,?_⟩
 change ∀e∈([(35,62),(53,8),(39,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_8_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=8)(h39:q 39=6):hasPath q:=by
 refine ⟨25,?_⟩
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
theorem branch_62_6_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=55):hasPath q:=by
 refine ⟨23,?_⟩
 change ∀e∈([(35,62),(53,6),(39,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl
 all_goals first | exact h35 | exact h53 | exact h39
theorem branch_62_6_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6)(h39:q 39=15):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62),(53,6),(39,15)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62),(53,6),(39,15)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals first | exact h35 | exact h53 | exact h39
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 55 u=true → u ∈ ([1,8,48,55,57]:List Cell)))=true:=by decide +kernel
 have pick:q 55 ∈ ([1,8,48,55,57]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 55) (List.mem_finRange _))) (nextFits q b ps pre 55)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v
 · exact branch_62_6_15_1 q b h35 h53 h39 v
 · exact branch_62_6_15_8 q b h35 h53 h39 v
 · exact branch_62_6_15_48 q b h35 h53 h39 v
 · exact branch_62_6_15_55 q b h35 h53 h39 v
 · exact branch_62_6_15_57 q b h35 h53 h39 v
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
theorem branch_62_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=1):hasPath q:=by
 refine ⟨16,?_⟩
 change ∀e∈([(35,62),(53,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=15):hasPath q:=by
 refine ⟨13,?_⟩
 change ∀e∈([(35,57),(53,15)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57_8 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=8):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,57),(53,8)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,57),(53,8)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  all_goals first | exact h35 | exact h53
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 39 u=true → u ∈ ([6,15,55,62]:List Cell)))=true:=by decide +kernel
 have pick:q 39 ∈ ([6,15,55,62]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 39) (List.mem_finRange _))) (nextFits q b ps pre 39)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v
 · exact branch_57_8_6 q b h35 h53 v
 · exact branch_57_8_15 q b h35 h53 v
 · exact branch_57_8_55 q b h35 h53 v
 · exact branch_57_8_62 q b h35 h53 v
theorem branch_57_1 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=1):hasPath q:=by
 refine ⟨4,?_⟩
 change ∀e∈([(35,57),(53,1)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57_62 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=62):hasPath q:=by
 refine ⟨15,?_⟩
 change ∀e∈([(35,57),(53,62)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=55):hasPath q:=by
 refine ⟨50,?_⟩
 change ∀e∈([(35,62),(53,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=6):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,62),(53,6)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,62),(53,6)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  all_goals first | exact h35 | exact h53
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 39 u=true → u ∈ ([15,48,55,57]:List Cell)))=true:=by decide +kernel
 have pick:q 39 ∈ ([15,48,55,57]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 39) (List.mem_finRange _))) (nextFits q b ps pre 39)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v
 · exact branch_62_6_15 q b h35 h53 v
 · exact branch_62_6_48 q b h35 h53 v
 · exact branch_62_6_55 q b h35 h53 v
 · exact branch_62_6_57 q b h35 h53 v
theorem branch_62_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=15):hasPath q:=by
 refine ⟨48,?_⟩
 change ∀e∈([(35,62),(53,15)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=55):hasPath q:=by
 refine ⟨14,?_⟩
 change ∀e∈([(35,57),(53,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57)(h53:q 53=6):hasPath q:=by
 refine ⟨5,?_⟩
 change ∀e∈([(35,57),(53,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=48):hasPath q:=by
 refine ⟨49,?_⟩
 change ∀e∈([(35,62),(53,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_62_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62)(h53:q 53=57):hasPath q:=by
 refine ⟨51,?_⟩
 change ∀e∈([(35,62),(53,57)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl
 all_goals first | exact h35 | exact h53
theorem branch_57 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=57):hasPath q:=by
 let ps:List (Cell×Cell):=[(35,57)]
 have pre:∀e∈ps,q e.1=e.2:=by
  intro e he;change e∈([(35,57)] : List (Cell×Cell)) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  all_goals first | exact h35
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 53 u=true → u ∈ ([1,6,8,15,55,62]:List Cell)))=true:=by decide +kernel
 have pick:q 53 ∈ ([1,6,8,15,55,62]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 53) (List.mem_finRange _))) (nextFits q b ps pre 53)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v|v
 · exact branch_57_1 q b h35 v
 · exact branch_57_6 q b h35 v
 · exact branch_57_8 q b h35 v
 · exact branch_57_15 q b h35 v
 · exact branch_57_55 q b h35 v
 · exact branch_57_62 q b h35 v
theorem branch_62 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=62):hasPath q:=by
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
 · exact branch_62_1 q b h35 v
 · exact branch_62_6 q b h35 v
 · exact branch_62_8 q b h35 v
 · exact branch_62_15 q b h35 v
 · exact branch_62_48 q b h35 v
 · exact branch_62_55 q b h35 v
 · exact branch_62_57 q b h35 v
theorem branch_55 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=55):hasPath q:=by
 refine ⟨3,?_⟩
 change ∀e∈([(35,55)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl
 all_goals first | exact h35
theorem branch_6 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=6):hasPath q:=by
 refine ⟨0,?_⟩
 change ∀e∈([(35,6)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl
 all_goals first | exact h35
theorem branch_15 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=15):hasPath q:=by
 refine ⟨1,?_⟩
 change ∀e∈([(35,15)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl
 all_goals first | exact h35
theorem branch_48 (q:Board)(b:∀i,base i (q i)=true)(h35:q 35=48):hasPath q:=by
 refine ⟨2,?_⟩
 change ∀e∈([(35,48)] : List (Cell×Cell)),q e.1=e.2
 intro e he
 simp only [List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl
 all_goals first | exact h35
theorem branch_root (q:Board)(b:∀i,base i (q i)=true):hasPath q:=by
 let ps:List (Cell×Cell):=[]
 have pre:∀e∈ps,q e.1=e.2:=by
  simp [ps]
 have covers:(List.finRange 64).all (fun u=>decide (nodeAllows ps 35 u=true → u ∈ ([6,15,48,55,57,62]:List Cell)))=true:=by decide +kernel
 have pick:q 35 ∈ ([6,15,48,55,57,62]:List Cell):=(of_decide_eq_true (List.all_eq_true.mp covers (q 35) (List.mem_finRange _))) (nextFits q b ps pre 35)
 simp only [List.mem_cons,List.not_mem_nil,or_false] at pick
 rcases pick with v|v|v|v|v|v
 · exact branch_6 q b  v
 · exact branch_15 q b  v
 · exact branch_48 q b  v
 · exact branch_55 q b  v
 · exact branch_57 q b  v
 · exact branch_62 q b  v
theorem compelsOtherPins (q:Board)(n:Fin 52)(b:∀i,base i (q i)=true)(raw:∀e∈route n.val,q e.1=e.2) : ∀e∈pinsAt n.val,q e.1=e.2:=by
 have check:∀j:Fin 52,(pinsAt j.val).all (fun e=>decide (e∈route j.val) || (List.finRange 64).all (fun v=>decide (physical (route j.val) e.1 v=true → v=e.2)))=true:=by intro j;fin_cases j <;> decide +kernel
 intro e he
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (check n) e he) with h|h
 · exact raw e (of_decide_eq_true h)
 · exact (of_decide_eq_true (List.all_eq_true.mp h (q e.1) (List.mem_finRange _))) (placementRemains q b _ raw _)
theorem fiveLandmarks (q:Board)(b:∀i,base i (q i)=true)(rank:q 31<q 63):∃n:Fin 52,∀i,ranked (pinsAt n.val) i (q i)=true:=by
 obtain ⟨n,h⟩:=branch_root q b
 exact ⟨n,canonicalPairPreserves q b _ (compelsOtherPins q n b h) rank⟩
end ActualEightGridRoomGeometry
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom16
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,134,344,308,164,286,344,367,262,136,227,193,341,378,341,186,254,342,286,377,352,265,254,320,355,371,356,150,187,341,357,329,345,170,254,150,358,1,286,318,278,295,361,0,362,295,201,301]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 4 2 78187493530 #[-512,-256,0,256,512,768,1024,1280,1536,1792,2048] (back s)) | 11 => (pr 4 2 78118934136 #[0,256,512,768,1280,1792,2048,2304,2560] (back s)) | 17 => (pr 4 2 78187095945 #[-768,-512,-256,0,256,512,1024,1280,1536,1792] (back s)) | _ => 0)
  | 9 => 128*Del8.x s+(-128)*Del8.y s
  | 12 => (match i.val with | 11 => (pr 3 0 4345299466 #[0,-1792,-1024,-512,8192] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 36702412879877 #[32768,-4608,0,1792,3072,16384,30976,32512,37120] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 2 0 73740 #[-41728,-35584,-6400,0] (back s)) | _ => (pr 2 2 33856 #[0,4608,8192] (slash s)))
  | 15 => (match i.val with | 14 => (pr 3 0 0x4A8A224962164A #[2048,0,512,3584,4096] ((possible i).idxOf s)) | 44 => (pr 3 0 296696820460 #[1536,-4096,-3584,-512,0,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 3 1 60240834577 #[16384,-8192,-6144,0,2048,6144,8192,14336] (back s)) | 47 => 0 | 63 => (pr 3 1 60240834577 #[8192,-16384,-14336,-8192,-6144,-2048,0,6144] (back s)) | _ => (pr 3 7 18049 #[0,-10240,-6144,-4096,-2048] (back s)))
  | 18 => (match i.val with | 17 => (pr 1 2 870 #[-3072,0] (back s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 58 1 #[-12288,0] (rad s)) | _ => (pr 1 2 6 #[0,6144] (back s)))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 70331482122 #[6144,0,5632] (close s)))
  | 25 => (match i.val with | 49 => 0 | _ => (pr 2 26 65538 #[0,-8192,-4096] (rad s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 3350544 #[0,-262144,-131072,-65536] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 2 1 51201 #[0,-41728,-33536,-7936] (back s)) | _ => (pr 4 0 0x782816405003 #[0,4864,7936,18176,32768,33536,38656,40960,41728] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 2 10 0x4201008000000002004042 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x4202008000000001008042 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 36633427805319 #[6144,-2048,0,5632,6400,14080,14336,20480,22528] ((possible i).idxOf s)) | _ => (pr 4 0 22084841912437 #[-20480,-22528,-14336,-14080,-6400,-6144,-5632,0,2048] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,121344,45824,123904,98816,149504,41216,293376,38912,168704,207104,225792,38912,319744,45824,344576,245248,143104,36352,505600,98304,149504,196608,410112,49152,1743616,55808,338432,115200,89088,143104,1278976,8192,102144,110848,496128,8192,1705984,8192,248064,361472,80384,8192,1818880,45824,285184,110848,255488,8192,1202688,130304,482816,123904,102400,8192,2220288,8192,115200,397056,350720]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,0,486912,388096,388096,486912,716288,0,714496,388096,224256,150528,150528,224256,392704,716288,486912,224256,90112,32768,32768,90112,224256,486912,388096,150528,32768,0,0,32768,150528,388096,388096,150528,32768,0,0,32768,150528,388096,486912,224256,90112,32768,32768,90112,224256,487424,716288,388608,224256,150528,150528,224256,392192,718080,0,716288,486912,388096,388096,486912,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,4096,768,0,512,0,1280,6144,0,3072,2048,4096,2048,19200,2304,17408,13824,0,3584,2048,-3072,0,4608,0,0,0,6144,0]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom16
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room16
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom16:∀ i:Cell,(roomDomain 16 i).all (fun s=>decide (s∈Grid.Sheet.Prices.PhysicalRoom16.possible i))=true:=by decide +kernel
theorem paidRoom16 (q:Board)(fit:∀i,q i∈roomDomain 16 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom16.whole q
 intro i;exact of_decide_eq_true (List.all_eq_true.mp (fitRoom16 i) (q i) (fit i))
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 16 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 16,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom16 q (ActualEightGridRoomGeometry.paidEntry q 16 geometry b pins ord)
end Landmarks.Room16
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom17
def den:Int := 3
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,134,344,310,164,286,344,367,262,136,227,225,341,378,341,221,254,342,286,377,352,265,254,346,355,371,356,150,222,341,357,329,345,170,254,150,358,317,286,1,278,295,361,0,362,295,240,306]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-768)*Del8.x s+(-768)*Del8.y s
  | 6 => (match i.val with | 5 => (pr 3 0 0x2010440000022080628 #[0,-4096,-2048,-633,-512,1024] ((possible i).idxOf s)) | 11 => (pr 3 0 8796145451269 #[0,-8192,-7168,-4506,-4096,1024] ((possible i).idxOf s)) | 17 => (pr 3 0 22063314808837 #[0,-73728,-70143,-57344,-49152,-32768] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-1536,0] s.val) | _ => 0)
  | 8 => (match i.val with | 15 => (pr 3 0 899523163 #[15361,-8192,-6136,0,6144,9216,12289,15360] ((possible i).idxOf s)) | 23 => 1536*Del8.x s+1536*Del8.y s | 31 => (pr 4 0 452452622642 #[6145,-16384,-12288,-6144,-4096,-3071,3072,6144,15360,18432] ((possible i).idxOf s)) | 39 => 3072 | 47 => 0 | 55 => -18432 | 63 => (pr 4 0 578303586835 #[15361,-16384,-12288,-6144,-5888,-3071,3072,6144,6145,14336,18432] ((possible i).idxOf s)) | _ => (pr 3 0 0xD3E428A19400041 #[0,-8192,3072,8192,9216,12288,12289,14336] ((possible i).idxOf s)))
  | 10 => (match i.val with | 9 => (pr 3 0 72079931240274450 #[0,-2048,-1024,-512,-32,8192] ((possible i).idxOf s)) | 19 => (pr 2 0 9456 #[0,-5120,-4917,32768] ((possible i).idxOf s)) | 49 => (pr 3 0 0x8101A000D8406 #[0,-12288,-10240,-8192,-6144,-6030,-5632] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 4 0 0x77587647774321 #[-1792,-22528,-20480,-18432,-16384,-10240,-2685,0,8192] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-3904,0] s.val) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 51264 #[0,16384,23040,24576] (slash s)) | 27 => (pr 2 0 18444 #[0,23040,36864,131072] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 3 0 0x4A868249471649 #[4096,0,8192,10240,12162,12288,16384] ((possible i).idxOf s)) | 44 => (pr 3 0 4638263396 #[2048,-16428,-14336,-12288,0,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 569409361444 #[65536,-30986,-29790,-16384,0,12288,16384,64512,78582,78921] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 442519393602 #[-32768,-103178,-101982,-49152,-22528,-15360,0,6390,6729] ((possible i).idxOf s)) | _ => (pr 3 0 309021329 #[-8192,-4096,0,6483,7680,8192,16384] ((possible i).idxOf s)))
  | 17 => (match i.val with | 50 => (pr 2 3 0x1040401000000000C010108000 #[0,-7680,-7168,-6656] s.val) | _ => 0)
  | 18 => (match i.val with | 17 => (pr 3 0 360989955567698 #[-131072,-65536,-32768,0,10854,11008,24576] ((possible i).idxOf s)) | _ => 0)
  | 19 => (match i.val with | 37 => (pr 2 3 0xE0005000003400240000000000000 #[0,4096,8192,16384] s.val) | 56 => (pr 2 0 2199033872410 #[0,-2048,-768] ((possible i).idxOf s)) | _ => (pr 1 11 12952272896 #[0,4096] s.val))
  | 20 => (match i.val with | 19 => (pr 2 0 597 #[98304,0,73728] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 2 9 #[-16384,0] (back s)) | _ => (pr 1 50 1 #[-8192,0] (rad s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0x7608002756001043501 #[0,-7680,-6144,-5120,-4096,1536,4096,8192,16384] ((possible i).idxOf s)) | _ => (pr 3 0 83316595824263258 #[0,-8192,-4096,-2048,-1536,4096] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,24576] (rad s)) | _ => (pr 1 10 257 #[18432,0] (rad s)))
  | 24 => (match i.val with | 47 => 0 | _ => (pr 1 48 1 #[0,-99] s.val))
  | 25 => (match i.val with | 49 => (pr 4 0 0x77596187773474772 #[-4096,-9444,-6912,-6400,-5120,-4480,-2048,0,5120,8192] ((possible i).idxOf s)) | _ => (pr 3 0 0xAA44959009232A4500 #[8192,-4096,-2048,-867,0,16384] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 4 0 0x7708003867052054601 #[0,-9985,-9984,-8448,-7424,-2048,1024,4096,8192] ((possible i).idxOf s)) | _ => (pr 3 0 0x150C00000859000001048 #[0,-16384,-14080,-13825,-12289,-12288,-6144] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 3280896 #[0,131072,172203,173056] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 293966409 #[201843,0,131072,165376,192627] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x2080802000000000C010204000 #[0,-16384,-14336,-12288] s.val) | _ => (pr 1 3 297 #[0,16384] (back s)))
  | 31 => (match i.val with | 61 => (pr 2 3 0x1F404010C030C03080101F8000 #[-8192,-20480,-18432,0] s.val) | _ => (pr 1 3 297 #[0,24576] (back s)))
  | 32 => (match i.val with | 63 => (pr 4 0 212642076250 #[2048,-37899,-32949,-20928,-20096,-3456,0,16384,28672,78411,83361] ((possible i).idxOf s)) | _ => (pr 4 0 99422323605 #[-73728,-94929,-89979,-27648,-12288,0,2048,8192,21381,26331] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[24534,85974,105174,191958,116694,357254,137430,377844,293358,450035,123606,864146,116694,507647,625793,685052,116694,907609,137430,1122163,718836,429300,109014,1523186,317510,436211,761684,1297436,147414,5230847,167382,1029156,345582,267246,430836,3826943,24534,306414,332526,3638783,24534,5117951,24534,744180,1087445,247254,24534,5456639,137430,843136,324846,764146,24534,3608831,392436,3713279,372468,307158,24534,6671615,24534,327126,1191593,1013994]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[1,1,1460749,1162764,1162764,1458777,1,1,2135551,1162765,673537,451626,451626,672786,1185793,1,1460750,672786,270378,98346,98346,270378,673879,1458775,1162764,451626,98346,42,42,98346,451626,1162764,1162764,451626,98346,42,42,98346,451626,1164300,1457678,672786,270378,98346,98346,270378,672786,1459543,2140843,1176919,672786,451626,451626,672786,1171969,2176855,1,2138625,1462615,1162764,1164301,1458008,1,1]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,768,0,0,-75282,2304,1,2304,-7875,3840,17283,0,46080,1878,-10773,-1536,31590,6144,150528,23040,0,16896,6045,5049,-13057,186027,211059,0,0,0,720]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom17
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room17
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom17:∀ i:Cell,(roomDomain 17 i).all (fun s=>decide (s∈Grid.Sheet.Prices.PhysicalRoom17.possible i))=true:=by decide +kernel
theorem paidRoom17 (q:Board)(fit:∀i,q i∈roomDomain 17 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom17.whole q
 intro i;exact of_decide_eq_true (List.all_eq_true.mp (fitRoom17 i) (q i) (fit i))
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 17 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 17,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom17 q (ActualEightGridRoomGeometry.paidEntry q 17 geometry b pins ord)
end Landmarks.Room17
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
namespace Grid.Sheet.PhysicalEntrance18
open Grid
open Grid.Sheet
def den:Int := 128
def possible (i:Cell): List Cell := (#[[19,20,26,27,28],[18,19,20,21,26,29,34,37,42,43,44,45],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[3,4,9,10,11,12,13,17,22,24,25,30,32,33,38,41,46,50,51,52,53,59,60],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,5,16,23,31,32,39,40,47,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[3,4,5,9,14,23,24,31,39,54,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[9,16,24,32,40,49,54,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[1,2,3,4,5,9,16,23,24,31,32,39,40,47,58,59,60,61],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[5,23,40,47,57,58,61],[2,3,4,5,9,14,23,31,39,47,54],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[11,12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[48,57],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,54,59,60],[2,3,4,5,9,10,13,14,16,17,22,23,24,31,32,39,40,41,46,47,49,50,53,54,58,59,60,61],[2,5,9,14,16,23,40,47,49,54,58,61],[1,2,5,16,40,47,48,55,57,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[63],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[1,2,5,16,23,40,47,48,55,57,58],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[10,11,12,13,17,22,25,30,33,38,41,46,50,51,52,53],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[62],[20,26,27,28,29],[3,4,9,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[15],[26,27,28,29,34],[56],[27,28,29,34,35],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[1,2,5,16,23,40,47,48,55,57,58,61],[10,11,12,13,17,18,21,22,25,30,33,38,41,42,45,46,50,51,52,53],[28,29,34,35,36],[7],[12,18,19,20,21,25,26,29,30,33,34,37,38,42,43,44,45,51,52],[2,3,4,5,9,16,23,24,31,32,39,40,47,54,58,59,60,61],[3,4,9,10,11,12,13,14,17,22,24,25,30,31,32,33,38,39,41,46,49,50,51,52,53,54,59,60],[2,3,4,5,9,14,16,23,24,31,32,39,40,47,49,54,58,59,60,61],[29,34,35,36,37],[6],[3,4,9,10,13,14,17,22,24,31,32,39,41,46,49,50,53,54,59,60],[8],[3,4,9,10,13,14,17,22,24,30,31,32,38,39,41,46,49,50,53,54,59,60],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[34,35,36,37,43],[0],[35,36,37,43,44],[3,4,10,11,12,13,17,22,24,25,30,31,32,33,38,39,41,46,50,51,52,53,59,60],[1,2,5,23,47,55],[2,5,16,23,40,47,48,55,57,58,61]]:Array (List Cell))[i.val]?.getD []
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-32768)*Del8.x s+(-32768)*Del8.y s
  | 6 => (match i.val with  | 5 => (match s.val with  | 41 => -65024  | 53 => -3712  | 13 => 7979  | 17 | 31 | 39 => 65536  | 10 => 81600  | 3 => 131072  | 22 => 139051  | 9 => 163840  | 4 => 196608  | 14 | 25 => 262144  | 11 | 12 | 30 => 524288 | _ => 0)  | 11 => (match s.val with  | 40 => -353280  | 61 => -333056  | 58 => -327552  | 16 => -254976  | 47 => -169365  | 5 | 23 => 20587  | 2 => 94208  | 39 => 131072  | 31 => 262144 | _ => 0)  | 17 => (match s.val with  | 40 => -1490944  | 16 => -1300992  | 24 | 32 => -786432  | 9 => -212992  | 58 => -131072 | _ => 0)  | 23 => (match s.val with  | 57 => -131072 | _ => 0) | _ => 0)
  | 8 => (match i.val with  | 15 => (match s.val with  | 24 => -524288  | 32 => -393216  | 40 => -262144  | 49 => -21653  | 58 => 240491  | 59 => 371563  | 60 => 524288  | 61 => 655360  | 54 => 677099 | _ => -655360)  | 23 => 65536*Del8.x s+65536*Del8.y s  | 31 => (match s.val with  | 2 => -655360  | 16 => -611968  | 5 => -262144  | 40 => -240405  | 48 => -152725  | 57 => 109419  | 23 => 240491  | 58 => 283883  | 47 => 677099  | 55 => 786432 | _ => -786432)  | 39 => 131072  | 47 => 0  | 55 => -786432  | 63 => (match s.val with  | 2 => -655360  | 16 => -633707  | 5 => -283883  | 40 => -262144  | 48 => -174464  | 57 => 87680  | 23 => 218752  | 58 => 262144  | 55 => 786432 | _ => 655360) | _ => (match s.val with  | 9 => -655360  | 4 | 32 => -393216  | 13 | 41 => -131072  | 14 | 49 => 0  | 22 | 50 => 131072  | 31 | 59 => 349824  | 39 | 60 => 480896  | 46 | 53 => 524288  | 54 => 655360 | _ => -524288))
  | 9 => (match i.val with  | 17 => (match s.val with  | 16 => -341525  | 40 => -153664  | 2 | 9 => -54400  | 23 => -32640  | 24 | 31 => -10880  | 32 | 39 => 10880  | 47 => 32640  | 58 | 59 | 60 | 61 => 76160 | _ => -76160)  | 26 => (match s.val with  | 49 => -273920  | 9 | 14 => -54400  | 16 | 23 => -32640  | 40 | 47 => 32640  | 54 => 54400  | 58 | 61 => 76160 | _ => -76160)  | 35 => 76160  | 44 => (match s.val with  | 1 => -76160  | 16 => -32640  | 23 => -30315  | 2 => 7040  | 57 => 76160  | 40 => 111701  | 5 => 131904  | 61 => 246251  | 58 => 257856  | 48 => 273920 | _ => 54400)  | 53 => -76160  | 62 => (match s.val with  | 23 => -30315  | 2 => -14720  | 47 => 32640  | 55 => 54400  | 5 => 131904 | _ => -76160) | _ => (match s.val with  | 10 => -257856  | 22 => -200405  | 3 | 4 => -76160  | 9 | 11 | 12 => -54400  | 24 | 25 | 30 => -10880  | 32 | 33 | 38 => 10880  | 51 | 52 => 54400  | 59 | 60 => 76160 | _ => -273920))
  | 10 => (match i.val with  | 9 => (match s.val with  | 31 => -70528  | 24 => -63232  | 54 => -4992  | 3 | 4 | 32 | 39 | 60 => 0  | 9 | 59 => 57344  | 14 => 262144  | 49 => 491520 | _ => 524288)  | 19 => (match s.val with  | 61 => -453013  | 58 => -381589  | 40 => 1048576 | _ => 0)  | 49 => (match s.val with  | 47 => -629760  | 61 => -529152  | 23 => -467477  | 5 => -419840  | 16 => -407680  | 58 => -320384  | 39 | 54 => -196608  | 31 => -155264  | 60 => -149248  | 2 => -143232  | 24 => -100736  | 9 => -83712  | 40 => -71808  | 4 => -65536 | _ => 0) | _ => 0)
  | 12 => (match i.val with  | 11 => (match s.val with  | 2 => -1041920  | 5 => -951168  | 16 => -867328  | 23 => -802837  | 40 => -774528  | 58 => -491136  | 47 => -353323  | 32 => -262144  | 61 => -95104  | 54 => 262144 | _ => 0)  | 23 => (match s.val with  | 57 => -359979 | _ => 0) | _ => 0)
  | 14 => (match i.val with  | 13 => (match s.val with  | 24 => -5359488  | 60 => -4540288  | 9 => -3648256  | 54 => -2639744  | 3 => -1583872  | 39 => -1001344  | 4 => -895744  | 31 => -542592 | _ => 0)  | 27 => (match s.val with  | 57 => -1623936  | 58 => -1310848  | 48 => -983040  | 61 => -786560  | 55 => 14336  | 47 => 262144  | 5 => 4194304 | _ => 0) | _ => 0)
  | 15 => (match i.val with  | 14 => (match s.val with  | 9 => -229376  | 4 => -204928  | 60 => -196608  | 39 => -180224  | 59 => -174720  | 49 => 0  | 54 | 61 => 10496  | 2 | 40 | 47 => 131072  | 23 => 132053  | 16 => 225280  | 58 => 229376  | 5 | 14 => 294272 | _ => -163968)  | 44 => (match s.val with  | 57 => -480384  | 48 => -318165  | 1 => -196608  | 61 => -22144  | 40 => -16256  | 23 | 47 => 0  | 5 => 16384  | 16 => 98304  | 55 => 131072 | _ => 65536) | _ => 0)
  | 16 => (match i.val with  | 31 => (match s.val with  | 23 => -8026517  | 5 => -7951744  | 47 => -6171947  | 2 => -5516587  | 55 => -5308416  | 16 => -2299840  | 58 => -593707  | 40 => -518933  | 57 => -26283  | 48 => 136832 | _ => -4834432)  | 47 => 0  | 63 => (match s.val with  | 23 => -8077845  | 5 => -8003072  | 47 => -6296939  | 61 => -3080192  | 16 => -2424832  | 58 => -645035  | 40 => -570261  | 57 => -77611  | 48 => 85504 | _ => -5242880) | _ => (match s.val with  | 54 => -1438464  | 61 => -993920  | 16 => -298624  | 60 => -273024  | 59 => -30272  | 24 => 0  | 32 => 262144  | 58 => 394987  | 40 => 469760  | 49 => 700267 | _ => -888448))
  | 17 => (match i.val with  | 33 => (match s.val with  | 46 => -5504 | _ => 0)  | 50 => (match s.val with  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -327680  | 10 => -316800  | 3 | 4 | 9 | 24 | 31 | 32 | 59 => -29184 | _ => 0) | _ => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 196608 | _ => 0))
  | 18 => (match i.val with  | 17 => (match s.val with  | 23 | 31 | 39 | 47 => -4194304  | 61 => -3145728  | 5 => -2097152  | 4 | 60 => -1048576  | 9 => 2097152  | 16 | 40 => 2639360  | 24 | 32 => 3145728 | _ => 0) | _ => 0)
  | 19 => (match i.val with  | 37 => (match s.val with  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => 0  | 10 => 8192  | 11 | 12 | 25 | 33 => 196608  | 30 | 38 => 229376  | 51 | 52 => 245760 | _ => 524288)  | 56 => (match s.val with  | 9 => -192896  | 54 => -127360  | 3 | 4 | 24 | 31 | 32 | 59 => -94592  | 39 | 60 => -61824 | _ => 0) | _ => (match s.val with  | 11 | 25 => -16384  | 30 => -5504  | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 131072 | _ => 0))
  | 20 => (match i.val with  | 19 => (match s.val with  | 40 => -3145728  | 47 => -2097152  | 57 => 0  | 58 | 61 => 819200 | _ => -8388608) | _ => 0)
  | 21 => (match i.val with  | 41 => 0  | 62 => (match s.val with  | 1 => -1572864  | 55 => -1376256 | _ => 0) | _ => (match s.val with  | 9 => -786432  | 54 => -731776  | 14 => -578944  | 5 | 23 => -513408  | 47 => -480640  | 2 => -458752 | _ => 0))
  | 22 => (match i.val with  | 43 => (match s.val with  | 2 | 16 => -393216  | 5 | 40 => -316800  | 23 => -162731  | 9 => -131072  | 61 => -98304  | 3 | 24 => -65536  | 4 | 32 | 58 => 0  | 47 => 65536  | 14 => 196608  | 39 | 54 => 393216 | _ => 262144) | _ => (match s.val with  | 9 => -204800  | 24 => -196608  | 4 => -147456  | 3 => -114688  | 32 => -106496  | 39 | 60 => 65536  | 54 => 131072  | 22 | 46 | 50 | 53 => 262144 | _ => 0))
  | 23 => (match i.val with  | 45 => (match s.val with  | 13 | 22 | 41 | 46 | 50 | 53 => 131072  | 18 => 786432  | 21 | 42 | 45 => 1048576 | _ => 0) | _ => (match s.val with  | 19 | 20 | 26 | 29 | 34 | 37 | 43 | 44 => 0  | 18 | 21 | 42 => 65536  | 45 => 131072 | _ => 786432))
  | 24 => (match i.val with  | 47 => 0 | _ => -2688)
  | 25 => (match i.val with  | 49 => (match s.val with  | 40 => -675499  | 2 => -601984  | 23 => -571029  | 5 => -518272  | 61 => -485504  | 58 => -480640  | 16 => -469760  | 47 => -364160  | 3 => -114688  | 32 | 59 => -101888  | 4 => -69120  | 24 => -67968  | 31 => -24320  | 54 => 131072 | _ => 0) | _ => (match s.val with  | 17 => -130944  | 25 => -82432  | 46 => -78208  | 13 => -72704  | 10 => -59392  | 41 => -54528  | 50 | 53 => -53888  | 11 => -50944  | 33 => -38784  | 38 => -16896  | 51 => -16384  | 9 | 12 | 30 | 52 => 0  | 22 => 19627  | 60 => 524288 | _ => 262144))
  | 26 => (match i.val with  | 51 => (match s.val with  | 2 | 16 => -753664  | 5 => -688128  | 40 => -671744  | 23 => -588203  | 9 => -425472  | 47 => -415104  | 3 | 24 => -359936  | 58 | 61 => -344064  | 4 | 32 => -294400  | 60 => 98304 | _ => 0) | _ => (match s.val with  | 9 => -245760  | 3 | 4 => -237568  | 24 => -202112  | 32 => -172032  | 31 | 59 => -73728  | 14 => -62848  | 39 | 60 => -8192  | 54 => 56832  | 16 | 23 | 40 | 47 | 58 | 61 => 524288 | _ => 0))
  | 27 => (match i.val with  | 53 => 0 | _ => (match s.val with  | 5 => -11534464  | 14 => -10431232  | 23 => -10376576  | 2 => -7056128  | 47 => -4183296  | 9 => -3265920  | 54 => -305664  | 40 => 5242880  | 49 | 58 => 7340032 | _ => 0))
  | 28 => (match i.val with  | 55 => 0 | _ => (match s.val with  | 1 => -16777216  | 5 => -10223616  | 40 => -10063360  | 48 => -9670144  | 57 => -6946688  | 58 => -4470912  | 61 => -604288  | 47 => -294912  | 55 => 0 | _ => -12582912))
  | 29 => (match i.val with  | 57 => (match s.val with  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -655360  | 10 => -644480  | 3 | 4 | 24 | 31 | 32 | 59 => -291328  | 39 | 60 => -258560 | _ => 0) | _ => (match s.val with  | 18 | 21 | 42 | 45 => -65536  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0 | _ => 1048576))
  | 31 => (match i.val with  | 61 => (match s.val with  | 13 | 17 | 22 | 41 | 46 | 50 | 53 => -884736  | 10 => -873856  | 3 | 4 | 24 | 31 | 32 | 59 => -717312  | 39 | 60 => -684544 | _ => 0) | _ => (match s.val with  | 11 | 12 | 25 | 30 | 33 | 38 | 51 | 52 => 0  | 18 | 21 | 42 | 45 => 131072 | _ => 1048576))
  | 32 => (match i.val with  | 63 => (match s.val with  | 57 => -852224  | 48 => -524288  | 58 => -116480  | 40 => 0  | 61 => 1948864  | 16 => 2031616  | 55 => 4587520  | 47 => 5039680  | 23 => 6997632  | 5 => 7325568 | _ => 4194304) | _ => (match s.val with  | 57 => -5376704  | 48 => -5048768  | 58 => -4777856  | 40 => -4524480  | 16 => -2566528  | 47 => 441536  | 2 => 524288  | 23 => 2473152  | 5 => 2801088 | _ => 0))
  | _ => 0
def rent (i:Cell) : Int := (#[941120,3562560,4381760,8084544,4873280,15326912,5758016,16080576,12202176,19261504,5168192,36770880,4873280,21203520,26412992,29179243,4873280,42188843,5758016,44185728,30672960,18384960,4545600,64434133,13536320,19130432,32289941,46854784,6184000,223182848,7035968,38892160,14704320,11361984,18384960,163359104,941120,13033152,14147264,155254784,941120,218365952,941120,31688768,46271872,10443840,941120,232816640,5758016,35695424,13819584,32213568,941120,153900672,16746560,158433280,15832768,12999744,941120,284655616,941120,13851712,50957696,43343573]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,91670784,62387648,49608640,49608640,62256576,0,0,0,49608640,28762112,19375040,19375040,28746048,50066880,0,62387648,28746048,11641792,4301760,4301760,11641792,28819563,62094358,49608640,19375040,4301760,107456,107456,4301760,19375040,49608640,49608640,19375040,4301760,107456,107456,4301760,19375040,49674176,62385558,28746048,11641792,4301760,4301760,11641792,28746048,62157312,91899307,50142571,28746048,19375040,19375040,28746048,49783104,92194176,0,91539328,62551275,49608640,49674176,62283243,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,32768,0,0,-1388757,98304,-65045,-547456,-336405,163840,498645,0,407552,76032,-7372224,-65536,3524096,200320,3047424,983040,0,720896,259456,-512,-368640,7929856,0,0,0,0,2473152]:Array Int)[i]?.getD 0
theorem zeroBill (q : Board) (rs : List Row) (k : Int) (hk:0≤k) : 0≤realBill q (fun _ _=>0) rs k := by
  have h:payRows q (fun _ _=>0) rs=0 := by induction rs with | nil => rfl | cons a rs ih => simpa [payRows] using ih
  rw [realBill,h,add_zero]
  exact mul_nonneg hk (add_nonneg (sq_nonneg _) (sq_nonneg _))
end Grid.Sheet.PhysicalEntrance18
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
namespace Grid.Sheet.PhysicalEntrance18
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
  apply le_trans _ (original_box_paid (rows possible 4) q hf (wage 4) (den*weight 4) 32768 32768)
  decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
open Grid
open Grid.Sheet
theorem bank5 (q:Board) (hf:fits q (rows possible 5)) : (income 5)≤realBill q (wage 5) (rows possible 5) (den*weight 5) := by
  exact zeroBill q (rows possible 5) (den*weight 5) (by decide +kernel)
def ticket6 : SquareBook := (.apart 11 17 16 (.paid 53 1 33 37945 (-14519) #[1042788,912068,508498,236000,94574,84220,204938,456728,839590,617992,345494,204068,193714,314432,566222,949084,818364,676938,666584,787302,1039092,817494,413924,141426,0,-10354,110364,362154,745016,916634,644136,502710,492356,613074,864864,734144,461646,320220,309866,430584,682374,853992,450422,177924,36498,26144,146862,398652,781514,1295448,1073850,932424,922070]) (.paid 3 1 1 59528 (-69120) #[-72704,-126224,-53520]))
theorem bank6 (q:Board) (hf:fits q (rows possible 6)) : (income 6)≤realBill q (wage 6) (rows possible 6) (den*weight 6) := by
  apply book_real _ _ _ q ticket6 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
theorem bank7 (q:Board) (hf:fits q (rows possible 7)) : (income 7)≤realBill q (wage 7) (rows possible 7) (den*weight 7) := by
  apply le_trans _ (original_box_paid (rows possible 7) q hf (wage 7) (den*weight 7) 0 0)
  decide +kernel
def ticket8 : SquareBook := (.apart 23 63 57 (.apart 23 63 48 .empty (.apart 23 31 48 .empty (.paid 101 1 10 (-66616) (-65428) #[2610640,1564224,779952,257824,-2160,0,264304,790752,1579344,2630080,2872568,1826152,1041880,519752,259768,261928,526232,1052680,1841272,2892008,3396640,2350224,1565952,1043824,783840,786000,1050304,1576752,2365344,3416080,4182856,3136440,2352168,1830040,1570056,1572216,1836520,2362968,3151560,4202296,5231216,4184800,3400528,2878400,2618416,2620576,2884880,3411328,4199920,5250656,6541720,5233160,4186744,3402472,2880344,2620360,2622520,2886824,3413272,4201864,5252600,4184368,3137952,2353680,1831552,1571568,1573728,1838032,2364480,3153072,4203808,3397720,2351304,1567032,1044904,784920,787080,1051384,1577832,2366424,3417160,2873216,1826800,1042528,520400,260416,262576,526880,1053328,1841920,2892656,2610856,1564440,780168,258040,-1944,216,264520,790968,1579560,2630296]))) (.apart 23 31 57 .empty (.paid 113 1 82 (-75128) (-63792) #[1003232,760272,779456,1060784,1604256,2409872,3477632,4086176,2794640,1765248,998000,492896,249936,269120,550448,1093920,1899536,2967296,4297200,4643600,4138496,3895536,3914720,3933904,3953088,4234416,4777888,4075712,2784176,1754784,987536,482432,239472,258656,539984,1083456,1889072,2956832,4286736,3322416,2293024,1525776,1020672,777712,796896,1078224,1621696,2427312,3495072,4103616,3336368,2831264,2588304,2607488,2888816,3432288,4237904,5305664,3817056,2525520,1496128,728880,223776,-19184,0,281328,824800,1630416,2698176,4028080,4112336,3082944,2315696,1810592,1567632,1586816,1868144,2411616,3217232,4087920,3058528,2291280,1786176,1543216,1562400,1843728,2387200,3192816,4260576,3820544,2529008,1499616,732368,227264,-15696,3488,284816,828288,1633904,2701664,4031568,5164400,4135008,3367760,2862656,2619696,2638880,2920208,3463680,4269296,3304976,2275584,1508336])))
theorem bank8 (q:Board) (hf:fits q (rows possible 8)) : (income 8)≤realBill q (wage 8) (rows possible 8) (den*weight 8) := by
  apply book_real _ _ _ q ticket8 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
open Grid
open Grid.Sheet
def ticket9 : SquareBook := (.apart 44 17 16 (.apart 44 17 1 (.paid 103 1 84 (-7328) 3508 #[509372,917244,1718332,2912636,4500156,3576052,2804276,2425716,2440372,2848244,3649332,4843636,6431156,7113124,5161700,3603492,2438500,1666724,1288164,1302820,1710692,2511780,3706084,3568412,2403420,1631644,1253084,1267740,1675612,2476700,3671004,5258524,7239260,6348364,4790156,3625164,2853388,2474828,2489484,2897356,3698444,4347204,2788996,1624004,852228,473668,488324,896196,1697284,2891588,4479108,6459844,7928244,6370036,5205044,4433268,4054708,4069364,4477236,5278324,3961004,2402796,1237804,466028,87468,102124,509996,1311084,2505388,4092908,6073644,6329188,5950628,5965284,6373156,6027804,6042460,6450332,5919444,3968020,2409812,1244820,473044,94484,109140,517012,1318100,2512404,4099924,5141900,4370124,3991564,4006220,4414092,5215180,6409484,7997004,6319676,4368252,2810044,1645052,873276,494716]) (.apart 44 62 1 .empty (.paid 39 1 15 (-17966) 10163 #[1209171,1245103,1668085,1310801,1346733,1775881,2321675,1177959,427459,70175,106107,535255,1357619,2573199,2725777,2368493,1611827,861327,504043,539975,969123,1791487,1550849,800349,443065,478997,908145,1730509,2546707,2975855,2342001,1198285,447785,90501,126433,555581,1377945,2316955,1566455]))) (.paid 32 1 5 (-8500) 1020 #[1281352,1691568,2473240,2818176,2420200,1650768,1274552,1291552,1701768,1631728,862296,486080,503080,913296,1236472,467040,90824,107824,518040,1234432,465000,88784,105784,516000,1319432,856176,479960,496960,907176,1710608,1640568,1264352]))
theorem bank9 (q:Board) (hf:fits q (rows possible 9)) : (income 9)≤realBill q (wage 9) (rows possible 9) (den*weight 9) := by
  apply book_real _ _ _ q ticket9 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
def ticket10 : SquareBook := (.apart 19 49 58 (.paid 53 1 7 0 36252 #[727864,334648,203576,334648,727864,1383224,1179648,524288,131072,0,131072,524288,1179648,1238216,582856,189640,58568,189640,582856,1238216,1558928,903568,510352,379280,510352,903568,1558928,2141784,1486424,1093208,962136,1093208,1486424,2141784,2387168,2331424,1938208,1807136,1938208,1921448,1528232,1397160,1528232,1921448,2576808,1848944,1193584,800368,669296,800368,1193584,1848944,1383224]) (.paid 48 1 30 (-3610) 29064 #[1390508,2315232,1988492,1864640,2002932,2141216,1230932,582792,196796,72944,211236,611672,1274252,1150392,764396,640544,778836,1179272,1841852,1515112,1129116,1005264,1143556,1543992,1157988,509848,123852,0,138292,538728,1201308,1863880,1477884,1354032,1492324,1892760,1566020,917880,531884,408032,546324,946760,1347188,699048,313052,189200,327492,727928]))
theorem bank10 (q:Board) (hf:fits q (rows possible 10)) : (income 10)≤realBill q (wage 10) (rows possible 10) (den*weight 10) := by
  apply book_real _ _ _ q ticket10 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
theorem bank11 (q:Board) (hf:fits q (rows possible 11)) : (income 11)≤realBill q (wage 11) (rows possible 11) (den*weight 11) := by
  apply le_trans _ (original_box_paid (rows possible 11) q hf (wage 11) (den*weight 11) 0 0)
  decide +kernel
theorem bank12 (q:Board) (hf:fits q (rows possible 12)) : (income 12)≤realBill q (wage 12) (rows possible 12) (den*weight 12) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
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
theorem bank16 (q:Board) (hf:fits q (rows possible 16)) : (income 16)≤realBill q (wage 16) (rows possible 16) (den*weight 16) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
open Grid
open Grid.Sheet
def ticket17 : SquareBook := (.paid 41 1 15 0 0 #[3407872,3407872,4456448,6553600,9699328,6553600,4456448,3407872,3407872,3407872,1310720,262144,262144,1310720,3407872,6553600,6553600,7602176,9699328,7602176,4456448,2359296,1310720,1310720,2359296,2359296,1310720,1310720,2359296,4456448,7602176,9699328,7602176,6553600,6553600,3407872,1310720,262144,262144,1310720,3407872])
theorem bank17 (q:Board) (hf:fits q (rows possible 17)) : (income 17)≤realBill q (wage 17) (rows possible 17) (den*weight 17) := by
  apply book_real _ _ _ q ticket17 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
theorem bank18 (q:Board) (hf:fits q (rows possible 18)) : (income 18)≤realBill q (wage 18) (rows possible 18) (den*weight 18) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
def ticket19 : SquareBook := (.paid 64 1 17 0 0 #[8552448,7372800,7372800,3833856,1474560,294912,294912,1474560,3833856,7372800,12091392,13271040,15630336,19169280,15630336,10911744,7372800,5013504,3833856,3833856,5013504,2654208,1474560,1474560,2654208,5013504,8552448,13271040,19169280,21528576,19169280,13271040,8552448,5013504,2654208,1474560,1474560,2654208,5013504,3833856,3833856,5013504,7372800,10911744,15630336,19169280,15630336,13271040,12091392,7372800,3833856,1474560,294912,294912,1474560,3833856,7372800,7372800,8552448,10911744,14450688,19169280,14450688,10911744])
theorem bank19 (q:Board) (hf:fits q (rows possible 19)) : (income 19)≤realBill q (wage 19) (rows possible 19) (den*weight 19) := by
  apply book_real _ _ _ q ticket19 _ hf
  apply CyclicSheet.original_paid
  decide +kernel
theorem bank20 (q:Board) (hf:fits q (rows possible 20)) : (income 20)≤realBill q (wage 20) (rows possible 20) (den*weight 20) := by
  apply SmallDonor.approved q _ _ _ _ (by decide +kernel) hf
  decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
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
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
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
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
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
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
open Grid
open Grid.Sheet
theorem salaries : ∀j:Fin 8,paySlice den wage possible rent chair (j.val*8)=true := by
  intro j
  fin_cases j <;> decide +kernel
end Grid.Sheet.PhysicalEntrance18
end
section
open Finset
namespace Grid.Sheet.PhysicalEntrance18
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
end Grid.Sheet.PhysicalEntrance18
end
section
namespace Landmarks.Room18
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom18:∀ i:Cell,(roomDomain 18 i).all (fun s=>decide (s∈Grid.Sheet.PhysicalEntrance18.possible i))=true:=by decide +kernel
theorem paidRoom18 (q:Board)(fit:∀i,q i∈roomDomain 18 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.PhysicalEntrance18.whole q
 intro i;exact of_decide_eq_true (List.all_eq_true.mp (fitRoom18 i) (q i) (fit i))
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 18 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 18,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom18 q (ActualEightGridRoomGeometry.paidEntry q 18 geometry b pins ord)
end Landmarks.Room18
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom19
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,312,164,286,344,372,262,136,227,90,341,378,341,87,254,342,286,377,352,265,254,346,355,371,356,150,88,341,357,329,345,170,254,150,358,317,286,366,278,295,361,0,362,295,106,224]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => 171*Del8.x s+(-256)*Del8.y s
  | 8 => (-171)*Del8.x s+256*Del8.y s
  | 9 => 85*Del8.y s
  | 10 => (match i.val with | 9 => (pr 5 0 0x392B84D112C84F1B424530C7 #[2564,-512,-340,-170,0,2,170,682,856,1198,1536,1710,2048,2390,3076,3244,3246,3416,3586,3758] ((possible i).idxOf s)) | 19 => (pr 3 0 18250 #[1708,-1026,-686,0,3244,3584] ((possible i).idxOf s)) | 49 => (pr 5 0 0xB6C126891E37058A114E8 #[4,-2730,-2390,-2388,-2046,-1878,-1704,-1366,-854,-850,0,516,854,1028,1196,1538,1540,1880] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 1 50 1 #[0,2048] (rad s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 98304 #[0,1536,6144] (slash s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 13574370390 #[4950,-57344,-34986,-31744,-24916,-15700,-10752,-6144,0,6827] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 35207083589 #[-41812,-62464,-54613,-51371,-49152,-43008,-25771,-19627,0] ((possible i).idxOf s)) | _ => (pr 3 2 6423616 #[0,340,1877,3072,5973] (slash s)))
  | 18 => (match i.val with | 17 => (pr 2 0 69001347080 #[0,-65536,-16384,3072] ((possible i).idxOf s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 1 0 1 #[0,-32768] (s.val%8)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 32769 #[0,-12458,-12288] (close s)) | _ => (pr 3 2 0x148000084000800923 #[1024,-4778,-3754,-2900,0,170] (close s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 4367090338 #[-65536,-262144,-131072,-16384,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 2 0 24624 #[0,3072,30720,64512] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 4 0 10319574165 #[-342,-40278,-39082,-20651,-18432,0,8533,10752,17578,32768] ((possible i).idxOf s)) | _ => (pr 4 0 27675211860 #[-3754,-6826,0,2219,6998,12970,29184,31403,49834,51030] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,63575,38912,119552,45824,125952,98217,154796,41216,295596,38912,170752,209152,228352,38912,322393,45824,349272,241154,145152,36352,503041,106496,151552,195329,405161,49152,1743616,55808,345260,115200,89088,145152,1279062,8192,102144,110848,1212416,8192,1705984,8192,251052,367534,82432,8192,1818880,45824,287747,110848,258476,8192,1203369,132352,1240832,125952,106496,8192,2220883,8192,115200,402435,304982]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,711850,483498,386048,386048,511146,0,0,711679,386048,224256,150528,150528,224256,386048,0,486228,224256,90112,32768,32768,90112,224256,481620,386048,150528,32768,0,0,32768,150528,387584,386390,150869,32768,0,0,32768,150528,386219,486229,224256,90112,32768,32768,90112,224256,482645,0,393046,224256,150528,150528,224256,386219,713044,0,718847,487425,386049,386049,484353,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,0,683,5124,1280,14848,0,13824,0,-47446,2048,6912,2304,17408,7680,0,0,2048,0,0,4608,79872,0,0,0,10752]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom19
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room19
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom19:∀ i:Cell,roomDomain 19 i=Grid.Sheet.Prices.PhysicalRoom19.possible i:=fun _=>rfl
theorem paidRoom19 (q:Board)(fit:∀i,q i∈roomDomain 19 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom19.whole q
 intro i;rw [←fitRoom19 i];exact fit i
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 19 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 19,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom19 q (ActualEightGridRoomGeometry.paidEntry q 19 geometry b pins ord)
end Landmarks.Room19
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
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom20
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,310,164,286,344,367,262,136,227,89,341,378,341,85,254,342,286,377,352,265,254,346,355,371,356,150,86,341,357,329,345,170,254,150,358,317,286,370,278,295,361,0,362,295,105,223]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (-512)*Del8.x s+(-512)*Del8.y s
  | 10 => (match i.val with | 9 => (pr 3 0 441112480274624 #[0,-3072,-1024,1024,2048,8192] ((possible i).idxOf s)) | 19 => (pr 3 0 83784 #[0,-1024,2048,4096,5120,6144] ((possible i).idxOf s)) | 49 => (pr 3 0 0xA14ABE00E6A04 #[0,-4096,-2048,-1024,1024,2048,3072,8192] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 2 0 281116777 #[0,-8192,-7168,-6144] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-8192,0] s.val) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 3 2 155289673 #[-33280,0,2048,5120,11264] (slash s)) | 27 => (pr 3 0 606750636 #[-51712,-47104,-33280,-3072,0,8192,65536] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (pr 2 0 558412901568 #[0,-1024,4096,5120] ((possible i).idxOf s)) | 44 => (pr 3 0 6611032259 #[0,-7168,-6144,-2048,-1024,1024,2048] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 662903939380 #[27648,-23552,-17408,-5120,-4096,-3072,0,7168,22528,28672,32768] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 590901044499 #[-19456,-52224,-46080,-33792,-31744,-28672,-20480,-6144,-1024,0] ((possible i).idxOf s)) | _ => (pr 4 0 375851996209 #[-17408,-28672,-21504,-20480,-14336,-8192,-5120,-2048,0] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 4 0 0x345192A2A197803456 #[-76800,-107520,-104448,-58368,-43008,-30720,-21504,-12288,-6144,0,3072] ((possible i).idxOf s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 3 0 18129 #[0,-172032,-122880,-49152,-8192] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 0 2 #[0,-12288] s.val) | _ => (pr 2 2 8796898344962 #[0,-12288,-6144,-1024] (close s)))
  | 22 => (match i.val with | 43 => (pr 3 0 0xD978A6DB06C4D9 #[-2048,-2560,-1024,0,1024,3072,4096] ((possible i).idxOf s)) | _ => (pr 3 0 4686874483754496 #[0,-3072,-1024,-512,4096,8192] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 3 11 0xD2200880500080400052200024 #[6144,-2048,0,2048,5632] s.val))
  | 25 => (match i.val with | 49 => (pr 4 0 0x87194116773251771 #[-3072,-8192,-7168,-6144,-5120,-2048,-1024,0,2048,4096] ((possible i).idxOf s)) | _ => (pr 3 0 0xBBFDA0FC0FC6DB9680 #[0,-16384,-13312,-11264,-8192,-7168,-6144,-2048] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 3 0 0xDA7416DB0232D8 #[-3072,-2048,-1024,0,3072,4096] ((possible i).idxOf s)) | _ => (pr 3 0 0xDC7511686DBB5875BAD8 #[3072,-3072,-1024,0,2048,8192] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 4 0 9243963303187 #[-69120,-294912,-276480,-225792,-179712,-161280,-115200,-18432,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 4 0 636214612839 #[-187392,-199680,-76800,-73728,-65536,-32768,-12288,-6144,-2048,0] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 2 3 0x20808020000100008020208004 #[0,-7168,-4096] s.val) | _ => (pr 2 10 0xC30341800000000200C083 #[0,-3072,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[0,-2048,4096] (rad s)) | _ => (pr 3 0 0x9005849204C890 #[6144,-1536,0,2048,10240] ((possible i).idxOf s)))
  | 32 => (match i.val with | 63 => (pr 4 0 211129292455 #[-4096,-30720,-27648,-26624,-23552,-12288,-1024,0,8192,19456,22528] ((possible i).idxOf s)) | _ => (pr 4 0 79197063525 #[0,-7168,-4096,11264,16384,19456,23552,31744,43008,46080] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8192,28672,35072,62464,38912,119552,45824,130048,97792,151552,41216,285952,38912,170752,209152,223232,38912,322816,45824,346112,241152,145152,36352,500992,100352,151552,195584,366336,49152,1743616,55808,369664,115200,89088,145152,1278720,8192,102144,110848,1211392,8192,1705984,8192,247552,360960,80384,8192,1818880,45824,279552,110848,253952,8192,1202944,132352,1234688,125952,102400,8192,2220288,8192,113152,398080,317440]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,716800,485376,386048,386048,486400,0,0,719872,387072,224256,150528,150528,224256,391168,0,486400,224256,90112,32768,32768,90112,224256,485376,386048,150528,32768,0,0,32768,150528,386048,386048,150528,32768,0,0,32768,150528,386048,486400,224256,90112,32768,32768,90112,224256,485376,721920,393216,224256,150528,150528,224256,386048,0,0,711680,487424,386048,386048,485376,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,0,768,4096,1280,-1536,0,5120,0,-21504,2048,6912,2304,17408,7680,0,3584,2048,-9216,0,4608,0,0,0,4096,19456]:Array Int)[i]?.getD 0
end PhysicalRoom20
end Grid.Sheet.Prices
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20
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
end Grid.Sheet.Prices.PhysicalRoom20
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
open Grid AffinePanel
def pool:Array Nat:=#[1,2,4,8,16,24,32,36,40,64,128,256,258,260,512,520,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x20418,0x22000,0x22400,0x22418,0x22618,0x240000,0x400000,0x420000,0x800000,0x800002,0x800004,0x800022,0x1000000,0x1000020,0x1000200,0x1000208,0x1c180000,0x3c100000,0x80000000,0x80000004,0x80000010,0x80000018,0x100000000,0x100000008,0x101020418,0x101020608,0x101020610,0x101020618,0x180000000,0x181000200,0x43c000000,0xc38000000,0x1c30000000,0x3c20000000,0x8000000000,0x8080000000,0x8080000008,0x8080000010,0x8080000018,0x8100000000,0x8100000018,0x8180000000,0x8180000018,0x10000000000,0x10000000004,0x10000010000,0x10000800000,0x10000800004,0x10000800020,0x10000800024,0x10000810004,0x20000000000,0x40000022000,0x83c00000000,0x182424180000,0x183800000000,0x1c24243c0000,0x200000000000,0x240000240000,0x3c24243c0000,0x400000000000,0x400000002000,0x400000020000,0x400000022000,0x800000000000,0x800000000020,0x800000800002,0x800000800022,0x800000800024,0x800000800026,0x808080000038,0x1000000000000,0x2000000000000,0x4000000000000,0x4000000002000,0x4000000402000,0x4420000422400,0x8004242001000,0x8004242001800,0x8044242241800,0x8244242241000,0x8244242241800,0x83c66663c1800,0xc000040403000,0x10000000000000,0x18004242001000,0x18004242001800,0x18004242023800,0x18004242241800,0x18044242023800,0x18044242241000,0x18044242241800,0x18186666181800,0x181c66663c1800,0x18244242241000,0x18244242241800,0x18386666181800,0x183c66663c1000,0x183c66663c1800,0x18404242003800,0x18404242021800,0x18404242023800,0x1c424242423c00,0x20000000000000,0x20000000020000,0x20000000400000,0x20020000000000,0x20020000020000,0x20020000022000,0x20020000022400,0x20020000400000,0x20400000000000,0x20400000002000,0x20400000022000,0x20420000002000,0x20420000020000,0x20420000022000,0x20420000022400,0x20420000402000,0x20420000422400,0x24020000422400,0x24420000020400,0x24420000022400,0x24420000422400,0x24660000662400,0x28424242023c00,0x30424202020c00,0x38024242023c00,0x38404242003800,0x38404242023800,0x38424242003800,0x38424242021800,0x38424242023400,0x38424242023800,0x38424242023c00,0x38424242423c00,0x38664242663c00,0x3c024242423c00,0x3c264242663c00,0x3c424242021c00,0x3c424242023c00,0x3c424242423c00,0x3c464242663c00,0x3c664242663c00,0x40000000000000,0x40000000000200,0x40000100000008,0x40008080402000,0x40800000000000,0x4080808080423c,0x80000000000000,0x100000000000000,0x200000000000000,0x200000000000020,0x200000000000024,0x200010000000020,0x200010000000024,0x200010000800020,0x200010000800024,0x200800000800024,0x200810000800024,0x200810000810004,0x200810000810020,0x200810000810024,0x201000000000000,0x400000000000000,0x400000000010004,0x400000000010106,0x402000000000000,0x402010100000000,0x600000000000000,0x600000000010004,0x600810000810024,0x601810000810024,0x601810000810126,0x800000000000000,0x800000000000218,0x800000001000200,0x800000001000218,0x800000100000000,0x800000180000010,0x800000181000018,0x800008000000000,0x800008080000018,0x800008100000000,0x800008101000018,0x800008180000010,0x800008180000018,0x800008180000038,0x800008181000000,0x800008181000018,0x800008181000020,0x800008181000038,0x80000818100003c,0x800010100000000,0xc00010100000000,0xc02000100000000,0xc02010100000000,0x1000000000000000,0x1000000001000218,0x1000008081000238,0x1000008081004238,0x1000008180000018,0x1000008181000018,0x1000008181000218,0x103c42c343423c08,0x103c42c3c3423018,0x103c42c3c3423c18,0x1040008081804238,0x1040008181000218,0x1040008181402218,0x1064428181422418,0x1064428181422618,0x1800000000000218,0x1800000001000200,0x1800000001000218,0x1800000101000218,0x1800000180000018,0x1800000181000018,0x1800000181000218,0x1800008080000018,0x1800008081000018,0x180000808100003c,0x1800008180000000,0x1800008180000018,0x180000818000003c,0x1800008181000000,0x1800008181000018,0x180000818100003c,0x1800008181000208,0x1800008181000210,0x1800008181000218,0x1800008181402218,0x181c40c3c3023018,0x1824428101422408,0x1824428181422418,0x1824428181422618,0x183842c343423c08,0x183842c3c3423018,0x183842c3c3423c18,0x183c02c343423c08,0x183c02c3c3423018,0x183c02c3c3423c18,0x183c424343423c08,0x183c424343423e18,0x183c4243c3423018,0x183c4243c3423c18,0x183c42c343423c00,0x183c42c343423c08,0x183c42c3c3423008,0x183c42c3c3423010,0x183c42c3c3423018,0x183c42c3c3423c08,0x183c42c3c3423c10,0x183c42c3c3423c18,0x183c42c3c3423e18,0x1840000181000218,0x1840000181402218,0x1840008181000018,0x184000818100001c,0x184000818100003c,0x1840008181000208,0x1840008181000210,0x1840008181000218,0x1840008181402018,0x1840008181402208,0x1840008181402210,0x1840008181402218,0x184001818180001c,0x184001818180003c,0x1844408181420218,0x1844408181424218,0x1860428181402218,0x1860428181422418,0x1860428181422618,0x1864028181422418,0x1864028181422618,0x1864420181422418,0x1864420181422618,0x1864428181400000,0x1864428181422408,0x1864428181422410,0x1864428181422418,0x1864428181422608,0x1864428181422610,0x1864428181422618,0x1866428181426618,0x186642c1c1426618,0x187c42c3c3423e18,0x187e42c3c3427e18,0x1c40008181800238,0x1c40008181810238,0x1c40018180810024,0x1c4001818180003c,0x1c4001818180023c,0x1c4001818181003c,0x1c4001818181023c,0x2000000000000000,0x2000000000800000,0x2000000000800002,0x2000800000000000,0x2000800000800002,0x2000810000810124,0x2200000000000000,0x2200000000000020,0x2200000000800020,0x2200010000000020,0x2200010000800020,0x2200800000800020,0x2200800000810106,0x2200810000810000,0x2200810000810020,0x2200810000810124,0x2400000000000000,0x2400800000810106,0x2442810000814224,0x2600000000000000,0x2600800000810006,0x2600800000810106,0x2600810000800020,0x2601810000010126,0x2601810000810124,0x2601810000810126,0x3000000000000000,0x3440008181810238,0x3440818180810024,0x344081818181023c,0x3840008181810238,0x3840008181814238,0x3840808181000038,0x384080818100003c,0x3840818180810024,0x3840818181000038,0x384081818100003c,0x384081818100023c,0x384081818180003c,0x384081818181023c,0x384081818181423c,0x3c00008081800230,0x3c00008181810238,0x3c00818180810024,0x3c0081818180003c,0x3c0081818180023c,0x3c0081818181023c,0x3c0081818181033e,0x3c40000181810238,0x3c40008181800228,0x3c40008181800238,0x3c40008181810038,0x3c40008181810218,0x3c40008181810228,0x3c40008181810230,0x3c40008181810238,0x3c40008181814238,0x3c4080818180003c,0x3c4080818180023c,0x3c4080818181003c,0x3c4080818181023c,0x3c40810180810024,0x3c4081018181023c,0x3c40818180810004,0x3c40818180810020,0x3c40818180810024,0x3c4081818100003c,0x3c4081818100023c,0x3c4081818180002c,0x3c4081818180003c,0x3c4081818180022c,0x3c4081818180023c,0x3c4081818181003c,0x3c4081818181021c,0x3c4081818181022c,0x3c40818181810234,0x3c40818181810238,0x3c4081818181023c,0x3c40818181814238,0x3c4081818181423c,0x3c42010101010200,0x3c42818180810024,0x3c4281818181423c,0x3c66c38181c3663c,0x4000000000000000,0x8000000000000000]
def patterns:Array Nat:=#[0x3004fa4e00130dafa56c6412389198c8c75050dcdb40918d95c350a18cc628ca464fa63579b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0x5a005484e00130dafa56c641238922488c75050dcdb40920d95c350a2492428ca46548925a9b72a6d0597e32802f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0x5807d3a4e00130da40569001238012308475050dcda01020d95c350a2311828ca1013a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807cf64e00130c829568e41238011f88475050dcda01020d95c350a0489428ca0b4f655581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa387d484e00130dafa56c641238b0a488475050dcda01b08d95c350a2492428ca4654892581b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0x5807d3a4e00130da29568e41238012308475050dcda01020d95c350a2311828ca0b53a8c581972a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de95181a26852369349a27,0xa516a2a4e001321f3456c781238c6a488c75050dd4d44c40d95c350a2492428ca47949315b9b72a6d05afe3d122f1ddfc3da99d888526e5dc2652a19e644a4191a26852369349a27,0x22804fa4e00130dafa56c6412389218c8c75050dcdb40920d95c350a18cc628ca464fa63579b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0xa79722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca4794931619c32a6f062fe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d444e00130dafa56be812387da408475050dcda017d8d95c350a2412028ca3e94490581b72a6d05af1f41d2f135f405a01d82a522fa9c26522b945dc12131a02e52369349a27,0x5807d464e00130dafa56be812387da448475050dcda017d8d95c350a2452228ca3e94691581b72a6d05af1f41d2f135f43aa01d82a522fa9c26522b945dc61131a03452369349a27,0x5807d284e00130d629568e41238012308467050dcca01020d95c350a2311828ca0b5288c581972a6505af1ba1d2f1358c03a01a02a522fa9c26522b9441c60119a03252329349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4181a26852369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4191a26852369349a27,0xa50822a4e00130db3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e554a4181a26852369349a27,0x5807d3a4e00130daf956be41238022308475050dcda01010d95c350a2311828ca3e53a8c581b72a6d05af1ec1d2f135f203a01d82a522fa9c26522b945da60129a03252369349a27,0x57804fa4e00130dafa56c6412389218c8c75050dcdb40920d95c350a18cc628ca464fa63241b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0x5807d3a4e00130dacf56b3c1238012308475050dcda01020d95c350a2311828ca33d3a8c581b72a6d05af1ba1d2f1345203a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d484e00130dafa56c641238b0a488475050dcda01b08d95c350a2492428ca4654892581b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0x5807d364e00130c829568e41238012308475050dcd801020d95c350a2311828ca0b5368c581932a1105af1ba1d2f1358c03a01d42a522fa9c26522b9441c601199c3252361349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1b72a6d05afd1b122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3da99d82a526e5a42652a19e644a4181a26852369349a27,0xa007d484e00130dafa56c6412388d2488475050dcda018d0d95c350a2492428ca4654892031b72a6d05af232802f135f43d579d82a522faa426522b945dc62131a03452369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0x5807d304e00130c829568e41238011fc8475050dcda01020d95c350a2209428ca0b53088581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa716a264e001321f3256c701238c52480875050dd4d44c50d95c350a2492428ca471492f5d1b72a6d05afe39102f1ddf83ba99d888526e5d42652c09e640a4181a26452369349a27,0x5a005484e00130dafa56c6412389e2488c75050dcdb40920d95c350a2492428ca46548925a9b72a6d0597e32802f135f43d609d82a526d2a426522b945dc62131a03452369349a27,0xa716a2a4e001321f3456c781238c6a4b1a75050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1de4a3da99d888526e5dc2652c09e644a4191a26852369349a27,0x5807d3a4e00130daf756bdc12387c2308475050dcda017c0d95c350a2311828ca3dd3a8c581b72a6d05af0461d2f135ee05a01d82a522fa9c26522b945d860079a03452369349a27,0x5807d3a4e00130dace56b381238012308475050dcda01158d95c350a2311828ca3393a8c581b72a6d05af1ba1d2f1345a05a01d82a522fa9c26522b9441c60119a03452369349a27,0x5807d3a4e00130da29568b41238012308475050dcda01020d95c350a2311828ca0e53a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130da2d568e81238012308475050dcda01020d95c350a2311828ca0e93a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1b72a6d05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa487d484e00130db0256c781238c1a488675050dcda01c10d95c350a2492428ca4794902599b72a6d0597e3c852f1cdfc3da99d82a526d2a42652a19e5de6a181a03652369349a27,0x2b88a2a4e001321f3456c7812389fa488c75050dd4c209f0d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3d609d888526e4e82652a01e644a4191a26852369349a27,0x5807d384e00130c829568e41238012088475050dcda01020d95c350a22d0c28ca0b5388b581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa716a2a4e001321f3456c781238c6a4b1a75050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1dc3c3da99d888526e5dc2652c09e644a4191a26852369349a27,0xa50822a4e00130db3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0xa716a2a4e001321f0356bf81238b724adc75050dd4d44b70d95c350a2492428ca3f949025d1b72a6d05afdfd122f1dd4e3da99d888526e5a82652b59e5fea4191a20652369349a27,0x5807d3a4e00130dad556b541238012308475050dcda01658d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9459260131a03452369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1c32a6d05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa50822a4e00130db3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0x5807d2e4e00130c829568e41238010588475050dcda01020d95c350a21c9428ca0b52e87581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0x5a0062a4e001321f3456c7812389ea488c75050dd4c579e0d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3d609d82a526e4e42652a01e644a4191a26852369349a27,0xa716a0c4e00132092956c781238c6a3b1a75050dd3f44c68d95c350a2391c28ca4793d285d1b72a6d05afe3d052f1dcc03da99d888526e5dc2652c09e6449e191a25252369349a27,0x5807cdc4e00130c829568e41238011f88475050dcda01020d95c350a14c9428ca0b4dc18581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa716a284e001321d3356c741238c5a480675050dd4d44c58d95c350a2492428ca47549305d1b72a6d05afe3b112f1ddfa3ca99d888526e5d82652c09e642a4189a26652369349a27,0x23805484e00130dafa56c6412389e2488c75050dcdb40920d95c350a2492428ca4654892241b72a6d0597e32802f135f43d579d82a526d2a426522b945dc62131a03452369349a27,0xa387d484e00130dafa56c641238b0a488475050dcda01b08d95c350a2492428ca4654892589b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0xa516a2a4e001321f3456c781238c3a488c75050dd4d44c28d95c350a2492428ca47949315b9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1cdfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0xa487d484e00130db0256c781238c1a488675050dcda01c10d95c350a2492428ca4794902599b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de6a181a03652369349a27,0xa716a2a4e001321f3456c781238c6a4ab475050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c6a489275050dd4d44c40d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652a19e644a4191a26852369349a27,0x5807d384e00130c829568e41238012088475050dcda01020d95c350a22d1628ca0b5388b581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de6a181a25c52369349a27,0x5807d3a4e00130dad556b541238012308475050dcda016b8d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f135aa05a01d82a522fa9c26522b9459260131a03452369349a27,0xa416a2a4e001321f3456c781238be2484275050dd4d44bd8d95c350a2492428ca47949315b1b72a6d05afe3d122f1ddfc3da99d884526dddc2652a19e644a4191a26852369349a27,0x5807cfa4e00130dafa56c6412388d98c8475050dcda018d8d95c350a18cc628ca464fa63581b72a6d05af2327e2f135f43da01d82a522faa426522b945dc62131a03452369349a27,0x5a005464e00130dafa56c641238922448c75050dcdb40920d95c350a2452228ca46546915a9b72a6d0597e321d2f135f43d5e1d82a526caa426522b945dc61131a03452369349a27,0xa387d484e00130dafa56c641238b02488475050dcda01b00d95c350a2492428ca4654892011b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0xa716a2a4e001321f3456c781238c6a486875050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c6a489275050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0x5807d3a4e00130dad256b481238012308475050dcda01658d95c350a2311828ca3493a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9441c60119a03452369349a27,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0xac1722a4e001322b3656cd41238c94e31a78050dd4d59c90d95c350a4e22c28ca4d5493862a9b2aa6abd4b27375d9e66aacab1e6de79c8649ce79c89e66b0b9a9a67079531e4a427,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de6a181a26852369349a27,0x5807d3a4e00130dacf56b3c1238012308475050dcda01148d95c350a2311828ca33d3a8c581b72a6d05af1ba1d2f1340803a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130da29568e41238012308475050dcda01020d95c350a2311828ca0b53a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de6a181a03652369349a27,0xa79722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca4794931621c32a6f5f2fe4f125d9de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d3a4e00130da41569041238012308475050dcda01158d95c350a2311828ca1053a8c581b72a6d05af1ba1d2f1358c05a01d82a522fa9c26522b9441c60119a03452369349a27,0xa5081484e00130db0256c781238c3a488c75050dcdb42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0x5807d3a4e00130da39568cc1238012308475050dcda01020d95c350a2311828ca0cd3a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130dafa56be812387da308475050dcda017d8d95c350a2311828ca3e93a8c581b72a6d05af1ee1d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27,0xa71722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca47949315d1c32a6f062fe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d54c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1c32a1c05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa700a2a4e001321f3456c781238c724b1875050dd4c01c70d95c350a2492428ca47949315c9c32a6f05afe4f122f1de4c5da99d888526e5e1c052c01e644a4191a26852369349a27,0x5807d3a4e00130daf956be4123801a308475050dcda01010d95c350a2311828ca3e53a8c581b72a6d05af1ec1d2f135f204a01d82a522fa9c26522b945da60129a03252369349a27,0xa5081484e00130db0256bf81238b6a488c75050dcdb42b60d95c350a2492428ca3f948a75a9b72a6d05afdfc852f1cdfc3da99d82a526e0b82652a19e5dea4181a20652369349a27,0xa51622a4e001321f3456c781238c3a488c75050dd4c01c28d95c350a2492428ca47949315b9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c71050dd4b42c28d95c350a2492428ca47949315a9b72a6d05afe3d122f141fc3da99c82a4f6e2a4264fa19d244a41819a684f369349a27,0x5807d3a4e00130dad556b541238152308475050dcda016c0d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f135aa05a01d82a522fa9c26522b9459260131a03452369349a27,0xa716a2a4e001321f3456c781238c6a488c75050dd4d44c40d95c350a2492428ca47949315b9b72a6d05afe3d122f1ddfc3da99d888526e5dc2652a19e644a4191a26852369349a27,0x5807cf44e00130c829568e41238011f88475050dcda01020d95c350a0589428ca0b4f454581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0x5807d344e00130c829568e41238010488475050dcda01020d95c350a2291428ca0b5348a581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0x5807d3a4e00130da29568e41238012308475050dcda01020d95c350a2311828ca0b53a8c581972a6505af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130da29568f81238012308475050dcda01020d95c350a2311828ca0f93a8c581b72a6d05af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0xa5005484e00130db0256c781238c3a488c75050dcdb41c28d95c350a2492428ca47949025a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5de6a181a03652369349a27,0x5807d384e00130c829568e41238010408475050dcda01020d95c350a22d1628ca0b5388b581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03052369349a27,0x5807d464e00130dafa56c6412388da448475050dcda018d8d95c350a2452228ca4654691581b72a6d05af2321d2f135f43da01d82a522f8b826522b945dc61131a03452369349a27,0x5807d384e00130c829568e412380120c8475050dcda01020d95c350a22d1628ca0b5388b581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa79722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca4794931619c32a6f5f2fe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0xa71722a4e001321f3456c781238c7a4b1a75050dd4d54c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0xa70062a4e001321f3456c781238c7a4b1a75050dd4cc2c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa4805484e00130dafa56c641238c12488675050dcda1fb20d95c350a2492428ca4654892599b72a6d0597e32802f135f43da99d82a526d2a42652a1945dc62131a03452369349a27,0xa79722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca47949315d1c32a6f062fe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d3a4e00130dad256b481238012308475050dcda01650d95c350a2311828ca3493a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9441c60119a03452369349a27,0xa716a2a4e001321f3456c781238c6a495675050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3d002f1cdfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0x5807d364e001302229568e41238012308475050dcd801020d95c350a2311828ca0b5368c581932a6405af1ba1d2f1358c03a01d42a522fa9c26522b9441c601199c3252361349a27,0xa79722a4e001321f3456c781238b424ace75050dd4d4cb40d95c350a2492428ca47949315e1c32a6f0617e4f122f1de4c5da31d888526cd7dc052b11e644a4191a26852369349a27,0x5a0822a4e001321f3456c7812389ea488c75050dd4c209e0d95c350a2492428ca47949312b9b72a6d05afe3d122f1ddfc3d609d82a526e4e42652a01e644a4191a26852369349a27,0xa5081484e00130db0256c781238c3a488c75050dd2742c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0xa50822a4e00132033456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e644a4181a26852369349a27,0x5807d3a4e00130dacc56b301238012308475050dcda011c8d95c350a2311828ca3313a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9459260131a03452369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1b72a6d05afe3d122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa596a2a4e001321f3456c781238bd2482a75050dd4d44bc8d95c350a2492428ca47949315b1b72a6d05afe3d122f1ddfc3da99d884526ddc82652a19e644a4191a26852369349a27,0xa487d484e00130dafa56c641238b22488675050dcda01b20d95c350a2492428ca4654892599b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0xa5081484e00130db3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0x5807d484e00130dafa56c6412388da488475050dcda018d8d95c350a2492428ca4654892581b72a6d05af232802f135f43da01d82a522faa426522b945dc62131a03452369349a27,0xa487d484e00130dafa56c641238b1a480475050dcda01b18d95c350a2492428ca4654892591b72a6d05af232802f135f43da31d82a522faa42652a1945dc62131a03452369349a27,0x5807d344e00130c829568e41238012088475050dcda01020d95c350a2282428ca0b5348a581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa5081484e00130daa856c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0x5807d3a4e00130dafa56be81238152308475050dcda017d8d95c350a2311828ca3e93a8c581b72a6d05af19a1d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27,0xa7169cc4e00131c8eb56ba01238aea498c75050dd4d44ae8d95c350a2492428ca3a148ea5d1b72a6d05afdd0e52f1ddc63da99d888526056c2652ae1e5d2a4191a1d652369349a27,0x5807d3a4e00130c829568e41238012308475050dcda01020d95c350a2311828ca0b53a8c581972a6505af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130dad556b541238012308475050dcda01658d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f135a205a01d82a522fa9c26522b9459260131a03452369349a27,0x5807d3a4e00130dad256b481238012308475050dcda01158d95c350a2311828ca3493a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9441c60119a03452369349a27,0x5807d3a4e00130daf156bc412381ca308475050dcda01010d95c350a2311828ca3c53a8c581b72a6d05af1e01d2f135e205a01d82a522fa9c26522b945dc60131a03452369349a27,0x57804fa4e00130dafa56c6412389218c8c75050dcdb40920d95c350a18cc628ca464fa63229b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0xa716a124e001320f2b56c781238c6a3f1a75050dd4344c68d95c350a23d1e28ca479412a5d1b72a6d05afe3d082f1dca63da99d888526e5dc2652c09e644a0191a25652369349a27,0xa716a2a4e001321f3456c781238c6a4b1a75050dd4d44c68d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0x5807d3a4e00130dafa56be81238152308475050dcda017d8d95c350a2311828ca3e93a8c581b72a6d05af0581d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d54c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d44c28d95c350a2492428ca47949315b9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4191a26852369349a27,0x5807d3a4e00130c829568e412380120c8475050dcda01020d95c350a2311828ca0b53a8c581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03052369349a27,0xa487d484e00130db0256c781238b2a488675050dcda01b20d95c350a2492428ca4794902599b72a6d05af23c852f1cdfc3da31d82a522faa42652a19e5de6a181a03652369349a27,0xa69662a4e001321f3456c781238c4a480c75050dd4d44c48d95c350a2492428ca47949315c1b72a6d05afe3d122f1ddfc3da99d888526e5d02652bf9e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d54c78d95c350a2492428ca47949315d1c32a6f05afe4f122f1de4c58a99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d464e00130dafa56be812387da448475050dcda017d8d95c350a2452228ca3e94691581b72a6d05af1f41d2f135f43da01d82a522fa9c26522b945dc61131a03452369349a27,0x5807d3a4e00130dad556b541238012308475050dcda01658d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f1359605a01d82a522fa9c26522b9459260079a03452369349a27,0x5807d2c4e00130c829568e412380114c8475050dcda01020d95c350a2110828ca0b52c84581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130c829568e412380120c8475050dcda01020d95c350a2311828ca0b53a8c581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0x5807d3a4e00130daf456bd01238152308475050dcda017a8d95c350a2311828ca3d13a8c581b72a6d05af05a1d2f135e805a01d82a522fa9c26522b945dc60131a03452369349a27,0x5807d3a4e00130daf456bd0123816a308475050dcda01010d95c350a2311828ca3d13a8c581b72a6d05af1e61d2f135e805a01d82a522fa9c26522b945dc60131a03452369349a27,0x5807d3a4e00130dafa56be812387da308475050dcda017d8d95c350a2311828ca3e93a8c581b72a6d05af1f41d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27,0x5807d284e00130ca29568e41238012308467050dcca01020d95c350a2311828ca0b5288c581af2a6505af1ba1d2f1358c03a01a02a522fa9c26522b9441c60119a03252329349a27,0x5807d284e00130ca29568e41238012308467050dcca01020d95c350a2311828ca0b5288c581972a6b05af1ba1d2f1358c03a01a02a522fa9c26522b9441c60119a03252329349a27,0x69722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca47949315d1c32a6f062fe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d3a4e00130dad256b481238012308475050dcda01698d95c350a2311828ca3493a8c581b72a6d05af1ba1d2f1344605a01d82a522fa9c26522b9458e60079a03452369349a27,0x5807d3a4e00130da3f568fc1238012308475050dcda01148d95c350a2311828ca0fd3a8c581b72a6d05af1ba1d2f1358c05a01d82a522fa9c26522b9441c60119a03452369349a27,0xa716a2a4e001321f3456c781238c6a489275050dd4d44c40d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc26529d9e644a4191a26852369349a27,0x5807d3a4e00130dad256b481238012308475050dcda01118d95c350a2311828ca3493a8c581b72a6d05af1ba1d2f135a205a01d82a522fa9c26522b9458e60079a03452369349a27,0xa716a2a4e001321f3456c781238b3a497875050dd4d44b38d95c350a2492428ca47949315d1b72a6d0597e3d122f1ddfc3da31d888526cd782652b11e644a4191a26852369349a27,0x5807d3a4e00130dacc56b301238012308475050dcda01658d95c350a2311828ca3313a8c581b72a6d05af1ba1d2f1347205a01d82a522fa9c26522b9459260131a03452369349a27,0x5807d3a4e00130dad556b541238012308475050dcda016b8d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f135a205a01d82a522fa9c26522b9459260131a03452369349a27,0xa5081484e00130db0256c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0xa96a2a4e001321f3456c781238bd2484275050dd4d44bc8d95c350a2492428ca47949315b1b72a6d05afe3d122f1ddfc3da99d884526ddc82652a19e644a4191a26852369349a27,0xa29722a4e001321f3456c781238c7a4b1a75050dd4d51c78d95c350a2492428ca47949312f1c32a6f5f2fe4f12579de4c5da81d888526e5e1c052c09e644a4191a26852369349a27,0xa5082264e001321f3256c701238c32488c75050dd4d42c20d95c350a2492428ca471492f5a9b72a6d05afe39102f1ddf83ba99d82a526e5c42652a19e640a4021a26452369349a27,0xa50822a4e001321f3456c781238c3a488c75050dd4d44c28d95c350a2492428ca47949315a9b72a6d05afe3d122f1ddfc3da99d82a526e5c82652a19e644a4191a26852369349a27,0x5807cf84e00130c829568e41238011f88475050dcda01020d95c350a1589428ca0b4f856581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0x5807d3a4e00130dad556b541238012308475050dcda01040d95c350a2311828ca3553a8c581b72a6d05af1ba1d2f135a205a01d82a522fa9c26522b9459260131a03452369349a27,0xa716a2a4e001321f3456c781238c6a489275050dd4d44c40d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652c09e644a4191a26852369349a27,0xa596a2a4e001321f3456c781238bd2484275050dd4d44bc8d95c350a2492428ca47949310a9b72a6d05afe3d122f1ddfc3da99d884526ddc82652a19e644a4191a26852369349a27,0x5a004fa4e00130dafa56c6412389218c8c75050dcdb40920d95c350a18cc628ca464fa635a9b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0x5807d3a4e00130dad456b501238012308475050dcda016b0d95c350a2311828ca3513a8c581b72a6d05af1ba1d2f1340604a01d82a522fa9c26522b9459060129a03252369349a27,0xa716a1a4e00132152d56c5c1238bf2487275050dd4d44bf0d95c350a2492428ca45d492c5d1b72a6d05afe2f0c2f1dde42ca99d888526e5c02652be9e630a4191a25a52369349a27,0x5807d324e00130c829568e41238012048475050dcda01020d95c350a2242c28ca0b53289581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a02052369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d12f2a6d05afe4f122f1de4c3da99d888526e5e1c052c09e644a4191a26852369349a27,0xa716e2a4e001321f3456c781238c7a4b1a75050dd4c0bc78d95c350a2492428ca47949315d1c32a6f00afe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0xa716a2a4e001321f3456c781238c7a4b1a75050dd4d44c78d95c350a2492428ca47949315d1b72a6d05afe3d122f1de4c3da99d888526e5e1be52c09e644a4191a26852369349a27,0xa79722a4e001321f3456c781238c7a4b1a75050dd4d55c78d95c350a2492428ca4794931619c32a6f5eafe4f122f1de4c5da99d888526e5e1c052c09e644a4191a26852369349a27,0x5807d3a4e00130dad056b40123814a308475050dcda01010d95c350a2311828ca3413a8c581b72a6d05af1ba1d2f135a005a01d82a522fa9c26522b9459260131a03452369349a27,0x5807d3a4e00130dafa56be81238152308475050dcda017d8d95c350a2311828ca3e93a8c581b72a6d05af1ee1d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27,0xa5081f44e00130db3456c781238c3a488c75050dd4d42c28d95c350a2492428ca47949315a9b72a6d05afe3c852f1cdfc3da99d82a526e2a42652a19e5dea4181a26852369349a27,0xa716a2a4e001321f3456c781238c6a488c75050dd4d44c40d95c350a2492428ca47949315d1b72a6d05afe3d122f1ddfc3da99d888526e5dc2652a19e644a4191a26852369349a27,0x5807d3a4e00130dae256b881238632308475050dcda01010d95c350a2311828ca3893a8c581b72a6d05af1c21d2f135c405a01d82a522fa9c26522b945bc60131a03452369349a27,0x57804fa4e00130dafa56c6412389218c8c75050dcdb40920d95c350a18cc628ca464fa63039b72a6d0597e327e2f135f43d5e1d82a526caa426522b945dc62131a03452369349a27,0x5807d3a4e00130dad556b5412386ea308475050dcda01010d95c350a2311828ca3553a8c581b72a6d05af1a41d2f135aa05a01d82a522fa9c26522b9459260131a03452369349a27,0x5807d464e00130dafa56be812387da448475050dcda017d8d95c350a2452228ca3e94691581b72a6d05af1f41d2f135f405a01d82a522fa9c26522b945dc61131a03452369349a27,0x5807d3a4e00130c829568e41238012308475050dcda01020d95c350a2311828ca0b53a8c581972a6405af1ba1d2f1358c03a01d82a522fa9c26522b9441c60119a03252369349a27,0xa5005484e00130dafa56c641238c2a488c75050dcdb41b30d95c350a2492428ca46548925a9b72a6d0597e32802f135f43da99d82a526d2a42652a1945dc62131a03452369349a27,0x5807d464e00130dafa56c6412388da448475050dcda018d8d95c350a2452228ca4654691581b72a6d05af2321d2f135f43da01d82a522faa426522b945dc61131a03452369349a27,0xa716a2a4e001321f3156c641238c42489275050dd4d44070d95c350a2492428ca46549315d1b72a6d05afe33122f1ddf43da99d888526e5cc2652c09e63ea4179a26252369349a27,0x5807d3a4e00130dafa56be81238122308475050dcda01010d95c350a2311828ca3e93a8c581b72a6d05af1ee1d2f135f405a01d82a522fa9c26522b945dc60131a03452369349a27]
def allowedBits (h:Nat)(i:Cell):Nat:=pool[(((patterns[h]?.getD 0) >>> (9*i.val))%512)]?.getD 0
def scope (h:Nat)(i:Cell):List Cell:=(List.finRange 64).filter fun s=>(allowedBits h i).testBit s.val
theorem trueDividend (q:Board)(n d:Nat)(hd:d∈Icc 1 32)(fit:∀i,q i∈scope n i)(bill:Int)(tree:Gate)
 (rc:valid (wage d) (den*weight d) bill tree (rows (scope n) d)=true):
 bill ≤ realBill q (wage d) (rows possible d) (den*weight d):=by
 rw [bill_ignores_passbook q possible (scope n) den wage d hd]
 exact AffinePanel.paid q (wage d) (den*weight d) bill tree (rows (scope n) d) (rowsFit q (scope n) fit d) rc
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
open Grid
namespace ChairMenus
abbrev M:=Cell → Cell → Bool
def lives (q:Board)(A:M):Prop:=∀i,A i (q i)=true
def listed (n:Nat):M:=fun i s=>(allowedBits n i).testBit s.val
theorem numberedScope (q:Board)(n:Nat):lives q (listed n) ↔ ∀ i,q i∈scope n i:=by
 constructor
 · intro h i;exact List.mem_filter.mpr ⟨List.mem_finRange _,h i⟩
 · intro h i;exact (List.mem_filter.mp (h i)).2
def rowWindow (A:M)(i:Cell)(mask:Nat)(side:Bool):M:=fun j t=>
 A j t && (decide (j≠i) || decide (mask.testBit t.val=side))
theorem livesWindow (q:Board)(A:M)(fit:lives q A)(i:Cell)(mask:Nat)(side:Bool)
 (inWindow:mask.testBit (q i).val = side):lives q (rowWindow A i mask side):=by
 intro j
 by_cases e:j=i
 · subst j;simp [rowWindow,fit i,inWindow]
 · simp [rowWindow,fit j,e]
def forceSeat (A:M)(i s:Cell):M:=fun j t=> A j t && decide ((j=i) ↔ (t=s))
theorem actuallyForced (q:Board)(A:M)(fit:lives q A)(i s:Cell)(owns:q i=s):lives q (forceSeat A i s):=by
 intro j
 have e:(j=i) ↔ (q j=s):=⟨fun h=>h ▸ owns,fun h=>q.injective (h.trans owns.symm)⟩
 simp [forceSeat,fit j,e]
def mandatory (A:M)(i s:Cell):Bool:=
 ((List.finRange 64).all fun t=> !(A i t) || decide (t=s)) ||
 ((List.finRange 64).all fun j=> !(A j s) || decide (j=i))
theorem mustOwn (q:Board)(A:M)(fit:lives q A)(i s:Cell)(tested:mandatory A i s=true):q i=s:=by
 obtain h|h:=Bool.or_eq_true_iff.mp tested
 · have r:=List.all_eq_true.mp h (q i) (List.mem_finRange _)
   simpa [fit i] using r
 · obtain ⟨j,hj⟩:=q.surjective s
   have r:=List.all_eq_true.mp h j (List.mem_finRange _)
   have inside:A j s=true:=hj ▸ fit j
   have eq:j=i:=by simpa [inside] using r
   exact eq ▸ hj
def weaken (A B:M):Bool:=(List.finRange 64).all fun i=>(List.finRange 64).all fun s=> !(A i s) || B i s
theorem less (q:Board)(A B:M)(fit:lives q A)(leq:weaken A B=true):lives q B:=by
 intro i
 have t:=List.all_eq_true.mp (List.all_eq_true.mp leq i (List.mem_finRange _)) (q i) (List.mem_finRange _)
 simpa [fit i] using t
def route (B:M):List (Cell × Cell) → M → Bool
 | [],A=>weaken A B
 | (i,s)::rest,A=>mandatory A i s && route B rest (forceSeat A i s)
theorem sound (q:Board)(B:M)(xs:List (Cell × Cell)):∀A:M,lives q A → route B xs A=true → lives q B:=by
 induction xs with
 | nil=>intro A fit ok;exact less q A B fit ok
 | cons z zs ih=>
   obtain ⟨i,s⟩:=z
   intro A fit ok
   obtain ⟨must,next⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (actuallyForced q A fit i s (mustOwn q A fit i s must)) next
def vacantRow (i:Cell):M:=fun j _=>decide (j≠i)
def vacantSeat (s:Cell):M:=fun _ t=>decide (t≠s)
theorem noEmptyRow (q:Board)(i:Cell)(h:lives q (vacantRow i)):False:=by simpa [vacantRow] using h i
theorem noEmptySeat (q:Board)(s:Cell)(h:lives q (vacantSeat s)):False:=by
 obtain ⟨i,hi⟩:=q.surjective s
 simpa [vacantSeat,hi] using h i
end ChairMenus
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.PackedOwnership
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
def result (q:Board):Goal→Prop
 | .next n=>ChairMenus.lives q (ChairMenus.listed n)
 | .empty _=>False
def terminal:Goal→M→Bool
 | .empty i,A=>decide (A i=0)
 | .next n,A=>(List.finRange 64).all fun i=>decide ((A i &&& allowedBits n i) = A i)
theorem finish (q:Board)(goal:Goal)(A:M)(fit:fits q A)(ok:terminal goal A=true):result q goal:=by
 cases goal with
 | empty i=>
   have x:=fit i
   rw [of_decide_eq_true ok] at x
   simp at x
 | next n=>
   intro i
   have h:=of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange i))
   have v:=congrArg (fun m:Nat=>m.testBit (q i).val) h
   change (A i &&& allowedBits n i).testBit (q i).val=(A i).testBit (q i).val at v
   change (allowedBits n i).testBit (q i).val = true
   simpa only [Nat.testBit_and,fit i,Bool.true_and] using v
def check (g:Goal):List (Cell × Cell)→M→Bool
 | [],A=>terminal g A
 | (i,s)::ops,A=>sole A i s && check g ops (pin A i s)
theorem replay (q:Board)(g:Goal)(ops:List (Cell × Cell)):∀A:M, fits q A → check g ops A=true → result q g:=by
 induction ops with
 | nil=>intro A fit ok;exact finish q g A fit ok
 | cons z zs ih=>
   obtain ⟨i,s⟩:=z
   intro A fit ok
   obtain ⟨h,next⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (pinned q A fit i s (forced q A fit i s h)) next
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.PackedOwnership
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ChairProgram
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
def goodEnd (known:List Nat):PackedOwnership.Goal → Bool
 | .empty _=>true
 | .next n=>known.contains n
def excluded (q:Board)(done:List Nat):Prop:=∀n∈done,¬ ChairMenus.lives q (ChairMenus.listed n)
theorem impossible (q:Board)(done:List Nat)(ruled:excluded q done)(g:PackedOwnership.Goal)(good:goodEnd done g=true):¬PackedOwnership.result q g:=by
 cases g with
 | empty _=>exact id
 | next n=>exact ruled n (List.contains_iff_mem.mp good)
structure Fork where
 room:Nat
 tile:Cell
 exits:List Exit
def complete (f:Fork):Bool:=(List.finRange 64).all fun s=>
 !(allowedBits f.room f.tile).testBit s.val || f.exits.any fun e=>meets e.pick s
def feeSteps (f:Fork):Bool:=f.exits.all fun e=>
 PackedOwnership.check e.toGoal e.forced (cropped (allowedBits f.room) f.tile e.pick)
def allowedEnds (done:List Nat)(f:Fork):Bool:=f.exits.all fun e=>goodEnd done e.toGoal
theorem soundFork (q:Board)(done:List Nat)(ruled:excluded q done)(f:Fork)
 (covered:complete f=true)(reach:feeSteps f=true)(finish:allowedEnds done f=true):
 ¬ChairMenus.lives q (ChairMenus.listed f.room):=by
 intro fit
 have seat:=(List.all_eq_true.mp covered (q f.tile) (List.mem_finRange _))
 have lives:(allowedBits f.room f.tile).testBit (q f.tile).val=true:=fit f.tile
 have side:f.exits.any (fun e=>meets e.pick (q f.tile))=true:=by simpa only [lives,Bool.not_true,Bool.false_or] using seat
 obtain ⟨exit,mem,selected⟩:=List.any_eq_true.mp side
 have toPlace:=PackedOwnership.replay q exit.toGoal exit.forced _ (livesCrop q (allowedBits f.room) fit f.tile exit.pick selected) (List.all_eq_true.mp reach exit mem)
 exact impossible q done ruled exit.toGoal (List.all_eq_true.mp finish exit mem) toPlace
inductive Step where
 | fork (f:Fork)
 | sweep (old fresh:Nat)
def parent:Step→Nat
 | .fork f=>f.room
 | .sweep n _=>n
def gate (known:List Nat)(sweeps:List (Nat × Nat)):Step→Bool
 | .fork f=>complete f && feeSteps f && allowedEnds known f
 | .sweep n m=>sweeps.contains (n,m) && known.contains m
def usable (q:Board)(sweeps:List (Nat × Nat)):Prop:=
 ∀n m,(n,m)∈sweeps → ChairMenus.lives q (ChairMenus.listed n) → ChairMenus.lives q (ChairMenus.listed m)
theorem accepts (q:Board)(done:List Nat)(ruled:excluded q done)(sw:List (Nat × Nat))(refresh:usable q sw)(x:Step)
 (valid:gate done sw x=true):excluded q (parent x::done):=by
 intro n hn
 rcases List.mem_cons.mp hn with e|tail
 · subst n
   cases x with
   | fork f=>
     obtain ⟨both,c⟩:=Bool.and_eq_true_iff.mp valid
     obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp both
     exact soundFork q done ruled f a b c
   | sweep a b=>
     obtain ⟨pair,target⟩:=Bool.and_eq_true_iff.mp valid
     intro fit
     exact ruled b (List.contains_iff_mem.mp target) (refresh a b (List.contains_iff_mem.mp pair) fit)
 · exact ruled n tail
def verify (sw:List (Nat × Nat))(wanted:Nat):List Step→List Nat→Bool
 | [],known=>known.contains wanted
 | s::ss,known=>gate known sw s && verify sw wanted ss (parent s::known)
theorem soundProgram (q:Board)(sw:List (Nat × Nat))(refresh:usable q sw)(wanted:Nat)(ss:List Step):
 ∀known:List Nat,excluded q known→verify sw wanted ss known=true→¬ChairMenus.lives q (ChairMenus.listed wanted):=by
 induction ss with
 | nil=>intro known ruled ok;exact ruled wanted (List.contains_iff_mem.mp ok)
 | cons x xs ih=>
   intro known ruled ok
   obtain ⟨h,next⟩:=Bool.and_eq_true_iff.mp ok
   exact ih _ (accepts q known ruled sw refresh x h) next
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ChairProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ChairProgram
open Grid
def roll:List Step → List Nat → List Nat
 | [],known=>known
 | x::xs,known=>roll xs (parent x::known)
def honest (sw:List (Nat × Nat)):List Step → List Nat → Bool
 | [],_=>true
 | x::xs,known=>gate known sw x && honest sw xs (parent x::known)
theorem integrate (q:Board)(sw:List (Nat × Nat))(refresh:usable q sw)(xs:List Step):
 ∀known:List Nat,excluded q known → honest sw xs known=true → excluded q (roll xs known):=by
 induction xs with
 | nil=>intro known ruled _;exact ruled
 | cons s ss ih=>
   intro known ruled valid
   obtain ⟨this,next⟩:=Bool.and_eq_true_iff.mp valid
   exact ih _ (accepts q known ruled sw refresh s this) next
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ChairProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open ChairProgram
def seed:List Nat:=[0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]
def transitions:List (Nat × Nat):=[(68,73),(92,177),(131,112)]
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part0:List Step:=[(.fork ⟨18,31,[⟨(.window 0x24 true),[],(.next 173)⟩,⟨(.window 0x10000800000 true),[],(.next 124)⟩,⟨(.window 0x10000800024 false),[],(.empty 31)⟩]⟩),(.fork ⟨160,63,[⟨(.window 0x20 true),[(63,5),(31,57)],(.next 0)⟩,⟨(.window 0x10000800000 true),[(31,57)],(.next 8)⟩,⟨(.window 0x10000800020 false),[(63,57)],(.next 18)⟩]⟩),(.fork ⟨1,24,[⟨(.window 0x400000 true),[(24,22)],(.next 62)⟩,⟨(.window 0x400000 false),[(24,53)],(.next 160)⟩]⟩),(.fork ⟨28,19,[⟨(.window 0x200000000000000 true),[(19,57)],(.next 50)⟩,⟨(.window 0x200000000000000 false),[(19,58)],(.next 1)⟩]⟩),(.fork ⟨177,44,[⟨(.window 0x800000 true),[(44,23)],(.next 99)⟩,⟨(.window 0x800000 false),[(44,61),(11,47)],(.next 28)⟩]⟩),(.sweep 92 177)]
theorem advance0 (q:Board)(refresh:usable q transitions)(ready:excluded q seed):excluded q [92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part0 seed ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part1:List Step:=[(.fork ⟨156,38,[⟨(.window 0x2000 true),[(38,13)],(.next 3)⟩,⟨(.window 0x20000 true),[(38,17)],(.next 88)⟩,⟨(.window 0x400000000000 true),[(38,46)],(.next 48)⟩,⟨(.window 0x400000022000 false),[],(.empty 38)⟩]⟩),(.fork ⟨26,50,[⟨(.window 0x20000 true),[(50,17)],(.next 45)⟩,⟨(.window 0x20000 false),[(50,53)],(.next 156)⟩]⟩),(.fork ⟨57,37,[⟨(.window 0x2000 true),[(37,13)],(.next 116)⟩,⟨(.window 0x20000 true),[(37,17)],(.next 163)⟩,⟨(.window 0x20400000000000 true),[],(.next 37)⟩,⟨(.window 0x20400000022000 false),[(37,41)],(.next 26)⟩]⟩),(.fork ⟨95,50,[⟨(.window 0x2000 true),[(50,13)],(.next 89)⟩,⟨(.window 0x2000 false),[],(.next 57)⟩]⟩),(.fork ⟨137,5,[⟨(.window 0x22000 true),[],(.next 130)⟩,⟨(.window 0x22000 false),[(5,10)],(.next 95)⟩]⟩),(.fork ⟨176,50,[⟨(.window 0x400 true),[(50,10)],(.next 93)⟩,⟨(.window 0x400000000000 true),[(50,46)],(.next 136)⟩,⟨(.window 0x400000000400 false),[],(.next 137)⟩]⟩)]
theorem advance1 (q:Board)(refresh:usable q transitions)(ready:excluded q [92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part1 [92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part2:List Step:=[(.fork ⟨120,28,[⟨(.window 0x800 true),[(28,11)],(.next 21)⟩,⟨(.window 0x800 false),[],(.next 176)⟩]⟩),(.fork ⟨90,57,[⟨(.window 0x800 true),[(57,11)],(.next 104)⟩,⟨(.window 0x10000000000000 true),[(57,52)],(.next 12)⟩,⟨(.window 0x10000000000800 false),[],(.next 120)⟩]⟩),(.fork ⟨5,28,[⟨(.window 0x10000000000000 true),[(28,52)],(.next 142)⟩,⟨(.window 0x10000000000000 false),[],(.next 90)⟩]⟩),(.fork ⟨71,30,[⟨(.window 0x10000000000000 true),[(30,52)],(.next 141)⟩,⟨(.window 0x10000000000000 false),[],(.next 5)⟩]⟩),(.fork ⟨91,54,[⟨(.window 0x100000000 true),[(54,32)],(.next 32)⟩,⟨(.window 0x100000000 false),[(54,39)],(.next 71)⟩]⟩),(.fork ⟨2,56,[⟨(.window 0x100000000 true),[(56,32)],(.next 33)⟩,⟨(.window 0x8000000000 true),[(56,39)],(.next 76)⟩,⟨(.window 0x8100000000 false),[(56,31)],(.next 91)⟩]⟩),(.fork ⟨74,43,[⟨(.window 0x80000000 true),[(43,31)],(.next 145)⟩,⟨(.window 0x80000000 false),[(43,4),(20,3)],(.next 2)⟩]⟩)]
theorem advance2 (q:Board)(refresh:usable q transitions)(ready:excluded q [176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part2 [176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def threeBlock0:List Step:=[(.fork ⟨122,21,[⟨(.window 0x10 true),[(21,4),(20,3),(43,31)],(.next 70)⟩,⟨(.window 0x80000000 true),[(21,31),(43,4),(20,3)],(.next 19)⟩,⟨(.window 0x100000000 true),[(21,32)],(.next 31)⟩,⟨(.window 0x180000010 false),[(21,59)],(.next 74)⟩]⟩),(.fork ⟨66,43,[⟨(.window 0x800000100000000 true),[],(.next 101)⟩,⟨(.window 0x800000100000000 false),[],(.next 122)⟩]⟩)]
theorem advanceThreeA (q:Board)(refresh:usable q transitions)(ready:excluded q [74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 exact integrate q transitions refresh threeBlock0 [74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def threeBlock1:List Step:=[(.fork ⟨41,7,[⟨(.window 0x208 true),[],(.next 135)⟩,⟨(.window 0x208 false),[(7,24),(9,9)],(.next 66)⟩]⟩),(.fork ⟨121,21,[⟨(.window 0x8000000000 true),[(21,39)],(.next 149)⟩,⟨(.window 0x8000000000 false),[],(.next 41)⟩]⟩),(.fork ⟨150,43,[⟨(.window 0x28 true),[],(.next 157)⟩,⟨(.window 0x1000000 true),[(43,24)],(.next 147)⟩,⟨(.window 0x8000000000 true),[(43,39)],(.next 109)⟩,⟨(.window 0x8001000028 false),[],(.next 121)⟩]⟩)]
theorem advanceThreeB (q:Board)(refresh:usable q transitions)(ready:excluded q [66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 exact integrate q transitions refresh threeBlock1 [66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part4:List Step:=[(.fork ⟨59,21,[⟨(.window 0x8 true),[(21,3),(20,4)],(.next 161)⟩,⟨(.window 0x1000000 true),[(21,24)],(.next 144)⟩,⟨(.window 0x1000008 false),[],(.next 150)⟩]⟩),(.fork ⟨86,51,[⟨(.window 0x80000000 true),[(51,31),(43,2)],(.next 168)⟩,⟨(.window 0x80000000 false),[(51,2)],(.next 59)⟩]⟩),(.fork ⟨169,25,[⟨(.window 0x80000018 true),[],(.next 127)⟩,⟨(.window 0x100000000 true),[(25,32)],(.next 138)⟩,⟨(.window 0x800008000000000 true),[],(.next 118)⟩,⟨(.window 0x800008180000018 false),[(25,60)],(.next 86)⟩]⟩)]
theorem advance4 (q:Board)(refresh:usable q transitions)(ready:excluded q [150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part4 [150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part5:List Step:=[(.fork ⟨77,51,[⟨(.window 0x8 true),[(51,3),(20,4),(43,2)],(.next 82)⟩,⟨(.window 0x10 true),[(51,4),(20,3),(43,2)],(.next 17)⟩,⟨(.window 0x1000020 true),[(43,2)],(.next 180)⟩,⟨(.window 0x100000000 true),[(51,32),(43,2)],(.next 139)⟩,⟨(.window 0x8000000000 true),[(51,39),(43,2)],(.next 123)⟩,⟨(.window 0x800000000000000 true),[(51,59),(43,2)],(.next 172)⟩,⟨(.window 0x1000000000000000 true),[(51,60),(43,2)],(.next 174)⟩,⟨(.window 0x1800008101000038 false),[],(.next 169)⟩]⟩),(.fork ⟨140,25,[⟨(.window 0x1000000 true),[(25,24)],(.next 30)⟩,⟨(.window 0x1000000 false),[],(.next 77)⟩]⟩)]
theorem advance5 (q:Board)(refresh:usable q transitions)(ready:excluded q [169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part5 [169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part6:List Step:=[(.fork ⟨175,8,[⟨(.window 0x2000 true),[(8,13)],(.next 10)⟩,⟨(.window 0x2000 false),[(8,50)],(.next 140)⟩]⟩),(.fork ⟨134,20,[⟨(.window 0x8080000000 true),[],(.next 11)⟩,⟨(.window 0x8080000000 false),[],(.next 175)⟩]⟩),(.fork ⟨178,14,[⟨(.window 0x100000008 true),[],(.next 94)⟩,⟨(.window 0x100000008 false),[(14,54)],(.next 134)⟩]⟩),(.fork ⟨114,24,[⟨(.window 0x20000000000000 true),[(24,53)],(.next 61)⟩,⟨(.window 0x20000000000000 false),[(24,22)],(.next 178)⟩]⟩),(.fork ⟨20,19,[⟨(.window 0x200000000000000 true),[(19,57),(31,5)],(.empty 63)⟩,⟨(.window 0x200000000000000 false),[(19,61),(11,47)],(.next 114)⟩]⟩),(.fork ⟨4,63,[⟨(.window 0x2000000000000000 true),[(63,61),(11,47),(19,57),(31,5)],(.next 24)⟩,⟨(.window 0x2000000000000000 false),[],(.next 20)⟩]⟩)]
theorem advance6 (q:Board)(refresh:usable q transitions)(ready:excluded q [140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part6 [140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part7:List Step:=[(.fork ⟨51,31,[⟨(.window 0x4 true),[(31,2)],(.next 63)⟩,⟨(.window 0x4 false),[],(.next 4)⟩]⟩),(.fork ⟨112,49,[⟨(.window 0x4 true),[(49,2)],(.next 115)⟩,⟨(.window 0x4 false),[(49,40)],(.next 51)⟩]⟩),(.sweep 131 112),(.fork ⟨54,26,[⟨(.window 0x2000000000000 true),[(26,49)],(.next 35)⟩,⟨(.window 0x2000000000000 false),[(26,58),(15,49)],(.next 131)⟩]⟩),(.fork ⟨72,62,[⟨(.pin 1),[],(.next 92)⟩,⟨(.pin 23),[(44,1)],(.next 54)⟩]⟩),(.fork ⟨69,5,[⟨(.window 0x1864428181400000 true),[],(.next 58)⟩,⟨(.window 0x1864428181400000 false),[],(.next 72)⟩]⟩),(.fork ⟨67,8,[⟨(.window 0x30424202020c00 true),[],(.next 6)⟩,⟨(.window 0x30424202020c00 false),[],(.next 69)⟩]⟩),(.fork ⟨75,32,[⟨(.window 0x40000000000000 true),[(32,54)],(.next 83)⟩,⟨(.window 0x40000000000000 false),[],(.next 67)⟩]⟩)]
theorem advance7 (q:Board)(refresh:usable q transitions)(ready:excluded q [4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part7 [4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part8:List Step:=[(.fork ⟨151,45,[⟨(.window 0x24660000662400 true),[],(.next 107)⟩,⟨(.window 0x24660000662400 false),[],(.next 75)⟩]⟩),(.fork ⟨113,56,[⟨(.window 0x40000000000200 true),[],(.next 117)⟩,⟨(.window 0x40000000000200 false),[],(.next 151)⟩]⟩),(.fork ⟨39,61,[⟨(.window 0x1800008181000018 true),[],(.next 170)⟩,⟨(.window 0x1800008181000018 false),[],(.next 113)⟩]⟩),(.fork ⟨43,9,[⟨(.window 0x40008080402000 true),[],(.next 16)⟩,⟨(.window 0x40008080402000 false),[],(.next 39)⟩]⟩),(.fork ⟨44,57,[⟨(.window 0x1824428101422408 true),[],(.next 108)⟩,⟨(.window 0x1824428101422408 false),[],(.next 43)⟩]⟩),(.fork ⟨53,24,[⟨(.window 0x181c40c3c3023018 true),[],(.next 103)⟩,⟨(.window 0x181c40c3c3023018 false),[],(.next 44)⟩]⟩),(.fork ⟨25,22,[⟨(.window 0x200000000000 true),[(22,45)],(.next 85)⟩,⟨(.window 0x200000000000 false),[],(.next 53)⟩]⟩),(.fork ⟨13,14,[⟨(.window 0x3c00008081800230 true),[],(.next 23)⟩,⟨(.window 0x3c00008081800230 false),[],(.next 25)⟩]⟩)]
theorem advance8 (q:Board)(refresh:usable q transitions)(ready:excluded q [75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part8 [75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def nineBlock0:List Step:=[(.fork ⟨15,7,[⟨(.window 0x10 true),[(7,4)],(.next 154)⟩,⟨(.window 0x10 false),[],(.next 13)⟩]⟩),(.fork ⟨155,44,[⟨(.window 0x800000000000 true),[(44,47),(11,61),(62,1)],(.next 46)⟩,⟨(.window 0x800000000000 false),[],(.next 15)⟩]⟩),(.fork ⟨129,31,[⟨(.window 0x800000000000 true),[(31,47),(11,61)],(.next 106)⟩,⟨(.window 0x800000000000 false),[],(.next 155)⟩]⟩)]
theorem advanceNineA (q:Board)(refresh:usable q transitions)(ready:excluded q [13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 exact integrate q transitions refresh nineBlock0 [13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def nineBlock1:List Step:=[(.fork ⟨52,62,[⟨(.window 0x800000000020 true),[(44,1)],(.next 84)⟩,⟨(.window 0x800000000020 false),[],(.next 129)⟩]⟩),(.fork ⟨7,17,[⟨(.window 0x10000000000 true),[(17,40)],(.next 60)⟩,⟨(.window 0x10000000000 false),[(17,16)],(.next 52)⟩]⟩),(.fork ⟨87,63,[⟨(.window 0x10000 true),[(63,16),(17,40)],(.next 152)⟩,⟨(.window 0x800000000000 true),[(63,47),(11,61)],(.next 36)⟩,⟨(.window 0x800000010000 false),[],(.next 7)⟩]⟩)]
theorem advanceNineB (q:Board)(refresh:usable q transitions)(ready:excluded q [129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 exact integrate q transitions refresh nineBlock1 [129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part10:List Step:=[(.fork ⟨171,31,[⟨(.window 0x10000 true),[(31,16),(17,40)],(.next 159)⟩,⟨(.window 0x10000 false),[],(.next 87)⟩]⟩),(.fork ⟨56,49,[⟨(.window 0x10000 true),[(49,16),(17,40)],(.next 111)⟩,⟨(.window 0x10000 false),[],(.next 171)⟩]⟩),(.fork ⟨158,11,[⟨(.window 0x1c40018180810024 true),[],(.next 146)⟩,⟨(.window 0x1c40018180810024 false),[],(.next 56)⟩]⟩),(.fork ⟨65,43,[⟨(.window 0x200 true),[(43,9)],(.next 179)⟩,⟨(.window 0x200 false),[],(.next 158)⟩]⟩)]
theorem advance10 (q:Board)(refresh:usable q transitions)(ready:excluded q [87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part10 [87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part11:List Step:=[(.fork ⟨126,49,[⟨(.window 0x8 true),[(49,3)],(.next 49)⟩,⟨(.window 0x10 true),[(49,4)],(.next 27)⟩,⟨(.window 0x20 true),[(49,5)],(.next 132)⟩,⟨(.window 0x181000200 true),[],(.next 64)⟩,⟨(.window 0x8000000000 true),[(49,39)],(.next 162)⟩,⟨(.window 0x40800000000000 true),[],(.next 102)⟩,⟨(.window 0x400000000000000 true),[(49,58),(26,49)],(.next 148)⟩,⟨(.window 0x800000000000000 true),[(49,59)],(.next 119)⟩,⟨(.window 0x3000000000000000 true),[],(.next 55)⟩,⟨(.window 0x3c40808181000238 false),[],(.next 65)⟩]⟩),(.fork ⟨29,21,[⟨(.window 0x420000 true),[],(.next 38)⟩,⟨(.window 0x400000000000 true),[(21,46)],(.next 125)⟩,⟨(.window 0x4000000000000 true),[(21,50)],(.next 47)⟩,⟨(.window 0x40000000000000 true),[(21,54)],(.next 40)⟩,⟨(.window 0x44400000420000 false),[],(.next 126)⟩]⟩)]
theorem advance11 (q:Board)(refresh:usable q transitions)(ready:excluded q [65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part11 [65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part12:List Step:=[(.fork ⟨110,13,[⟨(.window 0x1000008081000238 true),[],(.next 166)⟩,⟨(.window 0x1000008081000238 false),[(13,14)],(.next 29)⟩]⟩),(.fork ⟨34,25,[⟨(.window 0x20420000402000 true),[],(.next 22)⟩,⟨(.window 0x20420000402000 false),[],(.next 110)⟩]⟩),(.fork ⟨42,30,[⟨(.window 0x40000022000 true),[],(.next 164)⟩,⟨(.window 0x40000022000 false),[],(.next 34)⟩]⟩),(.fork ⟨14,28,[⟨(.window 0x240000 true),[],(.next 80)⟩,⟨(.window 0x240000 false),[],(.next 42)⟩]⟩),(.fork ⟨79,44,[⟨(.window 0x600000000010004 true),[(62,1)],(.next 98)⟩,⟨(.window 0x600000000010004 false),[],(.next 14)⟩]⟩),(.fork ⟨128,20,[⟨(.window 0x800000000020 true),[],(.next 133)⟩,⟨(.window 0x800000000020 false),[],(.next 79)⟩]⟩),(.fork ⟨97,62,[⟨(.window 0x4 true),[(62,2),(44,1)],(.next 81)⟩,⟨(.window 0x4 false),[],(.next 128)⟩]⟩)]
theorem advance12 (q:Board)(refresh:usable q transitions)(ready:excluded q [29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [97,128,79,14,42,34,110,29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part12 [29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram
def part13:List Step:=[(.fork ⟨78,27,[⟨(.window 0x2 true),[(27,1),(44,8)],(.next 165)⟩,⟨(.window 0x2 false),[(27,8)],(.next 97)⟩]⟩),(.fork ⟨100,63,[⟨(.window 0x104 true),[],(.next 143)⟩,⟨(.window 0x104 false),[],(.next 78)⟩]⟩),(.fork ⟨9,31,[⟨(.window 0x400000000000000 true),[(31,58),(26,49)],(.next 105)⟩,⟨(.window 0x400000000000000 false),[],(.next 100)⟩]⟩),(.fork ⟨96,27,[⟨(.window 0x400000000010004 true),[],(.next 167)⟩,⟨(.window 0x400000000010004 false),[],(.next 9)⟩]⟩),(.fork ⟨73,23,[⟨(.window 0x200000000000000 true),[(23,57),(31,48)],(.next 153)⟩,⟨(.window 0x200000000000000 false),[(23,48)],(.next 96)⟩]⟩),(.sweep 68 73)]
theorem advance13 (q:Board)(refresh:usable q transitions)(ready:excluded q [97,128,79,14,42,34,110,29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]):excluded q [68,73,96,9,100,78,97,128,79,14,42,34,110,29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180]:=by
 have iter:=integrate q transitions refresh part13 [97,128,79,14,42,34,110,29,126,65,158,56,171,87,7,52,129,155,15,13,25,53,44,43,39,113,151,75,67,69,72,54,131,112,51,4,20,114,178,134,175,140,77,169,86,59,150,121,41,66,122,74,2,91,71,5,90,120,176,137,95,57,26,156,92,177,28,1,160,18,0,3,6,8,10,11,12,16,17,19,21,22,23,24,27,30,31,32,33,35,36,37,38,40,45,46,47,48,49,50,55,58,60,61,62,63,64,70,76,80,81,82,83,84,85,88,89,93,94,98,99,101,102,103,104,105,106,107,108,109,111,115,116,117,118,119,123,124,125,127,130,132,133,135,136,138,139,141,142,143,144,145,146,147,148,149,152,153,154,157,159,161,162,163,164,165,166,167,168,170,172,173,174,179,180] ready (by decide +kernel)
 exact iter
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
open Grid
def fares:Array Int:=#[0,512,1024,1536,2048,2560,3072,4096,4608,5120,6144,7168,8192,8704,9216,10240,11264,12288,13312,14336,16384,17408,18432,19456,21504,24576,28672,29696,31744,33280,44032,45056,54272,67072,69632,75776,76800,106496,108032,114176,115712,122880,123904,155136,173056,177664,223744,230912,237056,274432,293888]
def codes:Array Nat:=#[0x0,0x30000c00000000000000000000000000000030000c000000000000000000000000000,0xe38000000018000600000e00000038000e00000038000018000600000000e380000000000000000,0x30000c00000c24000930000000000000000000000000000c24000930000030000c000000000000000,0x6180000000000000000006000000180006000000180000000000000000006180000000000000000,0xb2c02c000000000000000b0000002c000b0000002c000000000000000900b2c0080000000000000,0x6180000000180006000000180006000000006180000000000000000000000000000,0xc2c000000e3c000b40000f0000002403000000000022c000000000000b00000010000e240004000000002000000,0xf3c000000000410000000000000000000400000010f00400000010f00000000000000000410040000000f3c0000,0x48000c24001000000038000000000000200000000000000400000030000a10000c000000000000000,0x4100000000002080000004080002100004080002100000002080000000004100000000000000000,0x2c0000000000000000000000000000000000000000000000000000000000000000000000000,0x6180000000000000000006000000180006000000180000000000000000006180000000000000000,0x1d000000000000000000000000000000000000000000000300000000000000000000080000000000000,0x40000000000002c0240000000009000000000000000000000000000000000002000000000080000000007000,0x58b0000000180000001000000000000000000000000000000000000090000000000110000000005c0000000000000,0x6180000000000000000006000000180006000000180000000000000000006180000000000000000,0x8e281c000000000000000940000000000a0000000000ca0000000000c94000000000000000000065400092281b680,0x6180000000180006000000180006000000006180000000000000000000000000000,0x7c000000001e000000000000000000000000a80000000000000000000000000b00000000,0x11000000000000000000000000000000000000000000000240000000000009000000480000000009000,0x23000003c000000000034000000000000000000000000000000000000000230000d080000000000000,0x20800000000000070000030000000c00020000000800001c00070000000030c0000000000000000,0x0,0xb0000000000000000001000000000000000000000000000000000000000000004c94c0000000000000,0x3c00120000001000103c03c40000001100000000000000000000000002440000003d000910000f08000028000f000,0x840000000026000000000b40000000015000000000000000000000000c40000000027031000000ac0000c8002e000,0xc00000800000000000029bc000000001c0000000000000000000000000000000000020000000000000002c0004000,0x1c00070000071c000730000000000000000000000000000c0800021c0000300007000000000000000,0x0,0x1c00070000072000021c0000000000000000000000000007200008000000000007000000000000000,0x200000000000000000000000000000000000000000000000200000000000a0000000001c0,0x410000000400a28038000000000000010a00000028410a00000028400000000000000b00a280180000004100000,0x0,0x30000c2c000c00000030000000000000000000000000000c00000030000930000c080000000000000,0x0,0x0,0xc30000000000618000000000000000030600000018c30600000018c00000000000000000618038000000c300000,0x71c00000070092404000000000000001c90000002471c900000024700000000000000e0092402400000071c0000,0x0,0x0,0x0,0x0,0x5000000000000180040000000000000000000000000000000000000000000003004000000000000000001000,0xe000000000006000000000000000000000000000000000000000000000004000180000000,0x80002000000000000000000000000000000080002000000000000000000000000000,0x0,0x0,0x6180000000180006000000180006000000006180000000000000000000000000000,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x71c00000070092404000000000000001c90000002471c900000024700000000000000e0092402400000071c0000,0x180000000000000000000000000000000000000000000000002004000000080000000000000,0x0,0x0,0x1c00072c00070000001c00000000000000000000000000070000001c00091c0007080000000000000,0x0,0x1000042c000400000010000f00000000000f000000000004000000100009100004080000000000000,0x410000000000000000000000000000010000000000438000000000400000000000000000000000000000e100000,0x0,0x0,0x0,0x0,0x80000000,0x6000000000000009000000000000000000000000000000000000000000000000000000000000000000000000]
def trueCost (i s:Cell):Int:=fares[(((codes[i.val]?.getD 0) >>> (6*s.val))%64)]?.getD 0
def farePage (a:Nat):Bool:=(List.range 8).all fun j=>
 let i:Cell:=⟨(a+j)%64,by omega⟩
 (possible i).all fun s=>decide (trueCost i s = rent i+chair s-quickPay den wage i s)
theorem allFarePages:∀j:Fin 8,farePage (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
theorem trueCostIsOriginal (i s:Cell)(inside:s∈possible i):trueCost i s=rent i+chair s-quickPay den wage i s:=by
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have h:=List.all_eq_true.mp (allFarePages j) (i.val%8) (List.mem_range.mpr (by omega))
 have eq:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 dsimp only at h
 rw [eq] at h
 exact of_decide_eq_true (List.all_eq_true.mp h s inside)
theorem totalSettlement (q:Board)(fitOriginal:∀i,q i∈possible i)(A:Cell → List Cell)(inA:∀i,q i∈A i)(rowPay colPay:Cell → Int)(cash:Nat → Int)
 (funds:∀d∈Icc 1 32,cash d ≤ realBill q (wage d) (rows possible d) (den*weight d))
 (allPayments:∀i s,s∈A i → rowPay i+colPay s ≤ trueCost i s)
 (solvent:(∑i,rent i)+(∑s,chair s) < (den*64)*550472+(∑i,rowPay i)+(∑s,colPay s)+(∑d∈Icc 1 32,cash d)):
 Del8.original q ≤ 550468:=by
 let posted:=fun s=>chair s-colPay s
 apply original_funded q (den*64) (by decide) (numbered wage) rent posted rowPay (fun _=>0) cash
 · intro i
   have h:=allPayments i (q i) (inA i)
   rw [trueCostIsOriginal i (q i) (fitOriginal i)] at h
   rw [truePay];unfold posted;omega
 · intro d hd
   rw [add_zero,bank_is_measured possible den wage d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 q]
   exact funds d hd
 · simp
 · simp only [posted,Finset.sum_sub_distrib]
   linarith
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
open Grid
theorem nonnegativeFare:∀i s:Cell,0 ≤ trueCost i s:=by decide +kernel
def credit (v:List (Cell × Int))(i:Cell):Int:=(v.lookup i).getD 0
theorem positiveFees (h:Nat)(a b:List (Cell × Int))
 (paid:∀ i s:Cell, (0 < credit a i + credit b s ∧ (allowedBits h i).testBit s.val=true) → credit a i + credit b s ≤ trueCost i s)
 (i s:Cell)(hs:s∈scope h i):credit a i+credit b s ≤ trueCost i s:=by
 by_cases pos:0 < credit a i+credit b s
 · exact paid i s ⟨pos,(List.mem_filter.mp hs).2⟩
 · exact le_trans (by omega) (nonnegativeFare i s)
def settleBank (d0:Nat)(p:Int)(old:Nat→Int)(d:Nat):Int:=if d=d0 then p else old d
theorem addInvoice (q:Board)(old:Nat→Int)(oldPay:∀d∈Icc 1 32,old d ≤ realBill q (wage d) (rows possible d) (den*weight d))(d0:Nat)(price:Int)
 (raised:price ≤ realBill q (wage d0) (rows possible d0) (den*weight d0)):
 ∀d∈Icc 1 32,settleBank d0 price old d ≤ realBill q (wage d) (rows possible d) (den*weight d):=by
 intro d hd
 by_cases e:d=d0
 · subst d;simp only [settleBank,if_pos rfl];exact raised
 · simpa only [settleBank,if_neg e] using oldPay d hd
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.PhysicalInvoice
open Grid
structure Gain where
 donor:Nat
 value:Int
 witness:AffinePanel.Gate
def paidGain (h:Nat)(g:Gain):Bool:= decide (g.donor∈Icc 1 32) &&
 AffinePanel.valid (wage g.donor) (den*weight g.donor) g.value g.witness (rows (scope h) g.donor)
def wages:List Gain → Nat → Int
 | []=>income
 | g::gs=>settleBank g.donor g.value (wages gs)
theorem realWages (q:Board)(fitOriginal:∀i,q i∈possible i)(h:Nat)(fit:∀i,q i∈scope h i):
 ∀gs:List Gain, gs.all (paidGain h)=true → ∀d∈Icc 1 32,wages gs d ≤ realBill q (wage d) (rows possible d) (den*weight d):=by
 intro gs
 induction gs with
 | nil=>intro _;exact allRawBanks q fitOriginal
 | cons g gs ih=>
   intro test
   obtain ⟨this,later⟩:=Bool.and_eq_true_iff.mp test
   obtain ⟨range,charge⟩:=Bool.and_eq_true_iff.mp this
   exact addInvoice q (wages gs) (ih later) g.donor g.value (trueDividend q h g.donor (of_decide_eq_true range) fit g.value g.witness charge)
structure Ticket where
 atRoom:Nat
 r:List (Cell × Int)
 c:List (Cell × Int)
 extras:List Gain
def feeRow (t:Ticket)(i:Cell):Bool:=
 (decide (credit t.r i=0) && t.c.isEmpty) ||
 (scope t.atRoom i).all fun s=>decide (credit t.r i+credit t.c s ≤ trueCost i s)
theorem feeReal (t:Ticket)(ok:(List.finRange 64).all (feeRow t)=true)(i s:Cell)(hs:s∈scope t.atRoom i):
 credit t.r i+credit t.c s ≤ trueCost i s:=by
 have x:=List.all_eq_true.mp ok i (List.mem_finRange _)
 obtain easy|check:=Bool.or_eq_true_iff.mp x
 · obtain ⟨row,col⟩:=Bool.and_eq_true_iff.mp easy
   have h:credit t.r i=0:=of_decide_eq_true row
   have c:t.c=[]:=List.isEmpty_iff.mp col
   rw [h,c]
   simpa [credit] using nonnegativeFare i s
 · exact of_decide_eq_true (List.all_eq_true.mp check s hs)
def good (t:Ticket):Bool:= t.extras.all (paidGain t.atRoom) && (List.finRange 64).all (feeRow t) &&
 decide ((∑i,rent i)+(∑s,chair s) <
     den*64*550472+(∑i,credit t.r i)+(∑s,credit t.c s)+(∑d∈Icc 1 32,wages t.extras d))
theorem whole (q:Board)(fitOriginal:∀i,q i∈possible i)(t:Ticket)(fit:∀i,q i∈scope t.atRoom i)(ok:good t=true):
 Del8.original q ≤ 550468:=by
 obtain ⟨both,total⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨bank,fees⟩:=Bool.and_eq_true_iff.mp both
 exact totalSettlement q fitOriginal (scope t.atRoom) fit (credit t.r) (credit t.c) (wages t.extras)
   (realWages q fitOriginal t.atRoom fit t.extras bank) (feeReal t fees) (of_decide_eq_true total)
theorem excludedPage (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q)(ts:List Ticket)
 (ok:ts.all good=true):∀n∈ts.map Ticket.atRoom,¬ChairMenus.lives q (ChairMenus.listed n):=by
 intro n hn fit
 obtain ⟨t,mem,eq⟩:=List.mem_map.mp hn
 subst n
 exact (not_le_of_gt high) (whole q fitOriginal t ((ChairMenus.numberedScope q t.atRoom).mp fit) (List.all_eq_true.mp ok t mem))
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.PhysicalInvoice
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
inductive Piece where
 | tilt (a b:Int)
 | split (i:Cell)(mask:Nat)(left right:Nat)
def atlas:Array Piece:=#[(.tilt (-148) (-257)),(.tilt 0 0),(.tilt (-513) (-75)),(.tilt (-3073) 3071),(.tilt 511 1535),(.tilt 1535 639),(.tilt 1023 1364),(.tilt (-126) 165),(.tilt (-2342) 1023),(.tilt (-1025) (-2049)),(.tilt (-3073) 1023),(.tilt 1279 1279),(.tilt (-3073) (-1)),(.tilt (-1281) (-1281)),(.tilt (-1708) (-1281)),(.tilt (-1281) (-961)),(.tilt 340 2559),(.tilt 2559 255),(.tilt 2559 1023),(.tilt (-2561) (-5633)),(.tilt 10239 1315),(.tilt 1151 1535),(.tilt (-10753) 6143),(.tilt (-3585) (-2391)),(.tilt 3173 2047),(.tilt 10239 5631),(.tilt (-20000001) (-20000001)),(.split 8 0x2000 26 26),(.split 5 0x20000 26 26),(.tilt (-1025) 1023),(.tilt (-411) (-1025)),(.split 14 0x8 29 30),(.tilt (-7681) 7679),(.tilt 2047 (-1537)),(.split 25 0x8000000000 32 33),(.tilt (-1281) 1279),(.split 43 0x8 15 35),(.tilt (-769) 767),(.tilt 255 (-257)),(.split 63 0x20 37 38),(.tilt 767 (-769)),(.split 31 0x20 39 40),(.tilt (-769) (-257)),(.tilt (-769) (-513)),(.tilt 1279 (-1281)),(.split 63 0x20 43 44),(.split 31 0x20 42 45),(.tilt 2559 (-2561)),(.tilt 9983 (-2305)),(.split 27 0x4 40 48),(.split 27 0x10000 47 49),(.split 15 0x10000000000 26 26),(.split 15 0x100000000 26 51),(.tilt (-2561) (-2561)),(.tilt (-1) (-3073)),(.tilt 340 3412),(.split 49 0x101000000 54 55),(.split 49 0x200 53 56),(.tilt (-2561) 4095),(.tilt (-4097) (-2561)),(.tilt 2559 (-4097)),(.split 49 0x4 59 60),(.split 49 0x800000 58 61),(.tilt (-20000001) (-3073)),(.tilt (-20000001) 3071),(.split 15 0x10000000000 63 64),(.split 15 0x100000000 63 65),(.tilt (-1537) 1535),(.split 63 0x20 26 26),(.split 31 0x20 67 68),(.tilt 1096 1535),(.split 7 0x200 69 70),(.tilt 19999999 (-513)),(.tilt 19999999 511),(.tilt (-20000001) 639),(.split 9 0x18 74 74),(.split 9 0x200 73 75),(.split 9 0x1000000 72 76),(.tilt (-1537) (-7681)),(.tilt (-4609) (-1)),(.tilt 1535 (-7681)),(.tilt 4607 (-1)),(.split 38 0x20000000000 80 81),(.split 38 0x2400 79 82),(.split 38 0x20000 78 83),(.tilt 6143 (-20000001)),(.tilt 2047 19999999),(.tilt 10239 19999999),(.split 63 0x2000000000000020 86 87),(.split 63 0x10000010100 85 88),(.split 63 0x200000000000000 26 89),(.split 63 0x4 26 90),(.tilt (-18433) (-2269)),(.tilt (-26625) (-6145)),(.tilt (-6145) (-2269)),(.tilt 2047 (-18433)),(.split 31 0x810000000000 94 95),(.split 31 0x24 93 96),(.split 31 0x810000 92 97),(.tilt 3071 (-9217)),(.tilt (-2357) 6143),(.tilt 6143 (-15105)),(.split 20 0x20 26 26),(.split 62 0x800000000000 101 102),(.split 62 0x800000 100 103),(.split 62 0x2 99 104),(.tilt (-20000001) (-769)),(.tilt (-20000001) (-5377)),(.split 13 0x8000000000 26 26),(.split 13 0x38 107 108),(.split 13 0x200 26 109),(.split 13 0x81000000 106 110),(.tilt (-7169) 5119),(.tilt (-11265) 1023),(.tilt (-3073) 2559),(.tilt 3071 (-7169)),(.split 31 0x800000000000 114 115),(.split 31 0x24 113 116),(.split 31 0x800000 112 117),(.tilt (-20000001) 511),(.tilt 19999999 5631),(.tilt (-20000001) 1535),(.tilt (-20000001) 2559),(.split 9 0x40000000000000 120 122),(.split 9 0x8100000000 119 123),(.split 9 0x18 122 124),(.split 9 0x2200 121 125),(.split 9 0x400000 120 126),(.split 9 0x81000000 119 127),(.tilt (-1) 3583),(.tilt (-1537) (-1)),(.tilt (-1) (-1)),(.tilt 511 3583),(.tilt 3583 (-1)),(.split 54 0x8000000000 132 133),(.split 54 0x18 131 134),(.split 54 0x80000000 129 135),(.split 34 0x8000000000 129 136),(.split 34 0x18 130 137),(.split 34 0x80000000 129 138),(.tilt (-4609) (-1537)),(.tilt (-4609) 1535),(.tilt (-1537) (-4609)),(.tilt 1535 (-4609)),(.tilt 1535 4607),(.tilt 4607 1535),(.split 38 0x400000000000 144 145),(.split 38 0x20000000000 143 146),(.split 38 0x20000 142 147),(.split 38 0x2000 141 148),(.split 38 0x400 140 149),(.split 51 0x80000000 150 142),(.tilt (-1025) (-1793)),(.tilt (-733) (-1281)),(.tilt (-1281) (-2241)),(.tilt 145 255),(.tilt (-257) (-449)),(.split 3 0x8000000000000 156 0),(.split 3 0x4000000000 155 157),(.split 3 0x200000000 152 158),(.split 3 0x40000000 0 159),(.split 3 0x2000000 154 160),(.split 3 0x1000 153 161),(.split 3 0x800 152 162),(.tilt (-3841) (-11521)),(.tilt (-11521) (-3841)),(.tilt (-3841) 11519),(.tilt 3839 (-11521)),(.tilt 3839 11519),(.tilt (-11521) 3839),(.tilt 11519 (-3841)),(.tilt 11519 3839),(.split 61 0x800000000000000 170 171),(.split 61 0x10 169 172),(.split 61 0x8000000000 168 173),(.split 61 0x100000000 167 174),(.split 61 0x80000000 166 175),(.split 61 0x8 165 176),(.split 61 0x1000000 164 177),(.tilt 3327 255),(.tilt 2815 (-257)),(.tilt 2303 (-769)),(.tilt 3327 767),(.tilt 2815 1279),(.tilt 1791 1791),(.split 5 0x40400000400000 11 184),(.split 5 0x20000000000000 183 185),(.split 5 0x1000000000000000 182 186),(.split 5 0x101000000 44 187),(.split 5 0x20000000000 181 188),(.split 5 0x4000000000000 180 189),(.split 5 0x800000000000000 179 190),(.split 7 0x200 0 155),(.split 7 0x1000000 0 192),(.tilt 730 1279),(.tilt 255 447),(.tilt 437 767),(.split 3 0x8000000000000 195 196),(.split 3 0x4000000000 194 197),(.split 3 0x200000000 0 198),(.split 3 0x40000000 194 199),(.split 3 0x2000000 0 200),(.split 3 0x1000 193 201),(.split 3 0x800 0 202),(.tilt (-1537) 4607),(.tilt (-1537) 2559),(.tilt 1535 (-513)),(.tilt 511 2559),(.tilt (-3585) 4607),(.split 63 0x2000000000000020 207 208),(.split 63 0x10000000000 206 209),(.split 63 0x200000000000000 206 210),(.tilt (-1537) 5631),(.tilt (-2561) 3583),(.tilt 511 511),(.split 63 0x10000000000 206 214),(.split 63 0x20 213 215),(.split 63 0x800000 212 216),(.split 31 0x10000000000 211 217),(.split 31 0x24 205 218),(.split 31 0x800000 204 219),(.tilt (-257) (-155)),(.tilt (-769) 255),(.tilt (-769) (-769)),(.tilt (-257) (-257)),(.tilt 255 (-1793)),(.tilt 511 255),(.tilt 767 (-1793)),(.tilt 767 383),(.tilt 1791 (-769)),(.tilt 1791 895),(.split 3 0x8000000000000 229 230),(.split 3 0x4000000000 228 231),(.split 3 0x200000000 227 232),(.split 3 0x40000000 226 233),(.split 3 0x2000000 225 234),(.split 3 0x1000 224 235),(.split 3 0x800 223 236),(.split 63 0x20 222 237),(.split 51 0x1000000 0 238),(.split 31 0x20 221 239),(.split 11 0x800000000000000 26 26),(.split 11 0x400000000000000 26 241),(.split 11 0x40000000000000 26 242),(.split 11 0x20 26 243),(.split 11 0x10000000000 26 244),(.split 11 0x8000000000 26 245),(.split 11 0x100000000 26 246),(.split 11 0x80000000 26 247),(.split 11 0x800000 26 248),(.split 11 0x4 26 249),(.split 11 0x10000 26 250),(.tilt (-3073) (-2945)),(.tilt (-3073) 2943),(.tilt (-2817) (-2817)),(.tilt (-2817) 2815),(.tilt 2943 (-3073)),(.tilt 2815 (-2817)),(.tilt 2815 2815),(.tilt 2943 3071),(.split 45 0x4000000000000 257 258),(.split 45 0x400000000000 259 260),(.split 45 0x200000000000 258 261),(.split 45 0x40000000000 257 262),(.split 45 0x20000000000 256 263),(.split 45 0x400000 255 264),(.split 45 0x200000 255 265),(.split 45 0x40000 254 266),(.split 45 0x20000 254 267),(.split 45 0x2000 253 268),(.split 45 0x400 252 269),(.tilt (-1025) 1364),(.tilt (-20000001) (-1)),(.tilt 19999999 (-3073)),(.split 14 0x8000000000 26 273),(.split 14 0x30 63 274),(.split 14 0x200 26 275),(.split 14 0x800000 26 276),(.split 14 0x81000000 272 277),(.tilt (-20000001) 5119),(.tilt 19999999 2047),(.split 14 0x8000000000 26 280),(.split 14 0x30 279 281),(.split 14 0x200 26 282),(.split 14 0x800000 26 283),(.split 14 0x81000000 272 284),(.split 44 0x2 278 285),(.split 44 0x800000 271 286),(.tilt (-513) 127),(.tilt (-1025) (-1)),(.split 2 0x80000000000 26 26),(.split 2 0x2000000000 26 290),(.split 2 0x400000000 26 291),(.split 2 0x20000000 26 292),(.split 2 0x4000000 26 293),(.split 2 0x100000 26 294),(.split 2 0x80000 26 295),(.tilt (-1) 2047),(.split 38 0x400000000000 297 4),(.split 38 0x20000000000 296 298),(.split 38 0x20000 289 299),(.tilt (-1) 1535),(.split 32 0x400000000000 297 301),(.split 32 0x20000000000 300 302),(.split 32 0x20000 288 303),(.tilt (-2049) (-2049)),(.tilt (-20000001) 1023),(.tilt (-20000001) 7167),(.tilt 19999999 1023),(.tilt 19999999 5119),(.split 14 0x8100000000 308 309),(.split 14 0x38 307 310),(.split 14 0x200 26 311),(.split 14 0x810000 306 312),(.split 14 0x81000000 306 313),(.tilt 19999999 (-1)),(.split 14 0x8100000000 315 280),(.split 14 0x38 64 316),(.split 14 0x200 26 317),(.split 14 0x810000 272 318),(.split 14 0x81000000 272 319),(.split 44 0x800000000000 314 320),(.split 44 0x2 305 321),(.split 44 0x800000 29 322),(.tilt (-3585) (-3585)),(.tilt (-3585) 3583),(.tilt (-3585) (-10753)),(.tilt (-10753) (-3585)),(.tilt 3583 (-10753)),(.tilt 3583 10751),(.tilt 3583 (-3585)),(.tilt 3583 3583),(.tilt 10751 (-3585)),(.tilt 10751 3583),(.split 57 0x800000000000000 332 333),(.split 57 0x20000000000000 331 334),(.split 57 0x4000000000000 330 335),(.split 57 0x400000000000 331 336),(.split 57 0x20000000000 330 337),(.split 57 0x8000000000 329 338),(.split 57 0x100000000 328 339),(.split 57 0x8 327 340),(.split 57 0x1000000 326 341),(.split 57 0x400000 325 342),(.split 57 0x20000 324 343),(.split 57 0x2000 325 344),(.split 57 0x400 324 345),(.tilt (-4609) 4607),(.tilt (-3073) (-3073)),(.tilt (-1537) (-3073)),(.tilt 1535 (-3073)),(.tilt 1535 (-1537)),(.split 8 0x10000000000000 67 3),(.split 8 0x8000000000000 131 352),(.split 8 0x4000000000000 351 353),(.split 8 0x400000000000 347 354),(.split 8 0x20000000000 350 355),(.split 8 0x4000000000 347 356),(.split 8 0x200000000 54 357),(.split 8 0x40000000 347 358),(.split 8 0x2000000 349 359),(.split 8 0x400000 347 360),(.split 8 0x20000 348 361),(.split 8 0x2000 347 362),(.split 8 0x1000 347 363),(.split 8 0x800 347 364),(.split 8 0x400 347 365),(.split 62 0x20 79 366),(.tilt (-20000001) (-3585)),(.tilt (-20000001) 3583),(.tilt (-20000001) (-10753)),(.tilt (-20000001) 10751),(.tilt (-20000001) (-17921)),(.tilt (-20000001) 17919),(.split 57 0x800000000000000 272 272),(.split 57 0x20000000000000 369 374),(.split 57 0x10000000000000 272 375),(.split 57 0x8000000000000 272 376),(.split 57 0x4000000000000 368 377),(.split 57 0x400000000000 371 378),(.split 57 0x20000000000 370 379),(.split 57 0x8000000000 373 380),(.split 57 0x4000000000 371 381),(.split 57 0x200000000 370 382),(.split 57 0x100000000 372 383),(.split 57 0x40000000 371 384),(.split 57 0x8 272 385),(.split 57 0x2000000 370 386),(.split 57 0x1000000 372 387),(.split 57 0x400000 371 388),(.split 57 0x20000 370 389),(.split 57 0x2000 369 390),(.split 57 0x1000 272 391),(.split 57 0x800 272 392),(.split 57 0x400 368 393),(.split 45 0x10000000000000 26 26),(.split 45 0x8000000000000 26 395),(.split 45 0x4000000000000 26 396),(.split 45 0x400000000000 26 397),(.split 45 0x40000000000 26 398),(.split 45 0x20000000000 26 399),(.split 45 0x4000000000 26 400),(.split 45 0x200000000 26 401),(.split 45 0x40000000 26 402),(.split 45 0x2000000 26 403),(.split 45 0x400000 26 404),(.split 45 0x200000 26 405),(.split 45 0x40000 26 406),(.split 45 0x20000 26 407),(.split 45 0x2000 26 408),(.split 45 0x1000 26 409),(.split 45 0x800 26 410),(.split 45 0x400 26 411),(.split 38 0x20000000002000 301 297),(.split 38 0x20000000000 296 413),(.tilt 1535 (-1)),(.tilt 2047 (-1)),(.split 38 0x420000000000 415 416),(.split 38 0x2000 296 417),(.tilt 1023 1023),(.split 32 0x400000000000 419 419),(.split 32 0x20000000000 418 420),(.split 32 0x2000 414 421),(.split 50 0x20000000000 422 419),(.tilt (-13377) (-19201)),(.tilt (-11521) (-11521)),(.tilt (-11521) (-16727)),(.tilt (-19201) (-11521)),(.tilt 84 3839),(.tilt (-2476) 11519),(.tilt (-11521) (-19201)),(.tilt (-7617) (-11521)),(.tilt (-19201) (-3841)),(.tilt 3839 3839),(.tilt 3839 (-3841)),(.tilt 3839 959),(.tilt 11519 2879),(.split 61 0x800000000000000 436 436),(.split 61 0x20000000000000 435 437),(.split 61 0x10000000000000 435 438),(.split 61 0x8000000000000 435 439),(.split 61 0x4000000000000 434 440),(.split 61 0x400000000000 433 441),(.split 61 0x20000000000 164 442),(.split 61 0x10 432 443),(.split 61 0x8000000000 429 444),(.split 61 0x4000000000 428 445),(.split 61 0x200000000 431 446),(.split 61 0x100000000 430 447),(.split 61 0x80000000 429 448),(.split 61 0x40000000 428 449),(.split 61 0x8 427 450),(.split 61 0x2000000 426 451),(.split 61 0x1000000 424 452),(.split 61 0x400000 166 453),(.split 61 0x20000 424 454),(.split 61 0x2000 169 455),(.split 61 0x1000 165 456),(.split 61 0x800 425 457),(.split 61 0x400 424 458),(.tilt 3071 3071),(.tilt (-20000001) (-4609)),(.tilt 19999999 (-1537)),(.split 8 0x420000000000 315 462),(.split 8 0x4200000000 315 463),(.split 8 0xc00 461 464),(.split 8 0x20000 26 465),(.split 8 0x2000000 26 466),(.split 62 0x800000 460 467),(.split 44 0x2 12 468),(.split 44 0x800000 10 469),(.tilt (-1) 7679),(.tilt 19999999 3071),(.split 8 0x420000000000 315 472),(.split 8 0x4200000000 315 473),(.split 8 0xc00 272 474),(.split 8 0x20000 26 475),(.split 8 0x2000000 26 476),(.tilt 4607 4607),(.split 44 0x2 477 478),(.split 44 0x800000 471 479),(.tilt (-4609) (-4609)),(.split 8 0x420000000000 315 315),(.split 8 0x4200000000 315 482),(.split 8 0xc00 63 483),(.split 8 0x20000 26 484),(.split 8 0x2000000 26 485),(.split 44 0x2 481 486),(.split 44 0x800000 477 487),(.split 62 0x800000 480 488),(.split 26 0x2000000000000 470 489),(.tilt (-13825) (-13825)),(.tilt (-13825) (-4609)),(.tilt (-9217) (-1)),(.tilt (-4609) (-13825)),(.split 18 0x8000000000000 26 26),(.split 18 0x200000000000 26 495),(.split 18 0x40000000000 26 496),(.split 18 0x4000000000 26 497),(.split 18 0x200000000 26 498),(.split 18 0x40000000 26 499),(.split 18 0x2000000 26 500),(.split 18 0x200000 26 501),(.split 18 0x40000 26 502),(.split 18 0x1000 26 503),(.split 18 0x800 26 504),(.tilt (-1) (-9217)),(.split 37 0x4000000000000 506 505),(.split 37 0x400000000000 505 507),(.split 37 0x20000000000 494 508),(.split 37 0x400000 493 509),(.split 37 0x20000 491 510),(.split 37 0x2000 492 511),(.split 37 0x400 491 512),(.tilt (-1) 9215),(.tilt 4607 13823),(.tilt 9215 (-1)),(.tilt 13823 13823),(.tilt 13823 4607),(.split 37 0x4000000000000 518 517),(.split 37 0x400000000000 517 519),(.split 37 0x20000000000 516 520),(.split 37 0x400000 515 521),(.split 37 0x20000 505 522),(.split 37 0x2000 514 523),(.split 37 0x400 505 524),(.split 56 0x200 513 525)]
def getTree:Nat→Nat→AffinePanel.Gate
 | 0,_=>.empty
 | fuel+1,n=>match atlas[n]? with
  | none=>.empty
  | some (.tilt a b)=>.plane a b
  | some (.split i m a b)=>.owns i m (getTree fuel a) (getTree fuel b)
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting0:List Ticket:=[⟨82,[(15,2048),(43,512)],[],[⟨4,1,getTree 1 0⟩]⟩,⟨139,[(15,2048),(43,512)],[],[⟨4,1,getTree 1 0⟩]⟩,⟨33,[(15,2048)],[],[⟨5,513,getTree 1 1⟩]⟩,⟨76,[(15,2048)],[],[⟨5,513,getTree 1 2⟩]⟩,⟨48,[(15,2048)],[],[⟨3,769,getTree 1 1⟩]⟩,⟨159,[(31,1024)],[],[⟨6,1537,getTree 1 1⟩]⟩,⟨60,[],[(16,1024)],[⟨6,1537,getTree 1 1⟩]⟩,⟨32,[(15,2048)],[],[⟨7,1281,getTree 1 3⟩]⟩,⟨81,[],[],[⟨9,3329,getTree 1 1⟩]⟩,⟨98,[],[],[⟨9,3329,getTree 1 1⟩]⟩]
theorem payments0 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([82,139,33,76,48,159,60,32,81,98]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting0 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting1:List Ticket:=[⟨16,[],[],[⟨10,6657,getTree 1 4⟩]⟩,⟨99,[],[],[⟨9,3329,getTree 1 1⟩]⟩,⟨35,[],[],[⟨9,3329,getTree 1 1⟩]⟩,⟨10,[(15,2048)],[],[⟨9,1281,getTree 1 1⟩]⟩,⟨162,[],[],[⟨10,6657,getTree 1 1⟩]⟩,⟨148,[(49,1024)],[],[⟨10,5633,getTree 1 5⟩]⟩,⟨50,[],[],[⟨15,2048,getTree 1 6⟩,⟨10,4609,getTree 1 7⟩]⟩,⟨94,[(15,2048)],[],[⟨15,513,getTree 1 1⟩]⟩,⟨45,[(15,2048)],[],[⟨11,1793,getTree 1 1⟩]⟩,⟨3,[(15,2048)],[],[⟨13,513,getTree 1 1⟩]⟩]
theorem payments1 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([16,99,35,10,162,148,50,94,45,3]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting1 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting2:List Ticket:=[⟨88,[(15,2048)],[],[⟨11,1793,getTree 1 1⟩]⟩,⟨153,[(31,1024)],[],[⟨16,(-19967),getTree 1 8⟩]⟩,⟨165,[(44,2048)],[],[⟨15,513,getTree 1 9⟩]⟩,⟨63,[(15,2048)],[],[⟨16,(-20991),getTree 1 10⟩]⟩,⟨11,[(15,2048)],[],[⟨21,8193,getTree 1 1⟩]⟩,⟨19,[(15,2048)],[],[⟨22,513,getTree 1 1⟩]⟩,⟨116,[(15,2048)],[],[⟨19,2817,getTree 1 1⟩]⟩,⟨37,[(15,2048)],[],[⟨19,2817,getTree 1 1⟩]⟩,⟨38,[],[],[⟨22,2561,getTree 1 1⟩]⟩,⟨125,[],[],[⟨22,2561,getTree 1 1⟩]⟩]
theorem payments2 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([88,153,165,63,11,19,116,37,38,125]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting2 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting3:List Ticket:=[⟨47,[],[],[⟨22,2561,getTree 1 1⟩]⟩,⟨109,[(15,2048)],[],[⟨22,513,getTree 1 11⟩]⟩,⟨149,[(15,2048)],[],[⟨22,513,getTree 1 11⟩]⟩,⟨70,[(15,2048)],[],[⟨22,513,getTree 1 1⟩]⟩,⟨145,[(15,2048)],[],[⟨22,513,getTree 1 1⟩]⟩,⟨27,[],[],[⟨25,(-6655),getTree 1 12⟩]⟩,⟨179,[],[],[⟨22,2561,getTree 1 13⟩]⟩,⟨174,[(15,2048),(43,512)],[],[⟨22,1,getTree 1 14⟩]⟩,⟨161,[(15,2048)],[],[⟨22,513,getTree 1 15⟩]⟩,⟨49,[],[],[⟨25,(-6655),getTree 1 12⟩]⟩]
theorem payments3 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([47,109,149,70,145,27,179,174,161,49]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting3 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting4:List Ticket:=[⟨102,[],[],[⟨25,(-6655),getTree 1 16⟩]⟩,⟨119,[],[],[⟨25,(-6655),getTree 1 17⟩]⟩,⟨55,[],[],[⟨25,(-6655),getTree 1 18⟩]⟩,⟨111,[],[],[⟨6,2048,getTree 1 1⟩,⟨25,(-8703),getTree 1 19⟩]⟩,⟨61,[(15,2048)],[],[⟨25,(-8703),getTree 1 1⟩]⟩,⟨22,[(25,2048)],[],[⟨26,513,getTree 1 1⟩]⟩,⟨8,[],[],[⟨32,22017,getTree 1 20⟩]⟩,⟨123,[(15,2048),(43,512)],[],[⟨26,1,getTree 1 21⟩]⟩,⟨127,[(15,2048)],[],[⟨26,513,getTree 1 22⟩]⟩,⟨168,[(15,2048),(43,512)],[],[⟨26,1,getTree 1 1⟩]⟩]
theorem payments4 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([102,119,55,111,61,22,8,123,127,168]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting4 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting5:List Ticket:=[⟨104,[(15,2048)],[],[⟨29,513,getTree 1 23⟩]⟩,⟨21,[(15,2048)],[],[⟨29,513,getTree 1 23⟩]⟩,⟨36,[],[],[⟨6,512,getTree 1 1⟩,⟨32,21505,getTree 1 24⟩]⟩,⟨106,[],[],[⟨6,512,getTree 1 1⟩,⟨32,21505,getTree 1 25⟩]⟩,⟨62,[],[],[⟨9,3329,getTree 2 27⟩]⟩,⟨124,[],[],[⟨32,22017,getTree 1 20⟩]⟩,⟨24,[(15,2048)],[],[⟨32,19969,getTree 1 1⟩]⟩,⟨93,[(15,2048)],[],[⟨6,513,getTree 2 28⟩]⟩,⟨130,[(15,2048)],[],[⟨6,513,getTree 2 28⟩]⟩,⟨83,[(32,2048)],[],[⟨15,513,getTree 2 31⟩]⟩]
theorem payments5 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([104,21,36,106,62,124,24,93,130,83]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting5 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting6:List Ticket:=[⟨118,[(15,2048)],[],[⟨26,513,getTree 2 34⟩]⟩,⟨157,[(15,2048)],[],[⟨22,513,getTree 2 36⟩]⟩,⟨101,[(15,2048)],[],[⟨4,513,getTree 3 41⟩]⟩,⟨12,[(15,2048)],[],[⟨4,513,getTree 3 46⟩]⟩,⟨167,[],[],[⟨14,7681,getTree 3 50⟩]⟩,⟨0,[],[],[⟨16,(-18943),getTree 3 52⟩]⟩,⟨141,[(15,2048)],[],[⟨4,513,getTree 3 46⟩]⟩,⟨142,[(15,2048)],[],[⟨4,513,getTree 3 46⟩]⟩,⟨64,[],[],[⟨25,(-6655),getTree 3 57⟩]⟩,⟨103,[],[],[⟨25,(-6655),getTree 3 62⟩]⟩]
theorem payments6 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([118,157,101,12,167,0,141,142,64,103]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting6 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting7:List Ticket:=[⟨173,[],[],[⟨16,(-18943),getTree 3 66⟩]⟩,⟨30,[(15,2048)],[],[⟨8,513,getTree 4 71⟩]⟩,⟨135,[(15,2048)],[],[⟨8,513,getTree 4 71⟩]⟩,⟨115,[(15,2048)],[],[⟨10,4609,getTree 4 77⟩]⟩,⟨144,[(15,2048)],[],[⟨8,513,getTree 4 71⟩]⟩,⟨147,[(15,2048)],[],[⟨8,513,getTree 4 71⟩]⟩,⟨136,[(15,2048)],[],[⟨13,513,getTree 4 84⟩]⟩,⟨105,[],[],[⟨32,22017,getTree 5 91⟩]⟩,⟨143,[],[],[⟨32,22017,getTree 4 98⟩]⟩,⟨133,[],[],[⟨21,10241,getTree 5 105⟩]⟩]
theorem payments7 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([173,30,135,115,144,147,136,105,143,133]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting7 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting8:List Ticket:=[⟨166,[],[],[⟨14,7681,getTree 5 111⟩]⟩,⟨152,[],[],[⟨6,2048,getTree 1 1⟩,⟨16,(-20991),getTree 4 118⟩]⟩,⟨132,[],[],[⟨10,6657,getTree 7 128⟩]⟩,⟨31,[(15,2048)],[],[⟨5,513,getTree 7 139⟩]⟩,⟨138,[(15,2048)],[],[⟨13,513,getTree 7 151⟩]⟩,⟨17,[(15,2048),(43,512)],[],[⟨4,1,getTree 8 163⟩]⟩,⟨170,[],[],[⟨31,6657,getTree 8 178⟩]⟩,⟨58,[],[],[⟨6,2561,getTree 8 191⟩]⟩,⟨172,[(15,2048),(43,512)],[],[⟨4,1,getTree 8 203⟩]⟩,⟨154,[(7,1024)],[],[⟨8,1537,getTree 7 220⟩]⟩]
theorem payments8 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([166,152,132,31,138,17,170,58,172,154]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting8 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting9:List Ticket:=[⟨180,[(15,2048),(43,512)],[],[⟨4,1,getTree 11 240⟩]⟩,⟨146,[],[],[⟨12,1025,getTree 12 251⟩]⟩,⟨107,[],[],[⟨23,6145,getTree 12 270⟩]⟩,⟨23,[],[],[⟨15,2561,getTree 8 287⟩]⟩,⟨89,[(15,2048)],[],[⟨3,769,getTree 12 304⟩]⟩,⟨40,[(21,1024)],[],[⟨15,1537,getTree 9 323⟩]⟩,⟨108,[],[],[⟨29,2561,getTree 14 346⟩]⟩,⟨46,[],[],[⟨6,512,getTree 1 1⟩,⟨9,2817,getTree 16 366⟩]⟩,⟨84,[],[],[⟨9,3329,getTree 17 367⟩]⟩,⟨80,[(28,1024)],[],[⟨29,1537,getTree 22 394⟩]⟩]
theorem payments9 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([180,146,107,23,89,40,108,46,84,80]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting9 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
open Grid PhysicalInvoice
def posting10:List Ticket:=[⟨85,[],[],[⟨23,6145,getTree 19 412⟩]⟩,⟨163,[(15,2048)],[],[⟨3,769,getTree 12 423⟩]⟩,⟨164,[],[],[⟨31,6657,getTree 24 459⟩]⟩,⟨6,[],[],[⟨9,3329,getTree 10 490⟩]⟩,⟨117,[],[],[⟨19,4865,getTree 20 526⟩]⟩]
theorem payments10 (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):
 ∀n∈([85,163,164,6,117]:List Nat),¬ChairMenus.lives q (ChairMenus.listed n):=by
 have re:=excludedPage q fitOriginal high posting10 (by decide +kernel)
 exact re
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.SettledTickets
end
section
open Finset
namespace Grid.Sheet
open Grid
def oneRow (P:OriginalPost) (r:Cell→Int) (i s j:Cell):Int :=
 if j=i then quickPay P.den P.wage i s-P.col s else r j
def postedTotal (P:OriginalPost) (r:Cell→Int) := (∑j,r j)+(∑u,P.col u)
def bankTotal (P:OriginalPost) := (P.den*64)*550472+(∑d∈Icc 1 32,P.base d)
def ownerExcess (P:OriginalPost) (r:Cell→Int) (i s:Cell) :=
 postedTotal P r + (quickPay P.den P.wage i s-P.col s-r i)-bankTotal P
theorem oneRow_total (P:OriginalPost) (r:Cell→Int) (i s:Cell):
 postedTotal P (oneRow P r i s)=postedTotal P r+(quickPay P.den P.wage i s-P.col s-r i):=by
 have ee (j:Cell):oneRow P r i s j=r j+if j=i then quickPay P.den P.wage i s-P.col s-r i else 0:=by
   by_cases e:j=i <;> simp [oneRow,e]
 simp only [postedTotal,ee,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true];ring
theorem lBoundAtOwner (P:OriginalPost) (r:Cell→Int) (A:Menu) (paid:∀j:Fin 8,paySlice P.den P.wage A r P.col (j.val*8)=true)
 (i s:Cell) : ∀j:Fin 8,paySlice P.den P.wage (physicalPin A i s) (oneRow P r i s) P.col (j.val*8)=true:=by
 intro j;apply List.all_eq_true.mpr
 intro k hk;apply List.all_eq_true.mpr;intro v hv
 let z:Cell:=⟨(j.val*8+k)%64,by omega⟩
 change v∈physicalPin A i s z at hv
 change decide (quickPay P.den P.wage z v ≤oneRow P r i s z + P.col v)=true
 by_cases e:z=i
 · have he:v=s:=by simpa [physicalPin,e] using hv
   rw [e,he];simp [oneRow]
 · have h:v∈A z:=(show v∈A z ∧ v≠s from by simpa [physicalPin,e] using hv).1
   simpa [oneRow,e] using List.all_eq_true.mp (List.all_eq_true.mp (paid j) k hk) v h
def markedSalaryCheck (P:OriginalPost) (A:Menu) (r:Cell→Int) (i s:Cell) (d:Nat) : Bool :=
 let x:=ownerExcess P r i s
 if x<0 then true else decide (d∈Icc 1 32) &&
 SmallDonor.paidOriginal (rows (physicalPin A i s) d) (P.wage d) (P.den*weight d) (P.base d+x+1)
theorem markedSalaryOriginal (q:Board) (P:OriginalPost) (hp:0<P.den) (A:Menu) (r:Cell→Int) (fit:∀j,q j∈A j)
 (paid:∀j:Fin 8,paySlice P.den P.wage A r P.col (j.val*8)=true)
 (base:∀d∈Icc 1 32,P.base d≤realBill q (P.wage d) (rows A d) (P.den*weight d))
 (i s:Cell) (own:q i=s) (d:Nat) (pass:markedSalaryCheck P A r i s d=true) :
 Del8.original q ≤ 550468:=by
 let A':=physicalPin A i s
 have f:=physicalPin_fit q A fit i s own
 have pb (t:Nat)(ht:t∈Icc 1 32):P.base t≤realBill q (P.wage t) (rows A' t) (P.den*weight t):=by
   rw [bill_ignores_passbook q A' A P.den P.wage t ht];exact base t ht
 unfold markedSalaryCheck at pass
 dsimp only at pass
 split at pass
 · rename_i h
   apply originalBound q A' f P.den hp P.wage (oneRow P r i s) P.col P.base (lBoundAtOwner P r A paid i s) pb
   change postedTotal P (oneRow P r i s)<bankTotal P
   rw [oneRow_total];unfold ownerExcess at h;omega
 · obtain ⟨inc,cert⟩:=Bool.and_eq_true_iff.mp pass
   have hd:d∈Icc 1 32:=of_decide_eq_true inc
   let x:=ownerExcess P r i s+1
   let cash:=fun t:Nat=>P.base t+(if t=d then x else 0)
   apply originalBound q A' f P.den hp P.wage (oneRow P r i s) P.col cash (lBoundAtOwner P r A paid i s)
   · intro t ht;by_cases e:t=d
     · subst t;simp only [cash,ite_true]
       have p:=SmallDonor.fundedOriginal q (rows A' d) (P.wage d) (P.den*weight d) _ ?_ (rowsFit q A' f d) cert
       · simpa [x,Int.add_assoc] using p
       · rw [rowsList];obtain ⟨hl,hu⟩:=mem_Icc.mp hd
         let z:Fin 32:=⟨d-1,by omega⟩
         have e:z.val+1=d:=by dsimp [z];omega
         simpa only [e] using (listCorrect z).1
     · simpa [cash,e] using pb t ht
   · have cc:(∑t∈Icc 1 32,cash t)=(∑t∈Icc 1 32,P.base t)+x:=by
       simp [cash,Finset.sum_add_distrib,hd]
     change postedTotal P (oneRow P r i s)<(P.den*64)*550472+(∑t∈Icc 1 32,cash t)
     rw [oneRow_total,cc];dsimp [x,ownerExcess,bankTotal];omega
end Grid.Sheet
end
section
open Finset
namespace Grid.Sheet.GlobalAssignmentWindows
open Grid
def bitSeats (m:Array Nat)(i s:Cell):Bool:=(m[i.val]?.getD 0).testBit s.val
def affordableSlice (P:OriginalPost)(A:Menu)(r:Cell → Int)(limit:Int)(m:Array Nat)(a:Nat):Bool:=
 (List.range 8).all fun j=>
   let i:Cell:=⟨(a+j)%64,by omega⟩
   (A i).all fun s=> bitSeats m i s || decide (limit < r i+P.col s-quickPay P.den P.wage i s)
theorem liveOriginal (q:Board)(P:OriginalPost)(hp:0 < P.den)(A:Menu)(r:Cell → Int)(limit:Int)(m:Array Nat)
 (fit:∀i,q i∈A i)(high:550468 < Del8.original q)
 (floor:∀d∈Icc 1 32,P.base d ≤ realBill q (P.wage d) (rows A d) (P.den*weight d))
 (paid:∀j:Fin 8,paySlice P.den P.wage A r P.col (j.val*8)=true)
 (tag:postedTotal P r-bankTotal P=limit)(slices:∀j:Fin 8,affordableSlice P A r limit m (j.val*8)=true):
 ∀i,bitSeats m i (q i)=true:=by
 intro i
 let j:Fin 8:=⟨i.val/8,by omega⟩
 have rem : i.val%8<8:=by omega
 have a:=List.all_eq_true.mp (slices j) (i.val%8) (List.mem_range.mpr rem)
 have eq:(⟨(j.val*8+i.val%8)%64,by omega⟩:Cell)=i:=by apply Fin.ext;dsimp [j];omega
 dsimp only at a
 rw [eq] at a
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp a (q i) (fit i)) with yes|no
 · exact yes
 · have exceeds:=of_decide_eq_true no
   have gain:ownerExcess P r i (q i)<0:=by unfold ownerExcess;omega
   have rc:markedSalaryCheck P A r i (q i) 0=true:=by simp [markedSalaryCheck,gain]
   have stops:=markedSalaryOriginal q P hp A r fit paid floor i (q i) rfl 0 rc
   exact False.elim ((not_le_of_gt high) stops)
end Grid.Sheet.GlobalAssignmentWindows
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep68
open Grid GlobalAssignmentWindows ChairMenus
def rwage (i:Cell):Int:=(#[8192,28672,35072,62464,38912,119552,45824,130048,97792,151552,41216,285952,38912,170752,209152,223232,38912,322816,45824,346112,241152,145152,36352,500992,100352,151552,195584,366336,49152,1741055,55808,369664,115200,89088,145152,1276159,8192,102144,110848,1208831,8192,1703423,8192,247552,360960,80384,8192,1816319,45824,279552,110848,253952,8192,1200383,132352,1232127,125952,102400,8192,2217727,8192,113152,398080,317440]:Array Int)[i.val]?.getD 0
def cpay (s:Cell):Int:=(#[2561,716800,485376,386048,386048,486400,2561,2561,719872,387072,224256,150528,150528,224256,391168,2561,486400,224256,90112,32768,32768,90112,224256,485376,386048,150528,32768,0,0,32768,150528,386048,386048,150528,32768,0,0,32768,150528,386048,486400,224256,90112,32768,32768,90112,224256,485376,721920,393216,224256,150528,150528,224256,386048,2561,2561,711680,487424,386048,386048,485376,2561,2561]:Array Int)[s.val]?.getD 0
def truePost:OriginalPost:=⟨den,wage,cpay,income⟩
def live:Array Nat:=#[0x1c180000,0x182424180000,0x182424180000,0x18004242001800,0x3c24243c0000,0x1864428181422618,0x8244242241800,0x101020618,0x3c424242423c00,0x1840008181402218,0x183c66663c1800,0x3c40818180810024,0x3c24243c0000,0x1000008081004238,0x3c40008181814238,0xc02010100000000,0x3c24243c0000,0x10000010000,0x18244242241800,0x2600000000000000,0x808080000038,0x1844408181424218,0x18386666181800,0x201000000000000,0x183c42c3c3423018,0x1860428181402218,0x402000000000000,0x400000000010106,0x18004242241800,0x8000000000000000,0x18044242023800,0x601810000810024,0x1864428181422418,0x3c424242423c00,0x1840008181000218,0x4000000000000000,0x3c100000,0x24420000422400,0x24420000422400,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x3c4081818181423c,0x2600800000810106,0x3c664242663c00,0x1c30000000,0x80,0x18244242241000,0x3c4081818181023c,0x24420000422400,0x3c4081818181423c,0x3c20000000,0x40,0x1840008181000218,0x80000000000000,0x1864428181422618,0x183c42c343423c08,0x83c00000000,0x1,0x183800000000,0x183c42c3c3423c18,0x800000800026,0x2200810000810124]
theorem allBills (q:Board)(fitOriginal:∀i,q i∈possible i)(actual:∀i,q i∈scope 68 i)(d:Nat)(hd:d∈Icc 1 32):
 truePost.base d ≤ realBill q (truePost.wage d) (rows (scope 68) d) (truePost.den*weight d):=by
 change income d ≤ realBill q (wage d) (rows (scope 68) d) (den*weight d)
 rw [bill_ignores_passbook q (scope 68) possible den wage d hd]
 exact (allRawBanks q fitOriginal) d hd
theorem keep (q:Board)(fitOriginal:∀i,q i∈possible i)(fit:lives q (listed 68))(high:550468 < Del8.original q):lives q (listed 73):=by
 have actual:=(numberedScope q 68).mp fit
 have posts:∀j:Fin 8,paySlice truePost.den truePost.wage (scope 68) rwage truePost.col (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have exactDebt:postedTotal truePost rwage-bankTotal truePost=2560:=by decide +kernel
 have passes:∀j:Fin 8,affordableSlice truePost (scope 68) rwage 2560 live (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have keepers:=liveOriginal q truePost (by decide) (scope 68) rwage 2560 live actual high (allBills q fitOriginal actual) posts exactDebt passes
 have table:∀i:Cell,live[i.val]?.getD 0=allowedBits 73 i:=by decide +kernel
 intro i
 have yes:=keepers i
 change (live[i.val]?.getD 0).testBit (q i).val=true at yes
 rw [table i] at yes
 exact yes
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep68
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
open Grid AffinePanel
theorem bill83d15p513 (q:Board)(fit:∀i,q i∈scope 83 i):(513:Int) ≤ realBill q (wage 15) (rows possible 15) (den*weight 15):=by
 apply trueDividend q 83 15 (by decide) fit 513 (.owns 14 8 (.plane (-1025) 1023) (.plane (-411) (-1025)))
 decide +kernel
theorem bill92d15p1537 (q:Board)(fit:∀i,q i∈scope 92 i):(1537:Int) ≤ realBill q (wage 15) (rows possible 15) (den*weight 15):=by
 apply trueDividend q 92 15 (by decide) fit 1537 (.owns 44 0x800000 (.plane (-3073) 1023) (.plane 1023 1364))
 decide +kernel
theorem bill157d22p513 (q:Board)(fit:∀i,q i∈scope 157 i):(513:Int) ≤ realBill q (wage 22) (rows possible 22) (den*weight 22):=by
 apply trueDividend q 157 22 (by decide) fit 513 (.owns 43 8 (.plane (-1281) (-961)) (.plane (-1281) 1279))
 decide +kernel
theorem bill118d26p513 (q:Board)(fit:∀i,q i∈scope 118 i):(513:Int) ≤ realBill q (wage 26) (rows possible 26) (den*weight 26):=by
 apply trueDividend q 118 26 (by decide) fit 513 (.owns 25 0x8000000000 (.plane (-7681) 7679) (.plane 2047 (-1537)))
 decide +kernel
theorem bill12d4p513 (q:Board)(fit:∀i,q i∈scope 12 i):(513:Int) ≤ realBill q (wage 4) (rows possible 4) (den*weight 4):=by
 apply trueDividend q 12 4 (by decide) fit 513 (.owns 31 32 (.plane (-769) (-257)) (.owns 63 32 (.plane (-769) (-513)) (.plane 1279 (-1281))))
 decide +kernel
theorem bill101d4p513 (q:Board)(fit:∀i,q i∈scope 101 i):(513:Int) ≤ realBill q (wage 4) (rows possible 4) (den*weight 4):=by
 apply trueDividend q 101 4 (by decide) fit 513 (.owns 31 32 (.owns 63 32 (.plane (-769) 767) (.plane 255 (-257))) (.plane 767 (-769)))
 decide +kernel
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep92
open Grid GlobalAssignmentWindows ChairMenus
def rwage (i:Cell):Int:=(#[7168,27648,34048,61440,37888,118528,44800,129024,96768,150528,40192,284928,37888,169728,208128,222208,37888,321792,44800,345088,240128,144128,35328,499968,99328,150528,195584,365312,48128,1742592,54784,368640,114176,88064,144128,1277696,7168,101120,109824,1210368,7168,1704960,7168,246528,359936,79360,7168,1817856,44800,278528,109824,252928,7168,1201920,131328,1233664,124928,101376,7168,2219264,7168,112128,397056,316416]:Array Int)[i.val]?.getD 0
def cpay (s:Cell):Int:=(#[1024,717824,486400,387072,387072,487424,1024,1024,720896,388096,225280,151552,151552,225280,392192,1024,487424,225280,91136,33792,33792,91136,225280,486400,387072,151552,33792,1024,1024,33792,151552,387072,387072,151552,33792,1024,1024,33792,151552,387072,487424,225280,91136,33792,33792,91136,225280,486400,722944,393216,225280,151552,151552,225280,387072,1024,1024,712704,488448,387072,387072,486400,1024,1024]:Array Int)[s.val]?.getD 0
def truePost:OriginalPost:=⟨den,wage,cpay,(settleBank 15 (1537) income)⟩
def live:Array Nat:=#[0x1c180000,0x182424180000,0x182424180000,0x18004242001800,0x3c24243c0000,0x22418,0x8244242241800,0x1000208,0x4000000402000,0x1800000001000218,0x240000240000,0x2000800000000000,0x3c24243c0000,0x4000,0x40000100000008,0xc00010100000000,0x3c24243c0000,0x10000,0x18244242241800,0x2600000000000000,0x8080000018,0x1800008181000018,0x182424180000,0x1000000000000,0x20000000400000,0x1840008181000018,0x2000000000000,0x100,0x18004242001800,0x8000000000000000,0x18004242001800,0x200010000800024,0x24420000422400,0x3c424242423c00,0x1840008181000018,0x4000000000000000,0x3c100000,0x24420000422400,0x24420000422400,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x384081818180003c,0x2000000000800000,0x18004242001800,0x1c30000000,0x80,0x18244242241000,0x10000800004,0x24420000422400,0x3c4081818180003c,0x3c20000000,0x40,0x1840008181000018,0x80000000000000,0x1800008181000018,0x18004242001800,0x83c00000000,0x1,0x183800000000,0x3c424242423c00,0x2,0x2200010000800020]
theorem allBills (q:Board)(fitOriginal:∀i,q i∈possible i)(actual:∀i,q i∈scope 92 i)(d:Nat)(hd:d∈Icc 1 32):
 truePost.base d ≤ realBill q (truePost.wage d) (rows (scope 92) d) (truePost.den*weight d):=by
 change (settleBank 15 (1537) income) d ≤ realBill q (wage d) (rows (scope 92) d) (den*weight d)
 rw [bill_ignores_passbook q (scope 92) possible den wage d hd]
 exact (addInvoice q income (allRawBanks q fitOriginal) 15 (1537) (bill92d15p1537 q actual)) d hd
theorem keep (q:Board)(fitOriginal:∀i,q i∈possible i)(fit:lives q (listed 92))(high:550468 < Del8.original q):lives q (listed 177):=by
 have actual:=(numberedScope q 92).mp fit
 have posts:∀j:Fin 8,paySlice truePost.den truePost.wage (scope 92) rwage truePost.col (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have exactDebt:postedTotal truePost rwage-bankTotal truePost=1023:=by decide +kernel
 have passes:∀j:Fin 8,affordableSlice truePost (scope 92) rwage 1023 live (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have keepers:=liveOriginal q truePost (by decide) (scope 92) rwage 1023 live actual high (allBills q fitOriginal actual) posts exactDebt passes
 have table:∀i:Cell,live[i.val]?.getD 0=allowedBits 177 i:=by decide +kernel
 intro i
 have yes:=keepers i
 change (live[i.val]?.getD 0).testBit (q i).val=true at yes
 rw [table i] at yes
 exact yes
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep92
end
section
open Finset
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep131
open Grid GlobalAssignmentWindows ChairMenus
def rwage (i:Cell):Int:=(#[8192,28672,35072,62464,38912,119552,45824,129535,97792,151039,41216,285439,38912,170239,208639,220671,38912,322303,45824,345599,240639,144639,36352,500479,100352,151039,195071,365823,49152,1743103,55808,369151,115200,89088,144639,1278207,8192,102144,110848,1210879,8192,1705471,8192,247039,360447,80384,8192,1818367,45824,279039,110848,253439,8192,1202431,131839,1234175,125439,102400,8192,2219775,8192,113152,397567,316927]:Array Int)[i.val]?.getD 0
def cpay (s:Cell):Int:=(#[513,717313,485889,386561,386561,486913,513,513,720385,387585,224256,150528,150528,224256,391681,513,486913,224256,90112,32768,32768,90112,224256,485889,386561,150528,32768,0,0,32768,150528,386561,386561,150528,32768,0,0,32768,150528,386561,486913,224256,90112,32768,32768,90112,224256,485889,722433,393729,224256,150528,150528,224256,386561,513,513,712193,487937,386561,386561,485889,513,513]:Array Int)[s.val]?.getD 0
def truePost:OriginalPost:=⟨den,wage,cpay,income⟩
def live:Array Nat:=#[0x1c180000,0x182424180000,0x182424180000,0x18004242001800,0x3c24243c0000,0x22418,0x8244242241800,0x1000208,0x4000000402000,0x1800000001000218,0x240000240000,0x2000800000000000,0x3c24243c0000,0x4000,0x40000100000008,0x2000000000000,0x3c24243c0000,0x10000,0x18244242241800,0x2200000000000000,0x8080000018,0x1800008181000018,0x182424180000,0x1000000000000,0x20000000400000,0x1840008181000018,0x400000000000000,0x100,0x18004242001800,0x8000000000000000,0x18004242001800,0x200010000000024,0x24420000422400,0x3c424242423c00,0x1840008181000018,0x4000000000000000,0x3c100000,0x24420000422400,0x24420000422400,0x8000,0x43c000000,0x100000000000000,0xc38000000,0x384081818100003c,0x2,0x18004242001800,0x1c30000000,0x80,0x18244242241000,0x10000000004,0x24420000422400,0x384081818100003c,0x3c20000000,0x40,0x1840008181000018,0x80000000000000,0x1800008181000018,0x18004242001800,0x83c00000000,0x1,0x183800000000,0x3c424242423c00,0x800000,0x2200010000000020]
theorem allBills (q:Board)(fitOriginal:∀i,q i∈possible i)(actual:∀i,q i∈scope 131 i)(d:Nat)(hd:d∈Icc 1 32):
 truePost.base d ≤ realBill q (truePost.wage d) (rows (scope 131) d) (truePost.den*weight d):=by
 change income d ≤ realBill q (wage d) (rows (scope 131) d) (den*weight d)
 rw [bill_ignores_passbook q (scope 131) possible den wage d hd]
 exact (allRawBanks q fitOriginal) d hd
theorem keep (q:Board)(fitOriginal:∀i,q i∈possible i)(fit:lives q (listed 131))(high:550468 < Del8.original q):lives q (listed 112):=by
 have actual:=(numberedScope q 131).mp fit
 have posts:∀j:Fin 8,paySlice truePost.den truePost.wage (scope 131) rwage truePost.col (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have exactDebt:postedTotal truePost rwage-bankTotal truePost=512:=by decide +kernel
 have passes:∀j:Fin 8,affordableSlice truePost (scope 131) rwage 512 live (j.val*8)=true:=by intro j;fin_cases j <;> decide +kernel
 have keepers:=liveOriginal q truePost (by decide) (scope 131) rwage 512 live actual high (allBills q fitOriginal actual) posts exactDebt passes
 have table:∀i:Cell,live[i.val]?.getD 0=allowedBits 112 i:=by decide +kernel
 intro i
 have yes:=keepers i
 change (live[i.val]?.getD 0).testBit (q i).val=true at yes
 rw [table i] at yes
 exact yes
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.Sweep131
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram SettledTickets
def seatsOf (p:Fin 11):List Nat:=match p.val with
 | 0=>[82,139,33,76,48,159,60,32,81,98]
 | 1=>[16,99,35,10,162,148,50,94,45,3]
 | 2=>[88,153,165,63,11,19,116,37,38,125]
 | 3=>[47,109,149,70,145,27,179,174,161,49]
 | 4=>[102,119,55,111,61,22,8,123,127,168]
 | 5=>[104,21,36,106,62,124,24,93,130,83]
 | 6=>[118,157,101,12,167,0,141,142,64,103]
 | 7=>[173,30,135,115,144,147,136,105,143,133]
 | 8=>[166,152,132,31,138,17,170,58,172,154]
 | 9=>[180,146,107,23,89,40,108,46,84,80]
 | _=>[85,163,164,6,117]
def indexOf (n:Nat):Fin 11:=⟨((0x9300003780804682aa130006008280031793776600807707805004025400046a2700040399575646010000150009200a950090000000003000006254008004000013039100009022510008700300594502081000621040a001006:Nat) >>> (4*n))%16%11,by omega⟩
theorem paidInputs (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):excluded q seed:=by
 have bank:∀p:Fin 11,excluded q (seatsOf p):=by
   intro p;fin_cases p
   · exact payments0 q fitOriginal high
   · exact payments1 q fitOriginal high
   · exact payments2 q fitOriginal high
   · exact payments3 q fitOriginal high
   · exact payments4 q fitOriginal high
   · exact payments5 q fitOriginal high
   · exact payments6 q fitOriginal high
   · exact payments7 q fitOriginal high
   · exact payments8 q fitOriginal high
   · exact payments9 q fitOriginal high
   · exact payments10 q fitOriginal high
 have lookup:seed.all (fun n=>(seatsOf (indexOf n)).contains n)=true:=by decide +kernel
 intro n hn
 exact bank (indexOf n) n (List.contains_iff_mem.mp (List.all_eq_true.mp lookup n hn))
theorem trueTransfers (q:Board)(fitOriginal:∀i,q i∈possible i)(high:550468 < Del8.original q):usable q transitions:=by
 intro n m hm
 simp only [transitions,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
 rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · intro fit;exact Sweep68.keep q fitOriginal fit high
 · intro fit;exact Sweep92.keep q fitOriginal fit high
 · intro fit;exact Sweep131.keep q fitOriginal fit high
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
open Grid ChairProgram ChairMenus
theorem completeOriginalRoom20ThroughSmallVerifiedProgram (q:Board)(fitOriginal:∀i,q i∈possible i):Del8.original q ≤ 550468:=by
 have lookup:∀i:Cell,(possible i).all (listed 68 i)=true:=by decide +kernel
 have first:lives q (listed 68):=by intro i;exact List.all_eq_true.mp (lookup i) (q i) (fitOriginal i)
 by_contra exceeded
 have high:550468 < Del8.original q:=lt_of_not_ge exceeded
 have refresh:=trueTransfers q fitOriginal high
 have done0:=paidInputs q fitOriginal high
 have done1:=advance0 q refresh done0
 have done2:=advance1 q refresh done1
 have done3:=advance2 q refresh done2
 have done4:=advanceThreeB q refresh (advanceThreeA q refresh done3)
 have done5:=advance4 q refresh done4
 have done6:=advance5 q refresh done5
 have done7:=advance6 q refresh done6
 have done8:=advance7 q refresh done7
 have done9:=advance8 q refresh done8
 have done10:=advanceNineB q refresh (advanceNineA q refresh done9)
 have done11:=advance10 q refresh done10
 have done12:=advance11 q refresh done11
 have done13:=advance12 q refresh done12
 have done14:=advance13 q refresh done13
 exact done14 68 (by decide) first
end Grid.Sheet.Prices.PhysicalRoom20.CompletePositive.ReducedProgram
end
section
namespace Landmarks.Room20
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem paidTwentyOnOriginalMenu (q:Grid.Board)(fit:∀i,q i∈roomDomain 20 i):Del8.original q ≤ 550468 := Prices.PhysicalRoom20.CompletePositive.ReducedProgram.completeOriginalRoom20ThroughSmallVerifiedProgram q fit

private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 20 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 20,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidTwentyOnOriginalMenu q (ActualEightGridRoomGeometry.paidEntry q 20 geometry b pins ord)
end Landmarks.Room20
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom21
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,312,164,286,344,366,262,136,227,90,341,378,341,87,254,342,286,377,352,265,254,346,355,371,356,150,88,341,357,329,345,170,254,150,358,317,286,372,278,295,361,0,362,295,106,224]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => 24*Del8.x s+(-72)*Del8.y s
  | 6 => (match i.val with | 5 => (pr 3 0 342391 #[-512,0,512,1024,1536,2048,2560,3072] (s.val/8)) | 11 => (pr 3 0 342342 #[0,512,1024,1536,2048,2560,3584] (s.val/8)) | 17 => (pr 3 0 42798 #[-3584,-2560,-2048,-1536,-1024,-512,0] (s.val/8)) | _ => 0)
  | 8 => (-464)*Del8.x s+512*Del8.y s
  | 10 => (match i.val with | 9 => (pr 5 0 0x392A7CCF1248501B4255B0C8 #[12,-1240,-1236,-1114,-1110,-992,-870,-736,-622,-610,-362,-248,0,126,260,382,500,504,626,630] ((possible i).idxOf s)) | 19 => (pr 3 0 18250 #[748,-378,-134,0,1492,1736] ((possible i).idxOf s)) | 49 => (pr 5 0 0xB63D0589202705AA198E9 #[-236,-1362,-1236,-1118,-1110,-984,-870,-622,-610,-374,0,12,260,374,500,508,626,752] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 3 0 4299163201 #[0,-16384,-8192,-4096,2048] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 13 => (pr 2 2 33984 #[0,2321,7680,65536] (slash s)) | 27 => (pr 2 0 4152 #[0,7680,13824,42223] ((possible i).idxOf s)) | _ => 0)
  | 15 => (match i.val with | 14 => (match s.val with | 61 => 4096 | _ => 0) | 44 => (pr 2 0 67701 #[4096,0,2048,65536] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 13557523525 #[24192,-17632,-6788,-3948,0,5344,6496,12544,23488] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 35491243362 #[-10093,-34368,-23780,-19442,-16601,-6144,0,6912,7424] ((possible i).idxOf s)) | _ => (pr 3 2 0xE00000C6000200AD3 #[512,-8192,-238,0,2560,3072,7168] (close s)))
  | 18 => (match i.val with | 17 => (pr 2 1 0xC000D00000000008 #[0,-65536,-16384,3072] s.val) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 36 #[0,-65536,-32768] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 2 9 #[-12288,0] (back s)) | _ => (pr 2 2 8796361457667 #[0,-4096,-2624,-1640] (close s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0x8848853888716888882 #[-1631,-2834,-2474,-1874,-889,-605,-196,-1,0] ((possible i).idxOf s)) | _ => (pr 2 3 0x40000030000800000000000000 #[0,-1,320,4096] s.val))
  | 23 => (match i.val with | 45 => (pr 2 18 65538 #[0,-2048,8192] (rad s)) | _ => (pr 2 11 0x154010409040154000 #[6144,0,5632] s.val))
  | 25 => (match i.val with | 49 => (pr 2 0 270532832 #[0,1024,8192,12288] ((possible i).idxOf s)) | _ => (pr 3 0 0x4AE42D89009236A4600 #[2048,-16384,-5120,-4096,0,1024] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 3 0 4367106722 #[-65536,-262144,-131072,-16384,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => 0 | _ => (pr 3 0 262426 #[0,33792,36864,64512,110592] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 2 10 0x8202004000000001004082 #[0,4096,8192] s.val))
  | 31 => (match i.val with | 61 => (pr 1 26 1 #[0,6144] (rad s)) | _ => (pr 2 10 0x4202008000000001008082 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 10034427015 #[-9420,-23424,-23168,-17598,-14622,-5927,-2950,0,6790,6912] ((possible i).idxOf s)) | _ => (pr 4 0 23093917506 #[0,9740,12114,12717,16210,21412,24388,30016,30216] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8050,28526,34926,62697,38766,121965,45677,128809,97645,151150,41069,293304,38766,170094,208490,224812,38766,320109,45677,346022,240494,144489,36206,498908,102249,150890,195668,446724,49005,1743616,55661,364040,115053,88941,144490,1278528,8050,101997,110701,1217696,8050,1705984,8050,247129,364641,80237,8050,1825040,45677,286301,110701,257387,8050,1202944,131690,1235552,125290,102253,8050,2220624,8050,115053,399711,324047]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,715169,485421,386711,386711,559467,0,0,715171,386711,224407,150679,150679,224403,389031,0,488083,224407,90259,32914,32914,90259,224407,484437,386950,150679,32914,142,142,32914,150679,386711,387076,150679,32914,142,142,32914,150679,386711,486549,224407,90259,32914,32914,90259,224407,486810,717700,393132,224403,150679,150679,224407,386710,715169,0,0,487342,386711,386711,486168,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,2560,768,0,768,1252,1280,6656,0,52224,2048,359,2048,6912,2304,17408,7680,-1,3584,2048,1024,0,4608,113664,0,0,6144,6790]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom21
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room21
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem menuEquals21:∀i:Cell,roomDomain 21 i=Grid.Sheet.Prices.PhysicalRoom21.possible i:=fun _=>rfl
theorem paidAdditional21 (q:Board)(fit:∀i,q i∈roomDomain 21 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom21.whole q
 intro i;rw [←menuEquals21 i];exact fit i
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 21 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 21,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidAdditional21 q (ActualEightGridRoomGeometry.paidEntry q 21 geometry b pins ord)
end Landmarks.Room21
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom22
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,372,262,136,227,83,341,378,341,78,254,342,286,377,352,265,254,366,355,371,356,150,79,341,357,329,345,170,254,150,358,317,286,129,278,295,361,0,362,295,98,219]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 8 => (-790)*Del8.x s+572*Del8.y s
  | 9 => 224*Del8.x s
  | 12 => (match i.val with | 11 => (pr 1 50 1 #[0,2048] (rad s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 3 0 4572516 #[0,-3072,1536,3072,6144,7680] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 2 1 805322754 #[-4608,-3072,0,1536] s.val) | _ => (pr 2 2 34880 #[0,1536,4608] (slash s)))
  | 15 => (match i.val with | 14 => (pr 2 0 87481976084 #[2048,0,4096,8192] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 432224174935 #[20380,-18596,-15160,-14688,-4852,-3672,-1416,0,7108,10544,20852] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 645489235765 #[2256,-25704,-22268,-21796,-11960,-10780,-8524,0,3436,13272,13744] ((possible i).idxOf s)) | _ => (pr 4 0 302822094130 #[-4616,-11724,-10544,-3436,-944,0,2728,3436,6400,6636,6872] ((possible i).idxOf s)))
  | 18 => (match i.val with | 17 => (pr 2 0 70880329728 #[0,-65536,-16384,3072] ((possible i).idxOf s)) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 3 0 54042 #[-32768,-131072,-65536,-16384,-12288,0] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 2 1 8454404 #[0,12288,16384] (slash s)) | _ => (pr 1 0 8388644 #[0,-4096] s.val))
  | 22 => (match i.val with | 43 => (pr 2 0 279206449217 #[0,-2560,-2048] ((possible i).idxOf s)) | _ => 0)
  | 23 => (match i.val with | 45 => (pr 2 10 0x820000000000420000 #[0,6144,8192] s.val) | _ => (pr 2 11 69794611202 #[6144,0,5632] (close s)))
  | 27 => (match i.val with | 53 => 0 | _ => (match s.val with | 9 => -131072 | 54 => -65536 | _ => 0))
  | 28 => (match i.val with | 55 => (pr 2 1 268484610 #[9920,-6368,0,6144] s.val) | _ => (pr 3 0 637114074 #[8192,-65536,-6144,0,928,3776,13216,16384] ((possible i).idxOf s)))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[0,-2048,4096] (rad s)) | _ => (pr 2 10 0x8201004000000001004041 #[0,6144,8192] s.val))
  | 32 => (match i.val with | 63 => (pr 4 0 87266845553 #[7584,0,4224,4960,15616,16384,20480,20576,21920] ((possible i).idxOf s)) | _ => (pr 4 0 442820475220 #[-8896,-10240,-4672,-3936,0,4096,6720,7456,8192,11680,12288] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[8084,28564,34964,62352,38804,119440,45716,130799,98800,151440,41108,294540,38804,170640,209040,226882,38804,323568,45716,334220,241040,145040,36244,431198,106384,151440,199600,377584,49040,1743616,55696,350746,115088,88976,145040,1280288,8084,102032,110736,1204462,8084,1705984,8084,247440,365452,82320,8084,1828414,45716,287116,110736,257420,8084,1201376,132240,530718,125840,106384,8084,2220288,8084,113040,412812,352538]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,712788,484980,386160,387303,484980,0,0,713236,386160,224368,150640,150640,224368,390768,713236,484980,224368,90224,32876,32876,90220,224368,484980,386160,150640,32876,108,108,32876,150640,386160,386160,150640,32876,108,108,32876,150640,386160,486320,224368,90224,32876,32876,90224,224368,497268,0,390320,224368,150640,150640,224368,386160,715480,0,782300,484980,386160,386160,484980,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,0,768,-676,544,0,1280,14848,0,4608,2048,9316,2048,6912,2304,25600,19968,0,5632,2048,0,0,4608,9920,0,0,4096,11680]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom22
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room22
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom22:∀ i:Cell,roomDomain 22 i=Grid.Sheet.Prices.PhysicalRoom22.possible i:=fun _=>rfl
theorem paidRoom22 (q:Board)(fit:∀i,q i∈roomDomain 22 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom22.whole q
 intro i;rw [←fitRoom22 i];exact fit i
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 22 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 22,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom22 q (ActualEightGridRoomGeometry.paidEntry q 22 geometry b pins ord)
end Landmarks.Room22
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom23
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,308,164,286,344,367,262,136,227,82,341,378,341,76,254,342,286,377,352,265,254,370,355,371,356,150,77,341,357,329,345,170,254,150,358,317,286,128,278,295,361,0,362,295,97,218]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 4 => (-7)*Del8.x s+(-7)*Del8.y s
  | 5 => (-8)*Del8.x s+(-7)*Del8.y s
  | 6 => (match i.val with | 5 => (pr 3 0 0x10640000020040028 #[0,-512,-256,-64,-8,1024] ((possible i).idxOf s)) | 11 => (pr 2 0 268566531 #[0,-1024,-143,72] ((possible i).idxOf s)) | 17 => (pr 2 1 0x4000C000C0008000C000 #[0,-10316,-10176,-4096] s.val) | 23 => (pr 1 48 1 #[-60,0] s.val) | _ => 0)
  | 8 => (-1)*Del8.x s+(-1)*Del8.y s
  | 9 => 271*Del8.x s+232*Del8.y s
  | 10 => (match i.val with | 9 => (pr 2 3 57345 #[0,192,432,4096] s.val) | 19 => (pr 3 0 337124 #[-3072,-2854,0,4096,8192] ((possible i).idxOf s)) | 49 => (pr 3 0 0xA49260012F1C6 #[0,-12288,-8192,-4096,-2048,-256,240,2048] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 2 0 809648213 #[4096,0,1680,2048] ((possible i).idxOf s)) | 23 => (pr 1 48 1 #[-6508,0] s.val) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 4 0 4476755277687 #[-38912,-45920,-45496,-41984,-32768,-28946,-16384,0,2192] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 3 0 787 #[-39636,-39216,-6543,0,8480] ((possible i).idxOf s)) | _ => (pr 3 0 424593307 #[-16384,-4096,-256,0,4188,6144,8192] ((possible i).idxOf s)))
  | 15 => (match i.val with | 14 => (pr 3 0 0x508004D3032A98 #[0,-4096,-3072,-2816,-1417,1008,1024] ((possible i).idxOf s)) | 44 => (pr 3 0 35844667178 #[1536,-2427,-2,0,2048,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 0xAB593817246 #[14464,-6144,-6104,-6016,0,384,2086,4096,6144,13824,16421,17408] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 0x9AB58371624 #[8243,-6144,-6092,-5888,0,640,4096,6144,14080,14464,16433,17408] ((possible i).idxOf s)) | _ => (pr 2 2 35904 #[0,2048,2066,4096] (slash s)))
  | 18 => (match i.val with | 17 => (pr 2 1 0x8000C000C00080014000 #[0,16384,21312,24576] s.val) | _ => 0)
  | 19 => (match i.val with | 37 => (pr 2 3 0x30404010000000004020108000 #[0,-1984,-1983,-1920] s.val) | 56 => (pr 3 0 0x292490C8E4924924 #[-63,-66,-62,-56,0] ((possible i).idxOf s)) | _ => (pr 2 11 229377 #[0,2,8,1024] s.val))
  | 20 => (match i.val with | 19 => (pr 3 0 9175177 #[0,-16384,-8192,5536,5568] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 3 1 52445218 #[-67,-12350,-12255,0,1024] (slash s)) | _ => (pr 3 2 167772384 #[0,3742,3744,3844,3848] (slash s)))
  | 22 => (match i.val with | 43 => (pr 4 0 0x6658800676812884883 #[-1536,-2640,-2560,-2558,-2556,-1024,-32,-4,0] ((possible i).idxOf s)) | _ => (pr 3 0 0xA492431C924924 #[-78,-80,-76,-72,0] ((possible i).idxOf s)))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,6144] (rad s)) | _ => (pr 1 10 257 #[6144,0] (rad s)))
  | 24 => (match i.val with | 47 => 0 | _ => (pr 1 48 1 #[0,-4] s.val))
  | 25 => (match i.val with | 49 => (pr 3 0 26848454100257 #[8192,-2168,-1936,-1728,0,2048,4096] ((possible i).idxOf s)) | _ => (pr 3 0 0xF2D6D0B46B7126D36D #[2048,-4096,-2048,-1920,-1760,0,1536,4096] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 3 0 0xA0502D000280803 #[0,-3408,-3328,-3327,-3326,-2048] ((possible i).idxOf s)) | _ => (pr 3 0 0xD8A06000509000C01048 #[0,-7680,-7634,-7632,-7536,-6656,-4096] ((possible i).idxOf s)))
  | 27 => (match i.val with | 53 => 0 | _ => (pr 2 0 3389295 #[-32768,-131072,-65536,0] ((possible i).idxOf s)))
  | 28 => (match i.val with | 55 => (pr 3 0 2138 #[46140,0,3072,11757,52284] ((possible i).idxOf s)) | _ => (pr 4 0 8291053937713 #[47104,-16384,-4096,0,4096,8192,37455,40960,46140,50176,52284] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 1 3 297 #[0,8192] (back s)))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[-4096,-6144,0] (rad s)) | _ => (pr 1 3 297 #[0,8192] (back s)))
  | 32 => (match i.val with | 63 => (pr 4 0 3377529722245 #[52,-10194,-6144,-6016,-5632,0,7168,12544,13013,13312] ((possible i).idxOf s)) | _ => (pr 4 0 1267691305317 #[-12928,-17075,-12288,-8192,-6144,-4112,0,512,5888,6132,7168] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7614,28094,34494,61921,38365,118966,45239,123382,99180,149423,40631,292154,38334,168136,204010,225782,38335,330401,45241,345151,242376,142554,35774,499185,104012,141400,195273,373367,48567,1743511,55223,344074,114615,88503,142581,1281693,7614,99575,110263,1212231,7614,1705984,7614,244974,361977,81847,7614,1818880,45239,282732,110263,251628,7614,1202207,129781,531201,123369,101815,7614,2220491,7614,108471,396993,350967]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,714863,487515,388682,388668,487474,0,0,714941,388698,224842,151113,151113,224841,392852,718095,487514,224842,90704,33346,33346,90697,224841,487338,388682,151113,33346,578,578,33346,151113,388578,388666,151113,33346,578,578,33346,151113,388566,489003,224841,90697,33346,33346,90697,224841,488833,722715,393722,224841,151113,151113,224919,389698,0,0,716120,488956,388570,388568,488739,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-10319,768,0,265,-1406,1280,8336,0,-29765,629,14443,2048,28224,255,22944,11455,-80,5632,2044,1187,-7890,4608,52284,0,0,0,34]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom23
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room23
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom23:∀ i:Cell,roomDomain 23 i=Grid.Sheet.Prices.PhysicalRoom23.possible i:=fun _=>rfl
theorem paidRoom23 (q:Board)(fit:∀i,q i∈roomDomain 23 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom23.whole q
 intro i;rw [←fitRoom23 i];exact fit i
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 23 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 23,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom23 q (ActualEightGridRoomGeometry.paidEntry q 23 geometry b pins ord)
end Landmarks.Room23
end
section
open Finset
namespace Grid.Sheet.Prices
open Grid
namespace PhysicalRoom24
def den:Int := 1
def possible : Cell → List Cell := readNumberedRows #[351,350,344,341,344,254,343,286,274,286,344,237,344,246,150,332,344,2,344,309,164,286,344,366,262,136,227,83,341,378,341,78,254,342,286,377,352,265,254,372,355,371,356,150,79,341,357,329,345,170,254,150,358,317,286,129,278,295,361,0,362,295,98,219]
def wage (d:Nat) (i s:Cell) : Int := match d with
  | 6 => (match i.val with | 5 => (pr 3 3 0x180000040CB68C0035 #[0,1664,1792,2560,2591,3328,4096] s.val) | 11 => (pr 3 0 4427071096832 #[0,-7112,-5577,-4096,-1652] ((possible i).idxOf s)) | 17 => (pr 2 1 0x4000C000C0008000C000 #[0,-11264,-9177,-4096] s.val) | _ => 0)
  | 8 => (-879)*Del8.x s+646*Del8.y s
  | 9 => 121*Del8.x s+121*Del8.y s
  | 10 => (match i.val with | 9 => (pr 2 0 8891934208 #[0,2048,4096] ((possible i).idxOf s)) | 19 => (pr 3 0 74844 #[8192,-1023,0,1280,16384] ((possible i).idxOf s)) | 49 => (pr 4 0 0x88385488892786881 #[-3072,-3076,-2560,-2404,-2240,-2048,-1802,-439,0,512] ((possible i).idxOf s)) | _ => 0)
  | 12 => (match i.val with | 11 => (pr 3 0 3056277505617 #[4950,-8192,-4096,0,4096,6144,8192] ((possible i).idxOf s)) | _ => 0)
  | 14 => (match i.val with | 27 => (pr 3 0 346322816 #[0,-35405,-25600,-3850,5888,8192,16384,32768] ((possible i).idxOf s)) | 41 => 0 | 55 => (pr 2 1 805322754 #[6588,-3072,0,39679] s.val) | _ => (pr 3 0 174281698 #[-16384,-8192,-4096,-512,0,3773,6144,8192] ((possible i).idxOf s)))
  | 15 => (match i.val with | 14 => (pr 2 2 0x800020000000000010000082 #[0,1024,2048] s.val) | 44 => (pr 3 0 39948568 #[0,-512,1024,2048,4096] ((possible i).idxOf s)) | _ => 0)
  | 16 => (match i.val with | 31 => (pr 4 0 363235275062 #[12103,-16768,-16384,-8192,-7168,-4728,-4431,0,4288,12288] ((possible i).idxOf s)) | 47 => 0 | 63 => (pr 4 0 572441175571 #[3859,-16448,-16384,-8282,-7168,-4800,0,4216,12288] ((possible i).idxOf s)) | _ => (pr 4 0 302838665985 #[0,-4096,-2048,2048,2816,3584,4722,7008,7067,9280] ((possible i).idxOf s)))
  | 17 => (match i.val with | 50 => (pr 2 3 0x10404010000000004010108000 #[0,-2794,-2560] s.val) | _ => 0)
  | 18 => (match i.val with | 17 => (pr 3 0 1684168540160 #[0,16384,20245,20480,24576] ((possible i).idxOf s)) | _ => 0)
  | 19 => (match i.val with | 37 => (pr 2 3 0x10404010000000004010108000 #[0,-1920,-1728] s.val) | _ => 0)
  | 20 => (match i.val with | 19 => (pr 2 0 1912 #[-32768,-65536,-4096,0] ((possible i).idxOf s)) | _ => 0)
  | 21 => (match i.val with | 41 => 0 | 62 => (pr 1 58 1 #[0,12288] (rad s)) | _ => (pr 1 0 8388644 #[0,-2048] s.val))
  | 22 => (match i.val with | 43 => (pr 3 0 0x40102D000B40803 #[0,-2816,-2560,-2556,-2432,-2048] ((possible i).idxOf s)) | _ => (pr 2 3 2097156 #[0,512,2048] s.val))
  | 23 => (match i.val with | 45 => (pr 1 18 1 #[0,8192] (rad s)) | _ => (pr 1 10 257 #[6144,0] (rad s)))
  | 25 => (match i.val with | 49 => (pr 4 0 0x88387588884281886 #[-3072,-3430,-3266,-3260,-2560,-2544,-2362,-2048,0] ((possible i).idxOf s)) | _ => (pr 3 0 0x6D690B70B724ED9B6 #[2048,-1024,-512,-480,-243,0,4096] ((possible i).idxOf s)))
  | 26 => (match i.val with | 51 => (pr 3 0 0x60103D000DC0802 #[0,-3584,-3327,-3324,-3200,-2816,-2815,-2048] ((possible i).idxOf s)) | _ => (pr 2 2 0x8200000C0020000000080020800092 #[0,512,4096,8192] s.val))
  | 27 => (match i.val with | 53 => 0 | _ => (match s.val with | 9 => -65536 | 54 => -32768 | _ => 0))
  | 28 => (match i.val with | 55 => (pr 2 1 268484610 #[0,-43103,768,6912] s.val) | _ => (pr 3 0 712513627 #[4096,-32768,-1408,0,5424,33792,45455] ((possible i).idxOf s)))
  | 29 => (match i.val with | 57 => (pr 1 26 256 #[0,-4096] (rad s)) | _ => (pr 1 3 297 #[0,8192] (back s)))
  | 31 => (match i.val with | 61 => (pr 2 26 65538 #[-4096,-6144,0] (rad s)) | _ => (pr 1 3 297 #[0,8192] (back s)))
  | 32 => (match i.val with | 63 => (pr 4 0 165114311557 #[-3705,-8704,-8512,-5610,-5120,0,1792,2048,4496,5632] ((possible i).idxOf s)) | _ => (pr 4 0 442804676692 #[-4096,-5120,-1380,-1024,0,4096,6008,6144,8960,9216] ((possible i).idxOf s)))
  | _ => 0
def rent (i:Cell) : Int := (#[7841,28321,34721,62113,38561,121555,45473,130004,98409,149431,40865,290366,38561,168387,207031,224914,38561,330349,45473,342961,239031,143031,36001,429621,105665,149431,197350,376156,48801,1743616,55457,344659,114849,88737,143031,1280172,7841,99873,110497,1203033,7841,1705984,7841,245431,363659,82081,7841,1829555,45473,279666,107703,252081,7841,1202702,130231,529938,123831,102049,7841,2220288,7841,108705,411023,340429]:Array Int)[i.val]?.getD 0
def chair (i:Cell) : Int := (#[0,714697,486992,388169,388795,487198,0,0,714699,388169,224844,150879,150879,224607,392186,716387,488725,224607,90463,33119,33119,90463,224607,487504,388169,150879,33119,351,351,33119,150879,388169,388169,150879,33119,351,351,33119,150879,388169,487654,224607,90463,33119,33119,90463,224607,488527,783350,391450,224607,150879,150879,224607,388169,717612,0,0,486766,388169,388169,486998,0,0]:Array Int)[i.val]?.getD 0
def income (i:Nat) : Int := (#[0,0,0,256,0,0,-12163,768,-1002,526,-779,1280,11606,0,9583,2048,8543,-746,27157,384,17408,19968,0,5632,2048,1154,-255,4608,5424,0,0,0,391]:Array Int)[i]?.getD 0
theorem whole (q:Board) (fit:∀i,q i∈possible i) : Del8.original q ≤ 550468 := by
  apply wholeOriginal q possible fit den (by decide) wage rent chair income
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · decide +kernel
end PhysicalRoom24
end Grid.Sheet.Prices
end
section
namespace Landmarks.Room24
open Grid Grid.Sheet Grid.Sheet.Entry52
theorem fitRoom24:∀ i:Cell,roomDomain 24 i=Grid.Sheet.Prices.PhysicalRoom24.possible i:=fun _=>rfl
theorem paidRoom24 (q:Board)(fit:∀i,q i∈roomDomain 24 i):Del8.original q ≤ 550468:=by
 apply Grid.Sheet.Prices.PhysicalRoom24.whole q
 intro i;rw [←fitRoom24 i];exact fit i
private theorem geometry : ∀ i:Fin 64, ActualEightGridRoomGeometry.tileSeatMatch 24 i=true := by intro i; fin_cases i <;> decide +kernel
theorem low (q:Grid.Board)(b:∀i,ActualEightGridRoomGeometry.base i (q i)=true)
 (pins:∀e∈ActualEightGridRoomGeometry.pinsAt 24,q e.1=e.2)(ord:q 31<q 63) : Del8.original q ≤ 550468 :=
 paidRoom24 q (ActualEightGridRoomGeometry.paidEntry q 24 geometry b pins ord)
end Landmarks.Room24
end
section
namespace Landmarks
open ActualEightGridRoomGeometry
open Grid.Sheet.Entry52
theorem actualLeaf3 : H3 := by
 intro q b rank place high
 change 550468 < Del8.original q at high
 change ∀i,base i (q i)=true at b
 obtain ⟨n,raw⟩:=branch_root q b
 have exactPins:=compelsOtherPins q n b raw
 fin_cases n
 · have e:q 35=6:=raw (35,6) (by decide)
   omega
 · have e:q 35=15:=raw (35,15) (by decide)
   omega
 · have e:q 35=48:=raw (35,48) (by decide)
   omega
 · have e:q 35=55:=raw (35,55) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · have e:q 35=57:=raw (35,57) (by decide)
   omega
 · exact ((not_le_of_gt high) (Room16.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room17.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room18.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room19.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room20.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room21.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room22.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room23.low q b exactPins rank)).elim
 · exact ((not_le_of_gt high) (Room24.low q b exactPins rank)).elim
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=8:=raw (53,8) (by decide)
   rw [e];decide
 · have e:q 53=15:=raw (53,15) (by decide)
   rw [e];decide
 · have e:q 53=48:=raw (53,48) (by decide)
   rw [e];decide
 · have e:q 53=55:=raw (53,55) (by decide)
   rw [e];decide
 · have e:q 53=57:=raw (53,57) (by decide)
   rw [e];decide
end Landmarks
end
end WholeLandmarkOnTheActualGrid3

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := WholeLandmarkOnTheActualGrid3.Landmarks.actualLeaf3
