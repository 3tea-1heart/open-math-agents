import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- The normalized Delacorte formula follows @thehalvo and @sbkoth; Pavlovsky reported the value for the 8 by 8 board. The genuine original grid bounds below use the displayed integral physical salaries. -/
section
/- Original physical grid bound. Four-corner normalization follows @thehalvo and @sbkoth; Pavlovsky reported the value 137617. -/
namespace OriginalChairOwnersAndMenus
def s0 : Array ℕ := #[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]
def s1 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]
def s2 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s3 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]
def s4 : Array ℕ := #[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]
def s5 : Array ℕ := #[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]
def s6 : Array ℕ := #[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]
def s8 : Array ℕ := #[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
def s9 : Array ℕ := #[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]
def s12 : Array ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]
def s13 : Array ℕ := #[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]
def s15 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s17 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s18 : Array (Array ℕ) := #[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[10],#[11],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[],#[21],#[11,22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[11],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[6,14,21],#[],#[11,22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[11],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]]
def s20 : Array ℕ := #[5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5]
def s24 : Array ℕ := #[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s31 : Array ℕ := #[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]
def s34 : Array (Fin 64) := #[10,21,32,43,54]
def s46 : Array ℕ := #[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
def s49 : Array (Fin 64) := #[12,25,38,51]
def s51 : Array (Fin 64) := #[8,17,26,44,53,62]
def s52 : Array (Fin 64) := #[15,31,63]
def s53 : Array (Fin 64) := #[16,33,50]
def s54 : Array (Fin 64) := #[18,37,56]
def s56 : Array (Fin 64) := #[7,15,31,39,55,63]
def s61 : Array (Fin 64) := #[9,19,39,49]
def s68 : Array (Fin 64) := #[29,59]
def s70 : Array (Fin 64) := #[47]
def s72 : Array (Fin 64) := #[13,27,41,55]
def s74 : Array (Fin 64) := #[23,47]
def s77 : Array (Fin 64) := #[20,41,62]
def s80 : Array (Fin 64) := #[35]
def s83 : Array (Fin 64) := #[8,17,26,44,62]
def s85 : Array (Fin 64) := #[11,23,29,35,47,59]
def s88 : Array (Fin 64) := #[11,23,29,35,47,53,59]
def s93 : Array (Fin 64) := #[5,17,41,53]
def s94 : Array (Fin 64) := #[19,29,59]
def s95 : Array (Fin 64) := #[9,39,49]
end OriginalChairOwnersAndMenus
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
section
namespace OriginalBoard8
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

end OriginalBoard8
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
namespace OriginalBoard8.SharedBank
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
end OriginalBoard8.SharedBank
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
namespace OriginalBoard8.SharedBank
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
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.SharedBank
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
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.StaticAssignments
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
end OriginalBoard8.StaticAssignments
end

section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end
end
section
section
namespace OriginalBoard8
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
end OriginalBoard8
end

section
namespace OriginalBoard8.SharedBank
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
end OriginalBoard8.SharedBank
end

section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.SharedBank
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
end OriginalBoard8.SharedBank
end
end
section
section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8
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
end OriginalBoard8
end

section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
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
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs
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
end OriginalBoard8.Tariffs
end

section
namespace OriginalBoard8.Tariffs.Invoices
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
end OriginalBoard8.Tariffs.Invoices
end
end
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset SharedBank
def survivingRow (c:Sheet)(m:Nat)(seats:Cell→List Cell)(i:Cell):Bool:=
 (seats i).all fun s=>if c.quickAllow m i s then decide (c.salary i s≤c.row i+c.col s) else true
def survivingPage (c:Sheet)(m:Nat)(seats:Cell→List Cell)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;(c.purse d).quickAccept c.frame m d (c.rate d))
theorem trueConditionedUpper(c:Sheet)(m:Nat)(seats:Cell→List Cell)(goal:ℤ)(q:Board)
    (all:∀j:Fin 8,survivingPage c m seats j=true)
    (valid:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
    (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(board:∀i,q i∈seats i):original q≤4*goal:=by
 have core:c.scale*original q≤c.total:=by
   apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>s∈seats i ∧ c.allows i s=true) (fun i=>⟨board i,c.permitted q f h i⟩) c.row c.col c.low
   · intro i s ih
     let j:Fin 8:=⟨i.val/8,by omega⟩
     let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
     obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
     have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
     have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
     change survivingRow c m seats (tile j k)=true at ok
     rw [index] at ok
     have sm:=List.all_eq_true.mp ok s ih.1
     have allowed:c.quickAllow m i s=true:=(c.allowCorrect m valid i s).symm.trans ih.2
     rw [c.trueSalary i s men]
     simpa [allowed] using sm
   · intro d hd
     obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
     let j:Fin 8:=⟨(d-1)/4,by omega⟩
     let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
     obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
     have paid:=List.all_eq_true.mp bills k (List.mem_finRange k)
     have index:divisor j k=d:=by dsimp [divisor,j,k];omega
     dsimp only at paid
     rw [index] at paid
     have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
     have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
     have nonnegative:0≤c.rate d:=by rw [rate];positivity
     rw [←Tariff.quickCorrect _ c.frame m _ _ valid] at paid
     have b:=(c.purse d).everyFeeIsGenuine c.frame q d (c.rate d) nonnegative f paid
     change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
     rw [←mul_assoc,←rate]
     exact b
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt core low)
 have four:original q=4*OriginalGridArithmetic.original q:=OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end OriginalBoard8.Tariffs.Invoices
end
section
namespace OriginalBoard8.Coverage
abbrev Pin:=Cell×Cell
abbrev CoverMask:=Cell×Nat
def holdsPins(q:Board)(p:List Pin):Prop:=∀z∈p,q z.1=z.2
def holdsMasks(q:Board)(p:List CoverMask):Prop:=∀z∈p,z.2.testBit (q z.1).val=true
def permit (p:List Pin)(i s:Cell):Bool:=p.all fun z=>if i=z.1 then decide (s=z.2) else decide (s≠z.2)
theorem permitted(q:Board)(p:List Pin)(h:holdsPins q p)(i:Cell):permit p i (q i)=true:=by
 apply List.all_eq_true.mpr
 intro z hz
 by_cases e:i=z.1
 · simpa only [e,if_true,decide_eq_true_eq] using h z hz
 · simp only [e,if_false,decide_eq_true_eq]
   exact fun bad=>e (q.injective (bad.trans (h z hz).symm))
def prior (p:List CoverMask)(i s:Cell):Bool:=p.all fun z=>if i=z.1 then z.2.testBit s.val else true
theorem seen(q:Board)(p:List CoverMask)(h:holdsMasks q p)(i:Cell):prior p i (q i)=true:=by
 apply List.all_eq_true.mpr
 intro z hz
 by_cases e:i=z.1
 · simpa only [e,if_true] using h z hz
 · simp only [e,if_false]
structure Child where
 mask:Nat
 onlySeat:Option Cell
 row:Nat
deriving Inhabited
inductive Node where
 | leaf (name:Nat)
 | split (owner:Cell)(edges:List Child)
deriving Inhabited
structure Atlas where
 nodes:Array Node
 masks:Array (List CoverMask)
def Atlas.node(t:Atlas)(i:Nat):Node:=(t.nodes[i]?).getD (.leaf 0)
def Atlas.book(t:Atlas)(i:Nat):List CoverMask:=(t.masks[i]?).getD []
def Child.safe(c:Child):Bool:=match c.onlySeat with
 | none=>true
 | some a=>(List.finRange 64).all fun s=>if c.mask.testBit s.val then decide (s=a)else true
def Child.extend(c:Child)(i:Cell)(p:List Pin):List Pin:=match c.onlySeat with
 | none=>p
 | some a=>(i,a)::p
theorem Child.remains(c:Child)(i:Cell)(q:Board)(p:List Pin)(hp:holdsPins q p)
 (ok:c.safe=true)(inMask:c.mask.testBit (q i).val=true):holdsPins q (c.extend i p):=by
 cases ce:c.onlySeat with
 | none=>simpa only [extend,ce] using hp
 | some a=>
  have h:(List.finRange 64).all (fun s=>if c.mask.testBit s.val then decide (s=a)else true)=true:=by
   simpa only [safe,ce] using ok
  have one:=List.all_eq_true.mp h (q i) (List.mem_finRange _)
  have exactSeat:q i=a:=by simpa only [inMask,if_true,decide_eq_true_eq] using one
  intro z hz
  change z∈c.extend i p at hz
  simp only [extend,ce,List.mem_cons] at hz
  rcases hz with rfl|hprev
  · exact exactSeat
  · exact hp z hprev
def Atlas.exhaust(t:Atlas):Nat→Nat→List Pin→List CoverMask→Bool
 | 0,_,_,_=>false
 | n+1,k,p,v=>match t.node k with
  | .leaf b=>decide (b<t.masks.size) && (t.book b).all fun z=>
    (List.finRange 64).all fun s=>if permit p z.1 s && prior v z.1 s then z.2.testBit s.val else true
  | .split i es=>((List.finRange 64).all fun s=>if permit p i s && prior v i s then es.any (fun o=>o.mask.testBit s.val) else true) &&
     es.all (fun c=>c.safe && t.exhaust n c.row (c.extend i p) ((i,c.mask)::v))
theorem Atlas.reachesRealPrice(t:Atlas)(n k:Nat)(p:List Pin)(v:List CoverMask)(q:Board)
 (hp:holdsPins q p)(hv:holdsMasks q v)(h:t.exhaust n k p v=true):
 ∃b:Nat,b<t.masks.size ∧ holdsMasks q (t.book b):=by
 induction n generalizing k p v with
 | zero=>simp only [exhaust,Bool.false_eq_true] at h
 | succ n ih=>
  cases ee:t.node k with
  | leaf b=>
   simp only [exhaust,ee,Bool.and_eq_true,decide_eq_true_eq] at h
   refine ⟨b,h.1,?_⟩
   intro z hz
   have paid:=List.all_eq_true.mp (List.all_eq_true.mp h.2 z hz) (q z.1) (List.mem_finRange _)
   simpa only [permitted q p hp,seen q v hv,Bool.and_self,true_and,if_true] using paid
  | split i es=>
   simp only [exhaust,ee,Bool.and_eq_true] at h
   have width:=List.all_eq_true.mp h.1 (q i) (List.mem_finRange _)
   have inside:es.any (fun c=>c.mask.testBit (q i).val)=true:=by
    simpa only [permitted q p hp,seen q v hv,Bool.and_self,true_and,if_true] using width
   obtain ⟨c,hc,hm⟩:=List.any_eq_true.mp inside
   obtain ⟨safe,future⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 c hc)
   apply ih c.row (c.extend i p) ((i,c.mask)::v) (c.remains i q p hp safe hm) _ future
   intro z hz
   rcases List.mem_cons.mp hz with rfl|hz'
   · exact hm
   · exact hv z hz'
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage
def full : Nat := 2^64-1
def singleton (x:Cell) : Nat := 2^x.val
theorem finiteFull : ∀s:Cell,full.testBit s.val=true:=by decide +kernel
theorem singletonTruth : ∀x s:Cell,(singleton x).testBit s.val=decide (s=x):=by decide +kernel
def allowedByPin (i:Cell)(z:Pin):Nat:=if i=z.1 then singleton z.2 else full ^^^ singleton z.2
def pinSeats(i:Cell):List Pin→Nat
 | []=>full
 | z::zs=>allowedByPin i z &&& pinSeats i zs
theorem includesPins(q:Board)(i:Cell)(p:List Pin)(hp:holdsPins q p):(pinSeats i p).testBit (q i).val=true:=by
 induction p with
 | nil=>exact finiteFull _
 | cons z zs ih=>
  have h:q z.1=z.2:=hp z (List.mem_cons_self ..)
  have tail:=ih (fun w hw=>hp w (List.mem_cons_of_mem _ hw))
  rw [pinSeats,Nat.testBit_and,tail,Bool.and_true]
  by_cases e:i=z.1
  · simp [allowedByPin,e,singletonTruth,h]
  · have ne:q i≠z.2:=fun bad=>e (q.injective (bad.trans h.symm))
    simp [allowedByPin,e,Nat.testBit_xor,finiteFull,singletonTruth,ne]
def conditionSeats(i:Cell):List CoverMask→Nat
 | []=>full
 | z::zs=>if i=z.1 then z.2 &&& conditionSeats i zs else conditionSeats i zs
theorem includesConditions(q:Board)(i:Cell)(p:List CoverMask)(hp:holdsMasks q p):(conditionSeats i p).testBit (q i).val=true:=by
 induction p with
 | nil=>exact finiteFull _
 | cons z zs ih=>
  have h:=hp z (List.mem_cons_self ..)
  have tail:=ih (fun w hw=>hp w (List.mem_cons_of_mem _ hw))
  by_cases e:i=z.1
  · rw [conditionSeats,if_pos e,Nat.testBit_and,tail,Bool.and_true];simpa only [e] using h
  · simpa only [conditionSeats,if_neg e] using tail
def possible (p:List Pin)(v:List CoverMask)(i:Cell):Nat:=pinSeats i p &&& conditionSeats i v
theorem included(q:Board)(p:List Pin)(v:List CoverMask)(i:Cell)
 (hp:holdsPins q p)(hv:holdsMasks q v):(possible p v i).testBit (q i).val=true:=by
 simp only [possible,Nat.testBit_and,includesPins q i p hp,includesConditions q i v hv,Bool.and_self]
def contained (m n:Nat):Bool:=decide (m &&& n=m)
theorem inside {m n s:Nat} (h:contained m n=true)(v:m.testBit s=true):n.testBit s=true:=by
 have e:m &&& n=m:=of_decide_eq_true h
 have a:=congrArg (fun u:Nat=>u.testBit s) e
 simpa only [Nat.testBit_and,v,Bool.true_and] using a
def unionEdges:List Child→Nat
 | []=>0
 | c::cs=>c.mask ||| unionEdges cs
theorem chooseEdge (es:List Child)(s:Nat)(h:(unionEdges es).testBit s=true):
 ∃c∈es,c.mask.testBit s=true:=by
 induction es with
 | nil=>simp [unionEdges] at h
 | cons c cs ih=>
  rw [unionEdges,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with a|b
  · exact ⟨c,List.mem_cons_self ..,a⟩
  · obtain ⟨e,he,ed⟩:=ih b
    exact ⟨e,List.mem_cons_of_mem c he,ed⟩
def Child.uniquePin (c:Child):Bool:=match c.onlySeat with
 | none=>true
 | some a=>contained c.mask (singleton a)
theorem Child.truthful (c:Child)(h:c.uniquePin=true):c.safe=true:=by
 cases ce:c.onlySeat with
 | none=>simp only [safe,ce]
 | some a=>
  have u:contained c.mask (singleton a)=true:=by simpa only [uniquePin,ce] using h
  simpa only [safe,ce,List.all_eq_true] using
   (show ∀s∈List.finRange 64,(if c.mask.testBit s.val then decide (s=a)else true)=true from by
    intro s _
    by_cases has:c.mask.testBit s.val=true
    · simpa only [has,if_true,←singletonTruth] using inside u has
    · simp [has])
def Atlas.cover(t:Atlas):Nat→Nat→List Pin→List CoverMask→Bool
 | 0,_,_,_=>false
 | n+1,k,p,v=>match t.node k with
  | .leaf b=>decide (b<t.masks.size) && (t.book b).all (fun z=>contained (possible p v z.1) z.2)
  | .split i es=>contained (possible p v i) (unionEdges es) &&
    es.all (fun c=>c.uniquePin && t.cover n c.row (c.extend i p) ((i,c.mask)::v))
theorem Atlas.reachesOriginal (t:Atlas)(n k:Nat)(p:List Pin)(v:List CoverMask)(q:Board)
 (hp:holdsPins q p)(hv:holdsMasks q v)(h:t.cover n k p v=true):
 ∃b:Nat,b<t.masks.size ∧ holdsMasks q (t.book b):=by
 induction n generalizing k p v with
 | zero=>simp only [cover,Bool.false_eq_true] at h
 | succ n ih=>
  cases ee:t.node k with
  | leaf b=>
   simp only [cover,ee,Bool.and_eq_true,decide_eq_true_eq] at h
   exact ⟨b,h.1,fun z hz=>inside (List.all_eq_true.mp h.2 z hz) (included q p v z.1 hp hv)⟩
  | split i es=>
   simp only [cover,ee,Bool.and_eq_true] at h
   obtain ⟨c,hc,hm⟩:=chooseEdge es (q i).val (inside h.1 (included q p v i hp hv))
   obtain ⟨u,nxt⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 c hc)
   apply ih c.row (c.extend i p) ((i,c.mask)::v) (c.remains i q p hp (c.truthful u) hm) _ nxt
   intro z hz
   rcases List.mem_cons.mp hz with rfl|hs
   · exact hm
   · exact hv z hs
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage.FastPair48And23
def atlas:Atlas:=⟨#[.split 19 [⟨6556818844977987454,none,1⟩,⟨140737488355328,some 47,2⟩,⟨288230376151711744,some 58,3⟩,⟨2305843009213693952,some 61,7⟩],
.leaf 0,
.leaf 1,
.split 53 [⟨8826773794661072764,none,4⟩,⟨2,some 1,5⟩,⟨36028797018963968,some 55,6⟩],
.leaf 2,
.leaf 3,
.leaf 4,
.split 53 [⟨6809161161599090556,none,8⟩,⟨2,some 1,9⟩,⟨36028797018963968,some 55,10⟩],
.leaf 5,
.leaf 6,
.leaf 7],#[
[(11,8388608),(19,6556818844977987454),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(59,1)],
[(11,8388608),(19,140737488355328),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,8826773794661072764),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,2),(59,1)],
[(11,8388608),(19,288230376151711744),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,36028797018963968),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,6809161161599090556),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,2),(59,1)],
[(11,8388608),(19,2305843009213693952),(23,281474976710656),(29,9223372036854775808),(35,72057594037927936),(47,128),(53,36028797018963968),(59,1)]]⟩
def base:List Pin:=[(59,0),(29,63),(47,7),(35,56),(23,48),(11,23)]
theorem checked:atlas.cover 3 0 base []=true:=by decide +kernel
theorem covers(q:Board)(h60:q 59=0)(h30:q 29=63)(h48:q 47=7)(h36:q 35=56)(h24:q 23=48)(h12:q 11=23):∃b:Nat,b<atlas.masks.size ∧ holdsMasks q (atlas.book b):=by
 apply atlas.reachesOriginal 3 0 base [] q _ _ checked
 · intro z hz
   simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hz
   rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
   · exact h60
   · exact h30
   · exact h48
   · exact h36
   · exact h24
   · exact h12
 · intro z hz
   exact False.elim (List.not_mem_nil hz)
end OriginalBoard8.Coverage.FastPair48And23
end
section
namespace OriginalBoard8.Tariffs.Rooms
open Finset
def room(a b:Cell):Prop:=∀q:Board,q 59=0→q 29=63→q 47=7→q 35=56→q 23=a→q 11=b → original q≤550468
end OriginalBoard8.Tariffs.Rooms
end
section
namespace OriginalBoard8.Coverage
open Tariffs
def checksPhysical (ms:List CoverMask)(c:Sheet):Bool:=(List.finRange 64).all fun i=>
 let z:=conditionSeats i ms
 (if i∈c.frame.pinned then contained z (singleton (c.frame.pos i)) else true) &&
  contained z (c.allowedSeats[i.val]?.getD (2^64-1))
theorem earnsPhysical(q:Board)(ms:List CoverMask)(c:Sheet)(hit:holdsMasks q ms)
 (ok:checksPhysical ms c=true):c.frame.holds q ∧ ∀i,c.extra i (q i)=true:=by
 have one (i:Cell):=(List.all_eq_true.mp ok) i (List.mem_finRange _)
 constructor
 · intro i pin
   have h:=Bool.and_eq_true_iff.mp (one i)
   have b:contained (conditionSeats i ms) (singleton (c.frame.pos i))=true:=by simpa only [if_pos pin] using h.1
   exact of_decide_eq_true (by simpa only [singletonTruth] using inside b (includesConditions q i ms hit))
 · intro i
   have h:=Bool.and_eq_true_iff.mp (one i)
   exact inside h.2 (includesConditions q i ms hit)
theorem boundOfActualVisit(t:Atlas)(b:Nat)(q:Board)(c:Sheet)(hit:holdsMasks q (t.book b))
 (ok:checksPhysical (t.book b) c=true)
 (bound:c.frame.holds q → (∀i,c.extra i (q i)=true) → OriginalBoard8.original q≤550468):
 OriginalBoard8.original q≤550468:=by
 obtain ⟨f,h⟩:=earnsPhysical q (t.book b) c hit ok
 exact bound f h
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Coverage
open Tariffs
abbrev trueFirstRegionScore (j:Nat):Prop:=∀q:Board,q 59=0 → q 29=63 → q 47=7 → q 35=56 →
 holdsMasks q (FastPair48And23.atlas.book j) → original q≤550468
end OriginalBoard8.Coverage
end
section
namespace OriginalBoard8.Tariffs.ActualNumberedPairScope
open Finset SharedBank
def finitePairs(p:PairPrices)(seats:Cell→List Cell)(rate:ℤ):Bool:=
 (seats p.a).all fun s=>(seats p.b).all fun t=>if s != t then
 decide (p.floor≤physicalPairBill rate p.offX p.offY p.wageA p.wageB s t) else true
def literalPair(p:PairPrices)(f:Frame)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell):Bool:=
 (decide (p.truth f d ∧ (∑j∈range p.fixed.size,x (f.pos (p.frozen j)))=p.offX ∧
 (∑j∈range p.fixed.size,y (f.pos (p.frozen j)))=p.offY)) && finitePairs p seats rate
theorem truePair(p:PairPrices)(f:Frame)(q:Board)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell)
 (held:f.holds q)(coverSeats:∀i,q i∈seats i)(ok:literalPair p f d rate seats=true):
 p.floor≤rate*physicalSquare d q+∑i,p.fee i (q i):=by
 obtain ⟨header,pairs⟩:=Bool.and_eq_true_iff.mp ok
 obtain ⟨⟨cover,apart,df,dx,pinned,distinct,_,_⟩,sx,sy⟩:=of_decide_eq_true header
 have ex: q p.a ≠ q p.b:=fun h=>distinct (q.injective h)
 have row:=List.all_eq_true.mp pairs (q p.a) (coverSeats _)
 have bill:=List.all_eq_true.mp row (q p.b) (coverSeats _)
 have cost:p.floor≤physicalPairBill rate p.offX p.offY p.wageA p.wageB (q p.a) (q p.b):=by simpa [ex] using bill
 have ax:=pairPhysicalSum q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) x cover apart df dx (fun j hj=>held _ (pinned j hj))
 have ay:=pairPhysicalSum q d p.fixed.size p.a p.b p.frozen (fun j=>f.pos (p.frozen j)) y cover apart df dx (fun j hj=>held _ (pinned j hj))
 unfold physicalSquare
 rw [ax,ay,sx,sy]
 change _≤_+∑i,twoRowFee p.a p.b p.wageA p.wageB i (q i)
 rw [exactTwoRowPayroll]
 simpa [physicalPairBill,add_assoc] using cost
def physicalCheck(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell):Bool:=match t with
 | .two p=>literalPair p f d rate seats
 | other=>other.quickAccept f m d rate
theorem paid(t:Tariff)(f:Frame)(m:ℕ)(valid:f.matches m)(q:Board)(d:ℕ)(rate:ℤ)(seats:Cell→List Cell)
 (nonneg:0≤rate)(held:f.holds q)(allowed:∀i,q i∈seats i)(ok:physicalCheck t f m d rate seats=true):
 t.floor d rate≤rate*physicalSquare d q+∑i,t.wage rate i (q i):=by
 cases t with
 | two p=>exact truePair _ _ _ _ _ _ held allowed ok
 | _ =>apply Tariff.everyFeeIsGenuine _ f q d rate nonneg held
       rw [Tariff.quickCorrect _ f m d rate valid]
       exact ok
end OriginalBoard8.Tariffs.ActualNumberedPairScope
end
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset SharedBank
def doublyScopedPage(c:Sheet)(m:Nat)(seats:Cell→List Cell)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k; ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) seats)
theorem actualBothBound(c:Sheet)(m:Nat)(seats:Cell→List Cell)(goal:ℤ)(q:Board)
    (all:∀j:Fin 8,doublyScopedPage c m seats j=true)
    (valid:c.frame.matches m)(men:decide c.exactMenu=true)(pos:0<c.scale)(low:c.total<c.scale*(4*(goal+1)))
    (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(board:∀i,q i∈seats i):original q≤4*goal:=by
 have core:c.scale*original q≤c.total:=by
   apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>s∈seats i ∧ c.allows i s=true) (fun i=>⟨board i,c.permitted q f h i⟩) c.row c.col c.low
   · intro i s ih
     let j:Fin 8:=⟨i.val/8,by omega⟩
     let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
     obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
     have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
     have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
     change survivingRow c m seats (tile j k)=true at ok
     rw [index] at ok
     have sm:=List.all_eq_true.mp ok s ih.1
     have allowed:c.quickAllow m i s=true:=(c.allowCorrect m valid i s).symm.trans ih.2
     rw [c.trueSalary i s men]
     simpa [allowed] using sm
   · intro d hd
     obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
     let j:Fin 8:=⟨(d-1)/4,by omega⟩
     let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
     obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
     have paid:=List.all_eq_true.mp bills k (List.mem_finRange k)
     have index:divisor j k=d:=by dsimp [divisor,j,k];omega
     dsimp only at paid
     rw [index] at paid
     have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
     have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
     have nonnegative:0≤c.rate d:=by rw [rate];positivity
     have b:=ActualNumberedPairScope.paid (c.purse d) c.frame m valid q d (c.rate d) seats nonnegative f board paid
     change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
     rw [←mul_assoc,←rate]
     exact b
 have cut:original q<4*(goal+1):=by
   by_contra! deny
   exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny (le_of_lt pos))) (lt_of_le_of_lt core low)
 have four:original q=4*OriginalGridArithmetic.original q:=OriginalGridArithmetic.genuineCenteredValueIsFourTimesAnInteger q
 omega
end OriginalBoard8.Tariffs.Invoices
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant
open Finset
theorem foldBound (b d:ℤ)(l:List ℤ)(v:ℤ)(start:b≤d*v)(other:∀x∈l,b≤d*x):
 b≤d*l.foldl min v:=by
 induction l generalizing v with
 | nil => exact start
 | cons a t ih =>
   change b≤d*t.foldl min (min v a)
   apply ih
   · rcases le_total v a with h|h
     · simpa [min_eq_left h] using start
     · simpa [min_eq_right h] using other a (by simp)
   · exact fun x hx=>other x (List.mem_cons_of_mem _ hx)
theorem computeDominates (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤7*j,p j z≤d*large)
 (arc:∀j<n,∀z≤7*j,∀c:Fin 8,p (j+1) (z+c.val)≤p j z+d*get rows j c.val):
 ∀j≤n,∀z≤7*j,p j z≤d*look (compute rows large j) z:=by
 intro j
 induction j with
 | zero =>
   intro _ z hz
   have e:z=0:=by omega
   subst z
   simpa [look,compute] using origin
 | succ j ih =>
   intro hj z hz
   have h: z<7*(j+1)+1:=by omega
   let old:=compute rows large j
   let vals:List ℤ:=(List.finRange 8).map (proposed rows large j old z)
   have lower:p (j+1) z≤d*vals.foldl min large:=by
     apply foldBound _ _ _ _ (infinity _ hj _ hz)
     intro t ht
     obtain ⟨c,_,rfl⟩:=List.mem_map.mp ht
     dsimp only [proposed]
     split
     next cond =>
       obtain ⟨left,small⟩:=cond
       have rest:=ih (by omega) (z-c.val) small
       have one:=arc j (by omega) (z-c.val) small c
       rw [Nat.sub_add_cancel left] at one
       dsimp only [old]
       rw [mul_add]
       linarith
     next no => exact infinity _ hj _ hz
   simpa [vals,old,look,compute,next,h] using lower
theorem ordinaryFinalCheckOfPotentials (rows:Table)(large d:ℤ)(n:ℕ)(p:ℕ→ℕ→ℤ)(rate shift floor:ℤ)(pos:0<d)
 (origin:p 0 0≤0)(infinity:∀j≤n,∀z≤7*j,p j z≤d*large)
 (arc:∀j<n,∀z≤7*j,∀c:Fin 8,p (j+1) (z+c.val)≤p j z+d*get rows j c.val)
 (last:∀z≤7*n,d*floor≤d*tax rate shift z+p n z):
 finalCheck n rate shift floor large rows=true:=by
 unfold finalCheck
 apply List.all_eq_true.mpr
 intro z hz
 have bound:z≤7*n:=by have:=List.mem_range.mp hz;omega
 have h:=computeDominates rows large d n p pos origin infinity arc n (by omega) z bound
 have t:=last z bound
 apply decide_eq_true
 by_contra! deny
 have neg:=mul_lt_mul_of_pos_left deny pos
 rw [mul_add] at neg
 linarith
/-- Each row gives eight one-dimensional inequalities. There is no arc-by-arc recomputation
when a single slope lies below all actual numbered salaries. -/
def affine (a:ℤ)(g:Array ℤ)(j z:ℕ):ℤ:=a*(z:ℤ)+∑i∈range j,look g i
theorem affineArc (a d:ℤ)(g:Array ℤ)(n:ℕ)(rows:Table)
 (per:∀j<n,∀c:Fin 8,look g j+a*(c.val:ℤ)≤d*get rows j c.val):
 ∀j<n,∀z≤7*j,∀c:Fin 8,affine a g (j+1) (z+c.val)≤affine a g j z+d*get rows j c.val:=by
 intro j hj z _ c
 have h:=per j hj c
 simp only [affine,Finset.sum_range_succ,Nat.cast_add,mul_add]
 linarith
end RealPhysicalAxis8.SelfPaid.RationalMinorant
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
def back (m s k : ℕ) := (s+(m-k%m))%m
theorem back_step (m r k : ℕ) (hm : 0 < m) (hr : r < m) : back m ((r+k)%m) k=r:=by
 unfold back
 calc
  _ = (r+k+(m-k%m))%m := Nat.mod_add_mod _ _ _
  _ = (r+(m-k%m)+k)%m := by congr 1; omega
  _ = (r+(m-k%m)+k%m)%m := (Nat.add_mod_mod _ _ _).symm
  _ = r := by
   have h:=Nat.mod_lt k hm
   rw [show r+(m-k%m)+k%m=r+m by omega]
   simp [Nat.mod_eq_of_lt hr]
def prop (rows:Table)(j m:ℕ)(d a:ℤ)(previous:Array ℤ)(s:ℕ)(k:Fin 8):ℤ :=
 look previous (back m s k.val)+d*get rows j k.val-a*(k.val:ℤ)
def generate (rows:Table)(m:ℕ)(d a cap:ℤ):ℕ→Array ℤ
 | 0 => Array.ofFn fun r:Fin m=> if r.val=0 then (0:ℤ) else cap
 | j+1 => let old:=generate rows m d a cap j
          Array.ofFn fun s:Fin m=>((List.finRange 8).map (prop rows j m d a old s.val)).foldl min cap
theorem zeroPrice (rows:Table)(m:ℕ)(d a cap:ℤ)(hm : 0 < m):
 look (generate rows m d a cap 0) 0=0:=by simp [generate,look,hm]
theorem priceCap (rows:Table)(m j r:ℕ)(d a cap:ℤ)(hr : r < m)(ht:0≤cap):
 look (generate rows m d a cap j) r≤cap:=by
 cases j with
 | zero=>simp [generate,look,hr];split<;>omega
 | succ j=>
   have h:=foldMinStart ((List.finRange 8).map (prop rows j m d a (generate rows m d a cap j) r)) cap
   simpa [generate,look,hr] using h
theorem liftArc (rows:Table)(m j r:ℕ)(d a cap:ℤ)(hm : 0 < m)(hr : r < m)(k:Fin 8):
 look (generate rows m d a cap (j+1)) ((r+k.val)%m)+a*(k.val:ℤ)≤
 look (generate rows m d a cap j) r+d*get rows j k.val:=by
 let old:=generate rows m d a cap j
 let s:=(r+k.val)%m
 have hs : s < m:=Nat.mod_lt _ hm
 let f:=prop rows j m d a old s
 have mem:f k∈(List.finRange 8).map f:= List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
 have cmp:=foldMinMember _ cap _ mem
 have val:f k=look old r+d*get rows j k.val-a*(k.val:ℤ):=by simp [f,prop,s,back_step m r k.val hm hr]
 rw [val] at cmp
 have key:look (generate rows m d a cap (j+1)) s≤look old r+d*get rows j k.val-a*(k.val:ℤ):=by
   simpa [generate,look,hs,old,f] using cmp
 dsimp only [s,old] at key
 linarith only [key]
end RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
end
section
namespace RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
def pot (rows:Table)(m:ℕ)(d a cap:ℤ)(j z:ℕ):ℤ :=
 a*(z:ℤ)+look (generate rows m d a cap j) (z%m)
theorem sufficient (rows:Table)(n m:ℕ)(d a cap rate shift floor large:ℤ)
 (hm : 0 < m)(hd:0<d)(ht:0≤cap)
 (hcap:cap+max 0 (a*((7*n:ℕ):ℤ))≤d*large)
 (terminal:∀z:Fin (7*n+1),d*floor≤d*tax rate shift z.val+pot rows m d a cap n z.val):
 finalCheck n rate shift floor large rows=true:=by
 apply ordinaryFinalCheckOfPotentials rows large d n (pot rows m d a cap) rate shift floor hd
 · simp [pot,zeroPrice rows m d a cap hm]
 · intro j hj z hz
   have h:=priceCap rows m j (z%m) d a cap (Nat.mod_lt _ hm) ht
   have hn:z≤7*n:=by omega
   have b:a*(z:ℤ) ≤ max 0 (a*((7*n:ℕ):ℤ)):=by
    by_cases ha:0≤a
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (by positivity)) (le_max_left _ _)
   unfold pot
   linarith only [h,b,hcap]
 · intro j _ z _ k
   have h:=liftArc rows m j (z%m) d a cap hm (Nat.mod_lt _ hm) k
   rw [Nat.mod_add_mod] at h
   simp only [pot,Nat.cast_add,mul_add]
   linarith only [h]
 · intro z hz; exact terminal ⟨z,by omega⟩
end RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
end
section
namespace OriginalBoard8.Tariffs.ActualAxisWheels
open Finset RealPhysicalAxis8.SelfPaid.RationalMinorant.NoTable
structure Wheel where
 period : ℕ
 denom : ℤ
 slope : ℤ
def mayPay(w:Wheel)(p:AxisPrices)(rate:ℤ):Bool:=
 let n:=p.p.unpinned.size
 decide (0 < w.period ∧ 0 < w.denom ∧ (2^20:ℤ)+max 0 (w.slope*((7*n:ℕ):ℤ))≤w.denom*p.large ∧
  ∀z:Fin (7*n+1),w.denom*p.floor≤w.denom*RealPhysicalAxis8.tax rate p.shift z.val+
   pot p.rows w.period w.denom w.slope (2^20) n z.val)
theorem trueFloor(w:Wheel)(p:AxisPrices)(rate:ℤ)(h:mayPay w p rate=true):
 RealPhysicalAxis8.SelfPaid.finalCheck p.p.unpinned.size rate p.shift p.floor p.large p.rows=true:=by
 obtain ⟨m,d,c,z⟩:=of_decide_eq_true h
 exact sufficient _ _ _ _ _ _ _ _ _ _ m d (by decide) c z
def shiftPaid(p:AxisPrices)(f:Frame):Prop:=
 (∑j∈range p.p.pinned.size,SharedBank.signed p.a (f.pos (p.p.frozen j)))-7*(p.p.unpinned.size:ℤ)=p.shift
instance(p:AxisPrices)(f:Frame):Decidable (shiftPaid p f):=by unfold shiftPaid;infer_instance
def twoWheels (t:Tariff)(f:Frame)(d:ℕ)(rate:ℤ)(u v:Wheel):Bool:=
 match t with
 | .axes x y=>decide (x.a=false ∧ y.a=true ∧ x.p.truth f d ∧ shiftPaid x f ∧ mayPay u x rate=true ∧ y.p.truth f d ∧ shiftPaid y f ∧ mayPay v y rate=true)
 | _=>false
theorem twoWheelsPay(t:Tariff)(f:Frame)(d m:ℕ)(rate:ℤ)(u v:Wheel)(h:twoWheels t f d rate u v=true):
 t.quickAccept f m d rate=true:=by
 cases t with
 | axes x y =>
   obtain ⟨a,b,c,ex,hx,cy,ey,hy⟩:=of_decide_eq_true h
   apply decide_eq_true
   exact ⟨a,b,c,⟨ex,trueFloor _ _ _ hx⟩,cy,⟨ey,trueFloor _ _ _ hy⟩⟩
 | _ => contradiction
end OriginalBoard8.Tariffs.ActualAxisWheels
end
section
namespace OriginalBoard8.Tariffs.Invoices.WheelPages
open ActualAxisWheels
abbrev Codes:=List (ℕ×(Wheel×Wheel))
def fast(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell)(codes:Codes):Bool:=
 match codes.lookup d with
 | none=>ActualNumberedPairScope.physicalCheck t f m d rate seats
 | some (a,b)=> twoWheels t f d rate a b
theorem sound(t:Tariff)(f:Frame)(m d:ℕ)(rate:ℤ)(seats:Cell→List Cell)(codes:Codes)
 (h:fast t f m d rate seats codes=true):ActualNumberedPairScope.physicalCheck t f m d rate seats=true:=by
 cases e:codes.lookup d with
 | none=>simpa [fast,e] using h
 | some ab=>
  have p:twoWheels t f d rate ab.1 ab.2=true:=by simpa [fast,e] using h
  cases t with
  | axes u v=>exact twoWheelsPay (.axes u v) f d m rate ab.1 ab.2 p
  | _=>contradiction
def verify(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(j:Fin 8)(codes:Codes):Bool:=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;fast (c.purse d) c.frame m d (c.rate d) seats codes)
theorem genuinePage(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(j:Fin 8)(codes:Codes)
 (h:verify c m seats j codes=true) : doublyScopedPage c m seats j=true:=by
 obtain ⟨rows,bills⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 refine ⟨rows,List.all_eq_true.mpr ?_⟩
 intro k hk
 exact sound _ _ _ _ _ _ _ (List.all_eq_true.mp bills k hk)
end OriginalBoard8.Tariffs.Invoices.WheelPages
end
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalChairOwnersAndMenus
namespace OriginalDelacorteEightLiteral24At48
section
namespace OriginalBoard8.Tariffs.Invoices
open Finset
def allOriginalSeats(c:Sheet)(m:Nat)(i:Cell):List Cell :=
 (List.finRange 64).filter (c.quickAllow m i)
theorem actuallyPermitted(c:Sheet)(m:Nat)(valid:c.frame.matches m)(q:Board)
 (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(i:Cell):q i∈allOriginalSeats c m i := by
   apply List.mem_filter.mpr
   exact ⟨List.mem_finRange _,(c.allowCorrect m valid i _).symm.trans (c.permitted q f h i)⟩
end OriginalBoard8.Tariffs.Invoices
end
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Finset Invoices
def frame : Frame := ⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def bank6 : Tariff := .parity
def bank7 : Tariff := .parity
def bank8 : Tariff := .parity
def bank9 : Tariff := .parity
def bank10 : Tariff := .parity
def bank11 : Tariff := .parity
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13 : Tariff := .parity
def bank14 : Tariff := .parity
def bank15 : Tariff := .parity
def bank16 : Tariff := .parity
def bank17 : Tariff := .parity
def donors18 : Donors := ⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18 : Tariff := .axes ⟨donors18,false,#[#[0,69632,61440,73728,106496,61440,36864,0],#[(-75264),(-38400),84480,203264,203264,84480,(-38400),(-75264)]],(-7),0,2^60⟩ ⟨donors18,true,#[#[(-38400),(-1536),23040,35328,68096,23040,(-1536),(-38400)],#[(-36864),0,24576,36864,241664,122880,0,(-36864)]],(-21),0,2^60⟩
def bank19 : Tariff := .parity
def donors20 : Donors := ⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20 : Tariff := .axes ⟨donors20,false,#[#[0,57344,57344,73728,73728,57344,57344,0],#[(-73728),(-49152),81920,204800,0,0,(-49152),(-73728)]],(-21),2048,2^60⟩ ⟨donors20,true,#[#[(-57344),0,0,57344,16384,0,0,(-57344)],#[(-278528),(-253952),(-221184),0,0,(-122880),(-253952),(-278528)]],(-21),(-260096),2^60⟩
def bank21 : Tariff := .parity
def bank22 : Tariff := .parity
def bank23 : Tariff := .parity
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def donors25 : Donors := ⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25 : Tariff := .axes ⟨donors25,false,#[#[0,(-20480),(-40960),(-36864),(-61440),(-40960),(-20480),0],#[(-20480),0,20480,45056,20480,20480,0,(-20480)]],(-14),(-20480),2^60⟩ ⟨donors25,true,#[#[403456,374784,354304,333824,358400,354304,374784,403456],#[(-395264),(-350208),(-354304),(-329728),(-329728),(-354304),(-350208),(-395264)]],(-14),0,2^60⟩
def bank26 : Tariff := .parity
def bank27 : Tariff := .parity
def bank28 : Tariff := .parity
def bank29 : Tariff := .parity
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .parity
def donors32 : Donors := ⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32 : Tariff := .axes ⟨donors32,false,#[#[(-16384),0,0,57344,57344,0,0,(-16384)],#[(-612352),(-628736),(-628736),(-571392),(-571392),(-628736),(-628736),(-612352)]],(-14),(-628736),2^60⟩ ⟨donors32,true,#[#[0,16384,16384,73728,73728,16384,16384,0],#[16384,0,0,0,(-16384),0,0,16384]],(-14),16384,2^60⟩
def chart : Sheet := ⟨frame,256,#[32768,114688,140288,249856,155648,470016,183296,487424,382976,589824,164864,3118080,155648,666624,820224,897024,155648,1297920,183296,1363968,948224,564224,145408,4887552,751616,589824,794624,1477632,196608,6974464,223232,1363968,452608,356352,564224,6773760,32768,400384,435200,1642496,32768,2076672,32768,977920,1439744,329728,32768,7275520,183296,751616,435200,1007616,32768,1857024,513024,2083840,487424,417792,32768,8881152,32768,452608,1629184,751616],#[0,2879488,1961984,1560576,1560576,1961984,2879488,0,2879488,1560576,905216,602112,602112,905216,1560576,2879488,1961984,905216,360448,131072,131072,360448,905216,1961984,1560576,602112,131072,0,0,131072,602112,1560576,1560576,602112,131072,0,0,131072,602112,1560576,1961984,905216,360448,131072,131072,360448,905216,0,0,1560576,905216,602112,602112,905216,1560576,2879488,0,2879488,1961984,1560576,1560576,1961984,2879488,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[18],#[],#[20],#[],#[],#[],#[],#[25],#[],#[],#[],#[],#[],#[],#[32],#[],#[],#[],#[],#[],#[],#[],#[20],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[25],#[],#[],#[],#[18],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,13654914070187310781,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351781758
abbrev available : Cell→List Cell := allOriginalSeats chart freeChairs
def amongSeven(s:Cell) : Prop := s=1 ∨ s=6 ∨ s=8 ∨ s=15 ∨ s=55 ∨ s=57 ∨ s=62
instance(s:Cell):Decidable (amongSeven s):=by unfold amongSeven;infer_instance
theorem chairsOK : chart.frame.matches freeChairs := by decide +kernel
theorem menuOK : decide chart.exactMenu = true := by decide +kernel
theorem upperOK : chart.total < chart.scale*(4*(137612+1)) := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill0: doublyScopedPage chart freeChairs available 0=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill1: doublyScopedPage chart freeChairs available 1=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill2: doublyScopedPage chart freeChairs available 2=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill3: doublyScopedPage chart freeChairs available 3=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill4: doublyScopedPage chart freeChairs available 4=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill5: doublyScopedPage chart freeChairs available 5=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill6: doublyScopedPage chart freeChairs available 6=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem bill7: doublyScopedPage chart freeChairs available 7=true := by decide +kernel
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
open Invoices
theorem scope(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) : chart.frame.holds q := by
 intro i hi
 change i∈({11,23,29,35,47,59}:Finset Cell) at hi
 simp only [Finset.mem_insert,Finset.mem_singleton] at hi
 rcases hi with hi|hi|hi|hi|hi|hi
 · subst i; exact h12
 · subst i; exact h24
 · subst i; exact h30
 · subst i; exact h36
 · subst i; exact h48
 · subst i; exact h60
theorem actualExtra(q:Board)(out:¬amongSeven (q 41)):∀i,chart.extra i (q i)=true := by
 have all : ∀i s:Cell,(i≠41 ∨ ¬amongSeven s)→chart.extra i s=true := by decide +kernel
 intro i
 by_cases h:i=41
 · subst i;exact all _ _ (Or.inr out)
 · exact all _ _ (Or.inl h)
theorem trueHigh(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (high:550468<original q) : amongSeven (q 41):=by
 by_contra outside
 have f:=scope q h60 h30 h48 h36 h24 h12
 have h:=actualExtra q outside
 have all(j:Fin 8):doublyScopedPage chart freeChairs available j=true := by
  fin_cases j
  · exact bill0
  · exact bill1
  · exact bill2
  · exact bill3
  · exact bill4
  · exact bill5
  · exact bill6
  · exact bill7
 have b:=actualBothBound chart freeChairs available 137612 q all chairsOK menuOK (by decide) upperOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
 omega
end OriginalBoard8.Tariffs.SinglePhysicalEasternFortySevenExterior
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def donors3:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,53,56,62],#[11,23,29,35,41,47,59],#[14,14,0,14,14,1,14,14,2,14,14,14,14,14,3,14,14,4,14,14,5,14,14,14,14,14,6,14,14,14,14,14,7,14,14,14,14,14,8,14,14,14,14,14,9,14,14,14,14,14,10,14,14,11,14,14,12,14,14,14,14,14,13,14]⟩
def bank3:Tariff:=.axes ⟨donors3,false,(Array.replicate 14 #[(-14),(-10),(-6),(-2),2,6,10,14]),(-97),508,2^60⟩ ⟨donors3,true,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-93),512,2^60⟩
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[357,255,153,51,(-51),(-153),(-255),(-357)]),(-76),51,2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-357),(-255),(-153),(-51),51,153,255,357]),(-84),357,2^60⟩
def donors5:Donors:=⟨#[4,9,14,19,24,34,39,44,49,54],#[29,59],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,3,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,8,10,10,10,10,9,10,10,10,10,10,10,10,10,10]⟩
def bank5:Tariff:=.axes ⟨donors5,false,(Array.replicate 10 #[(-476),(-340),(-204),(-68),68,204,340,476]),(-70),0,2^60⟩ ⟨donors5,true,(Array.replicate 10 #[252,180,108,36,(-36),(-108),(-180),(-252)]),(-70),0,2^60⟩
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[(-72581),(-77804),(-90092),(-83946),(-81900),(-83948),(-77802),(-71656)],#[(-24582),(-18436),(-12290),(-6144),0,6146,4098,6144],#[(-12294),(-6148),0,6144,12288,14336,12288,18432]],(-20),(-94194),2^60⟩ ⟨donors6,true,#[#[6144,0,(-6144),(-3917),(-3988),(-34764),0,(-55244)],#[69580,63436,57292,90029,40908,26572,20428,8192],#[0,(-10240),(-16384),(-22528),(-32768),(-40908),(-51148),(-65484)]],(-16),0,2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[(-784),(-560),(-336),(-112),112,336,560,784]),(-44),224,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[560,400,240,80,(-80),(-240),(-400),(-560)]),(-42),0,2^60⟩
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[6811,4865,2919,973,(-973),(-2919),(-4865),(-6811)]),(-35),7374,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[(-19220),(-13076),0,12152,12288,25364,31508,37652],#[(-69160),(-63016),(-49940),(-43796),(-37652),(-24576),(-18432),(-12288)],#[(-25364),(-19220),(-6144),0,6144,19220,25364,31508]],(-28),0,2^60⟩ ⟨donors14,true,#[#[12288,6144,0,(-12884),(-12956),(-19100),(-25244),(-38129)],#[6144,0,(-6144),(-19028),(-19100),(-25244),(-31388),(-44273)],#[(-51171),(-57315),(-51171),(-57315),(-63459),0,(-88704),(-101588)]],(-16),(-89300),2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,(-21684),(-200019),(-192553),(-192552),(-178040),0,0,(-23630),(-214798),(-208211),0,0,(-85304),(-192539),(-21281),(-214798),(-222990),139617,0,0,139836,(-85371),(-184368),(-192567),140,0,0,0,0,0,(-192560),(-192571),0,290889,0,0,0,0,(-192564),(-179702),(-176187),139270,0,0,139416,(-85779),0,0,(-179702),(-184387),(-134),(-61),(-159811),(-177360),4089,0,(-20121),(-176789),(-192580),(-192579),(-176477),(-169168),0],#[0,(-30851),(-15631),56326,56326,(-15630),0,0,(-30851),(-22659),(-23823),0,509510,(-15631),(-20317),(-28509),(-11952),(-23838),736451,0,974163,736668,(-23831),(-9107),0,0,0,(-81167),0,976041,513265,62150,(-7458),0,977630,0,1313646,977846,515070,64091,(-15650),344500,(-23864),979508,0,742083,344855,0,0,(-7480),346382,0,0,346593,14779,6587,0,(-15672),(-15659),69915,69915,0,13711,0],0,0,(-200019)⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[52665,72563,92460,100652,132235,133420,153318,161510],#[(-52665),(-32768),(-24576),0,19897,28089,52665,60857],#[(-110291),(-85715),(-77523),0,(-33049),(-24857),(-4960),3232]],(-28),112076,2^60⟩ ⟨donors16,true,#[#[(-643445),(-651637),(-669201),(-672720),(-672735),(-669127),(-706668),(-643550)],#[(-570611),(-578803),(-596367),(-599886),(-547520),(-625642),(-613857),(-651397)],#[(-23091),(-31283),(-48847),(-52366),0,(-78122),(-86314),(-103878)]],(-14),(-1317934),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[(-12288),0,(-12288),(-12288),(-12288),(-12288),0,0],#[0,0,0,0,0,0,0,12288],#[(-925),(-24688),(-24688),(-24688),(-24556),(-24688),(-24688),0]],(-21),(-32880),2^60⟩ ⟨donors17,true,#[#[250892,250892,250892,250892,250892,250892,263180,250892],#[0,0,0,0,0,0,0,0],#[0,(-24444),(-24444),(-24444),(-24444),(-24444),(-24444),(-498)]],(-21),230544,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,(-6366),18210,36879,85928,49167,0,0,25797,59548,303726,49152,49167,334446,61455,86031,(-2274),293382,49152,61440,61440,686593,336385,61455,45338,24576,49152,1151411,61440,49152,49167,106222,41272,12288,36864,49152,1196330,895274,49152,102155,(-14874),280782,643334,827613,876733,673981,36864,0,0,60276,290920,409713,0,321635,105261,102265,0,(-98304),(-73728),20694,69743,(-24576),(-24576),0],#[0,(-12288),12303,36879,49167,49167,0,0,(-36864),212132,24576,840631,49152,49167,250718,36879,(-36864),580429,24576,1461064,36864,36879,49152,139806,174387,0,12288,24576,36864,49152,49152,67820,0,0,(-12288),12288,1857858,49152,49152,67820,(-98304),577768,(-36864),1438012,1413335,36864,600239,0,0,(-98304),(-61440),0,0,593993,234604,30956,0,(-147456),(-98304),0,194867,81993,17809,0],7,(-7),101390⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[(-29),(-7),(-20),(-15),(-12),(-7),(-7),0],#[(-3),0,5,12288,12288,17,22,25],#[0,5,12,17,22,22,744,925]],(-21),4618,2^60⟩ ⟨donors19,true,#[#[(-4603),(-4603),(-4603),(-4608),(-4608),(-4608),(-4608),(-4608)],#[28550,0,0,12266,12266,(-5),(-5),(-5)],#[664,340,71,71,0,0,0,166]],(-21),0,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,(-63012),(-173535),(-617),(-720),(-64136),0,0,(-64748),(-309),262271,426080,(-75231),262179,(-808),(-94714),(-64072),262274,643166,872511,(-42463),643074,(-45562),(-61946),0,426076,872509,1200158,1200127,872417,425922,(-720),103,426042,872476,1200125,1200094,872383,425889,(-617),(-94594),262186,643139,872413,872381,642974,(-45442),0,0,(-61826),262127,425914,(-12674),262030,(-61826),(-37222),0,(-94594),(-61826),(-45442),0,(-61826),(-69990),0],#[0,(-258533),(-128569),(-298899),847,(-282515),0,0,(-397203),555,394367,623872,624001,394754,855,(-257911),(-364435),(-298899),906110,1201151,1201280,906497,(-208759),(-125883),256,623099,1200764,1594110,1594239,1201152,623745,655,0,622842,1200507,1593853,1593982,1200895,623488,534,(-315283),393226,905411,0,1200509,905726,393867,0,0,(-282515),393103,622586,622716,393485,15449,(-257911),0,(-257790),(-127682),(-57),0,(-225022),(-228122),0],(-7),(-7),(-250105)⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,55365,(-60559),(-54209),(-54280),(-60320),0,0,(-127327),(-53934),93989,200486,0,(-98304),(-54275),55471,(-78175),(-98304),360225,0,0,360228,(-98304),(-172032),(-53599),0,0,0,0,0,200481,(-54097),(-53467),0,0,0,0,0,0,(-53965),(-78175),93989,360286,0,532247,360216,93989,0,0,(-40398),(-98304),0,0,93989,(-38416),81521,0,(-8748),(-57900),(-53284),(-53355),(-57805),86907,0],#[0,(-148401),(-92294),72,0,(-295553),0,0,(-148193),(-152643),322248,514760,514760,322248,1948,(-146355),(-88198),(-103491),762461,0,0,762461,324189,(-85857),6520,0,1022450,1378802,0,0,0,0,8598,0,0,0,1380744,0,520584,8093,(-82362),330030,(-33966),1026334,0,768285,330025,0,0,25556,331976,0,0,331971,(-78671),(-110579),0,(-132270),(-76018),14613,14541,(-78671),(-103247),0],(-7),5,(-126126)⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,114984,(-170981),(-178911),(-178983),(-168743),0,0,(-168391),(-178631),(-153588),(-108532),(-108532),(-153588),(-178976),115089,(-123607),(-153583),(-10228),100364,100364,(-209511),(-153588),(-121267),(-178286),(-108532),100364,(-270549),(-260309),100364,(-108532),(-178791),(-178150),(-108532),(-219110),309260,309260,100364,(-188895),(-178655),(-165074),(-153571),(-10155),100365,100364,(-10228),(-173337),0,0,(-165074),(-177959),(-108532),(-108532),(-153571),(-163097),141159,0,117527,(-167719),(-177959),(-178031),(-121042),146550,0],#[0,(-491327),(-599162),(-588819),(-588994),(-599234),0,0,(-614095),(-603855),(-432219),(-321730),(-321833),(-432528),(-589090),(-612119),(-598538),(-432008),(-157684),18341,18238,(-157993),(-432528),(-599042),(-587578),(-557844),18547,292876,292773,18238,(-547604),(-588802),(-588162),(-321216),18649,292979,292876,18341,(-321730),(-588564),(-598402),(-431688),(-157303),18650,18547,(-157684),(-547604),0,0,(-577922),(-557844),(-547604),(-321319),(-547604),(-578324),(-598562),0,(-598217),(-598210),(-587147),(-587322),(-595972),(-459556),0],0,0,(-766953)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,942364,465992,0,292045,466228,0,0,(-53260),292398,(-8209),6144,6144,79872,292052,942469,466205,79877,(-30732),(-22528),(-22528),(-30737),79872,468546,292742,0,(-22528),(-22528),0,(-22528),0,(-22528),292878,6144,(-22528),67584,67584,(-22528),6144,(-22528),466217,(-8192),(-14263),(-22527),(-22528),(-30720),79884,0,0,305954,79894,0,6144,(-8192),(-30720),(-53248),0,(-53248),468678,293070,292998,468770,973930,0],#[0,8192,(-14336),0,89293,197940,0,0,541271,89646,8192,0,0,8192,89300,543109,197917,8197,45056,22528,22527,45056,8192,200258,22528,0,22528,258048,0,22528,0,0,22528,0,22528,0,258048,102400,0,0,197929,8209,45129,102401,102400,30732,8204,0,0,103202,8214,0,0,8209,105179,569179,0,545547,200390,0,0,200482,574570,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,396093,2086,16326,16326,100469,0,0,394151,(-38874),(-18394),552,624,(-15688),16341,396494,99813,(-60888),69976,151968,152040,70192,(-15751),102658,16326,136,151760,332056,332128,151976,496,16326,16326,0,151624,331920,331992,151840,360,16326,99416,(-18993),69641,151561,151632,69784,(-16148),0,0,(-26884),(-16562),(-128),(-56),(-16351),(-26869),421883,0,397683,101750,16326,16326,102059,427066,0],#[0,(-673035),(-739736),(-708738),(-708738),(-739525),0,0,(-674977),(-708738),(-511592),(-380448),(-380376),(-511376),(-708723),(-672634),(-739939),(-511795),(-196336),344,416,(-196120),(-511440),(-737094),(-708738),(-380864),0,295120,(-817399),352,(-380504),(-708738),(-708738),(-381000),0,294984,295056,216,(-380640),(-708738),(-740336),(-512191),(-196671),(-63),(-756640),(-196528),(-511836),0,0,(-695862),(-512250),(-381128),(-381056),(-512039),(-693525),(-647245),0,(-671445),(-740400),(-708738),(-708738),(-737693),(-642062),0],0,0,(-735608)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,72,12360,72,0,51303,0,0,279946,352,33587,82739,72,0,(-12096),281784,(-13742),33592,185139,299827,299827,185139,33587,12480,696,(-13742),299827,512819,0,299827,82739,192,(-1215),(-13503),299827,512819,512819,299827,82739,328,51291,33603,185212,299828,299827,185139,24904,0,0,13909,33608,82739,82739,952,12616,328,0,284222,13312,1024,952,53845,952,0],#[0,(-629791),(-642079),(-627640),(-627815),(-642151),0,0,(-629167),(-641455),(-629791),(-348263),(-348366),(-463157),(-627911),(-542845),(-641455),(-653743),(-180121),0,(-103),(-180430),(-627623),(-639911),(-626399),(-347851),206,278631,278528,(-103),(-348366),(-627623),(-626160),(-347749),309,278734,278631,0,(-348263),(-627384),(-641319),(-462317),(-179740),309,206,(-180121),(-462836),0,0,(-616743),(-462312),(-347749),(-641199),(-641479),(-629191),(-627384),0,(-629031),(-641127),(-625968),(-626143),(-641199),(-628911),0],0,0,(-628839)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,(-5433),(-186514),(-188736),(-188808),(-170376),0,0,(-5224),(-186514),(-186860),(-5824),(-5824),(-87744),(-186860),(-205292),(-166414),(-186860),131286,278742,278742,(-76268),(-131564),(-164073),(-182288),(-1941),280683,526443,526443,280683,(-1941),(-182792),(-180210),0,282624,528384,528384,0,0,(-180715),(-161778),(-180210),(-174267),284566,284565,(-118971),(-174267),0,0,(-163252),(-181684),(-137403),3882,(-78021),(-161275),(-142843),0,10699,(-163252),(-174195),(-174267),(-161275),39721,0],#[0,(-1779101),(-1760669),(-1569203),(-1571323),(-1758693),0,0,(-1779101),(-1760669),(-1181479),(-1766109),(-964391),(-1181545),(-1758693),(-1777125),(-1759661),(-1747677),(-681877),(-1821405),(-386965),(-669656),(-1175497),(-1760166),(-1741229),(-946176),(-382976),0,(-2048),(-395316),(-1760166),(-1569683),(-1570909),(-950379),(-362603),(-1882541),(-1827245),(-399519),(-1753517),(-1573750),(-1735085),(-1753517),(-628876),(-1806864),(-1771949),(-1753517),(-1735085),0,0,(-1445406),(-1104171),(-934208),(-923968),(-1735085),(-1735430),(-1753862),0,(-1658528),(-1751568),(-1548509),(-1733208),(-1735430),(-1753862),0],0,0,(-1921945)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,92785,80497,210928,104329,141193,0,0,78969,186345,479572,668482,668451,498364,141193,128905,66681,460563,31345,1126548,1126517,890895,104329,92041,161633,31345,1107726,(-66959),1460444,1126517,43633,210825,155728,36864,0,0,0,14199,655477,63351,61440,435519,847120,1101494,1101462,865839,466388,0,0,47562,435524,0,36864,454311,100215,112503,0,39175,743,155728,155625,87583,99072,0],#[0,(-904791),(-867927),(-608748),(-602619),(-807231),0,0,(-918990),(-882126),(-202676),45189,51391,(-253676),(-831807),(-866337),(-882126),(-209781),320703,634104,640305,269703,(-178112),(-867927),(-640166),25613,621638,1033343,1039544,570638,0,(-589855),(-646295),19348,615373,1027078,1033279,564373,0,(-850120),(-874696),(-235496),295049,608378,614578,243976,(-203828),0,0,(-899272),(-837832),0,0,(-800968),(-612830),(-885456),0,(-959968),(-811500),(-862408),(-659386),(-862408),(-899272),0],0,0,(-806488)⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,804522,377301,228002,(-833),3447,0,0,802788,228283,64909,15757,15757,32119,227937,804626,377514,32129,3457,36237,36237,7565,64909,379855,228627,15757,(-12915),(-21107),150925,36237,15757,228122,228763,15757,36237,150925,150925,36237,15757,228258,3469,64926,3469,7565,36237,7565,64921,0,0,3469,32141,15757,15757,32141,3469,(-25208),0,807064,3469,228955,228883,380080,(-25203),0],#[0,25203,83643,(-120),(-192),83879,0,0,378058,160,(-32141),(-15757),(-15757),(-32141),(-185),379896,83856,(-32136),53875,(-36237),135795,(-3469),(-32141),86196,505,(-15757),135795,316019,316019,135795,(-15757),0,641,(-15757),135795,316019,316019,135795,(-15757),136,(-73101),(-32124),53948,(-36237),135795,53875,(-32129),0,0,13717,(-32119),(-15757),(-15757),(-32124),15694,(-89473),0,(-32119),86329,833,760,86421,(-122253),0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,131055,496712,175994,175922,496948,0,0,131060,161780,208896,167936,167936,208896,355540,907653,161780,192500,161780,204800,204800,180224,192495,499266,356230,167936,137216,45056,75776,204800,167936,176114,176755,167936,204800,327680,327680,204800,167936,355861,161792,192512,180297,204801,198656,167936,192507,0,0,176940,208918,167936,167936,192512,176594,933723,0,146220,161792,176947,192512,223232,192512,0],#[0,178460,(-223232),(-176875),(-176947),(-101068),0,0,176727,(-176594),(-192512),(-167936),(-167936),(-192512),(-176940),178565,(-101091),(-192507),(-90112),(-198656),0,(-90112),(-192512),(-98750),(-176250),(-167936),0,188416,188416,0,(-167936),(-176755),(-176114),(-167936),0,188416,188416,0,(-167936),(-176619),(-101079),(-192495),(-90039),1,0,(-90112),(-192500),0,0,(-163038),(-192490),(-167936),(-167936),(-192495),(-161061),204635,0,(-270336),(-98618),(-175922),(-175994),(-98526),210026,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-352018),(-335634),(-268364),(-320746),(-305952),0,0,(-394450),(-309300),(-29069),(-335634),0,378,(-274306),(-322336),(-410834),(-54997),(-401170),576499,(-388016),372993,(-322480),(-306096),(-350215),0,(-483090),879482,0,0,119480,(-269533),(-370097),64122,528207,859463,807154,557653,99461,(-289416),(-442639),(-108014),290591,523471,471161,(-385011),(-72680),0,0,(-381782),(-115086),0,0,(-401395),(-344466),(-358964),0,(-463846),(-447462),(-381782),(-434163),(-417779),(-399484),0],#[0,(-404328),(-387944),(-320674),(-373055),(-358261),0,0,(-439007),(-420712),(-86056),81360,29051,(-56610),(-358261),(-374645),(-463143),(-437096),(-420712),519511,467202,316005,(-56674),(-363084),(-460149),(-25794),438291,769547,717238,467737,29522,(-379468),(-427085),7134,471219,802476,750166,500665,(-339017),(-346404),(-499627),(-165002),233603,466483,414173,262976,(-109691),0,0,(-499627),(-167395),0,(-52309),(-388169),(-404553),(-411274),0,(-516156),(-499627),(-434091),(-486473),(-470089),(-431816),0],0,0,(-805724)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140294,250162,155887,394253,183296,495985,396023,598322,164864,3118080,155648,699378,636159,394255,394252,1347885,178681,1314816,902943,394252,122880,4887552,409848,598835,621624,1515413,212365,6974464,391168,394254,460793,356352,572722,6773760,32768,408576,443385,1725120,32768,5152768,32768,394254,1429446,329728,32768,7275520,183296,401584,394253,381033,32768,139213,521522,1110143,496422,393843,32768,8881152,32768,268288,1501631,831840],#[0,2865437,1946696,1551638,1551566,1946933,0,0,2863703,1551918,897024,602112,602112,897024,1551573,2865542,1946909,897029,360448,131072,131072,360448,897025,1949250,1552262,602112,131072,0,0,131072,602112,1551759,1552399,602112,131072,0,0,131072,602112,1551895,1946923,897042,360521,131073,131072,360448,897037,0,0,1565476,897047,602112,602112,897041,1567451,2891612,0,2867982,1949384,1552591,1552518,1949475,2897002,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,20],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,25],#[3,17],#[4,26],#[],#[3,6,9,18,27],#[5],#[4,8,14,28],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9150892230351781694
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,4⟩,⟨1,1,0⟩),(4,⟨1,1,(-102)⟩,⟨1,1,102⟩),(5,⟨1,1,136⟩,⟨1,1,(-72)⟩),(8,⟨1,1,224⟩,⟨1,1,(-160)⟩),(9,⟨1,1,(-1946)⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem bill7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=6) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  fin_cases j
  · exact bill0
  · exact bill1
  · exact bill2
  · exact bill3
  · exact bill4
  · exact bill5
  · exact bill6
  · exact bill7
 exact actualBothBound chart freeChairs seats 137617 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.AlwaysReal47At6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,55,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,(Array.replicate 3 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-8),13312,2^60⟩ ⟨donors6,true,(Array.replicate 3 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-14),17408,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[(-8876),(-6340),(-3804),(-1268),1268,3804,6340,8876]),(-49),9144,2^60⟩
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,(Array.replicate 3 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-16),15360,2^60⟩ ⟨donors14,true,(Array.replicate 3 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-14),21504,2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[25015,16823,(-7753),0,0,8192,16384,25015],#[(-87869),(-79677),(-71485),0,0,(-55540),(-63732),(-88308)]],(-14),(-63293),2^60⟩ ⟨donors15,true,#[#[521460,520728,517851,509659,509659,517851,517851,534674],#[(-16384),(-8192),(-8192),0,0,(-8192),(-11069),(-11800)]],(-14),509659,2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,(Array.replicate 3 #[(-28672),(-20480),(-12288),(-4096),4096,12288,20480,28672]),(-28),28672,2^60⟩ ⟨donors16,true,(Array.replicate 3 #[30037,21455,12873,4291,(-4291),(-12873),(-21455),(-30037)]),(-14),29647,2^60⟩
def bank17:Tariff:=.parity
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[(-78604),(-54028),(-41740),0,2048,(-41740),(-66316),(-64268)],#[0,12288,36864,49152,49152,36864,12288,6534]],(-7),(-27916),2^60⟩ ⟨donors18,true,#[#[99913,162914,139898,152186,198315,148968,176859,136680],#[(-36864),0,24576,36864,186466,24576,24576,21358]],(-21),175080,2^60⟩
def bank19:Tariff:=.parity
def donors20:Donors:=⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20:Tariff:=.axes ⟨donors20,false,#[#[(-112640),(-84748),(-51980),0,0,(-29940),(-31988),(-112640)],#[(-49152),0,32768,251709,251709,32768,0,(-27892)]],(-21),(-61440),2^60⟩ ⟨donors20,true,#[#[(-81920),(-32768),0,63488,16384,0,(-16384),(-49152)],#[(-645803),(-596651),(-563883),(-547499),(-547499),(-563883),(-596651),(-613035)]],(-21),(-594603),2^60⟩
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[406674,452510,454168,478744,478744,473381,448805,406674],#[(-265021),(-270385),(-245809),(-222891),(-198315),(-198315),(-222891),(-272043)]],(-9),211431,2^60⟩ ⟨donors21,true,#[#[(-72070),(-39692),(-15116),0,0,(-6144),(-73728),(-147456)],#[(-15116),0,32378,135363,132827,32378,(-16774),(-90502)]],(-7),(-12044),2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[18822,8582,34816,0,0,10240,8582,18822],#[0,10240,8582,18822,18822,8582,10240,0]],(-14),18822,2^60⟩ ⟨donors22,true,#[#[18822,12678,34816,0,0,10240,8582,18822],#[(-8582),1658,0,10240,10240,0,(-2438),(-8582)]],(-14),10240,2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[292864,0,(-22528),(-28672),(-28672),(-22528),0,292864],#[(-22528),0,36864,28672,28672,22528,0,90112]],(-14),0,2^60⟩ ⟨donors23,true,#[#[292864,6144,(-22528),(-28672),(-28672),(-22528),6144,(-22528)],#[22528,0,36864,28672,28672,22528,0,0]],(-14),0,2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[947346,926866,937106,949394,949394,937106,926866,947346],#[(-10240),10240,0,(-12288),30720,0,10240,(-10240)]],(-14),937106,2^60⟩ ⟨donors25,true,#[#[20480,0,10240,22528,(-10240),10240,0,20480],#[(-20480),0,(-10240),20480,(-10240),(-10240),0,(-20480)]],(-14),0,2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[0,(-4486),32768,(-13068),(-12288),0,(-4486),0],#[0,4486,0,12288,13068,780,4486,0]],(-14),0,2^60⟩ ⟨donors26,true,#[#[11020,4096,37254,0,0,37254,0,12288],#[(-8192),4096,(-8192),4096,6144,(-8192),0,(-6924)]],(-14),4096,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[54028,17652,(-37644),(-19212),(-19212),0,18432,54028],#[(-780),17652,36864,55296,55296,73728,55296,0]],(-14),36084,2^60⟩ ⟨donors27,true,#[#[125806,84358,65926,10630,0,55296,73728,108056],#[10630,29062,121905,238153,92160,132730,18432,0]],(-14),102790,2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[0,(-12288),0,36864,113810,53150,48274,35986],#[0,(-12288),165010,(-13166),310418,35986,48274,35986]],(-14),35986,2^60⟩ ⟨donors28,true,#[#[(-12288),0,12288,103570,109714,14336,26624,38912],#[(-775168),(-762880),(-750592),(-462702),(-760832),(-748544),(-736256),(-723968)]],(-14),(-736256),2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[1223826,1240210,1211538,1195154,1195154,1223826,1240210,1223826],#[0,(-16384),0,28672,28672,12288,(-16384),0]],(-14),1223826,2^60⟩ ⟨donors29,true,#[#[184320,(-28672),(-57344),(-73728),(-73728),(-57344),(-28672),184320],#[0,28672,57344,73728,73728,57344,28672,45056]],(-14),0,2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[0,(-8192),(-38912),(-63488),(-63488),(-32768),(-8192),0],#[(-32768),(-24576),0,30720,30720,6144,(-24576),(-32768)]],(-14),(-32768),2^60⟩ ⟨donors31,true,#[#[(-887954),(-896146),(-926866),(-951442),(-951442),(-926866),(-896146),(-865426)],#[865426,896146,926866,951442,951442,926866,896146,887954]],(-14),0,2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[26331,9947,15701,(-683),(-36766),(-20382),(-14629),(-31013)],#[(-22333),(-38717),(-32963),10825,2633,(-69047),(-63293),(-79677)]],(-14),(-53346),2^60⟩ ⟨donors32,true,#[#[(-48664),(-32280),(-25746),46324,(-16384),0,6534,22918],#[0,16384,22918,39302,103570,48664,55198,71582]],(-14),22918,2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,492544,183296,495616,397508,598016,164864,3118080,155648,699394,1363090,944714,155648,1363093,183296,1265665,1363092,591238,94208,4887552,1363090,598016,900537,1519763,1363090,6974464,(-736402),1363091,460800,356352,572416,6773760,32768,408576,443392,1363090,32768,5152768,32768,992257,1363092,358400,32768,7275520,183296,1120257,443392,1013761,32768,1982027,521216,1363091,495616,466944,32768,8881152,32768,1363090,1363092,1363091],#[0,2874221,1947647,1552384,1552384,1947647,2870125,0,2851205,1558526,897024,602112,602112,897024,1552384,2873539,1947647,901120,360448,131072,131072,360448,897024,1959155,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1948427,897024,360448,131072,131072,360448,897024,0,0,1554822,897024,602112,602112,897024,1553163,0,0,2867199,1947647,1552384,1552384,1947647,2863103,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[],#[],#[],#[],#[14],#[15],#[16],#[],#[6,9,18],#[],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[],#[],#[],#[],#[],#[],#[20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[],#[26],#[],#[6,9,18,27],#[],#[14,28],#[],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[]⟩
def freeChairs : ℕ := 9114863433332817790
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(6,⟨1,1,(-2048)⟩,⟨1,1,(-6144)⟩),(9,⟨1,1,0⟩,⟨1,1,2536⟩),(14,⟨1,1,(-6144)⟩,⟨1,1,(-6144)⟩),(16,⟨1,1,8192⟩,⟨1,1,(-8582)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137604+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem bill7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At55
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=55) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  fin_cases j
  · exact bill0
  · exact bill1
  · exact bill2
  · exact bill3
  · exact bill4
  · exact bill5
  · exact bill6
  · exact bill7
 exact actualBothBound chart freeChairs seats 137604 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.AlwaysReal47At55
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,1,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[0,10240,16384,22528,22528,16384,18304,24576],#[(-314368),(-304128),(-297856),(-257152),(-255360),(-210432),(-289792),(-289792)],#[(-24576),(-14336),58112,166400,166400,2048,0,0]],(-20),(-295936),2^60⟩ ⟨donors6,true,#[#[3968,1920,0,(-128),1920,0,1920,0],#[(-1920),0,(-1920),36992,0,(-1920),(-3840),(-5888)],#[(-178048),(-176000),(-131072),0,0,(-94208),(-180096),(-182016)]],(-26),(-182016),2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[6272,4480,2688,896,(-896),(-2688),(-4480),(-6272)]),(-35),6912,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def donors10:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[381952,381952,386048,381952,381952,381952,386048,381952],#[(-377856),(-377856),(-377856),(-377856),(-377856),(-377856),(-377856),(-381952)],#[0,4096,4096,4096,20480,4096,4096,0]],(-26),4096,2^60⟩ ⟨donors10,true,#[#[(-28672),(-26880),0,(-28672),(-28672),(-24576),(-28672),(-28672)],#[28672,28672,24576,28672,28672,24576,28672,28672],#[0,4096,4096,14336,2304,4096,0,0]],(-14),0,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[282624,288768,321536,282624,282624,286720,292864,299008],#[(-331776),(-325632),(-319488),(-241536),(-229248),(-292736),(-305152),(-299008)],#[(-241664),(-235520),(-217088),53248,65536,(-73600),(-215040),(-208896)]],(-28),(-241664),2^60⟩ ⟨donors14,true,#[#[(-36864),(-32768),16384,(-22528),(-22528),(-16384),(-12288),(-6144)],#[(-26624),(-20480),(-16384),88192,75904,12416,0,6144],#[(-282624),(-276480),(-141312),12288,0,(-237568),(-256000),(-249856)]],(-26),(-288768),2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-178176),(-192512),(-192512),(-178176),(-22656),0,(-14208),(-190720),(-86016),0,0,(-86016),(-195456),0,(-178176),(-182528),139264,0,0,139264,(-203648),(-178176),(-192512),0,0,540672,540672,0,0,(-192512),(-192512),0,290816,540672,540672,0,0,(-192512),(-184320),(-86016),139264,0,0,(-188416),(-180224),0,0,(-178176),(-186368),0,0,(-194688),(-188416),1792,0,10240,(-178176),(-192512),(-192512),(-186496),(-194688),0],#[0,0,(-532992),(-461312),(-461312),(-532992),(-549504),0,(-539264),(-531072),(-180992),(-532992),(-8960),(-180992),(-459520),0,(-535168),(-539264),218112,0,0,(-541312),(-543360),(-535168),(-526976),(-5376),457472,0,0,0,(-5376),(-455936),(-454144),(-3584),0,0,0,0,(-3584),(-454144),(-524032),(-515840),(-524032),0,0,(-545152),(-173824),0,0,(-524032),(-532224),(-535168),0,(-536960),(-528768),(-536960),0,(-532224),(-520448),(-448768),(-448768),(-520448),(-536960),0],0,0,(-719488)⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[(-20480),0,36608,44800,69376,77568,98048,106240],#[(-20480),0,8192,88064,137216,77568,98048,106240],#[0,20480,28672,75776,89856,98048,118528,126720]],(-28),212480,2^60⟩ ⟨donors16,true,#[#[709376,701184,680704,672512,647936,606976,598784,578304],#[(-447232),(-455424),(-475904),(-484096),(-469760),(-549632),(-557824),(-578304)],#[(-18432),(-26624),(-47104),0,(-79872),(-120832),(-129024),(-149504)]],(-14),112640,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[65536,0,0,0,0,0,0,65536],#[24576,0,0,0,0,0,0,24576]],(-21),0,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[65536,0,0,0,0,0,0,65536],#[24576,0,0,0,0,0,0,24576]],(-21),4096,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-27904),(-15616),(-15616),(-27904),(-12288),0,(-89344),(-52480),252416,(-15616),(-15616),(-15616),(-24576),0,(-89344),(-52480),(-27904),782464,0,0,(-12288),(-36864),(-28544),0,782464,0,12288,12288,0,(-24576),(-28544),(-61440),782464,1058944,1095936,782464,0,(-24576),(-122880),(-73728),(-36864),700416,0,522240,(-12288),0,0,(-98304),(-61440),359680,396672,(-24576),(-36864),(-61440),0,(-135168),(-98304),(-27648),(-61440),(-61440),(-73728),0],#[0,0,61440,73728,73728,61440,36864,0,12288,224640,73728,638720,86016,73728,52480,0,12288,538624,979072,1118976,86016,73728,64768,64768,0,36864,1181824,1414656,73728,77056,77056,64768,(-24576),622336,1202048,49152,64768,77056,77056,64768,(-61440),(-24576),1022080,1237120,52480,64768,64768,0,0,(-49152),(-12288),12288,644608,40192,40192,27904,0,(-86016),(-22912),(-24576),17664,3328,3328,0],7,(-7),52224⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,12288,12288,0,0,28672],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩ ⟨donors19,true,#[#[(-431616),(-431616),(-431616),(-431616),(-431616),(-431616),(-431616),(-431616)],#[0,(-28672),(-28672),(-28672),(-16384),(-28672),(-28672),0],#[455680,455680,455680,455680,455680,455680,455680,455680]],(-21),0,2^60⟩
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-352256),(-253952),(-253952),(-352256),(-376832),0,(-401408),(-327680),(-106496),0,0,(-106496),(-253952),0,(-352256),(-278528),159744,0,0,(-229376),(-106496),(-278528),(-253952),0,331776,0,0,331776,0,(-253952),(-253952),(-243712),331776,602112,0,331776,0,(-253952),(-292864),(-243712),159744,0,331776,159744,(-106496),0,0,(-268288),(-106496),0,0,(-253952),(-303104),(-278528),0,(-112640),(-260096),(-253952),(-253952),(-278528),(-145536),0],#[0,0,(-609536),(-517376),(-517376),(-719872),(-744448),0,(-793600),(-744448),(-719872),(-3584),(-3584),(-196096),(-670720),0,(-719872),(-194304),243968,502016,502016,243968,(-621568),(-615424),(-512000),0,503808,0,0,0,0,(-512000),(-510208),1792,505600,0,0,505600,1792,(-510208),(-600576),(-188928),249344,507392,507392,249344,(-621568),0,0,(-492288),(-596992),5376,5376,(-187136),(-646144),(-631808),0,(-621568),(-596992),(-504832),(-504832),(-646144),(-670720),0],(-7),(-5),(-844800)⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,(-8448),1792,24576,69632,69632,24576,(-6144),0,55296,0,167936,278528,278528,167936,24576,10240,0,69632,278528,487424,487424,278528,34816,0,0,(-10240),278528,(-81920),487424,278528,24576,0,10240,0,167936,278528,278528,24576,24576,0,0,14336,4096,(-10240),(-10240),0,4096,14336,0,24576,14336,0,0,55296,0,0],#[0,0,(-40960),(-30720),(-30720),(-40960),(-55296),0,(-45056),(-34816),(-30720),235520,235520,0,(-30720),0,(-40960),(-45056),399360,575488,575488,399360,124928,(-40960),(-30720),235520,575488,849920,849920,575488,235520,(-30720),(-30720),235520,575488,(-106496),849920,575488,235520,(-30720),(-40960),(-34816),399360,575488,575488,0,(-30720),0,0,(-16384),(-34816),235520,235520,(-42752),(-32512),(-22272),0,(-30720),(-40960),(-30720),(-30720),(-40960),(-42752),0],0,0,(-30720)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,67584,0,(-22528),(-30720),(-53248),0,950400,294656,45056,0,0,(-8192),(-30720),0,0,79872,(-14336),(-22528),(-22528),(-30720),(-8192),(-30720),22528,0,(-22528),67584,0,(-22528),0,292864,0,0,(-22528),67584,67584,(-22528),0,(-8192),(-30720),79872,(-30720),(-22528),(-22528),(-30720),(-8192),0,0,14336,(-8192),0,0,(-8192),(-30720),966400,0,974848,466944,0,292864,(-22528),941952,0],#[0,0,198656,0,0,198656,(-36864),0,8192,91904,8192,0,0,8192,90112,0,(-14336),8192,45056,102400,102400,45056,8192,198656,8192,0,102400,258048,0,102400,0,90112,8192,0,102400,0,258048,102400,0,(-22528),198656,8192,45056,102400,102400,45056,8192,0,0,104448,8192,0,0,8192,94208,(-22528),0,575488,30720,90112,0,198656,(-90112),0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,4096,16384,(-16384),4096,(-16384),0,(-10240),(-30720),(-16384),0,0,(-16384),16384,0,(-30720),(-51200),(-71680),(-98304),(-57344),(-36864),(-16384),4096,(-10240),0,151552,331776,0,0,0,16384,(-16384),0,(-57344),(-118784),0,0,0,16384,4096,(-16384),(-36864),(-98304),(-77824),(-36864),(-16384),0,0,30720,(-16384),0,0,(-16384),4096,24576,0,24576,4096,(-16384),16384,4096,(-16384),0],#[0,0,(-193536),(-173056),(-161024),(-193536),(-214016),0,(-214016),(-193536),29696,150528,162560,29696,(-193536),0,(-193536),(-173056),345088,(-111616),543488,345088,(-173056),(-193536),(-162816),160768,541696,826368,838400,541696,164864,(-162816),(-179200),144384,525312,809984,822016,525312,148480,(-179200),(-193536),(-173056),345088,531456,543488,345088,(-138240),0,0,(-193536),(-173056),150528,162560,(-132096),(-158720),(-179200),0,(-173056),(-193536),(-173056),(-161024),(-193536),(-179200),0],0,0,(-189440)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,12288,280448,0,6144,(-6144),0,(-12288),81920,0,(-12288),0,(-6144),(-12288),184320,299008,299008,184320,24576,12288,0,81920,299008,512000,512000,299008,81920,0,0,36864,299008,512000,512000,299008,36864,0,12288,24576,36864,299008,299008,184320,24576,0,0,(-2048),0,(-12288),81920,0,4096,304896,0,10240,51200,0,0,51200,0,0],#[0,0,(-12288),2048,2048,(-12288),(-10240),0,(-16384),(-4096),0,0,280576,0,2048,0,(-12288),(-16384),448512,628736,628736,448512,165888,(-12288),2048,280576,(-49152),907264,907264,(-49152),280576,2048,2048,280576,(-49152),907264,907264,(-12288),0,2048,(-12288),0,448512,628736,628736,448512,12288,0,0,12288,0,280576,280576,165888,6144,(-6144),0,0,(-12288),2048,2048,(-12288),(-6144),0],0,0,0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,29696,(-20224),11264,(-66944),(-48512),0,33280,14848,(-3584),0,193280,(-11648),(-66944),0,14848,(-3584),(-38656),477696,477696,6784,(-11648),(-66944),16640,0,(-57088),(-11648),6784,479488,196864,(-48512),18432,0,(-55296),(-36864),(-11648),6784,198656,(-30080),36864,18432,(-31488),(-49920),(-30080),(-11648),6784,0,0,36352,23808,5376,5376,(-13056),13824,32256,0,238848,42240,23808,23808,5376,(-4608),0],#[0,0,(-44032),(-62464),(-62464),(-80896),(-93440),0,(-70912),(-44032),(-25600),(-25600),(-7168),(-25600),(-44032),0,(-27008),(-45440),(-27008),(-7168),1025792,841472,(-20224),(-75520),3712,575104,(-45440),(-20224),(-1792),1022464,(-1792),(-57088),30080,(-8576),(-63872),(-45440),1331456,1024256,0,(-55296),28288,9856,(-8576),(-63872),1120768,0,(-18432),0,0,28288,9856,(-8576),(-36864),(-18432),(-36864),(-71936),0,9856,28288,9856,(-18432),(-34816),(-71936),0],0,0,(-38656)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,0,16512,(-12288),0,(-12288),(-24576),0,4352,16512,372864,0,12288,344064,(-12288),0,0,(-12288),772224,(-12288),921600,12288,350336,(-18304),12288,24576,935936,1171328,1183616,907136,448512,(-20480),0,456704,923648,1159040,1171328,894848,(-45056),(-32768),(-12288),24576,36864,882560,894848,(-20480),(-32768),0,0,(-12288),352384,423936,436224,(-32768),(-45056),(-32896),0,(-3968),(-16256),(-45056),(-32768),(-45056),(-57344),0],#[0,0,(-608256),(-620544),(-608256),(-620544),(-649344),0,(-620416),(-608256),(-620544),32768,45056,40960,(-641024),0,(-632704),(-620544),(-632832),616448,628736,559104,40960,(-641024),(-620544),32768,499712,751616,763904,(-702464),(-665600),(-653312),(-632832),20480,487424,739328,751616,583680,0,(-665600),(-635008),(-82048),(-665600),472960,485248,(-653312),(-102528),0,0,(-641024),(-653312),(-665600),(-653312),(-665600),(-653312),(-657664),0,(-628736),(-641024),(-653312),(-641024),(-653312),(-682112),0],0,0,(-653312)⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,94208,8192,229376,4096,804736,0,813184,231168,65536,16384,16384,32768,4096,0,4096,32768,20480,36864,36864,20480,32768,378880,0,16384,36864,151552,151552,36864,16384,229376,0,16384,36864,151552,151552,36864,16384,229376,378880,32768,4096,36864,36864,20480,32768,0,0,243712,32768,16384,16384,32768,4096,32768,0,837632,378880,229376,229376,378880,804736,0],#[0,0,(-61440),0,0,(-61440),(-90112),0,(-32768),1792,(-32768),(-16384),(-16384),(-32768),0,0,(-61440),(-32768),53248,135168,135168,53248,(-32768),83968,0,(-16384),135168,315392,315392,135168,(-16384),0,0,(-16384),135168,315392,315392,135168,(-16384),0,83968,(-32768),53248,135168,135168,53248,(-32768),0,0,14336,(-32768),(-16384),(-16384),(-32768),4096,403200,0,411648,83968,0,0,83968,(-122880),0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,789504,916480,736256,1057792,691200,0,701440,732160,769024,728064,728064,769024,916480,0,1057792,752640,721920,697344,697344,728064,758784,1057792,916480,728064,697344,887808,887808,764928,728064,916480,916480,728064,697344,887808,887808,764928,728064,916480,721920,752640,721920,764928,764928,728064,769024,0,0,930816,758784,728064,728064,769024,734464,703744,0,1500160,789504,758784,916480,1057792,703744,0],#[0,0,(-174336),(-176128),(-176128),(-229376),(-260096),0,186496,(-174336),(-192512),(-167936),(-167936),(-192512),(-176128),0,(-174336),(-192512),(-90112),(-198656),0,(-90112),(-192512),(-100352),(-176128),(-167936),0,188416,188416,0,(-167936),(-176128),(-176128),(-167936),(-198656),188416,188416,0,(-167936),(-176128),(-229376),(-192512),(-90112),0,0,(-90112),(-192512),0,0,(-161792),(-192512),(-167936),(-167936),(-192512),(-172032),202496,0,210944,(-100352),(-176128),(-176128),(-229376),178048,0],0,0,560128⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,0,69376,141056,126720,143104,151168,0,28544,44928,52992,546560,532224,448256,134784,0,(-8192),345856,747264,984832,970496,820992,448256,143104,(-4352),429824,896768,1232640,(-20736),970496,110336,126720,(-53504),(-90112),(-139264),1183488,1169152,921344,483072,77568,(-57344),(-73728),677888,915456,901120,751616,378880,0,0,(-57344),(-73728),448512,16384,32768,100352,77568,0,(-45056),(-57344),(-16384),0,16384,24448,0],#[0,0,(-379904),(-363520),(-322560),(-306176),(-318464),0,(-420736),(-404352),(-396288),41984,121856,(-1024),(-306176),0,(-457472),(-429056),297984,480256,560128,371712,(-1024),(-306176),(-441088),13312,480256,760832,840704,553984,(-240640),(-289792),(-434944),(-408320),466176,746752,826624,539904,(-257024),(-306176),(-506624),(-424704),228608,410880,(-306176),302336,(-70400),0,0,(-473856),(-172800),(-56064),23808,(-99072),(-388096),(-371712),0,(-514688),(-506624),(-490240),(-449280),(-432896),(-424832),0],0,0,(-363520)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,496512,183296,495616,395648,951296,164864,3118080,155648,951296,635904,1690112,151552,951296,(-252928),951296,702464,572416,122880,4887552,409600,598016,820352,1135744,212992,6974464,951296,951296,460800,356352,572416,6773760,32768,379904,443392,4849664,32768,5152768,32768,951296,910976,329728,32768,7275520,183296,951296,443392,1009664,32768,1691776,521216,951296,951296,393216,32768,8881152,32768,268288,982912,951296],#[0,0,1947648,1552384,1552384,1947648,2865024,0,2873472,1554176,897024,602112,602112,897024,1552384,0,1947648,897024,360448,131072,131072,360448,897024,1947648,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1947648,897024,360448,131072,131072,360448,897024,0,0,1566720,897024,602112,602112,897024,1556480,2889472,0,2897920,1947648,1552384,1552384,1947648,2865024,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[],#[],#[],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[]⟩
def freeChairs : ℕ := 9150892230351748988
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,(-1792)⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem bill7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=1) (h40:q 39=15) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  fin_cases j
  · exact bill0
  · exact bill1
  · exact bill2
  · exact bill3
  · exact bill4
  · exact bill5
  · exact bill6
  · exact bill7
 exact actualBothBound chart freeChairs seats 137617 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.AlwaysReal47At1And40Fixed15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5e750f7792
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,62,0,1,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def donors5:Donors:=⟨#[4,9,14,19,24,34,44,49,54],#[29,39,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def bank5:Tariff:=.axes ⟨donors5,false,(Array.replicate 9 #[(-392),(-280),(-168),(-56),56,168,280,392]),(-56),(-392),2^60⟩ ⟨donors5,true,(Array.replicate 9 #[133,95,57,19,(-19),(-57),(-95),(-133)]),(-58),95,2^60⟩
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[21113,0,9681,20480,11729,9681,11729,21969],#[(-54961),(-44162),(-34481),(-22565),(-26289),(-24241),(-22193),(-21969)],#[(-30720),(-20480),(-10240),(-4096),(-2048),0,(-2048),1489]],(-20),(-45280),2^60⟩ ⟨donors6,true,#[#[2048,4096,2048,856,856,856,2904,856],#[(-2048),0,0,37832,(-1192),(-3240),(-1192),(-3240)],#[0,2048,4096,2048,2048,2048,856,(-1192)]],(-26),(-336),2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[3780,2700,1620,540,(-540),(-1620),(-2700),(-3780)]),(-35),4776,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[(-3780),(-2700),(-1620),(-540),540,1620,2700,3780]),(-49),4776,2^60⟩
def donors10:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[4096,0,3761,4096,2085,4506,410,4170],#[(-4096),(-335),(-4431),(-670),(-335),(-2346),74,(-4022)],#[(-410),3351,0,1676,41277,0,4096,0]],(-14),(-336),2^60⟩ ⟨donors10,true,#[#[331711,335807,333703,331599,329495,327391,329495,327391],#[(-331711),(-333815),(-335919),(-258225),(-333926),(-338022),(-338134),(-342230)],#[(-1880),2216,(-1880),8397,(-6088),(-8192),(-4096),0]],(-16),(-8304),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[578253,615117,633549,639693,639693,645837,651981,658125],#[(-578253),(-572109),(-553677),(-516813),(-516813),(-510669),(-504525),(-498381)],#[(-1181631),(-1175487),(-1169343),(-1150911),(-1132479),(-1114047),(-1107903),(-1101759)]],(-28),(-1021887),2^60⟩ ⟨donors14,true,#[#[(-10240),(-34518),(-28374),(-28374),(-28374),(-22230),(-17873),(-10501)],#[(-16645),(-10501),(-6144),0,0,0,6144,10501],#[(-14857),(-10501),(-4357),0,6144,6144,6144,12288]],(-26),(-22230),2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[27369,7559,0,(-8192),(-745),11059,19251,27443],#[(-505176),(-496984),(-485181),(-408399),(-469541),(-477733),(-485292),(-493484)]],(-14),(-477734),2^60⟩ ⟨donors15,true,#[#[28113,19921,11729,0,37,5064,12772,20964],#[(-20964),11283,(-5064),(-37),0,(-8192),(-19921),(-28113)]],(-14),0,2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[(-59094),(-40960),0,8192,32768,40960,59094,67286],#[(-67286),(-49152),(-40960),0,24576,32768,50902,59094],#[(-126380),(-108246),(-100054),(-59094),20778,(-26326),(-8192),0]],(-28),0,2^60⟩ ⟨donors16,true,#[#[83372,75180,57344,55296,28672,8192,0,(-17836)],#[(-83372),(-91564),(-109400),(-117592),(-138072),(-158552),(-166744),(-184581)],#[101208,93016,75180,66988,46508,26028,17836,0]],(-14),(-1),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[695212,695212,695212,695212,695212,695212,695212,695212],#[65536,0,0,0,0,0,0,66392],#[4096,0,0,20480,20480,0,0,4952]],(-21),699308,2^60⟩ ⟨donors17,true,#[#[82479,82479,82479,82479,82479,82479,82479,82479],#[0,(-66095),(-66095),(-66095),(-66095),(-66095),(-66095),(-261)],#[(-15825),(-20480),(-20480),0,0,(-20480),(-20480),(-16086)]],(-21),0,2^60⟩
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[24576,49152,61440,73728,73728,61440,36864,0],#[(-891783),(-879495),(-854919),(-842631),(-703814),(-854919),(-879495),(-916359)]],(-7),(-816519),2^60⟩ ⟨donors18,true,#[#[(-389092),(-352228),(-327652),(-315364),(-277420),(-327652),(-339940),(-356622)],#[(-56152),(-24576),0,12288,12288,0,(-16682),(-28970)]],(-21),(-342798),2^60⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[(-41816),(-41816),(-41816),(-41816),(-41816),(-41816),(-41816),0],#[0,0,0,0,0,0,0,856]],(-21),(-37208),2^60⟩ ⟨donors19,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[41519,0,0,0,0,0,0,41258],#[559,0,0,0,0,0,0,298]],(-21),0,2^60⟩
def bank20:Tariff:=.one ⟨#[39,59],0,(-2)⟩ 19
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[(-25432),(-43567),5585,30161,30161,13070,0,(-24576)],#[(-74026),(-73728),(-24576),0,77377,(-24576),(-37646),(-54737)]],(-21),(-21504),2^60⟩ ⟨donors21,true,#[#[(-24315),17836,24576,24576,24576,24576,0,(-24576)],#[(-41965),(-24576),0,0,(-24576),(-49152),(-49152),(-49152)]],(-19),(-21504),2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[9384,(-856),(-261),(-10501),(-10501),(-261),0,10240],#[(-20741),(-10501),(-10240),0,0,(-10240),(-9644),(-19884)]],(-14),(-10501),2^60⟩ ⟨donors22,true,#[#[371982,362077,361779,351539,351539,361779,361481,371721],#[(-10240),0,(-298),9942,9942,(-298),(-596),(-10501)]],(-14),361481,2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[67584,90112,67584,75776,75776,67584,90112,67584],#[0,(-90112),(-67584),(-75776),(-75776),(-67584),(-90112),856]],(-14),0,2^60⟩ ⟨donors23,true,#[#[(-701915),(-679387),(-701915),(-693723),(-693723),(-701915),(-679387),(-701915)],#[770057,679387,701915,693723,693723,701915,679387,769797]],(-14),0,2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[61477,8080,(-12400),112,0,(-12735),7596,61552],#[(-67677),(-47197),(-26866),0,(-39713),(-27201),(-47681),(-68012)]],(-14),(-39601),2^60⟩ ⟨donors25,true,#[#[20666,0,(-20480),(-40811),(-40774),(-20294),186,20666],#[(-41146),(-20666),(-186),20294,20331,0,(-20480),(-40960)]],(-14),(-20480),2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[0,(-12288),(-5325),(-17613),(-17613),(-5325),(-410),856],#[(-82209),(-80943),(-76027),(-63739),(-61691),(-76027),(-69064),(-81352)]],(-14),(-81353),2^60⟩ ⟨donors26,true,#[#[18171,5883,12288,0,0,12288,5623,17911],#[(-12027),261,(-6405),7931,5883,(-6405),0,(-12288)]],(-14),5883,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[33327,0,(-18432),(-14932),(-56078),(-782),17650,41742],#[(-54514),(-36082),19214,158999,19214,0,(-18432),(-36864)]],(-14),(-18432),2^60⟩ ⟨donors27,true,#[#[56376,37944,19512,1080,0,17352,4766,23198],#[(-18432),0,(-12586),177096,176016,(-14746),(-33178),(-51610)]],(-14),4766,2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[0,1452,(-10240),(-22528),(-59392),(-47104),(-34816),(-47104)],#[12288,0,12288,24576,252947,(-24576),(-36268),(-34816)]],(-14),(-34816),2^60⟩ ⟨donors28,true,#[#[30236,29901,17613,88064,0,12288,15118,2830],#[27071,14783,17613,269554,17613,12288,0,(-335)]],(-14),29901,2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[0,17240,(-11432),(-27816),(-27816),(-11432),17240,856],#[(-856),(-17240),11432,27816,27816,11432,(-17240),0]],(-14),0,2^60⟩ ⟨donors29,true,#[#[793218,764546,748162,719490,719490,735874,764546,747604],#[512866,495923,524595,540979,540979,512307,495923,467251]],(-14),1260469,2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[803756,773036,742316,717740,717740,742316,773036,962309],#[22528,30720,61440,86016,86016,61440,30720,0]],(-14),803756,2^60⟩ ⟨donors31,true,#[#[261,(-7633),(-38353),(-62929),(-62929),(-32209),(-7633),0],#[(-62929),(-55296),(-30720),0,0,(-24576),(-55296),(-63190)]],(-14),(-62929),2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[99309,82925,73728,57344,40960,0,(-9830),(-26214)],#[99942,83558,73728,57344,16384,0,(-9197),(-25581)]],(-14),73728,2^60⟩ ⟨donors32,true,#[#[(-75366),(-58982),(-49152),(-65536),43008,0,9830,26214],#[(-519922),(-503538),(-493708),(-422028),(-401548),(-444556),(-434725),(-418341)]],(-14),(-493708),2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155873,491985,183296,495616,395488,933341,164864,3118080,155648,1303711,855414,1026941,933339,933342,178688,933339,961704,933339,(-480731),4887552,413512,598016,840463,933339,933338,6974464,933339,1251775,460800,290257,572043,6773760,32768,366760,443392,4849664,32768,5152768,32768,971217,933342,933339,32768,7275520,183296,1070251,422912,933339,32768,933339,520843,933339,495616,933339,32768,8881152,32768,466944,1525184,933339],#[0,0,1947648,1552384,1552384,1947648,2866790,0,2866716,1552682,897024,602112,602112,897024,1552384,2867088,1948207,897024,360448,131072,131072,360448,897024,1976019,1552943,602112,131072,0,0,131072,602112,1552682,1552946,602112,131072,0,0,131072,602112,1552682,1948207,897024,360448,131072,131072,360448,897024,0,0,1564933,897024,602112,602112,897024,1557597,2897771,0,2897696,1948505,1553241,1553241,1948505,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[5],#[6],#[],#[],#[9],#[5,10],#[],#[],#[],#[14],#[5,15],#[16],#[17],#[6,9,18],#[19],#[5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[5,9,15],#[23],#[],#[],#[],#[5,10,25],#[17],#[26],#[],#[6,9,18,27],#[5],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924393852
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(5,⟨1,1,112⟩,⟨1,1,(-38)⟩),(9,⟨1,1,(-1080)⟩,⟨1,1,1080⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137613+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.ActualChart5e750f7792
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart5e750f7792
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=1) (h40:q 39=62) : original q≤550452:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  have paid0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  fin_cases j
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
 exact actualBothBound chart freeChairs seats 137613 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.ActualChart5e750f7792
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart3f92e7c21c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,1,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,(Array.replicate 3 #[(-10157),(-7255),(-4353),(-1451),1451,4353,7255,10157]),(-20),(-2305),2^60⟩ ⟨donors6,true,(Array.replicate 3 #[6573,4695,2817,939,(-939),(-2817),(-4695),(-6573)]),(-26),(-4695),2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[2989,2135,1281,427,(-427),(-1281),(-2135),(-2989)]),(-35),4098,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[(-2989),(-2135),(-1281),(-427),427,1281,2135,2989]),(-49),4098,2^60⟩
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,(Array.replicate 3 #[(-21504),(-15360),(-9216),(-3072),3072,9216,15360,21504]),(-28),21504,2^60⟩ ⟨donors14,true,(Array.replicate 3 #[(-21504),(-15360),(-9216),(-3072),3072,9216,15360,21504]),(-26),15360,2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[36949,14421,8192,0,0,20395,28587,36949],#[(-43179),(-34987),(-14592),(-6400),58795,(-14592),0,(-29013)]],(-14),(-6400),2^60⟩ ⟨donors15,true,#[#[498176,483755,475563,461227,453035,461227,475733,498176],#[(-22699),16555,0,65109,0,(-8192),(-22528),(-28672)]],(-14),461226,2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,(Array.replicate 3 #[(-39123),(-27945),(-16767),(-5589),5589,16767,27945,39123]),(-28),36137,2^60⟩ ⟨donors16,true,(Array.replicate 3 #[35539,25385,15231,5077,(-5077),(-15231),(-25385),(-35539)]),(-14),33577,2^60⟩
def bank17:Tariff:=.parity
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[0,24576,36864,49152,49152,36864,12288,(-6229)],#[(-49152),(-36864),(-12288),171093,0,(-12288),(-36864),(-73728)]],(-7),1536,2^60⟩ ⟨donors18,true,#[#[(-88235),(-69717),(-45141),(-1024),0,(-42069),(-54357),(-78933)],#[(-205909),(-169045),(-144469),(-132181),0,(-144469),(-169045),(-178261)]],(-21),(-209578),2^60⟩
def bank19:Tariff:=.parity
def donors20:Donors:=⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20:Tariff:=.axes ⟨donors20,false,#[#[(-147541),(-98389),(-65621),0,0,(-22613),(-38997),(-71765)],#[(-281685),(-232533),(-126976),0,0,(-57429),(-232533),(-205909)]],(-21),(-253098),2^60⟩ ⟨donors20,true,#[#[(-65536),(-16384),16384,71765,32768,16384,0,0],#[(-463360),(-414208),(-381440),(-191915),(-365056),(-365056),(-381440),(-397824)]],(-21),(-363008),2^60⟩
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[(-55296),(-49152),0,24576,24576,0,(-24576),(-49152)],#[(-61013),(-49152),0,103168,24576,0,(-24576),(-49152)]],(-21),(-21504),2^60⟩ ⟨donors21,true,#[#[(-24576),24576,49152,49152,49152,24576,0,(-24576)],#[(-45227),0,24576,24576,109141,(-24576),(-49152),(-49152)]],(-19),3072,2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[(-10240),(-10240),0,(-10240),(-10240),20480,(-9216),(-10240)],#[0,(-1024),(-10240),0,0,(-10240),0,0]],(-14),(-10240),2^60⟩ ⟨donors22,true,#[#[0,0,30720,0,0,10240,0,0],#[344576,344576,334336,344576,344576,334336,344576,344576]],(-14),344576,2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[1496576,1216000,1193472,1195520,1195520,1193472,1216000,1193472],#[22528,0,22528,20480,20480,22528,0,77824]],(-14),1216000,2^60⟩ ⟨donors23,true,#[#[(-2048),26624,(-2048),0,0,(-2048),20480,301056],#[55296,(-22528),0,(-2048),(-2048),0,(-22528),0]],(-14),(-2048),2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[19456,(-1024),(-21504),(-41984),(-41984),(-21504),0,20480],#[(-21504),0,20480,51200,51200,20480,0,(-20480)]],(-14),(-1024),2^60⟩ ⟨donors25,true,#[#[47104,0,(-20480),(-35840),(-15360),(-21504),0,47104],#[(-21504),0,20480,14336,50176,19456,(-1024),(-21504)]],(-14),(-1024),2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[0,(-2048),10240,(-2048),(-2048),10240,(-2048),0],#[(-4096),(-2048),(-14336),0,0,(-14336),(-2048),(-4096)]],(-14),(-4096),2^60⟩ ⟨donors26,true,#[#[2048,0,12288,0,0,12288,0,2048],#[318976,321024,308736,323072,323072,308736,321024,318976]],(-14),321024,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[523776,505344,486912,468480,486912,505344,523776,542208],#[(-55296),(-36864),(-18432),0,169045,0,(-18432),(-36864)]],(-14),486912,2^60⟩ ⟨donors27,true,#[#[40277,18432,0,(-55296),(-73728),(-29696),0,34304],#[(-342016),(-312320),(-268288),(-249856),(-268288),(-286720),(-342016),(-360448)]],(-14),(-323584),2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[(-172629),(-184917),(-197205),(-95744),(-197205),(-184917),(-186965),(-199253)],#[34816,14336,12288,24576,12288,24576,12288,0]],(-14),(-172629),2^60⟩ ⟨donors28,true,#[#[53248,65536,53248,115797,109653,16384,0,12288],#[40960,53248,40960,24576,(-12288),154624,(-12288),0]],(-14),53248,2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[24576,28672,0,(-22528),(-22528),0,28672,229376],#[(-24576),(-28672),0,22528,22528,0,(-28672),(-24576)]],(-14),0,2^60⟩ ⟨donors29,true,#[#[0,4096,(-24576),(-47104),(-47104),(-24576),4096,0],#[0,(-4096),24576,47104,47104,24576,(-4096),0]],(-14),0,2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[1197568,1177088,1146368,1115648,1115648,1150464,1177088,1197568],#[(-51200),(-30720),0,30720,30720,0,(-30720),(-51200)]],(-14),1146368,2^60⟩ ⟨donors31,true,#[#[20480,0,(-30720),(-61440),(-61440),(-30720),0,176128],#[(-51200),(-30720),0,30720,30720,0,(-30720),(-51200)]],(-14),(-30720),2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[48811,32427,27477,77739,16384,0,(-4949),(-21333)],#[37717,21333,16384,0,55467,(-11093),(-16043),(-32427)]],(-14),16384,2^60⟩ ⟨donors32,true,#[#[(-97024),(-80640),(-75691),(-10155),0,(-45227),(-40277),(-23893)],#[(-86869),(-70485),(-65536),0,10155,(-35072),(-30123),(-13739)]],(-14),(-110763),2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,493400,183296,507904,400728,610304,164864,3118080,155648,711686,1338886,961705,155648,1250733,183296,1327106,968704,574464,1338880,4887552,410624,610304,1338882,1338882,178176,6974464,1338880,1339822,466944,362496,584704,6773760,32768,414720,449536,1338882,32768,5152768,32768,1338880,1410989,327680,32768,7275520,183296,1152000,449536,1338880,32768,1338882,533504,2132055,507904,428032,32768,8881152,32768,436224,1563739,1338883],#[0,0,1935360,1540096,1540096,1935360,2847660,0,2849705,1540096,890880,602112,602112,890880,1540096,2851753,1935360,890880,360448,131072,131072,360448,890880,1937408,1540096,602112,131072,0,0,131072,602112,1540096,1540096,602112,131072,0,0,131072,602112,1540096,1941417,890880,360448,131072,131072,360448,890880,0,0,1554256,891904,602112,602112,890880,1546234,2880425,0,2890665,1943465,1540096,1540096,1943465,2855849,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[],#[],#[],#[],#[14],#[15],#[16],#[],#[6,9,18],#[],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[],#[],#[],#[],#[],#[],#[20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[],#[26],#[],#[6,9,18,27],#[],#[14,28],#[],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,13835058055282130943,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351781756
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(6,⟨1,1,2902⟩,⟨1,1,(-1878)⟩),(9,⟨1,1,(-854)⟩,⟨1,1,854⟩),(14,⟨1,1,6144⟩,⟨1,1,6144⟩),(16,⟨1,1,11178⟩,⟨1,1,(-10154)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137614+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,(i=39 → s≠15 ∧ s≠62) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.ActualChart3f92e7c21c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart3f92e7c21c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=1) (omit40:q 39≠15 ∧ q 39≠62) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  have paid0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  fin_cases j
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
 exact actualBothBound chart freeChairs seats 137614 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.ActualChart3f92e7c21c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
theorem allEastern42At1(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=1):original q≤550468:=by
 by_cases a:q 39=15
 · exact le_trans (AlwaysReal47At1And40Fixed15.actual q p60 p30 p48 p36 p24 p12 p42 a) (by decide)
 by_cases b:q 39=62
 · exact le_trans (ActualChart5e750f7792.actual q p60 p30 p48 p36 p24 p12 p42 b) (by decide)
 exact le_trans (ActualChart3f92e7c21c.actual q p60 p30 p48 p36 p24 p12 p42 ⟨a,b⟩) (by decide)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd64a4874ac
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,55,0,15,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[(-6144),0,6144,12288,18432,24576,30720,36864],#[(-79872),(-73728),(-67584),(-61440),(-55296),(-49152),(-43008),(-36864)],#[(-92843),(-82603),(-76459),(-70315),0,(-62123),(-55979),(-49835)]],(-18),(-127659),2^60⟩ ⟨donors6,true,#[#[414592,404352,398208,388309,373632,358955,344277,334037],#[(-226091),(-240768),(-246912),(-256811),(-267051),(-281728),(-296405),(-311083)],#[76459,70315,60075,49835,35499,20821,6144,0]],(-14),171775,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[11947,14677,10581,5291,0,46251,(-10581),(-7851)],#[(-70485),(-75776),(-73045),0,(-16384),(-87723),(-93013),(-98304)],#[0,2731,(-1365),8875,(-4949),(-17237),(-22528),(-18432)]],(-16),(-83627),2^60⟩ ⟨donors10,true,#[#[299733,295637,303915,293077,293077,301184,290347,292992],#[(-292992),(-290347),(-301184),(-260224),(-293077),(-303915),(-295637),(-292992)],#[(-1536),0,(-171),3925,3413,(-6827),(-10923),(-15019)]],(-14),(-8278),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[142208,148352,166784,172928,179072,197504,203648,209792],#[(-147456),(-129024),(-122880),0,(-4096),(-92160),(-86016),(-79872)],#[0,18432,24576,30720,49152,55296,61440,67584]],(-26),123776,2^60⟩ ⟨donors14,true,#[#[49152,43008,36864,18432,0,(-18432),(-36864),49152],#[55296,49152,43008,24576,(-6144),(-24576),(-43008),(-49152)],#[98304,92160,98304,92160,73728,43008,0,(-6144)]],(-14),98304,2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[9899,0,2048,(-6144),(-6144),2048,2048,9899],#[(-64853),(-57003),(-57003),0,(-48811),(-57003),15019,(-63147)]],(-14),(-54955),2^60⟩ ⟨donors15,true,#[#[80768,81109,72917,64725,64725,72917,72576,80768],#[(-8192),0,(-341),69632,7851,(-341),(-8533),6485]],(-14),72576,2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[24576,49152,57344,81920,96256,98304,122880,131072],#[(-24576),0,8192,81920,40960,49152,73728,81920],#[(-106496),(-81920),(-73728),(-32768),(-40960),(-32768),(-8192),0]],(-28),106496,2^60⟩ ⟨donors16,true,#[#[34816,26624,8192,0,0,(-65536),8192,34816],#[108544,100352,81920,73728,55296,8192,0,(-18432)],#[(-253739),(-261931),(-280363),(-288555),(-313131),(-354091),(-362283),(-380715)]],(-14),(-237355),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,61440],#[484224,463744,463744,463744,463744,463744,463744,484224]],(-21),467840,2^60⟩ ⟨donors17,true,#[#[751488,751488,751488,751488,751488,751488,751488,751488],#[0,0,0,0,0,0,0,61440],#[20480,0,0,0,0,0,0,20480]],(-21),755584,2^60⟩
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[0,0,7168,37547,19456,7168,(-17408),(-54272)],#[(-7168),5120,12288,12288,12288,0,(-24576),(-61440)]],(-7),13824,2^60⟩ ⟨donors18,true,#[#[(-118101),(-81237),(-56661),1707,11947,(-24576),(-12288),0],#[(-999893),(-963029),(-938453),(-926165),(-913877),(-901589),(-901589),(-881792)]],(-21),(-924629),2^60⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[(-503168),(-503168),(-503168),(-503168),(-503168),(-503168),(-503168),(-503168)],#[498560,498560,498560,498560,498560,498560,498560,535424],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[36864,0,0,0,0,0,0,36864],#[407424,411520,407424,407424,407424,407424,407424,407424]],(-21),412032,2^60⟩
def bank20:Tariff:=.one ⟨#[39,59],(-2),0⟩ 19
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[(-40619),(-6144),18432,24576,24576,0,(-24576),(-37205)],#[(-707371),(-658219),(-633643),(-633643),(-529195),(-670848),(-695424),(-689280)]],(-19),(-667776),2^60⟩ ⟨donors21,true,#[#[(-77952),(-40747),(-16171),(-16171),(-16171),(-18901),(-89899),(-77952)],#[(-61781),(-61781),(-24576),0,0,(-24576),(-41301),(-61781)]],(-7),(-74880),2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[340864,330624,330624,320384,320384,330624,330624,340864],#[(-20480),(-10240),(-10240),0,0,(-10240),(-10240),(-20480)]],(-14),320384,2^60⟩ ⟨donors22,true,#[#[10240,6485,0,(-10240),(-10240),28672,0,10240],#[(-78976),(-68736),(-68736),(-58496),(-58496),(-68736),(-75221),(-78976)]],(-14),(-68736),2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[(-8192),20480,(-8192),0,0,(-8192),14336,(-8192)],#[8192,(-14336),8192,0,0,8192,(-14336),71680]],(-14),0,2^60⟩ ⟨donors23,true,#[#[1073024,790400,761728,769920,769920,761728,790400,812928],#[548736,577408,599936,591744,591744,599936,577408,548736]],(-14),1361664,2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[67584,0,20480,0,0,20480,18432,67584],#[(-239744),(-219264),(-221312),(-200832),(-187008),(-221312),(-200832),(-221312)]],(-14),(-200832),2^60⟩ ⟨donors25,true,#[#[509824,447189,458795,438315,442240,462720,460672,509824],#[(-13483),6997,4949,28843,29355,8875,20480,0]],(-14),467669,2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[16043,3755,12288,0,0,12288,3755,16043],#[(-122667),(-110379),(-118912),(-106624),(-104576),(-118912),(-110379),(-122667)]],(-14),(-106624),2^60⟩ ⟨donors26,true,#[#[305024,299221,301269,288981,288981,338133,292736,305024],#[0,12288,3755,18091,16043,3755,5803,0]],(-14),305024,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[36864,15360,(-39936),(-95232),(-39936),0,18432,36864],#[(-58368),(-39936),0,144043,73728,55296,0,(-55296)]],(-14),(-21504),2^60⟩ ⟨donors27,true,#[#[109781,91349,72917,63360,44928,63360,81792,100224],#[9557,27989,46421,64853,46421,118443,18432,0]],(-14),109781,2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[(-439424),(-451712),(-488576),(-500864),(-496768),(-484480),(-496768),(-509056)],#[12288,0,(-12288),264192,4096,(-8192),239616,(-57344)]],(-14),(-496768),2^60⟩ ⟨donors28,true,#[#[(-43008),(-30720),(-43008),(-61440),0,36864,49152,61440],#[(-12288),0,61440,98304,110592,98304,79872,92160]],(-14),49152,2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[0,12288,0,(-16384),(-16384),0,12288,221184],#[(-40960),(-12288),0,16384,16384,0,(-12288),0]],(-14),0,2^60⟩ ⟨donors29,true,#[#[714624,726912,714624,698240,698240,714624,726912,714624],#[493440,481152,493440,509824,509824,493440,481152,493440]],(-14),1208064,2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[172032,(-12288),(-43008),(-73728),(-73728),(-43008),(-12288),0],#[0,12288,43008,73728,73728,49152,12288,0]],(-14),0,2^60⟩ ⟨donors31,true,#[#[12288,0,(-30720),(-61440),(-61440),(-30720),0,12288],#[384896,397184,427904,458624,458624,434048,397184,384896]],(-14),397184,2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[88405,72021,57344,40960,0,16384,1707,(-14677)],#[16384,0,(-14677),1707,9899,(-55637),(-70315),(-86699)]],(-14),1706,2^60⟩ ⟨donors32,true,#[#[0,16384,31061,47445,115029,102059,116736,133120],#[(-133120),(-116736),(-102059),(-63829),(-47445),(-31061),(-16384),0]],(-14),0,2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,907136,183296,499712,391168,907136,164864,3118080,155648,907136,907136,1040384,907136,907137,(-319872),907136,907136,907136,907136,4887552,907136,907136,907136,907136,907136,6974464,149504,1556480,460800,356352,576512,6773760,32768,907136,443392,4849664,32768,5152768,32768,907136,1376598,907136,32768,7275520,183296,907136,907136,907136,32768,907136,525312,2186240,907136,907136,32768,8881152,32768,907136,907136,907136],#[0,2881536,1946282,1548288,1548288,1943552,2869248,0,2881536,1554773,897024,602112,602112,897024,1548288,0,1943552,897024,360448,131072,131072,360448,897024,1958228,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,1548288,1943552,897024,360448,131072,131072,360448,897024,0,0,1566720,897024,602112,602112,897024,1548288,0,0,2879488,1949696,1548288,1548288,1946966,2870955,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[],#[10],#[],#[],#[],#[14],#[15],#[16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[16,32]],#[]⟩
def freeChairs : ℕ := 9114863433332785022
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= []
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.ActualChartd64a4874ac
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartd64a4874ac
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=15) (h40:q 39=55) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  have paid0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  have paid7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
  fin_cases j
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
 exact actualBothBound chart freeChairs seats 137616 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.ActualChartd64a4874ac
end OriginalDelacorteEightLiteral24At48
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
open SharedBank
def rx(s:Cell):Cell:=⟨8*(s.val/8),by have:=s.isLt;omega⟩
def cy(s:Cell):Cell:=⟨s.val%8,by have:=Nat.mod_lt s.val (by decide : 0<8);omega⟩
theorem coords:∀s:Cell, x (rx s)=x s ∧ y (rx s)=y 0 ∧ x (cy s)=x 0 ∧ y (cy s)=y s ∧ coordinate false (rx s)=coordinate false s ∧ coordinate true (rx s)=coordinate true 0 ∧ coordinate false (cy s)=coordinate false 0 ∧ coordinate true (cy s)=coordinate true s :=by decide +kernel
theorem axisExact(v:AxisPrices)(i s:Cell):v.fee i s+v.fee i 0=v.fee i (rx s)+v.fee i (cy s):=by
 obtain ⟨_,_,_,_,a,b,c,d⟩:=coords s
 cases ax:v.a <;> simp only [AxisPrices.fee,singleAxisDue,ax,a,b,c,d] <;> omega
def nonpair:Tariff→Bool | .two _=>false | _=>true
theorem feeExact(t:Tariff)(rate:ℤ)(i s:Cell)(ok:nonpair t=true):
 t.wage rate i s+t.wage rate i 0=t.wage rate i (rx s)+t.wage rate i (cy s):=by
 obtain ⟨a,b,c,d,_⟩:=coords s
 cases t with
 | parity => rfl
 | frozen z => rfl
 | one z owner =>
   by_cases e:i=owner <;> simp [Tariff.wage,singleFee,e,a,b,c,d] <;> ring
 | axes u v =>
   simp only [Tariff.wage]
   have hu:=axisExact u i s;have hv:=axisExact v i s;omega
 | two z => contradiction
def works(c:Sheet)(i:Cell):Prop:=∀d∈c.contributors i,nonpair (c.purse d)=true
instance(c:Sheet)(i:Cell):Decidable (works c i):=by unfold works;infer_instance
theorem salaryExact(c:Sheet)(i s:Cell)(ok:works c i):c.salary i s+c.salary i 0=c.salary i (rx s)+c.salary i (cy s):=by
 have bankId:(∑d∈c.contributors i,c.pay d i s)+(∑d∈c.contributors i,c.pay d i 0)=(∑d∈c.contributors i,c.pay d i (rx s))+(∑d∈c.contributors i,c.pay d i (cy s)):=by
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun d hd=>feeExact _ _ _ _ (ok d hd)
 obtain ⟨u,v,w,z,_⟩:=coords s
 unfold Sheet.salary
 rw [u,v,w,z]
 linear_combination bankId
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
open SharedBank Invoices ActualAxisWheels
structure Input where
 xRow : Array (Array ℤ)
 yRow : Array (Array ℤ)
def toX(k:Fin 8):Cell:=⟨8*k.val,by have:=k.isLt;omega⟩
def toY(k:Fin 8):Cell:=⟨k.val,by have:=k.isLt;omega⟩
theorem trueX(s:Cell):rx s=toX (coordinate false s):=rfl
theorem trueY(s:Cell):cy s=toY (coordinate true s):=rfl
def amount (v:Array (Array ℤ))(i:Cell)(k:Fin 8):ℤ:=((v[i.val]?.getD #[])[k.val]?).getD 0
def anchorCheck(c:Sheet)(v:Input)(i:Cell):Bool:=
 (List.finRange 8).all fun k=>decide (amount v.xRow i k=c.salary i (toX k)-c.salary i 0 ∧ amount v.yRow i k=c.salary i (toY k))
def cheapRow(c:Sheet)(m:Nat)(seats:Cell→List Cell)(v:Input)(i:Cell):Bool:=
 decide (works c i) && anchorCheck c v i && (seats i).all fun s=>if c.quickAllow m i s then
 decide (amount v.xRow i (coordinate false s)+amount v.yRow i (coordinate true s)≤c.row i+c.col s) else true
theorem trueRow(c:Sheet)(m:Nat)(seats:Cell→List Cell)(v:Input)(i:Cell)(h:cheapRow c m seats v i=true):survivingRow c m seats i=true:=by
 obtain ⟨prior,pay⟩:=Bool.and_eq_true_iff.mp h
 obtain ⟨valid,anchors⟩:=Bool.and_eq_true_iff.mp prior
 have ok:works c i:=of_decide_eq_true valid
 apply List.all_eq_true.mpr
 intro s hs
 by_cases pres:c.quickAllow m i s=true
 · have xp:amount v.xRow i (coordinate false s)=c.salary i (toX (coordinate false s))-c.salary i 0:=(of_decide_eq_true (List.all_eq_true.mp anchors _ (List.mem_finRange (coordinate false s)))).1
   have yp:amount v.yRow i (coordinate true s)=c.salary i (toY (coordinate true s)):=(of_decide_eq_true (List.all_eq_true.mp anchors _ (List.mem_finRange (coordinate true s)))).2
   have bill:=List.all_eq_true.mp pay s hs
   have b:amount v.xRow i (coordinate false s)+amount v.yRow i (coordinate true s)≤c.row i+c.col s:=of_decide_eq_true (by simpa only [pres,if_true] using bill)
   have id:=salaryExact c i s ok
   rw [trueX,trueY] at id
   have hit:c.salary i s≤c.row i+c.col s:=by omega
   simpa only [pres,if_true] using decide_eq_true hit
 · simpa [pres]
def page(c:Sheet)(m:Nat)(seats:Cell→List Cell)(v:Input)(j:Fin 8)(codes:WheelPages.Codes):Bool:=
 ((List.finRange 8).all fun k=>cheapRow c m seats v (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;WheelPages.fast (c.purse d) c.frame m d (c.rate d) seats codes)
theorem truePage(c:Sheet)(m:Nat)(seats:Cell→List Cell)(v:Input)(j:Fin 8)(codes:WheelPages.Codes)(h:page c m seats v j codes=true):
 doublyScopedPage c m seats j=true:=by
 obtain ⟨rows,banks⟩:=Bool.and_eq_true_iff.mp h
 apply WheelPages.genuinePage c m seats j codes
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun k hk=>trueRow _ _ _ _ _ (List.all_eq_true.mp rows k hk)),banks⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,62,0,15,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def donors3:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,53,56,62],#[11,23,29,35,41,47,59],#[14,14,0,14,14,1,14,14,2,14,14,14,14,14,3,14,14,4,14,14,5,14,14,14,14,14,6,14,14,14,14,14,7,14,14,14,14,14,8,14,14,14,14,14,9,14,14,14,14,14,10,14,14,11,14,14,12,14,14,14,14,14,13,14]⟩
def bank3:Tariff:=.axes ⟨donors3,false,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-95),512,2^60⟩ ⟨donors3,true,(Array.replicate 14 #[2912,2080,1248,416,(-416),(-1248),(-2080),(-2912)]),(-91),3008,2^60⟩
def donors4:Donors:=⟨#[3,7,15,19,27,31,43,51,55,63],#[11,23,35,39,47,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,10,10,10,10,6,10,10,10,10,10,10,10,7,10,10,10,8,10,10,10,10,10,10,10,9]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 10 #[189,135,81,27,(-27),(-81),(-135),(-189)]),(-62),216,2^60⟩ ⟨donors4,true,(Array.replicate 10 #[(-581),(-415),(-249),(-83),83,249,415,581]),(-72),166,2^60⟩
def donors5:Donors:=⟨#[4,9,14,19,24,34,44,49,54],#[29,39,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def bank5:Tariff:=.axes ⟨donors5,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-56),0,2^60⟩ ⟨donors5,true,(Array.replicate 9 #[5831,4165,2499,833,(-833),(-2499),(-4165),(-5831)]),(-58),4165,2^60⟩
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,(Array.replicate 3 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-18),(-3072),2^60⟩ ⟨donors6,true,(Array.replicate 3 #[35840,25600,15360,5120,(-5120),(-15360),(-25600),(-35840)]),(-14),23552,2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,55,63],#[23,39,47],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,4]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 5 #[10241,7315,4389,1463,(-1463),(-4389),(-7315),(-10241)]),(-30),7315,2^60⟩ ⟨donors8,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-30),10240,2^60⟩
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[(-1407),(-1005),(-603),(-201),201,603,1005,1407]),(-35),(-72),2^60⟩ ⟨donors9,true,(Array.replicate 6 #[(-8554),(-6110),(-3666),(-1222),1222,3666,6110,8554]),(-49),8868,2^60⟩
def donors10:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank10:Tariff:=.axes ⟨donors10,false,(Array.replicate 3 #[1995,1425,855,285,(-285),(-855),(-1425),(-1995)]),(-14),1995,2^60⟩ ⟨donors10,true,(Array.replicate 3 #[1792,1280,768,256,(-256),(-768),(-1280),(-1792)]),(-16),1280,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,(Array.replicate 3 #[(-17983),(-12845),(-7707),(-2569),2569,7707,12845,17983]),(-26),12845,2^60⟩ ⟨donors14,true,(Array.replicate 3 #[27006,19290,11574,3858,(-3858),(-11574),(-19290),(-27006)]),(-14),25434,2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[29947,21755,13563,339,0,13063,21755,30780],#[(-21415),10623,339,8531,8192,0,(-13223),(-21415)]],(-14),8531,2^60⟩ ⟨donors15,true,#[#[13085,(-3613),(-3462),(-15196),(-13530),0,(-3673),18915],#[(-6890),(-1666),0,8192,81065,1666,(-1725),(-9917)]],(-14),(-5339),2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,(Array.replicate 3 #[(-53963),(-38545),(-23127),(-7709),7709,23127,38545,53963]),(-28),46737,2^60⟩ ⟨donors16,true,(Array.replicate 3 #[36477,26055,15633,5211,(-5211),(-15633),(-26055),(-36477)]),(-14),34247,2^60⟩
def bank17:Tariff:=.parity
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[(-39859),(-24576),(-12288),0,0,(-12288),(-36864),(-73728)],#[(-12288),0,15283,180375,159153,48934,(-9293),(-29693)]],(-7),(-10752),2^60⟩ ⟨donors18,true,#[#[(-61440),(-24576),0,58213,62913,21855,21855,34143],#[(-36864),0,24576,36864,49152,49152,49152,58719]],(-21),72543,2^60⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,(Array.replicate 3 #[0,0,0,0,0,0,0,0]),(-21),4608,2^60⟩ ⟨donors19,true,(Array.replicate 3 #[2912,2080,1248,416,(-416),(-1248),(-2080),(-2912)]),(-21),4192,2^60⟩
def bank20:Tariff:=.one ⟨#[39,59],0,(-2)⟩ 19
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[(-73228),(-24076),500,500,7417,0,(-47819),(-72395)],#[(-171248),(-124914),(-100338),0,(-124914),(-94578),(-140516),(-173233)]],(-19),(-169661),2^60⟩ ⟨donors21,true,#[#[(-70234),(-35350),0,7080,7080,(-1535),(-66648),(-140376)],#[(-114041),(-96187),(-61303),(-36727),44972,(-52103),(-110455),(-136973)]],(-7),(-103889),2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[9973,(-267),25129,(-8515),(-8854),25129,0,7709],#[(-7709),0,(-1386),8854,8515,(-1725),267,(-9973)]],(-14),0,2^60⟩ ⟨donors22,true,#[#[810236,799996,798916,788676,784747,821794,788337,798577],#[382658,392898,386247,396654,392558,382318,381238,370998]],(-14),1181234,2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[0,28672,0,8192,8192,0,28672,0],#[1138210,1050597,1073125,1064933,1064933,1074332,1050597,1139043]],(-14),1073125,2^60⟩ ⟨donors23,true,#[#[(-8192),14336,(-8192),0,0,(-8192),14336,299704],#[(-47555),(-25027),0,(-10691),(-10691),(-2499),(-25027),57590]],(-14),(-10691),2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[45480,14378,20480,0,26938,21688,14378,46313],#[237329,257809,250499,251707,272187,251707,257809,237329]],(-14),272187,2^60⟩ ⟨donors25,true,#[#[933288,921130,929272,908792,929272,931771,927334,947814],#[(-26685),(-6205),(-10641),(-8143),18887,(-8143),0,(-12159)]],(-14),921129,2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[775076,772348,774074,761786,761446,807717,772348,772812],#[922,1386,0,12288,11949,(-339),1386,(-1341)]],(-14),773734,2^60⟩ ⟨donors26,true,#[#[14336,0,10261,(-2027),(-6560),5728,(-6560),2676],#[3052,12288,0,13899,7755,(-4533),5728,(-6560)]],(-14),5728,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[570463,539537,521105,465809,517274,535706,537524,564717],#[(-16419),2013,3831,55296,73728,55296,0,(-18432)]],(-14),539537,2^60⟩ ⟨donors27,true,#[#[57467,39035,20603,0,(-55296),0,18432,36211],#[28403,20603,75899,249222,241634,20603,0,(-18432)]],(-14),39035,2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[(-80831),(-68543),(-56255),0,(-105407),(-117695),(-105407),(-93119)],#[(-24576),(-12288),0,(-12288),(-24576),(-61440),(-49152),(-36864)]],(-14),(-117695),2^60⟩ ⟨donors28,true,#[#[(-56911),(-62048),(-49760),48737,55454,(-16077),(-3789),(-172)],#[(-49589),(-45972),(-33684),(-45972),280426,0,12288,7150]],(-14),(-49761),2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[(-974752),(-960034),(-988706),(-1003882),(-1003882),(-984610),(-960034),(-973920)],#[973920,960034,987498,1003882,1003882,988706,960034,974752]],(-14),0,2^60⟩ ⟨donors29,true,#[#[6288,15176,0,(-28672),(-28672),0,15176,(-5372)],#[(-23300),(-43848),(-28672),0,0,(-28672),(-43848),(-34960)]],(-14),(-28672),2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[(-866727),(-876585),(-898662),(-929382),(-929382),(-898662),(-876585),(-865894)],#[865894,876585,898662,929382,929382,898662,876585,866727]],(-14),0,2^60⟩ ⟨donors31,true,#[#[11660,(-4028),(-32249),(-56825),(-56825),(-34748),(-4028),0],#[0,4028,34748,56825,56825,32249,4028,(-11660)]],(-14),0,2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[103030,98944,82560,98944,106191,44745,28361,11977],#[0,(-16384),(-32768),15939,(-86967),(-70583),(-86967),(-91052)]],(-14),11977,2^60⟩ ⟨donors32,true,#[#[(-119414),(-103030),(-86646),(-70262),0,(-47623),(-31239),(-14855)],#[(-16384),0,16384,92607,39022,55406,71790,88174]],(-14),(-31240),2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,141536,250298,158147,505627,183296,506580,394595,601421,164864,3118080,155648,700234,846086,969167,155648,1250688,185376,1276056,892353,1369635,145408,4887552,1369634,1369635,1369641,1369636,(-792098),6974464,(-710178),1369636,459549,356352,574082,6773760,32768,407325,442141,4849664,32768,5152768,32768,1369637,1428719,1369634,32768,7275520,183296,1369638,442141,1021113,32768,1950507,522882,2048174,497287,1369635,32768,8881152,32768,1369634,1369640,1369635],#[0,2866168,1950696,1553815,1549885,1946662,2866198,0,2893430,1559101,899523,602112,602112,897027,1546553,0,1951039,900355,360448,131072,131072,360448,897024,1974158,1556887,602112,131072,0,0,131072,602112,1545228,1556549,602112,131072,0,0,131072,602112,1544889,1950538,900357,360448,131072,131072,360448,898231,0,0,1559101,899523,602112,602112,897027,1546553,2868190,0,2868986,1946710,1551551,1550718,1942677,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5,10],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[],#[3,6,9,18],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[],#[5],#[],#[],#[19],#[3],#[],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,10,25],#[3],#[4,26],#[],#[3,6,9,18,27],#[5],#[4,8,14,28],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 4539206211924361086
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,0⟩,⟨1,1,(-832)⟩),(4,⟨1,1,(-54)⟩,⟨1,1,166⟩),(5,⟨1,1,0⟩,⟨1,1,(-1666)⟩),(6,⟨1,1,2048⟩,⟨1,1,(-10240)⟩),(8,⟨1,1,(-2926)⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,402⟩,⟨1,1,2444⟩),(10,⟨1,1,(-570)⟩,⟨1,1,(-512)⟩),(14,⟨1,1,5138⟩,⟨1,1,(-7716)⟩),(16,⟨1,1,15418⟩,⟨1,1,(-10422)⟩),(19,⟨1,1,0⟩,⟨1,1,(-832)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
def realMarginal0:Array ℤ:=#[0,(-393216),(-655360),(-786432),(-786432),(-655360),(-393216),0]
def realMarginal1:Array ℤ:=#[0,(-589824),(-983040),(-1179648),(-1179648),(-983040),(-589824),0]
def realMarginal2:Array ℤ:=#[0,(-651264),(-1085440),(-1302528),(-1302528),(-1085440),(-651264),0]
def realMarginal3:Array ℤ:=#[0,(-786486),(-1310828),(-1573026),(-1573080),(-1310990),(-786756),(-378)]
def realMarginal4:Array ℤ:=#[0,(-688128),(-1146880),(-1376256),(-1376256),(-1146880),(-688128),0]
def realMarginal5:Array ℤ:=#[0,(-968704),(-1613824),(-1935360),(-1933312),(-1607680),(-958464),14336]
def realMarginal6:Array ℤ:=#[0,(-724992),(-1208320),(-1449984),(-1449984),(-1208320),(-724992),0]
def realMarginal7:Array ℤ:=#[0,(-986020),(-1644360),(-1975020),(-1978000),(-1653300),(-1000920),(-20860)]
def realMarginal8:Array ℤ:=#[0,(-908910),(-1514716),(-1817418),(-1817016),(-1513510),(-906900),2814]
def realMarginal9:Array ℤ:=#[0,(-1032762),(-1721460),(-2066094),(-2066664),(-1723170),(-1035612),(-3990)]
def realMarginal10:Array ℤ:=#[0,(-700416),(-1167360),(-1400832),(-1400832),(-1167360),(-700416),0]
def realMarginal11:Array ℤ:=#[0,(-1290240),(-2150400),(-2580480),(-2580480),(-2150400),(-1290240),0]
def realMarginal12:Array ℤ:=#[0,(-1063918),(-1771484),(-2122698),(-2117560),(-1756070),(-1038228),35966]
def realMarginal13:Array ℤ:=#[0,(-1150976),(-1921024),(-2315176),(-2315515),(-1921524),(-1150976),833]
def realMarginal14:Array ℤ:=#[0,(-1167210),(-1941204),(-2321982),(-2309544),(-1903890),(-1105020),87066]
def realMarginal15:Array ℤ:=#[0,(-1321659),(-2199849),(-2631575),(-2629125),(-2192499),(-1321697),(-16719)]
def realMarginal16:Array ℤ:=#[0,(-1327728),(-2213088),(-2656080),(-2656704),(-2214960),(-1330848),(-4368)]
def realMarginal17:Array ℤ:=#[0,(-1155072),(-1933312),(-2334720),(-2327803),(-1933812),(-1178815),833]
def realMarginal18:Array ℤ:=#[0,(-1030144),(-1684684),(-2058296),(-2058635),(-1684684),(-1029877),(-2264)]
def realMarginal19:Array ℤ:=#[0,(-634880),(-1105920),(-1318912),(-1318912),(-1105920),(-634880),0]
def realMarginal20:Array ℤ:=#[0,(-1585152),(-2641920),(-3170304),(-3170304),(-2641920),(-1585152),0]
def realMarginal21:Array ℤ:=#[0,(-964990),(-1581480),(-1913256),(-1886318),(-1580272),(-964990),833]
def realMarginal22:Array ℤ:=#[0,(-1034920),(-1721322),(-2077674),(-2078014),(-1687679),(-1034920),(-2264)]
def realMarginal23:Array ℤ:=#[0,(-1161020),(-1932714),(-2364440),(-2312573),(-1916907),(-1161023),(-2932)]
def realMarginal24:Array ℤ:=#[0,(-1395748),(-2320456),(-2730157),(-2830480),(-2366644),(-1407192),23300]
def realMarginal25:Array ℤ:=#[0,(-722562),(-1242754),(-1503690),(-1503690),(-1238658),(-722562),832]
def realMarginal26:Array ℤ:=#[0,(-1708032),(-2846720),(-3416064),(-3416064),(-2846720),(-1708032),0]
def realMarginal27:Array ℤ:=#[0,(-771714),(-1301695),(-1586367),(-1586367),(-1301695),(-771714),833]
def realMarginal28:Array ℤ:=#[0,(-1367904),(-2289354),(-2719284),(-2699599),(-2289855),(-1376297),(-3987)]
def realMarginal29:Array ℤ:=#[0,(-958464),(-1597440),(-1916928),(-1916928),(-1597440),(-958464),0]
def realMarginal30:Array ℤ:=#[0,(-884736),(-1474560),(-1769472),(-1769472),(-1474560),(-884736),0]
def realMarginal31:Array ℤ:=#[0,(-1019904),(-1699840),(-2039808),(-2039808),(-1699840),(-1019904),0]
def realMarginal32:Array ℤ:=#[0,(-1658880),(-2764800),(-3317760),(-3317760),(-2764800),(-1658880),0]
def realMarginal33:Array ℤ:=#[0,(-921600),(-1536000),(-1843200),(-1843200),(-1536000),(-921600),0]
def realMarginal34:Array ℤ:=#[0,(-946176),(-1576960),(-1892352),(-1892352),(-1576960),(-946176),0]
def realMarginal35:Array ℤ:=#[0,(-1572864),(-2621440),(-3145728),(-3145728),(-2621440),(-1572864),0]
def realMarginal36:Array ℤ:=#[0,(-1671168),(-2785280),(-3342336),(-3342336),(-2785280),(-1671168),0]
def realMarginal37:Array ℤ:=#[0,(-1208857),(-2021305),(-2416623),(-2417016),(-2021806),(-1208860),(-2642)]
def realMarginal38:Array ℤ:=#[0,(-1368392),(-2312162),(-2770512),(-2770449),(-2311295),(-1390228),2814]
def realMarginal39:Array ℤ:=#[0,(-947773),(-1498685),(-1793597),(-1793597),(-1497478),(-947773),833]
def realMarginal40:Array ℤ:=#[0,(-1781760),(-2969600),(-3563520),(-3563520),(-2969600),(-1781760),0]
def realMarginal41:Array ℤ:=#[0,(-1258042),(-2117890),(-2543236),(-2523326),(-2118392),(-1260892),(-3990)]
def realMarginal42:Array ℤ:=#[0,(-1228390),(-2049030),(-2446396),(-2446789),(-2049531),(-1228660),(-2641)]
def realMarginal43:Array ℤ:=#[0,(-1527406),(-2548239),(-2849424),(-2849764),(-2455773),(-1526462),(-2268)]
def realMarginal44:Array ℤ:=#[0,(-995328),(-1658880),(-1990656),(-1990656),(-1658880),(-995328),0]
def realMarginal45:Array ℤ:=#[0,(-1595282),(-2653988),(-3200694),(-3210824),(-2708954),(-1621356),2818]
def realMarginal46:Array ℤ:=#[0,(-983040),(-1638400),(-1966080),(-1966080),(-1638400),(-983040),0]
def realMarginal47:Array ℤ:=#[0,(-947774),(-1542902),(-1837814),(-1837814),(-1541694),(-947774),832]
def realMarginal48:Array ℤ:=#[0,(-2174976),(-3624960),(-4349952),(-4349952),(-3624960),(-2174976),0]
def realMarginal49:Array ℤ:=#[0,(-947773),(-1564672),(-1853440),(-1853440),(-1564672),(-947773),833]
def realMarginal50:Array ℤ:=#[0,(-1415536),(-2365406),(-2752090),(-2876602),(-2358440),(-1429128),829]
def realMarginal51:Array ℤ:=#[0,(-1380202),(-2301652),(-2699259),(-2789727),(-2302153),(-1388595),(-3986)]
def realMarginal52:Array ℤ:=#[1605632,1212416,950272,819200,819200,950272,1212416,1605632]
def realMarginal53:Array ℤ:=#[2408448,1818624,1425408,1228800,1228800,1425408,1818624,2408448]
def realMarginal54:Array ℤ:=#[2662240,2010144,1575136,1357216,1356384,1572640,2005984,2656416]
def realMarginal55:Array ℤ:=#[3210872,2424606,1900484,1638506,1638672,1900982,2425436,3212034]
def realMarginal56:Array ℤ:=#[2815687,2125893,1665475,1434433,1432767,1660477,2117563,2804025]
def realMarginal57:Array ℤ:=#[3995488,3013664,2355424,2020768,2009696,2322208,2958304,3917984]
def realMarginal58:Array ℤ:=#[2960384,2235392,1752064,1510400,1510400,1752064,2235392,2960384]
def realMarginal59:Array ℤ:=#[4038265,3051295,2392005,2060395,2056465,2380215,3031645,4010755]
def realMarginal60:Array ℤ:=#[3705975,2798275,2193679,1892187,1893799,2198515,2806335,3717259]
def realMarginal61:Array ℤ:=#[4224402,3190032,2499726,2153484,2151306,2493192,3179142,4209156]
def realMarginal62:Array ℤ:=#[2860032,2159616,1692672,1459200,1459200,1692672,2159616,2860032]
def realMarginal63:Array ℤ:=#[5268480,3978240,3118080,2688000,2688000,3118080,3978240,5268480]
def realMarginal64:Array ℤ:=#[2809856,2121728,1662976,1433600,1433600,1662976,2121728,2809856]
def realMarginal65:Array ℤ:=#[4374335,3297563,2577143,2213075,2205359,2553995,3258983,4320323]
def realMarginal66:Array ℤ:=#[4718143,3556163,2791960,2396800,2395968,2787928,3543613,4706487]
def realMarginal67:Array ℤ:=#[4823595,3629595,2828811,2421243,2406891,2785755,3557835,4723131]
def realMarginal68:Array ℤ:=#[5389508,4078352,3201372,2804493,2800565,3197343,4081643,5424695]
def realMarginal69:Array ℤ:=#[2963296,2237472,1753312,1510816,1509984,1750816,2233312,2957472]
def realMarginal70:Array ℤ:=#[5362698,4049966,3179602,2751606,2765978,3222718,4121826,5463302]
def realMarginal71:Array ℤ:=#[4776698,3606526,2838228,2443068,2442236,2834197,3571068,4700732]
def realMarginal72:Array ℤ:=#[4984817,3954673,3273657,2923449,2919520,3296535,3943014,4973158]
def realMarginal73:Array ℤ:=#[2701312,2060288,1595392,1382400,1382400,1595392,2060288,3009208]
def realMarginal74:Array ℤ:=#[6472704,4887552,3830784,3302400,3302400,3830784,4887552,6472704]
def realMarginal75:Array ℤ:=#[4797975,3850263,3234147,2900705,2919519,3231648,3848137,4800839]
def realMarginal76:Array ℤ:=#[5004196,3957668,3279801,2923449,2918916,3275268,3951108,4992536]
def realMarginal77:Array ℤ:=#[5237073,4089757,3319273,2923450,2869766,3303506,4077214,5227101]
def realMarginal78:Array ℤ:=#[5641129,4215322,3277980,2897887,2897054,3289013,4235831,5645018]
def realMarginal79:Array ℤ:=#[2042096,1313704,807008,532576,532576,807008,1313704,2030436]
def realMarginal80:Array ℤ:=#[6974464,5266432,4127744,3558400,3558400,4127744,5266432,6974464]
def realMarginal81:Array ℤ:=#[2255845,1478301,942176,663648,663648,939677,1478301,2244185]
def realMarginal82:Array ℤ:=#[5610027,4235803,3320331,2863611,2919521,3316298,4235834,5614122]
def realMarginal83:Array ℤ:=#[3916640,2957344,2317536,1997216,1996384,2315040,2953184,3910816]
def realMarginal84:Array ℤ:=#[3612672,2727936,2138112,1843200,1843200,2138112,2727936,3612672]
def realMarginal85:Array ℤ:=#[4170439,3148869,2467267,2125633,2123967,2462269,3140539,4158777]
def realMarginal86:Array ℤ:=#[6773760,5114880,4008960,3456000,3456000,4008960,5114880,6773760]
def realMarginal87:Array ℤ:=#[3766112,2843680,2228448,1920416,1919584,2225952,2839520,3760288]
def realMarginal88:Array ℤ:=#[3866464,2919456,2287840,1971616,1970784,2285344,2915296,3860640]
def realMarginal89:Array ℤ:=#[6422528,4849664,3801088,3276800,3276800,3801088,4849664,6422528]
def realMarginal90:Array ℤ:=#[6823936,5152768,4038656,3481600,3481600,4038656,5152768,6823936]
def realMarginal91:Array ℤ:=#[5341981,4135875,3318382,2923451,2919521,3314951,4125045,5331483]
def realMarginal92:Array ℤ:=#[5690541,4294879,3362603,2903797,2976616,3364107,4294550,5687136]
def realMarginal93:Array ℤ:=#[4602975,3765343,3216930,2919519,2919519,3214431,3765343,4708120]
def realMarginal94:Array ℤ:=#[7275520,5493760,4305920,3712000,3712000,4305920,5493760,7275520]
def realMarginal95:Array ℤ:=#[5438566,4178916,3320334,2894670,2919522,3316298,4174231,5437846]
def realMarginal96:Array ℤ:=#[5021182,3801784,2970462,2574927,2568949,2966427,3796054,5012732]
def realMarginal97:Array ℤ:=#[6356807,4816667,3847527,3504318,3500390,3790923,4802076,6345159]
def realMarginal98:Array ℤ:=#[4070087,3073093,2407875,2074433,2072767,2402877,3064763,4058425]
def realMarginal99:Array ℤ:=#[6532099,4914342,3841832,3281322,3596074,3840578,4914372,6507316]
def realMarginal100:Array ℤ:=#[4019904,3035200,2378176,2048832,2047168,2373184,3026880,4008256]
def realMarginal101:Array ℤ:=#[4763996,3809560,3202144,2919520,2919520,3202144,3809560,4752336]
def realMarginal102:Array ℤ:=#[8881152,6706176,5256192,4531200,4531200,5256192,6706176,8881152]
def realMarginal103:Array ℤ:=#[4779622,3825186,3216930,2919519,2919519,3214431,3825186,4767962]
def realMarginal104:Array ℤ:=#[5678606,4235800,3297448,2836212,2919523,3311484,4229592,5666958]
def realMarginal105:Array ℤ:=#[5610027,4235803,3320331,2923450,2855513,3316297,4235833,5614121]
def geometricTable:FastPhysicalAxes.Input:=⟨#[realMarginal0,realMarginal1,realMarginal2,realMarginal3,realMarginal4,realMarginal5,realMarginal6,realMarginal7,realMarginal8,realMarginal9,realMarginal10,realMarginal11,realMarginal4,realMarginal12,realMarginal13,realMarginal14,realMarginal4,realMarginal15,realMarginal6,realMarginal16,realMarginal17,realMarginal18,realMarginal19,realMarginal20,realMarginal21,realMarginal22,realMarginal23,realMarginal24,realMarginal25,realMarginal26,realMarginal27,realMarginal28,realMarginal29,realMarginal30,realMarginal31,realMarginal32,realMarginal0,realMarginal33,realMarginal34,realMarginal35,realMarginal0,realMarginal36,realMarginal0,realMarginal37,realMarginal38,realMarginal39,realMarginal0,realMarginal40,realMarginal6,realMarginal41,realMarginal34,realMarginal42,realMarginal0,realMarginal43,realMarginal44,realMarginal45,realMarginal46,realMarginal47,realMarginal0,realMarginal48,realMarginal0,realMarginal49,realMarginal50,realMarginal51],#[realMarginal52,realMarginal53,realMarginal54,realMarginal55,realMarginal56,realMarginal57,realMarginal58,realMarginal59,realMarginal60,realMarginal61,realMarginal62,realMarginal63,realMarginal64,realMarginal65,realMarginal66,realMarginal67,realMarginal64,realMarginal68,realMarginal69,realMarginal70,realMarginal71,realMarginal72,realMarginal73,realMarginal74,realMarginal75,realMarginal76,realMarginal77,realMarginal78,realMarginal79,realMarginal80,realMarginal81,realMarginal82,realMarginal83,realMarginal84,realMarginal85,realMarginal86,realMarginal52,realMarginal87,realMarginal88,realMarginal89,realMarginal52,realMarginal90,realMarginal52,realMarginal91,realMarginal92,realMarginal93,realMarginal52,realMarginal94,realMarginal58,realMarginal95,realMarginal88,realMarginal96,realMarginal52,realMarginal97,realMarginal98,realMarginal99,realMarginal100,realMarginal101,realMarginal52,realMarginal102,realMarginal52,realMarginal103,realMarginal104,realMarginal105]⟩
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
theorem coordinateBill0:doublyScopedPage chart freeChairs seats 0=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 0 codes (by decide +kernel)
theorem coordinateBill1:doublyScopedPage chart freeChairs seats 1=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 1 codes (by decide +kernel)
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
theorem coordinateBill2:doublyScopedPage chart freeChairs seats 2=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 2 codes (by decide +kernel)
theorem coordinateBill3:doublyScopedPage chart freeChairs seats 3=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 3 codes (by decide +kernel)
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
theorem coordinateBill4:doublyScopedPage chart freeChairs seats 4=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 4 codes (by decide +kernel)
theorem coordinateBill5:doublyScopedPage chart freeChairs seats 5=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 5 codes (by decide +kernel)
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
theorem coordinateBill6:doublyScopedPage chart freeChairs seats 6=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 6 codes (by decide +kernel)
theorem coordinateBill7:doublyScopedPage chart freeChairs seats 7=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 7 codes (by decide +kernel)
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartde1958443a
open Finset Invoices ActualAxisWheels
theorem fastActual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=15) (h40:q 39=62) : original q≤550464:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  fin_cases j
  · exact coordinateBill0
  · exact coordinateBill1
  · exact coordinateBill2
  · exact coordinateBill3
  · exact coordinateBill4
  · exact coordinateBill5
  · exact coordinateBill6
  · exact coordinateBill7
 exact actualBothBound chart freeChairs seats 137616 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.ActualChartde1958443a
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart66bc2ebb80
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,15,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[(-6144),4096,(-6144),(-6144),(-6144),(-6144),0,21504],#[(-29696),(-29696),(-29696),(-23552),(-21504),(-21504),(-21504),(-21504)],#[(-158068),(-151924),(-149876),0,(-149876),(-149876),(-149876),(-135727)]],(-18),(-185716),2^60⟩ ⟨donors6,true,#[#[1372905,1364713,1354473,1345257,1345257,1322403,1313187,1372905],#[(-14383),0,(-32815),(-43055),(-55668),(-64884),(-74100),(-87738)],#[75404,48780,42636,221743,18060,10240,0,(-14336)]],(-14),1333946,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[(-16940),(-12100),(-7260),(-2420),2420,7260,12100,16940]),(-49),16056,2^60⟩
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[40029,(-6144),0,4655,9309,27741,33885,40029],#[229935,248367,254511,260655,265309,269964,276108,282252],#[(-316137),(-297705),(-291561),1676,(-268474),(-274618),(-269964),(-263820)]],(-26),0,2^60⟩ ⟨donors14,true,#[#[(-69446),(-75590),(-61254),(-100166),(-100166),(-112454),(-118598),(-145036)],#[69446,63302,57158,38726,32582,26438,0,(-6144)],#[51014,44870,148945,44870,290257,0,(-18432),(-24576)]],(-14),(-24576),2^60⟩
def donors15:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank15:Tariff:=.axes ⟨donors15,false,#[#[0,(-8192),(-16384),(-29417),(-29417),(-21225),(-8192),0],#[(-38167),0,(-16943),45056,45056,(-16943),(-29975),(-38167)]],(-14),(-38168),2^60⟩ ⟨donors15,true,#[#[21225,13033,4841,(-8192),(-8192),0,0,21225],#[(-84713),(-76521),(-76521),(-68329),0,(-76521),(-89553),(-97745)]],(-14),(-76521),2^60⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[1089257,974569,1015529,1023721,1048297,1056489,1081065,1089257],#[382697,407273,415465,456425,481001,489193,513769,521961],#[392937,417513,425705,466665,554729,499433,524009,532201]],(-28),2004155,2^60⟩ ⟨donors16,true,#[#[(-122880),(-131072),(-155648),(-163840),(-188416),(-196608),(-221184),(-229376)],#[122880,114688,90112,81920,57344,32768,24576,0],#[65536,57344,32768,79872,0,(-24576),(-32768),(-57344)]],(-14),(-57344),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[1681129,1681129,1681129,1681129,1681129,1681129,1681129,1681129],#[1480425,1480425,1480425,1480425,1480425,1480425,1480425,1480425],#[24576,0,0,0,0,0,0,24576]],(-21),3165650,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[1417961,1393385,1393385,1393385,1393385,1393385,1393385,1417961]],(-21),1397481,2^60⟩
def donors18:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank18:Tariff:=.axes ⟨donors18,false,#[#[(-35561),25274,1303,15639,13591,1303,0,(-43753)],#[24576,36864,61440,73728,73728,61440,36864,0]],(-7),39703,2^60⟩ ⟨donors18,true,#[#[(-73728),(-36864),(-12288),44311,0,0,0,12288],#[(-36864),0,24576,36864,245388,49152,49152,49152]],(-21),50688,2^60⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[28672,0,0,12288,12288,0,0,28672],#[1341161,1341161,1341161,1341161,1341161,1341161,1341161,1341161]],(-21),1345769,2^60⟩ ⟨donors19,true,#[#[1653481,1653481,1653481,1653481,1653481,1653481,1653481,1653481],#[0,0,0,12288,12288,0,0,28672],#[0,0,0,0,0,0,0,0]],(-21),1658089,2^60⟩
def donors20:Donors:=⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank20:Tariff:=.axes ⟨donors20,false,#[#[360169,325353,358121,390889,390889,358121,325353,360169],#[(-137309),(-88157),(-53341),(-20573),112361,(-4189),(-20573),(-53341)]],(-21),323212,2^60⟩ ⟨donors20,true,#[#[0,49152,81920,161792,98304,98304,81920,131072],#[(-131072),(-81920),36678,165702,165702,36678,0,0]],(-21),100352,2^60⟩
def donors21:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[874217,898793,923369,923369,907916,907916,923369,874217],#[(-24576),0,24576,127348,127348,(-9123),(-9123),(-24576)]],(-19),901865,2^60⟩ ⟨donors21,true,#[#[(-49152),(-24576),0,6144,6144,(-18432),(-67584),(-43008)],#[(-137402),(-131258),(-106682),0,(-4841),(-106682),(-155834),(-171287)]],(-7),(-128186),2^60⟩
def donors22:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank22:Tariff:=.axes ⟨donors22,false,#[#[0,(-10240),0,(-10240),(-10240),0,(-10240),0],#[(-10240),0,(-10240),0,0,(-10240),0,(-10240)]],(-14),(-10240),2^60⟩ ⟨donors22,true,#[#[1274601,1287633,1274601,1264361,1264361,1299177,1264361,1274601],#[854761,867793,854761,865001,865001,854761,844521,854761]],(-14),2129362,2^60⟩
def donors23:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank23:Tariff:=.axes ⟨donors23,false,#[#[28672,6144,(-22528),(-14336),(-14336),(-22528),0,292864],#[90112,0,22528,14336,14336,22528,0,(-28672)]],(-14),0,2^60⟩ ⟨donors23,true,#[#[(-8192),14336,(-8192),0,0,(-8192),14336,(-8192)],#[8192,(-14336),8192,0,0,8192,(-14336),8192]],(-14),0,2^60⟩
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
def donors25:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank25:Tariff:=.axes ⟨donors25,false,#[#[20480,0,(-20480),(-20480),(-20480),(-20480),0,20480],#[696041,716521,737001,737001,737001,737001,716521,696041]],(-14),716521,2^60⟩ ⟨donors25,true,#[#[1421033,1400553,1410793,1423081,1423081,1410793,1431273,1464041],#[(-40960),23273,0,30720,(-12288),0,10240,(-10240)]],(-14),1410793,2^60⟩
def donors26:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def bank26:Tariff:=.axes ⟨donors26,false,#[#[0,(-12288),0,(-12288),(-12288),8192,(-12288),0],#[(-12288),0,(-12288),0,0,(-12288),0,(-12288)]],(-14),(-12288),2^60⟩ ⟨donors26,true,#[#[0,12288,0,(-12288),(-12288),32768,(-12288),0],#[0,12288,0,12288,12288,0,(-12288),0]],(-14),0,2^60⟩
def donors27:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def bank27:Tariff:=.axes ⟨donors27,false,#[#[1054813,1036381,1017949,1009757,995421,1013853,1036381,1054813],#[(-36864),(-14336),4096,22528,8192,0,(-18432),(-36864)]],(-14),1017949,2^60⟩ ⟨donors27,true,#[#[41146,22714,0,(-18432),(-28113),(-9681),(-14522),7261],#[(-13591),4841,0,18432,8751,(-9681),(-28113),(-50828)]],(-14),(-9682),2^60⟩
def donors28:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def bank28:Tariff:=.axes ⟨donors28,false,#[#[54551,49152,36864,115060,36864,24576,12288,0],#[24576,12288,0,(-12288),(-24576),(-12288),(-24576),(-29975)]],(-14),24576,2^60⟩ ⟨donors28,true,#[#[0,11729,24017,121949,21597,58461,70749,75590],#[(-4841),0,36864,282252,36864,46732,59020,70749]],(-14),70749,2^60⟩
def donors29:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def bank29:Tariff:=.axes ⟨donors29,false,#[#[229376,16384,(-12288),(-28672),(-28672),(-12288),16384,0],#[1398505,1382121,1410793,1427177,1427177,1410793,1382121,1353449]],(-14),1398505,2^60⟩ ⟨donors29,true,#[#[(-16384),0,(-28672),(-45056),(-45056),(-16384),0,212992],#[16384,0,16384,45056,45056,28672,0,16384]],(-14),0,2^60⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def donors31:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def bank31:Tariff:=.axes ⟨donors31,false,#[#[1707753,1677033,1646313,1621737,1621737,1646313,1677033,1685225],#[(-63488),(-55296),(-24576),0,0,(-24576),(-55296),(-86016)]],(-14),1621737,2^60⟩ ⟨donors31,true,#[#[0,(-8192),(-38912),(-63488),(-63488),(-32768),(-8192),180224],#[0,8192,32768,63488,63488,38912,8192,0]],(-14),0,2^60⟩
def donors32:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def bank32:Tariff:=.axes ⟨donors32,false,#[#[10240,(-6144),(-22528),0,(-24576),(-96256),(-112640),(-129024)],#[106496,90112,73728,57344,8192,0,(-16384),(-32768)]],(-14),(-22528),2^60⟩ ⟨donors32,true,#[#[(-57344),(-40960),(-24576),0,16384,32768,49152,65536],#[(-106496),(-90112),(-73728),(-57344),(-32768),(-16384),0,16384]],(-14),(-40960),2^60⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,1836777,183296,495616,403268,598016,164864,3118080,155648,614680,820224,1836778,1836777,1171597,1836777,1836778,1836778,1836777,122880,4887552,1836777,585728,1836779,1836781,167936,6974464,1836777,1836778,460800,1836777,572416,6773760,32768,408576,443392,1836781,32768,5152768,32768,1836778,1330271,329728,32768,7275520,183296,1836778,1836777,1009665,32768,1803085,521216,1836781,1836777,1836777,32768,8881152,32768,444416,1467022,1836778],#[0,2879856,1947647,1552384,1552384,1947647,2875574,0,2887308,1565417,897024,602112,602112,897024,1552384,0,1947647,897024,360448,131072,131072,360448,897024,1978367,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1947647,897024,360448,131072,131072,360448,897024,0,0,1570815,897024,602112,602112,897024,1552384,2878181,0,2877622,1947647,1552384,1552384,1947647,2873343,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[],#[],#[],#[],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[],#[20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,13799029258263199743,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9150892230351748990
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,0⟩,⟨1,1,4840⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137602+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,(i=39 → s≠55 ∧ s≠62) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.ActualChart66bc2ebb80
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart66bc2ebb80
open Finset Invoices ActualAxisWheels
def realMarginal0:Array ℤ:=#[0,(-393216),(-655360),(-786432),(-786432),(-655360),(-393216),0]
def realMarginal1:Array ℤ:=#[0,(-589824),(-983040),(-1179648),(-1179648),(-983040),(-589824),0]
def realMarginal2:Array ℤ:=#[0,(-651264),(-1085440),(-1302528),(-1302528),(-1085440),(-651264),0]
def realMarginal3:Array ℤ:=#[0,(-786432),(-1310720),(-1572864),(-1572864),(-1310720),(-786432),0]
def realMarginal4:Array ℤ:=#[0,(-688128),(-1146880),(-1376256),(-1376256),(-1146880),(-688128),0]
def realMarginal5:Array ℤ:=#[0,(-960512),(-1617920),(-1941504),(-1941504),(-1617920),(-964608),27648]
def realMarginal6:Array ℤ:=#[0,(-724992),(-1208320),(-1449984),(-1449984),(-1208320),(-724992),0]
def realMarginal7:Array ℤ:=#[0,(-983040),(-1638400),(-1966080),(-1966080),(-1638400),(-983040),0]
def realMarginal8:Array ℤ:=#[0,(-909312),(-1515520),(-1818624),(-1818624),(-1515520),(-909312),0]
def realMarginal9:Array ℤ:=#[0,(-1032192),(-1720320),(-2064384),(-2064384),(-1720320),(-1032192),0]
def realMarginal10:Array ℤ:=#[0,(-700416),(-1167360),(-1400832),(-1400832),(-1167360),(-700416),0]
def realMarginal11:Array ℤ:=#[0,(-1290240),(-2150400),(-2580480),(-2580480),(-2150400),(-1290240),0]
def realMarginal12:Array ℤ:=#[0,(-1115229),(-1821789),(-2173486),(-2168832),(-1794048),(-1075200),0]
def realMarginal13:Array ℤ:=#[0,(-1150976),(-1921024),(-2314985),(-2314985),(-1925865),(-1150976),0]
def realMarginal14:Array ℤ:=#[0,(-1294336),(-2039808),(-2424832),(-2400256),(-1998848),(-1187840),0]
def realMarginal15:Array ℤ:=#[0,(-1278557),(-2195456),(-2621440),(-2621440),(-2187264),(-1295639),0]
def realMarginal16:Array ℤ:=#[0,(-1411072),(-2295808),(-2721792),(-2721792),(-2295808),(-1411072),0]
def realMarginal17:Array ℤ:=#[0,(-1179648),(-1957888),(-2359296),(-2374749),(-1973341),(-1155072),0]
def realMarginal18:Array ℤ:=#[0,(-1030144),(-1699840),(-2050048),(-2050048),(-1699840),(-1030144),0]
def realMarginal19:Array ℤ:=#[0,(-686080),(-1157120),(-1370112),(-1370112),(-1157120),(-692224),264192]
def realMarginal20:Array ℤ:=#[0,(-1585152),(-2641920),(-3170304),(-3170304),(-2641920),(-1585152),0]
def realMarginal21:Array ℤ:=#[0,(-954368),(-1597440),(-1908736),(-1908736),(-1597440),(-954368),0]
def realMarginal22:Array ℤ:=#[0,(-1044480),(-1720320),(-2076672),(-2076672),(-1712128),(-1044480),0]
def realMarginal23:Array ℤ:=#[0,(-1148928),(-1921024),(-2306048),(-2320384),(-1925120),(-1148928),0]
def realMarginal24:Array ℤ:=#[0,(-1400087),(-2348311),(-2735011),(-2808553),(-2345146),(-1409210),(-2234)]
def realMarginal25:Array ℤ:=#[0,(-950272),(-1470464),(-1732608),(-1732608),(-1470464),(-950272),(-229376)]
def realMarginal26:Array ℤ:=#[0,(-1708032),(-2846720),(-3416064),(-3416064),(-2846720),(-1708032),0]
def realMarginal27:Array ℤ:=#[0,(-792576),(-1331200),(-1609728),(-1609728),(-1331200),(-792576),(-22528)]
def realMarginal28:Array ℤ:=#[0,(-1368064),(-2293760),(-2689024),(-2689024),(-2293760),(-1368064),0]
def realMarginal29:Array ℤ:=#[0,(-958464),(-1597440),(-1916928),(-1916928),(-1597440),(-958464),0]
def realMarginal30:Array ℤ:=#[0,(-884736),(-1474560),(-1769472),(-1769472),(-1474560),(-884736),0]
def realMarginal31:Array ℤ:=#[0,(-1019904),(-1699840),(-2039808),(-2039808),(-1699840),(-1019904),0]
def realMarginal32:Array ℤ:=#[0,(-1658880),(-2764800),(-3317760),(-3317760),(-2764800),(-1658880),0]
def realMarginal33:Array ℤ:=#[0,(-950272),(-1564672),(-1859584),(-1859584),(-1564672),(-950272),0]
def realMarginal34:Array ℤ:=#[0,(-946176),(-1576960),(-1892352),(-1892352),(-1576960),(-946176),0]
def realMarginal35:Array ℤ:=#[0,(-1523712),(-2537472),(-3028992),(-2896058),(-2488320),(-1456128),83968]
def realMarginal36:Array ℤ:=#[0,(-1671168),(-2785280),(-3342336),(-3342336),(-2785280),(-1671168),0]
def realMarginal37:Array ℤ:=#[0,(-1206272),(-2027520),(-2422784),(-2422784),(-2027520),(-1206272),0]
def realMarginal38:Array ℤ:=#[0,(-1362665),(-2313496),(-2718441),(-2718441),(-2313496),(-1392640),0]
def realMarginal39:Array ℤ:=#[0,(-950272),(-1501184),(-1796096),(-1796096),(-1501184),(-950272),(-118784)]
def realMarginal40:Array ℤ:=#[0,(-1781760),(-2969600),(-3563520),(-3563520),(-2969600),(-1781760),0]
def realMarginal41:Array ℤ:=#[0,(-1257472),(-2088960),(-2514944),(-2514944),(-2088960),(-1257472),0]
def realMarginal42:Array ℤ:=#[0,(-970752),(-1601536),(-1916928),(-1916928),(-1601536),(-970752),0]
def realMarginal43:Array ℤ:=#[0,(-1216512),(-2048000),(-2445312),(-2445312),(-2048000),(-1216512),0]
def realMarginal44:Array ℤ:=#[0,(-1519616),(-2514944),(-2854540),(-3018752),(-2519040),(-1521664),(-2235)]
def realMarginal45:Array ℤ:=#[0,(-995328),(-1658880),(-1990656),(-1990656),(-1658880),(-995328),0]
def realMarginal46:Array ℤ:=#[0,(-1603584),(-2682880),(-2938507),(-3220945),(-2678225),(-1612707),(-2234)]
def realMarginal47:Array ℤ:=#[0,(-950272),(-1544192),(-1839104),(-1839104),(-1544192),(-950272),(-45056)]
def realMarginal48:Array ℤ:=#[0,(-2174976),(-3624960),(-4349952),(-4349952),(-3624960),(-2174976),0]
def realMarginal49:Array ℤ:=#[0,(-950272),(-1558528),(-1853440),(-1853440),(-1558528),(-950272),(-22528)]
def realMarginal50:Array ℤ:=#[0,(-1437696),(-2387968),(-2772620),(-2772620),(-2421667),(-1446819),0]
def realMarginal51:Array ℤ:=#[0,(-1368064),(-2293760),(-2727936),(-2689024),(-2293760),(-1368064),0]
def realMarginal52:Array ℤ:=#[1605632,1212416,950272,819200,819200,950272,1212416,1605632]
def realMarginal53:Array ℤ:=#[2408448,1818624,1425408,1228800,1228800,1425408,1818624,2408448]
def realMarginal54:Array ℤ:=#[2659328,2008064,1573888,1356800,1356800,1573888,2008064,2659328]
def realMarginal55:Array ℤ:=#[3211264,2424832,1900544,1638400,1638400,1900544,2424832,3211264]
def realMarginal56:Array ℤ:=#[2809856,2121728,1662976,1433600,1433600,1662976,2121728,2809856]
def realMarginal57:Array ℤ:=#[5330665,4351721,3694313,3361513,3361513,3662243,4300195,5330665]
def realMarginal58:Array ℤ:=#[2960384,2235392,1752064,1510400,1510400,1752064,2235392,2960384]
def realMarginal59:Array ℤ:=#[4014080,3031040,2375680,2048000,2048000,2375680,3031040,4014080]
def realMarginal60:Array ℤ:=#[3696084,2791612,2190244,1891980,1896820,2204764,2815812,3729964]
def realMarginal61:Array ℤ:=#[4214784,3182592,2494464,2150400,2150400,2494464,3182592,4214784]
def realMarginal62:Array ℤ:=#[2860032,2159616,1692672,1459200,1459200,1692672,2159616,2860032]
def realMarginal63:Array ℤ:=#[5268480,3978240,3118080,2688000,2688000,3118080,3978240,5268480]
def realMarginal64:Array ℤ:=#[4335895,3260695,2562327,2167063,2167063,2511127,3217687,4260305]
def realMarginal65:Array ℤ:=#[4687593,3536617,2766569,2372608,2372608,2761728,3523584,4687593]
def realMarginal66:Array ℤ:=#[5783273,4595433,3784425,3383017,3358441,3743465,4505321,5676777]
def realMarginal67:Array ℤ:=#[4490985,3802857,3344105,3114729,3114729,3344105,3802857,4490985]
def realMarginal68:Array ℤ:=#[5298876,4015571,3119244,2723979,2671895,3113983,4002535,5345417]
def realMarginal69:Array ℤ:=#[4613865,3888873,3405545,3163881,3163881,3405545,3888873,4613865]
def realMarginal70:Array ℤ:=#[5979881,4652777,3768041,3389161,3325673,3784425,4685545,6110953]
def realMarginal71:Array ℤ:=#[5742313,4562665,3784425,3389161,3389161,3765993,4519657,5748457]
def realMarginal72:Array ℤ:=#[5439209,4432337,3739369,3389161,3389161,3763945,4409065,5439209]
def realMarginal73:Array ℤ:=#[2729984,2088960,1624064,1411072,1411072,1624064,2088960,2729984]
def realMarginal74:Array ℤ:=#[6472704,4887552,3830784,3302400,3302400,3830784,4887552,6472704]
def realMarginal75:Array ℤ:=#[5254889,4300521,3688169,3389161,3389161,3688169,4331241,5297897]
def realMarginal76:Array ℤ:=#[4214784,3194880,2494464,2138112,2138112,2527232,3170304,4214784]
def realMarginal77:Array ℤ:=#[5695211,4551123,3779585,3389161,3384320,3784424,4538087,5695206]
def realMarginal78:Array ℤ:=#[6124172,4716637,3780701,3389161,3282665,3784425,4712355,6124172]
def realMarginal79:Array ℤ:=#[3223552,2502656,1982464,1720320,1720320,1994752,2502656,3452928]
def realMarginal80:Array ℤ:=#[6974464,5266432,4127744,3558400,3558400,4127744,5266432,6974464]
def realMarginal81:Array ℤ:=#[4818665,4048617,3509993,3231465,3231465,3516137,4048617,4998889]
def realMarginal82:Array ℤ:=#[6078185,4710121,3784425,3342057,3333865,3784425,4710121,6078185]
def realMarginal83:Array ℤ:=#[3913728,2955264,2316288,1996800,1996800,2316288,2955264,3913728]
def realMarginal84:Array ℤ:=#[5093097,4208361,3618537,3323625,3323625,3618537,4208361,5093097]
def realMarginal85:Array ℤ:=#[4164608,3144704,2464768,2124800,2124800,2464768,3144704,4164608]
def realMarginal86:Array ℤ:=#[6773760,5114880,4008960,3456000,3456000,4008960,5114880,6773760]
def realMarginal87:Array ℤ:=#[3791872,2870272,2255872,1960960,1960960,2255872,2870272,3820544]
def realMarginal88:Array ℤ:=#[3863552,2917376,2286592,1971200,1971200,2286592,2917376,3863552]
def realMarginal89:Array ℤ:=#[6154147,4630435,3700457,3305193,3305193,3700457,4712355,6285219]
def realMarginal90:Array ℤ:=#[6823936,5152768,4038656,3481600,3481600,4038656,5152768,6823936]
def realMarginal91:Array ℤ:=#[5811945,4608465,3784425,3389161,3389161,3784425,4585193,5811945]
def realMarginal92:Array ℤ:=#[5580244,4192444,3263396,2809484,2882653,3277916,4203612,5601092]
def realMarginal93:Array ℤ:=#[3610624,2727936,2177024,1882112,1882112,2177024,2727936,3610624]
def realMarginal94:Array ℤ:=#[7275520,5493760,4305920,3712000,3712000,4305920,5493760,7275520]
def realMarginal95:Array ℤ:=#[5873385,4659666,3784425,3389161,3346153,3784425,4646633,5904105]
def realMarginal96:Array ℤ:=#[5306089,4335337,3704553,3389161,3389161,3704553,4335337,5306089]
def realMarginal97:Array ℤ:=#[5005312,3788800,2957312,2560000,2560000,2957312,3764224,5005312]
def realMarginal98:Array ℤ:=#[6210005,4682941,3660988,3355463,3355463,3658007,4674559,6202924]
def realMarginal99:Array ℤ:=#[4064256,3068928,2405376,2073600,2073600,2405376,3068928,4064256]
def realMarginal100:Array ℤ:=#[6327668,4716637,3784424,3389161,3389160,3645347,4712355,6327668]
def realMarginal101:Array ℤ:=#[5355241,4372201,3716841,3389161,3389161,3716841,4372201,5355241]
def realMarginal102:Array ℤ:=#[5228265,4277993,3671785,3389161,3389161,3684073,4277993,5228265]
def realMarginal103:Array ℤ:=#[8881152,6706176,5256192,4531200,4531200,5256192,6706176,8881152]
def realMarginal104:Array ℤ:=#[3850240,2899968,2285568,1996800,1996800,2291712,2899968,3850240]
def realMarginal105:Array ℤ:=#[5792026,4340738,3395306,3019404,3019403,3409826,4340362,5792021]
def realMarginal106:Array ℤ:=#[6078185,4710121,3784425,3389161,3333865,3784425,4710121,6078185]
def geometricTable:FastPhysicalAxes.Input:=⟨#[realMarginal0,realMarginal1,realMarginal2,realMarginal3,realMarginal4,realMarginal5,realMarginal6,realMarginal7,realMarginal8,realMarginal9,realMarginal10,realMarginal11,realMarginal4,realMarginal12,realMarginal13,realMarginal14,realMarginal4,realMarginal15,realMarginal6,realMarginal16,realMarginal17,realMarginal18,realMarginal19,realMarginal20,realMarginal21,realMarginal22,realMarginal23,realMarginal24,realMarginal25,realMarginal26,realMarginal27,realMarginal28,realMarginal29,realMarginal30,realMarginal31,realMarginal32,realMarginal0,realMarginal33,realMarginal34,realMarginal35,realMarginal0,realMarginal36,realMarginal0,realMarginal37,realMarginal38,realMarginal39,realMarginal0,realMarginal40,realMarginal6,realMarginal41,realMarginal42,realMarginal43,realMarginal0,realMarginal44,realMarginal45,realMarginal46,realMarginal7,realMarginal47,realMarginal0,realMarginal48,realMarginal0,realMarginal49,realMarginal50,realMarginal51],#[realMarginal52,realMarginal53,realMarginal54,realMarginal55,realMarginal56,realMarginal57,realMarginal58,realMarginal59,realMarginal60,realMarginal61,realMarginal62,realMarginal63,realMarginal56,realMarginal64,realMarginal65,realMarginal66,realMarginal67,realMarginal68,realMarginal69,realMarginal70,realMarginal71,realMarginal72,realMarginal73,realMarginal74,realMarginal75,realMarginal76,realMarginal77,realMarginal78,realMarginal79,realMarginal80,realMarginal81,realMarginal82,realMarginal83,realMarginal84,realMarginal85,realMarginal86,realMarginal52,realMarginal87,realMarginal88,realMarginal89,realMarginal52,realMarginal90,realMarginal52,realMarginal91,realMarginal92,realMarginal93,realMarginal52,realMarginal94,realMarginal58,realMarginal95,realMarginal96,realMarginal97,realMarginal52,realMarginal98,realMarginal99,realMarginal100,realMarginal101,realMarginal102,realMarginal52,realMarginal103,realMarginal52,realMarginal104,realMarginal105,realMarginal106]⟩
theorem fastActual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=15) (omit40:q 39≠55 ∧ q 39≠62) : original q≤550408:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
  have paid0:doublyScopedPage chart freeChairs seats 0=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 0 codes (by decide +kernel)
  have paid1:doublyScopedPage chart freeChairs seats 1=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 1 codes (by decide +kernel)
  have paid2:doublyScopedPage chart freeChairs seats 2=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 2 codes (by decide +kernel)
  have paid3:doublyScopedPage chart freeChairs seats 3=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 3 codes (by decide +kernel)
  have paid4:doublyScopedPage chart freeChairs seats 4=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 4 codes (by decide +kernel)
  have paid5:doublyScopedPage chart freeChairs seats 5=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 5 codes (by decide +kernel)
  have paid6:doublyScopedPage chart freeChairs seats 6=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 6 codes (by decide +kernel)
  have paid7:doublyScopedPage chart freeChairs seats 7=true:=FastPhysicalAxes.truePage chart freeChairs seats geometricTable 7 codes (by decide +kernel)
  fin_cases j
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
 exact actualBothBound chart freeChairs seats 137602 q all chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.ActualChart66bc2ebb80
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
theorem allEastern42At15(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=15):original q≤550468:=by
 by_cases a:q 39=55
 · exact le_trans (ActualChartd64a4874ac.actual q p60 p30 p48 p36 p24 p12 p42 a) (by decide)
 by_cases b:q 39=62
 · exact le_trans (ActualChartde1958443a.fastActual q p60 p30 p48 p36 p24 p12 p42 b) (by decide)
 exact le_trans (ActualChart66bc2ebb80.fastActual q p60 p30 p48 p36 p24 p12 p42 ⟨a,b⟩) (by decide)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
theorem onlyThreeCritical42(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(high:550468<original q):q 41=8 ∨ q 41=57 ∨ q 41=62:=by
 have marks:=SinglePhysicalEasternFortySevenExterior.trueHigh q p60 p30 p48 p36 p24 p12 high
 change q 41=1 ∨ q 41=6 ∨ q 41=8 ∨ q 41=15 ∨ q 41=55 ∨ q 41=57 ∨ q 41=62 at marks
 rcases marks with h|h|h|h|h|h|h
 · have b:=allEastern42At1 q p60 p30 p48 p36 p24 p12 h; omega
 · have b:=AlwaysReal47At6.actual q p60 p30 p48 p36 p24 p12 h; omega
 · exact Or.inl h
 · have b:=allEastern42At15 q p60 p30 p48 p36 p24 p12 h; omega
 · have b:=AlwaysReal47At55.actual q p60 p30 p48 p36 p24 p12 h; omega
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr h)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs
end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.onlyThreeCritical42
