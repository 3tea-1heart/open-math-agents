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
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
open SharedBank Invoices ActualAxisWheels
def ownerFrame (p:Donors) : Frame := ⟨p.pinned.toList.toFinset,#[]⟩
theorem sameOwners(p:Donors)(d:ℕ)(f:Frame)(valid:p.truth (ownerFrame p) d)
 (included:∀j∈range p.pinned.size,p.frozen j∈f.pinned) : p.truth f d := by
 obtain ⟨a,b,c,e,_,t⟩:=valid
 exact ⟨a,b,c,e,included,t⟩
def numericalOnly (v:AxisPrices)(f:Frame)(r:ℤ)(w:Option Wheel):Bool:=
 match w with
 | none => decide (v.numerics f r)
 | some u => decide (shiftPaid v f) && mayPay u v r
theorem numericalTrue (v:AxisPrices)(f:Frame)(r:ℤ)(w:Option Wheel)
 (h:numericalOnly v f r w=true):v.numerics f r:=by
 cases w with
 | none=>exact of_decide_eq_true h
 | some u=>
   obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
   exact ⟨of_decide_eq_true a, trueFloor _ _ _ b⟩
theorem originalOwnerBank (x y:AxisPrices)(f:Frame)(m d:ℕ)(r:ℤ)(s:Cell→List Cell)
 (u v:Option Wheel)(dx:x.a=false)(dy:y.a=true)(same:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d)
 (included:∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned)
 (nx:numericalOnly x f r u=true)(ny:numericalOnly y f r v=true):
 ActualNumberedPairScope.physicalCheck (.axes x y) f m d r s=true:=by
 have one:=sameOwners x.p d f original included
 have two:y.p.truth f d:=same.symm ▸ one
 exact decide_eq_true ⟨dx,dy,one,numericalTrue _ _ _ _ nx,two,numericalTrue _ _ _ _ ny⟩
theorem physicalPageFromRealRowsAndFourDivisors(c:Sheet)(m:ℕ)(s:Cell→List Cell)(j:Fin 8)
 (rows:∀k:Fin 8,survivingRow c m s (tile j k)=true)
 (banks:∀k:Fin 4, let d:=divisor j k; ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) s=true):
 doublyScopedPage c m s j=true := by
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun k _=>rows k),List.all_eq_true.mpr (fun k _=>banks k)⟩
theorem allSixtyFourBitsAreOn : ∀s:Cell, (2^64-1:ℕ).testBit s.val=true := by decide +kernel
theorem noPhysicalSeatExclusion(c:Sheet)(i:Cell)(full:c.allowedSeats[i.val]?.getD (2^64-1)=2^64-1)(s:Cell):c.extra i s=true:=by
 unfold Sheet.extra
 rw [full]
 exact allSixtyFourBitsAreOn s
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.FastPhysicalAxes
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
open FastPhysicalAxes Invoices ActualAxisWheels SharedBank
structure PaidFamily where
 divisorNumber : ℕ
 tariff : Tariff
 bill : Frame → ℕ → ℤ → (Cell → List Cell) → Bool
 sound : ∀ f m r seats, bill f m r seats=true →
  ActualNumberedPairScope.physicalCheck tariff f m divisorNumber r seats=true

def ordinary (d:ℕ)(t:Tariff) : PaidFamily :=
 ⟨d,t,fun f m r s=>ActualNumberedPairScope.physicalCheck t f m d r s,fun _ _ _ _ h=>h⟩

def axes (d:ℕ)(x y:AxisPrices)(u v:Option Wheel)(dx:x.a=false)(dy:y.a=true)(both:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d) : PaidFamily where
 divisorNumber := d
 tariff := .axes x y
 bill := fun f _ r _ => (decide (∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned) &&
   numericalOnly x f r u) && numericalOnly y f r v
 sound := by
  intro f m r seats h
  obtain ⟨part,right⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨cover,left⟩:=Bool.and_eq_true_iff.mp part
  exact originalOwnerBank x y f m d r seats u v dx dy both original (of_decide_eq_true cover) left right

def get (b:Array PaidFamily)(d:ℕ) : PaidFamily := b[d]?.getD (ordinary d .parity)
def verify(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(b:Array PaidFamily)(j:Fin 8):Bool :=
 ((List.finRange 8).all fun k=>survivingRow c m seats (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;let e:=get b d;
   decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) seats)
theorem genuine(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(b:Array PaidFamily)(j:Fin 8)
 (same:∀k:Fin 4,c.purse (divisor j k)=(get b (divisor j k)).tariff)
 (h:verify c m seats b j=true) : doublyScopedPage c m seats j=true := by
 obtain ⟨rows,nums⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 refine ⟨rows,List.all_eq_true.mpr ?_⟩
 intro k hk
 let d:=divisor j k
 let e:=get b d
 have both:(decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) seats)=true :=
  List.all_eq_true.mp nums k hk
 obtain ⟨id,paid⟩:=Bool.and_eq_true_iff.mp both
 have dd:e.divisorNumber=d:=of_decide_eq_true id
 have result:=e.sound c.frame m (c.rate d) seats paid
 rw [dd] at result
 change ActualNumberedPairScope.physicalCheck (c.purse d) c.frame m d (c.rate d) seats=true
 rw [same k]
 exact result
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
theorem originalTariffAt (c:Sheet)(bb:Array PaidFamily)
 (data:c.banks=bb.map PaidFamily.tariff)(d:ℕ) : c.purse d=(get bb d).tariff:=by
 unfold Sheet.purse get
 rw [data, Array.getElem?_map]
 cases bb[d]? <;> rfl
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.BoundBooks
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
def owner0:Donors:=⟨#[1,3,5,7,9,13,15,17,19,21,25,27,31,33,37,39,43,45,49,51,53,57,61,63],#[11,23,29,35,41,47,55,59],#[24,0,24,1,24,2,24,3,24,4,24,24,24,5,24,6,24,7,24,8,24,9,24,24,24,10,24,11,24,24,24,12,24,13,24,24,24,14,24,15,24,24,24,16,24,17,24,24,24,18,24,19,24,20,24,24,24,21,24,24,24,22,24,23]⟩
def owner1:Donors:=⟨#[1,3,5,7,9,13,15,17,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[11,19,23,29,35,39,41,47,55,59],#[22,0,22,1,22,2,22,3,22,4,22,22,22,5,22,6,22,7,22,22,22,8,22,22,22,9,22,10,22,22,22,11,22,12,22,22,22,13,22,22,22,22,22,14,22,15,22,22,22,16,22,17,22,18,22,22,22,19,22,22,22,20,22,21]⟩
def owner2:Donors:=⟨#[1,3,5,7,9,15,17,19,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[11,13,23,29,35,39,41,47,55,59],#[22,0,22,1,22,2,22,3,22,4,22,22,22,22,22,5,22,6,22,7,22,8,22,22,22,9,22,10,22,22,22,11,22,12,22,22,22,13,22,22,22,22,22,14,22,15,22,22,22,16,22,17,22,18,22,22,22,19,22,22,22,20,22,21]⟩
def owner3:Donors:=⟨#[1,3,5,9,13,15,17,21,25,27,31,33,37,43,45,49,51,53,57,61,63],#[7,11,19,23,29,35,39,41,47,55,59],#[21,0,21,1,21,2,21,21,21,3,21,21,21,4,21,5,21,6,21,21,21,7,21,21,21,8,21,9,21,21,21,10,21,11,21,21,21,12,21,21,21,21,21,13,21,14,21,21,21,15,21,16,21,17,21,21,21,18,21,21,21,19,21,20]⟩
def owner4:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,53,56,62],#[11,23,29,35,41,47,59],#[14,14,0,14,14,1,14,14,2,14,14,14,14,14,3,14,14,4,14,14,5,14,14,14,14,14,6,14,14,14,14,14,7,14,14,14,14,14,8,14,14,14,14,14,9,14,14,14,14,14,10,14,14,11,14,14,12,14,14,14,14,14,13,14]⟩
def owner5:Donors:=⟨#[2,5,8,14,17,20,26,32,38,44,50,56,62],#[11,23,29,35,41,47,53,59],#[13,13,0,13,13,1,13,13,2,13,13,13,13,13,3,13,13,4,13,13,5,13,13,13,13,13,6,13,13,13,13,13,7,13,13,13,13,13,8,13,13,13,13,13,9,13,13,13,13,13,10,13,13,13,13,13,11,13,13,13,13,13,12,13]⟩
def owner6:Donors:=⟨#[2,5,8,14,17,20,26,32,38,50,53,56,62],#[11,23,29,35,41,44,47,59],#[13,13,0,13,13,1,13,13,2,13,13,13,13,13,3,13,13,4,13,13,5,13,13,13,13,13,6,13,13,13,13,13,7,13,13,13,13,13,8,13,13,13,13,13,13,13,13,13,13,13,9,13,13,10,13,13,11,13,13,13,13,13,12,13]⟩
def owner7:Donors:=⟨#[2,5,8,14,17,20,26,32,38,50,56,62],#[11,23,29,35,41,44,47,53,59],#[12,12,0,12,12,1,12,12,2,12,12,12,12,12,3,12,12,4,12,12,5,12,12,12,12,12,6,12,12,12,12,12,7,12,12,12,12,12,8,12,12,12,12,12,12,12,12,12,12,12,9,12,12,12,12,12,10,12,12,12,12,12,11,12]⟩
def owner8:Donors:=⟨#[2,5,8,14,20,26,32,38,50,56,62],#[11,17,23,29,35,41,44,47,53,59],#[11,11,0,11,11,1,11,11,2,11,11,11,11,11,3,11,11,11,11,11,4,11,11,11,11,11,5,11,11,11,11,11,6,11,11,11,11,11,7,11,11,11,11,11,11,11,11,11,11,11,8,11,11,11,11,11,9,11,11,11,11,11,10,11]⟩
def owner9:Donors:=⟨#[3,15,19,27,31,43,51,63],#[7,11,23,35,39,47,55,59],#[8,8,8,0,8,8,8,8,8,8,8,8,8,8,8,1,8,8,8,2,8,8,8,8,8,8,8,3,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner10:Donors:=⟨#[3,15,27,31,43,51,63],#[7,11,19,23,35,39,47,55,59],#[7,7,7,0,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,7,2,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,6]⟩
def owner11:Donors:=⟨#[3,19,27,31,39,43,51,63],#[7,11,15,23,35,47,55,59],#[8,8,8,0,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,3,8,8,8,8,8,8,8,4,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner12:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def owner13:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def owner14:Donors:=⟨#[3,7,15,19,27,31,43,51,55,63],#[11,23,35,39,47,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,10,10,10,10,6,10,10,10,10,10,10,10,7,10,10,10,8,10,10,10,10,10,10,10,9]⟩
def owner15:Donors:=⟨#[3,7,15,19,27,31,43,51,63],#[11,23,35,39,47,55,59],#[9,9,9,0,9,9,9,1,9,9,9,9,9,9,9,2,9,9,9,3,9,9,9,9,9,9,9,4,9,9,9,5,9,9,9,9,9,9,9,9,9,9,9,6,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8]⟩
def owner16:Donors:=⟨#[3,7,15,27,31,39,43,51,63],#[11,19,23,35,47,55,59],#[9,9,9,0,9,9,9,1,9,9,9,9,9,9,9,2,9,9,9,9,9,9,9,9,9,9,9,3,9,9,9,4,9,9,9,9,9,9,9,5,9,9,9,6,9,9,9,9,9,9,9,7,9,9,9,9,9,9,9,9,9,9,9,8]⟩
def owner17:Donors:=⟨#[3,7,15,27,31,43,51,63],#[11,19,23,35,39,47,55,59],#[8,8,8,0,8,8,8,1,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,8,8,8,3,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,7]⟩
def owner18:Donors:=⟨#[4,14,19,24,34,39,44,49,54],#[9,29,59],#[9,9,9,9,0,9,9,9,9,9,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,9,9,9,9,9,4,9,9,9,9,5,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner19:Donors:=⟨#[4,14,19,24,34,44,49,54],#[9,29,39,59],#[8,8,8,8,0,8,8,8,8,8,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner20:Donors:=⟨#[4,14,19,24,34,49,54],#[9,29,39,44,59],#[7,7,7,7,0,7,7,7,7,7,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner21:Donors:=⟨#[4,14,19,24,39,44,49,54],#[9,29,34,59],#[8,8,8,8,0,8,8,8,8,8,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,4,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner22:Donors:=⟨#[4,14,19,24,44,49,54],#[9,29,34,39,59],#[7,7,7,7,0,7,7,7,7,7,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner23:Donors:=⟨#[4,9,14,19,24,34,39,44,49,54],#[29,59],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,3,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,8,10,10,10,10,9,10,10,10,10,10,10,10,10,10]⟩
def owner24:Donors:=⟨#[4,9,14,19,24,34,39,49,54],#[29,44,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,6,9,9,9,9,9,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner25:Donors:=⟨#[4,9,14,19,24,34,44,49,54],#[29,39,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,5,9,9,9,9,9,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner26:Donors:=⟨#[4,9,14,19,24,34,44,54],#[29,39,49,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner27:Donors:=⟨#[4,9,14,19,24,34,49,54],#[29,39,44,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,8,8,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner28:Donors:=⟨#[4,9,14,19,24,39,44,49,54],#[29,34,59],#[9,9,9,9,0,9,9,9,9,1,9,9,9,9,2,9,9,9,9,3,9,9,9,9,4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,5,9,9,9,9,6,9,9,9,9,7,9,9,9,9,8,9,9,9,9,9,9,9,9,9]⟩
def owner29:Donors:=⟨#[4,9,14,19,24,44,49,54],#[29,34,39,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,3,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner30:Donors:=⟨#[4,9,14,19,24,49,54],#[29,34,39,44,59],#[7,7,7,7,0,7,7,7,7,1,7,7,7,7,2,7,7,7,7,3,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner31:Donors:=⟨#[4,9,14,24,34,44,49,54],#[19,29,39,59],#[8,8,8,8,0,8,8,8,8,1,8,8,8,8,2,8,8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,5,8,8,8,8,6,8,8,8,8,7,8,8,8,8,8,8,8,8,8]⟩
def owner32:Donors:=⟨#[4,9,14,24,44,49,54],#[19,29,34,39,59],#[7,7,7,7,0,7,7,7,7,1,7,7,7,7,2,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner33:Donors:=⟨#[9,14,24,34,44,49,54],#[4,19,29,39,59],#[7,7,7,7,7,7,7,7,7,0,7,7,7,7,1,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,4,7,7,7,7,5,7,7,7,7,6,7,7,7,7,7,7,7,7,7]⟩
def owner34:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def owner35:Donors:=⟨#[5,17],#[11,23,29,35,41,47,53,59],#[2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner36:Donors:=⟨#[13,20,27,34,48,62],#[6,41,55],#[6,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner37:Donors:=⟨#[6,13,20,27,34,48,62],#[41,55],#[7,7,7,7,7,7,0,7,7,7,7,7,7,1,7,7,7,7,7,7,2,7,7,7,7,7,7,3,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,7,7,7,6,7]⟩
def owner38:Donors:=⟨#[6,13,20,27,48,62],#[34,41,55],#[6,6,6,6,6,6,0,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner39:Donors:=⟨#[6,20,27,34,48,62],#[13,41,55],#[6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,2,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,5,6]⟩
def owner40:Donors:=⟨#[6,20,27,48,62],#[13,34,41,55],#[5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5]⟩
def owner41:Donors:=⟨#[15,31,63],#[7,23,39,47,55],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner42:Donors:=⟨#[31,39,63],#[7,15,23,47,55],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner43:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def owner44:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def owner45:Donors:=⟨#[7,15,31,55,63],#[23,39,47],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,4]⟩
def owner46:Donors:=⟨#[7,15,31,63],#[23,39,47,55],#[4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]⟩
def owner47:Donors:=⟨#[7,31,39,63],#[15,23,47,55],#[4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3]⟩
def owner48:Donors:=⟨#[17,26,44,53,62],#[8,35],#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,4,5]⟩
def owner49:Donors:=⟨#[17,26,62],#[8,35,44,53],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def owner50:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def owner51:Donors:=⟨#[8,17,26,53,62],#[35,44],#[5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,4,5]⟩
def owner52:Donors:=⟨#[8,17,26,62],#[35,44,53],#[4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4]⟩
def owner53:Donors:=⟨#[8,26,44,62],#[17,35,53],#[4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4]⟩
def owner54:Donors:=⟨#[8,26,62],#[17,35,44,53],#[3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def owner55:Donors:=⟨#[19,39,49],#[9,29,59],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner56:Donors:=⟨#[19,49],#[9,29,39,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner57:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner58:Donors:=⟨#[9,19,49],#[29,39,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner59:Donors:=⟨#[9,19],#[29,39,49,59],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner60:Donors:=⟨#[9,39,49],#[19,29,59],#[3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner61:Donors:=⟨#[9,49],#[19,29,39,59],#[2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner62:Donors:=⟨#[10,21,32,43,54],#[],#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5]⟩
def owner63:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def owner64:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def owner65:Donors:=⟨#[13,27],#[41,55],#[2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner66:Donors:=⟨#[27,55],#[13,41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def owner67:Donors:=⟨#[14,44],#[29,59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner68:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def owner69:Donors:=⟨#[31,63],#[15,47],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
def owner70:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def owner71:Donors:=⟨#[17,53],#[35],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def owner72:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def owner73:Donors:=⟨#[19,39],#[59],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner74:Donors:=⟨#[20,62],#[41],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2]⟩
def owner75:Donors:=⟨#[21,43],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner76:Donors:=⟨#[22,45],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner77:Donors:=⟨#[24,49],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner78:Donors:=⟨#[25,51],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2]⟩
def owner79:Donors:=⟨#[26,53],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2]⟩
def owner80:Donors:=⟨#[27,55],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2]⟩
def owner81:Donors:=⟨#[28,57],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2]⟩
def owner82:Donors:=⟨#[30,61],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2]⟩
def owner83:Donors:=⟨#[31,63],#[],#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers0 : owner0.truth (ownerFrame owner0) 2 := by decide +kernel
theorem covers1 : owner1.truth (ownerFrame owner1) 2 := by decide +kernel
theorem covers2 : owner2.truth (ownerFrame owner2) 2 := by decide +kernel
theorem covers3 : owner3.truth (ownerFrame owner3) 2 := by decide +kernel
theorem covers4 : owner4.truth (ownerFrame owner4) 3 := by decide +kernel
theorem covers5 : owner5.truth (ownerFrame owner5) 3 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers12 : owner12.truth (ownerFrame owner12) 4 := by decide +kernel
theorem covers13 : owner13.truth (ownerFrame owner13) 4 := by decide +kernel
theorem covers14 : owner14.truth (ownerFrame owner14) 4 := by decide +kernel
theorem covers15 : owner15.truth (ownerFrame owner15) 4 := by decide +kernel
theorem covers16 : owner16.truth (ownerFrame owner16) 4 := by decide +kernel
theorem covers17 : owner17.truth (ownerFrame owner17) 4 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers18 : owner18.truth (ownerFrame owner18) 5 := by decide +kernel
theorem covers19 : owner19.truth (ownerFrame owner19) 5 := by decide +kernel
theorem covers20 : owner20.truth (ownerFrame owner20) 5 := by decide +kernel
theorem covers21 : owner21.truth (ownerFrame owner21) 5 := by decide +kernel
theorem covers22 : owner22.truth (ownerFrame owner22) 5 := by decide +kernel
theorem covers23 : owner23.truth (ownerFrame owner23) 5 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers30 : owner30.truth (ownerFrame owner30) 5 := by decide +kernel
theorem covers31 : owner31.truth (ownerFrame owner31) 5 := by decide +kernel
theorem covers32 : owner32.truth (ownerFrame owner32) 5 := by decide +kernel
theorem covers33 : owner33.truth (ownerFrame owner33) 5 := by decide +kernel
theorem covers34 : owner34.truth (ownerFrame owner34) 6 := by decide +kernel
theorem covers35 : owner35.truth (ownerFrame owner35) 6 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers36 : owner36.truth (ownerFrame owner36) 7 := by decide +kernel
theorem covers37 : owner37.truth (ownerFrame owner37) 7 := by decide +kernel
theorem covers38 : owner38.truth (ownerFrame owner38) 7 := by decide +kernel
theorem covers39 : owner39.truth (ownerFrame owner39) 7 := by decide +kernel
theorem covers40 : owner40.truth (ownerFrame owner40) 7 := by decide +kernel
theorem covers41 : owner41.truth (ownerFrame owner41) 8 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers42 : owner42.truth (ownerFrame owner42) 8 := by decide +kernel
theorem covers43 : owner43.truth (ownerFrame owner43) 8 := by decide +kernel
theorem covers44 : owner44.truth (ownerFrame owner44) 8 := by decide +kernel
theorem covers45 : owner45.truth (ownerFrame owner45) 8 := by decide +kernel
theorem covers46 : owner46.truth (ownerFrame owner46) 8 := by decide +kernel
theorem covers47 : owner47.truth (ownerFrame owner47) 8 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers48 : owner48.truth (ownerFrame owner48) 9 := by decide +kernel
theorem covers49 : owner49.truth (ownerFrame owner49) 9 := by decide +kernel
theorem covers50 : owner50.truth (ownerFrame owner50) 9 := by decide +kernel
theorem covers51 : owner51.truth (ownerFrame owner51) 9 := by decide +kernel
theorem covers52 : owner52.truth (ownerFrame owner52) 9 := by decide +kernel
theorem covers53 : owner53.truth (ownerFrame owner53) 9 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers54 : owner54.truth (ownerFrame owner54) 9 := by decide +kernel
theorem covers55 : owner55.truth (ownerFrame owner55) 10 := by decide +kernel
theorem covers56 : owner56.truth (ownerFrame owner56) 10 := by decide +kernel
theorem covers57 : owner57.truth (ownerFrame owner57) 10 := by decide +kernel
theorem covers58 : owner58.truth (ownerFrame owner58) 10 := by decide +kernel
theorem covers59 : owner59.truth (ownerFrame owner59) 10 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers60 : owner60.truth (ownerFrame owner60) 10 := by decide +kernel
theorem covers61 : owner61.truth (ownerFrame owner61) 10 := by decide +kernel
theorem covers62 : owner62.truth (ownerFrame owner62) 11 := by decide +kernel
theorem covers63 : owner63.truth (ownerFrame owner63) 13 := by decide +kernel
theorem covers64 : owner64.truth (ownerFrame owner64) 14 := by decide +kernel
theorem covers65 : owner65.truth (ownerFrame owner65) 14 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers66 : owner66.truth (ownerFrame owner66) 14 := by decide +kernel
theorem covers67 : owner67.truth (ownerFrame owner67) 15 := by decide +kernel
theorem covers68 : owner68.truth (ownerFrame owner68) 16 := by decide +kernel
theorem covers69 : owner69.truth (ownerFrame owner69) 16 := by decide +kernel
theorem covers70 : owner70.truth (ownerFrame owner70) 17 := by decide +kernel
theorem covers71 : owner71.truth (ownerFrame owner71) 18 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers72 : owner72.truth (ownerFrame owner72) 19 := by decide +kernel
theorem covers73 : owner73.truth (ownerFrame owner73) 20 := by decide +kernel
theorem covers74 : owner74.truth (ownerFrame owner74) 21 := by decide +kernel
theorem covers75 : owner75.truth (ownerFrame owner75) 22 := by decide +kernel
theorem covers76 : owner76.truth (ownerFrame owner76) 23 := by decide +kernel
theorem covers77 : owner77.truth (ownerFrame owner77) 25 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers78 : owner78.truth (ownerFrame owner78) 26 := by decide +kernel
theorem covers79 : owner79.truth (ownerFrame owner79) 27 := by decide +kernel
theorem covers80 : owner80.truth (ownerFrame owner80) 28 := by decide +kernel
theorem covers81 : owner81.truth (ownerFrame owner81) 29 := by decide +kernel
theorem covers82 : owner82.truth (ownerFrame owner82) 31 := by decide +kernel
theorem covers83 : owner83.truth (ownerFrame owner83) 32 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbf7daa8374
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,32,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[(-224),(-160),(-96),(-32),32,96,160,224]),(-83),0,2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[(-147),(-105),(-63),(-21),21,63,105,147]),(-103),596,2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[189,135,81,27,(-27),(-81),(-135),(-189)]),(-72),(-243),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-140),(-100),(-60),(-20),20,60,100,140]),(-70),140,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner19
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[(-826),(-590),(-354),(-118),118,354,590,826]),(-60),472,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[(-588),(-420),(-252),(-84),84,252,420,588]),(-56),0,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[428789,423676,421628,419580,417532,412420,407307,405259],#[(-428789),(-374550),(-432885),(-434933),(-440045),(-445157),(-447205),(-452318)],#[19642,17594,15546,13498,8385,2241,(-7999),0]],(-6),10433,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[22304,12533,10176,11602,13027,10671,8623,6266],#[2356,0,(-2356),(-931),495,(-1862),(-3910),(-6266)],#[45556,2048,0,1117,2543,495,(-1862),(-3910)]],(-26),6452,2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner37
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 7 #[(-826),(-590),(-354),(-118),118,354,590,826]),(-47),1182,2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 7 #[(-574),(-410),(-246),(-82),82,246,410,574]),(-61),2438,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[(-8995),(-6425),(-3855),(-1285),1285,3855,6425,8995]),(-28),0,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-826),(-590),(-354),(-118),118,354,590,826]),(-35),592,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-574),(-410),(-246),(-82),82,246,410,574]),(-49),2028,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner56
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[(-20480),0,12288,243930,12288,0,77643,(-49152)],#[20480,32768,36864,32768,20480,0,(-28672),(-8192)]],(-18),(-12288),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[98474,(-27665),(-39953),(-84),0,(-39833),(-27545),(-23449)],#[(-119),12169,16265,60217,12288,16384,12288,0]],(-14),(-23569),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
abbrev donors11:Donors:=EasternCensus.owner62
def exactPhysicalX11:AxisPrices:=⟨donors11,false,(Array.replicate 5 #[(-826),(-590),(-354),(-118),118,354,590,826]),(-35),2442,2^60⟩
def exactPhysicalY11:AxisPrices:=⟨donors11,true,(Array.replicate 5 #[(-574),(-410),(-246),(-82),82,246,410,574]),(-35),2478,2^60⟩
def bank11:Tariff:=.axes exactPhysicalX11 exactPhysicalY11
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
abbrev donors13:Donors:=EasternCensus.owner63
def exactPhysicalX13:AxisPrices:=⟨donors13,false,(Array.replicate 4 #[(-826),(-590),(-354),(-118),118,354,590,826]),(-28),0,2^60⟩
def exactPhysicalY13:AxisPrices:=⟨donors13,true,(Array.replicate 4 #[(-574),(-410),(-246),(-82),82,246,410,574]),(-28),0,2^60⟩
def bank13:Tariff:=.axes exactPhysicalX13 exactPhysicalY13
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[98304,92160,73728,68969,0,(-30720),(-73728),(-79872)],#[24576,18432,0,(-30720),(-73728),(-104448),(-147456),(-153600)]],(-12),(-49152),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-196608),(-129024),(-73728),(-168),0,18432,24576,30720],#[(-221184),513840,309160,(-55296),181182,51239,0,6144]],(-26),30720,2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[7797,(-6821),1371,(-6821),(-6821),1371,0,9041],#[(-8192),0,(-1371),6821,6821,(-1371),35900,(-1371)]],(-14),0,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[222,0,(-6354),(-14546),(-14929),(-6737),(-4364),1247],#[(-16176),(-10565),(-8192),0,(-383),(-8575),(-14929),(-15151)]],(-14),(-14929),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-90112),(-65536),(-57344),(-32768),106846,0,24576,32768],#[(-81920),(-57344),(-49152),(-24576),0,8192,32768,40960],#[(-73728),(-49152),(-40960),27443,8192,16384,40960,49152]],(-28),0,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[471558,459872,435296,423610,421292,387348,362772,351086],#[(-471558),(-483244),(-507820),(-519506),(-544082),(-568658),(-580344),(-604920)],#[11686,0,(-24576),12890,(-57344),(-85414),(-97100),(-121676)]],(-14),(-125170),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-3354),(-272099),(-271733),(-271088),(-271023),(-271023),(-270722),0],#[58768,(-1507),(-1098),4121,(-431),(-431),0,62082],#[(-24818),(-24624),(-24451),0,1108,(-23741),(-23440),(-21917)]],(-21),(-292176),2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-5501),(-5501),(-5106),(-4877),(-4777),(-4798),(-4253),(-4153)],#[59870,0,79,495,5132,702,803,1348],#[0,0,208,24460,24709,702,932,1326]],(-21),(-1),2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-39290),(-2426),22150,34438,72782,22150,(-2426),0],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-61440)]],(-7),(-25466),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[0,36864,61440,73728,86016,86016,73728,49152],#[(-36864),0,24576,178121,195252,24576,0,12288]],(-21),87552,2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[(-5552),(-5095),(-4805),(-4570),(-4335),(-4045),(-3810),(-3354)],#[0,(-40179),(-39944),(-39488),(-39186),(-38962),(-38672),3354],#[415466,415756,416212,416447,416973,416973,417207,418326]],(-21),377066,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[36505,36794,37036,37255,37419,37582,37801,38043],#[(-2499),(-42870),(-42651),(-42409),(-42117),(-42027),(-41863),0],#[(-163),0,242,461,750,915,1007,1746]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-72559),(-24576),0,24576,24576,0,(-49152),(-71315)],#[(-72559),(-47983),0,24576,91478,0,(-49152),(-73012)]],(-7),(-44911),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-97077),(-48144),(-23568),(-84),0,(-22305),(-29662),(-96033)],#[(-73728),(-24576),0,0,91952,(-73728),(-95949),(-72465)]],(-19),(-92961),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[0,(-1287),208,(-10032),(-9968),272,(-8543),1697],#[(-11730),(-1490),(-10305),(-65),0,(-10240),(-8745),(-9696)]],(-14),(-10033),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[350029,339789,366120,339789,339916,350156,350120,351374],#[0,1254,1217,11457,11585,1345,11585,1345]],(-14),351373,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-281791),(-561706),(-590449),(-588523),(-588458),(-590363),(-561576),(-590363)],#[651141,567835,590693,588458,588523,591360,567964,654495]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[1361122,1383650,1361122,1363070,1363113,1361186,1389973,1672723],#[83643,(-65),22463,20537,20580,22528,0,22528]],(-14),1383649,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[46804,(-2348),0,20480,20545,7541,28021,48501],#[(-20480),0,20480,7476,7541,28021,30369,9889]],(-14),28021,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[26415,7059,(-13316),(-125),0,(-13195),7261,27741],#[(-285768),(-265288),(-244832),(-258027),(-209973),(-244711),(-265086),(-276668)]],(-14),(-258027),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[314316,313606,325894,313606,313671,325959,313929,316014],#[(-2408),(-323),(-12353),(-65),0,(-12288),0,1674]],(-14),313606,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[791,(-127),33819,(-127),0,12288,0,2135],#[(-4887),(-2752),(-15040),(-2711),(-2625),(-14913),0,(-1495)]],(-14),(-2752),2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[55296,36864,18432,0,18432,39278,57710,76142],#[0,18432,39278,57710,76142,57710,39278,20846]],(-14),76142,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[13284,0,(-18432),(-37956),(-56388),(-36808),(-18376),19695],#[(-18432),0,19580,38012,19580,1148,(-18376),(-31660)]],(-14),(-18376),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[(-3354),9449,(-9513),(-38185),(-38121),(-8803),9700,0],#[(-9513),(-19214),6266,28607,28672,0,(-18962),(-6160)]],(-14),(-9514),2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[747285,759699,733990,711921,712086,734614,759764,749784],#[(-15793),(-25773),(-624),21904,22069,0,(-25709),(-13295)]],(-14),733990,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[0,(-11773),(-36095),(-66025),(-65961),(-30355),(-11522),3354],#[(-69379),(-54504),(-30598),(-65),0,(-29931),(-54252),(-66025)]],(-14),(-66026),2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[942927,760915,737239,706519,706684,737404,760980,775576],#[(-2499),12098,35673,66393,66558,35838,12162,0]],(-14),773077,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[124204,107820,88339,115782,87465,19482,3098,(-16384)],#[16384,0,(-19482),(-35866),(-20355),(-88339),(-104723),(-124204)]],(-14),0,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-19482),0,16384,81920,53750,70134,89615,105999],#[(-19482),0,16384,32768,53750,70134,89615,105999]],(-14),86517,2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140363,249987,156048,918120,183690,514245,396386,2150400,165258,3118080,156042,778861,827328,1377906,(-120193),918112,216627,1216336,889438,918114,918116,4887552,445808,918115,845423,1300244,918117,6974464,918117,918118,466018,361207,577414,6773760,32768,332030,448610,4849664,32768,5152768,32768,987826,1425899,918116,32768,7275520,183690,918120,425032,1010587,32768,1879935,526214,4963328,918114,412429,32768,8881152,32768,448252,1518210,1301734],#[0,2890526,1940624,1545568,1545900,1941363,2869271,0,0,1545377,890747,602096,602139,891365,1564895,0,1940786,891072,359454,131072,131072,359946,891874,1951174,1545991,602117,131072,0,0,131072,602182,1548484,0,602182,131072,0,0,131092,602247,1548784,1941397,891741,360162,131072,131114,360654,892776,0,0,1567722,892249,602226,602390,892871,1550385,2916733,0,0,1951206,1548916,1549207,1951948,2879857,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9006777037980925566
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,64⟩,⟨1,1,42⟩),(4,⟨1,1,(-54)⟩,⟨1,1,40⟩),(5,⟨1,1,236⟩,⟨1,1,168⟩),(7,⟨1,1,236⟩,⟨1,1,164⟩),(8,⟨1,1,4096⟩,⟨1,1,2570⟩),(9,⟨1,1,236⟩,⟨1,1,164⟩),(11,⟨1,1,236⟩,⟨1,1,164⟩),(13,⟨1,1,236⟩,⟨1,1,164⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137612+1)):=by decide +kernel
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by decide +kernel
def physicalChairList0:List Cell:=[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList1:List Cell:=[32]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[56]
def physicalChairList6:List Cell:=[15]
def physicalChairList7:List Cell:=[57]
def physicalChairList8:List Cell:=[7]
def physicalChairList9:List Cell:=[8]
def physicalChairList10:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=by decide +kernel
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.axes 3 exactPhysicalX3 exactPhysicalY3 ((codes.lookup 3).map fun p=>p.1) ((codes.lookup 3).map fun p=>p.2) rfl rfl rfl EasternCensus.covers4,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers15,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers19,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.axes 7 exactPhysicalX7 exactPhysicalY7 ((codes.lookup 7).map fun p=>p.1) ((codes.lookup 7).map fun p=>p.2) rfl rfl rfl EasternCensus.covers37,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers46,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers56,
BoundBooks.axes 11 exactPhysicalX11 exactPhysicalY11 ((codes.lookup 11).map fun p=>p.1) ((codes.lookup 11).map fun p=>p.2) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
BoundBooks.axes 13 exactPhysicalX13 exactPhysicalY13 ((codes.lookup 13).map fun p=>p.1) ((codes.lookup 13).map fun p=>p.2) rfl rfl rfl EasternCensus.covers63,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
end OriginalBoard8.Tariffs.ActualChartbf7daa8374
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChartbf7daa8374
open Invoices ActualAxisWheels
theorem allBillsSame : chart.banks=boundFamilies.map BoundBooks.PaidFamily.tariff := by
 apply Array.toList_inj.mp
 rw [Array.toList_map]
 rfl
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ allBillsSame _
theorem emptyRowMask : ∀ i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChartbf7daa8374
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartbf7daa8374
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=8) (h40:q 39=15) (h10:q 9=32) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=by
  have p0:doublyScopedPage chart freeChairs actualChairs 0=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 0) (by decide +kernel)
  have p1:doublyScopedPage chart freeChairs actualChairs 1=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 1) (by decide +kernel)
  have p2:doublyScopedPage chart freeChairs actualChairs 2=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 2) (by decide +kernel)
  have p3:doublyScopedPage chart freeChairs actualChairs 3=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 3) (by decide +kernel)
  have p4:doublyScopedPage chart freeChairs actualChairs 4=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 4) (by decide +kernel)
  have p5:doublyScopedPage chart freeChairs actualChairs 5=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 5) (by decide +kernel)
  have p6:doublyScopedPage chart freeChairs actualChairs 6=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 6) (by decide +kernel)
  have p7:doublyScopedPage chart freeChairs actualChairs 7=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs 7) (by decide +kernel)
  fin_cases j
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartbf7daa8374
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart355a0fd6f2
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[77,55,33,11,(-11),(-33),(-55),(-77)]),(-72),(-99),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-1862),(-1330),(-798),(-266),266,798,1330,1862]),(-70),1862,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner19
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[(-2653),(-1895),(-1137),(-379),379,1137,1895,2653]),(-68),4548,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[(-1946),(-1390),(-834),(-278),278,834,1390,1946]),(-50),(-1668),2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[358,685,(-1363),(-1037),0,(-2758),(-4806),(-4479)],#[1395,1721,(-327),0,327,(-1721),(-3769),(-3443)],#[3443,5491,3443,106968,0,(-6144),(-16384),(-30720)]],(-6),3801,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[(-736),(-2784),(-4832),(-4275),(-3718),(-3161),0,11709],#[(-1113),(-557),0,557,1113,1670,(-378),(-2426)],#[25347,378,2426,134485,2048,0,(-2048),(-1491)]],(-26),(-5210),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner37
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 7 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-47),1119,2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 7 #[(-1862),(-1330),(-798),(-266),266,798,1330,1862]),(-61),4462,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[(-13370),(-9550),(-5730),(-1910),1910,5730,9550,13370]),(-28),0,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-35),424,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-1946),(-1390),(-834),(-278),278,834,1390,1946]),(-49),3204,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner56
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[(-262537),(-1034176),(-997312),(-561277),(-659280),(-935872),(-931776),(-935872)],#[(-891257),(-928578),(-855102),(-800698),(-800698),(-830274),(-826178),(-830274)]],(-26),(-1762050),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[47640,27160,(-1512),33435,0,(-4096),(-16384),52460],#[64024,61440,65536,92090,49152,28672,0,64024]],(-8),64024,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
abbrev donors11:Donors:=EasternCensus.owner62
def exactPhysicalX11:AxisPrices:=⟨donors11,false,(Array.replicate 5 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-35),2421,2^60⟩
def exactPhysicalY11:AxisPrices:=⟨donors11,true,(Array.replicate 5 #[(-1946),(-1390),(-834),(-278),278,834,1390,1946]),(-35),2282,2^60⟩
def bank11:Tariff:=.axes exactPhysicalX11 exactPhysicalY11
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
abbrev donors13:Donors:=EasternCensus.owner63
def exactPhysicalX13:AxisPrices:=⟨donors13,false,(Array.replicate 4 #[(-973),(-695),(-417),(-139),139,417,695,973]),(-28),0,2^60⟩
def exactPhysicalY13:AxisPrices:=⟨donors13,true,(Array.replicate 4 #[(-1946),(-1390),(-834),(-278),278,834,1390,1946]),(-28),0,2^60⟩
def bank13:Tariff:=.axes exactPhysicalX13 exactPhysicalY13
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[(-518838),(-539614),(-558046),(-540867),(-631774),(-480713),(-712833),(-513529)],#[393495,173219,154787,141740,81059,345832,0,(-18432)]],(-12),(-533470),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[0,67584,122880,165888,196608,215040,221184,227328],#[242317,(-153600),312966,(-55296),(-24576),(-6144),0,6144]],(-26),227328,2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[0,(-8192),0,(-633),(-355),7837,4498,12690],#[(-75584),(-3683),(-70731),0,(-62260),(-62894),(-21201),(-62894)]],(-14),(-62894),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[(-793),7399,0,(-8192),(-10776),(-2584),(-437),7755],#[(-356),7836,9983,18175,66413,7399,0,8192]],(-14),7399,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-589610),(-696484),(-688292),(-663716),(-642006),(-630948),(-606372),(-598180)],#[(-92978),(-65536),(-57344),(-32768),(-11058),0,24576,32768],#[(-35634),(-11058),0,79026,123814,57344,81920,90112]],(-28),(-601046),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[101558,84089,59513,42045,35665,0,(-17469),(-42045)],#[59513,42045,17469,0,(-17469),(-42045),(-59513),(-84089)],#[0,(-17469),(-42045),(-50237),(-74813),(-101558),(-119026),(-143602)]],(-14),8191,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[80717,80717,80995,81552,81831,81831,82109,356444],#[0,0,557,835,1113,1113,1392,66880],#[(-68330),(-87040),(-86483),(-86205),(-85168),(-85927),(-85648),(-61072)]],(-21),(-1),2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-1670),(-1392),(-557),0,557,835,1670,2227],#[58884,(-557),0,835,1440,1670,2227,71351],#[17924,(-557),0,1392,1392,1670,2227,30368]],(-21),5766,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-61114),(-24576),0,40526,40936,0,(-24576),(-38277)],#[(-1490471),(-1453933),(-1429357),(-1417069),(-1327775),(-1429357),(-1453933),(-1481636)]],(-7),(-1476647),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-49152),(-12288),12288,53963,24576,12288,0,(-24576)],#[(-61440),(-24576),0,12288,160573,0,(-24576),(-36864)]],(-21),(-10752),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[143363,143181,143411,144198,144476,144295,144525,145311],#[0,(-34816),(-34538),(-33751),(-33521),(-33703),(-33424),7257],#[(-1113),(-1113),(-508),(-230),785,0,5309,6144]],(-21),114086,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[153197,153754,154311,154868,155424,155981,155981,157095],#[16669,(-17965),(-17408),(-16295),(-15738),(-15738),(-15181),(-14068)],#[(-144851),(-144295),(-143181),(-142624),(-142624),(-142068),(-137481),(-132384)]],(-21),(-1),2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-24576),0,10457,35033,35770,10457,(-38695),(-112423)],#[14119,38695,49152,73728,136681,49152,0,17479]],(-7),52224,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-34731),0,351,120642,24927,351,(-25992),(-25992)],#[(-15104),0,24576,24576,114152,0,(-26343),(-1767)]],(-19),1656,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[154,(-10240),0,(-5535),(-4777),5463,(-4777),5463],#[(-5463),4777,(-5463),4777,5535,0,10240,0]],(-14),0,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[(-214258),(-209880),(-207172),(-217412),(-219996),(-209756),(-205960),(-205710)],#[0,250,4046,14286,11701,1461,4170,8548]],(-14),(-205711),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-22528),0,(-21507),(-14823),(-14545),(-21507),7395,(-21737)],#[(-7257),(-90855),(-68327),(-75519),(-75241),(-67770),(-90064),0]],(-14),(-90064),2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[226307,255439,226699,234520,235053,228369,257501,228369],#[0,(-83295),(-60767),(-67450),(-66918),(-59097),(-81233),12467]],(-14),167602,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[20480,0,(-20480),(-5641),(-5385),(-25865),(-46345),15136],#[0,20480,0,(-20480),(-20224),(-5385),(-25865),(-46345)]],(-14),(-25865),2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[11910,0,(-20278),(-2943),(-12819),(-20278),0,20480],#[0,20480,40758,33299,73653,40758,20480,8570]],(-14),20480,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[(-2221),(-14663),(-2375),0,736,25741,2283,3088],#[(-669721),(-668916),(-679657),(-667369),(-666633),(-664258),(-651970),(-664258)]],(-14),(-666633),2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[0,12288,17044,4756,2172,14460,2172,8570],#[8475,14872,2584,17453,14336,0,4756,19070]],(-14),17044,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[(-430291),(-468952),(-487384),(-505816),(-487384),(-456747),(-438315),(-412292)],#[(-49069),(-30637),0,18432,36864,18432,0,(-18432)]],(-14),(-468952),2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[37949,18432,0,(-30057),(-48489),(-21254),(-2822),15610],#[(-18432),0,27235,45667,27235,8803,(-21254),(-7622)]],(-14),(-2822),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[289066,82589,69075,51970,52248,69632,83380,73511],#[(-73511),(-83380),(-69632),(-52248),(-51970),(-69075),(-82589),(-66253)]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[204113,(-2062),(-15418),(-32173),(-31640),(-13748),0,28672],#[(-28672),0,13748,31640,32173,15418,2062,22034]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[239490,57588,29690,4393,4671,44910,58379,73086],#[(-15498),(-791),27341,52917,53195,27898,0,(-8240)]],(-14),57588,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[160447,129727,101987,77040,77573,103657,131789,323793],#[(-146798),(-131789),(-103657),(-77573),(-77040),(-101987),(-129727),(-160447)]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[107466,91082,64231,80615,64231,16384,0,(-26850)],#[59618,43234,16384,0,(-47847),(-31463),(-47847),(-74698)]],(-14),32768,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[0,23215,39599,105135,70355,86739,109953,139634],#[(-126337),(-103123),(-86739),(-70355),(-55983),(-39599),(-16384),0]],(-14),0,2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,250738,157063,476663,184027,511869,392238,2150400,165559,3118080,156343,358954,833079,358954,238036,1249304,483015,358954,963133,358952,358954,4887552,405579,604347,358954,1428461,248118,6974464,358954,1435745,461870,358954,576504,6773760,32768,358954,444462,4849664,32768,5152768,32768,994977,1373540,172516,32768,7275520,184027,358952,358954,358954,32768,358956,525220,4963328,358955,358954,32768,8881152,32768,358954,1627963,1259391],#[0,2890162,1940982,0,1545311,1941661,2869262,0,0,1543643,894425,601019,601551,896093,1550451,0,1935272,894422,358502,131072,131072,360170,897206,1961760,1543970,600510,131072,0,0,131072,602572,1556432,1545006,600788,131072,0,0,131350,602850,1557446,1956988,894981,359336,131072,131072,361005,897762,0,0,1575668,895815,601810,602342,897484,1557196,2939167,0,0,1960926,1554594,1552566,1961606,2889208,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[],#[11],#[],#[13],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[11],#[17],#[5,7],#[],#[],#[19],#[13],#[],#[],#[],#[],#[4,11,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,13,26],#[],#[6,9,18,27],#[5,11],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 9006777042275892854
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-22)⟩,⟨1,1,532⟩),(5,⟨1,1,758⟩,⟨1,1,556⟩),(7,⟨1,1,278⟩,⟨1,1,532⟩),(8,⟨1,1,4096⟩,⟨1,1,3820⟩),(9,⟨1,1,278⟩,⟨1,1,556⟩),(11,⟨1,1,278⟩,⟨1,1,556⟩),(13,⟨1,1,278⟩,⟨1,1,556⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
def physicalChairList0:List Cell:=[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList1:List Cell:=[3]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[56]
def physicalChairList6:List Cell:=[15]
def physicalChairList7:List Cell:=[57]
def physicalChairList8:List Cell:=[7]
def physicalChairList9:List Cell:=[8]
def physicalChairList10:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers15,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers19,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.axes 7 exactPhysicalX7 exactPhysicalY7 ((codes.lookup 7).map fun p=>p.1) ((codes.lookup 7).map fun p=>p.2) rfl rfl rfl EasternCensus.covers37,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers46,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers56,
BoundBooks.axes 11 exactPhysicalX11 exactPhysicalY11 ((codes.lookup 11).map fun p=>p.1) ((codes.lookup 11).map fun p=>p.2) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
BoundBooks.axes 13 exactPhysicalX13 exactPhysicalY13 ((codes.lookup 13).map fun p=>p.1) ((codes.lookup 13).map fun p=>p.2) rfl rfl rfl EasternCensus.covers63,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart355a0fd6f2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart355a0fd6f2
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart355a0fd6f2.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart355a0fd6f2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart355a0fd6f2
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=8) (h40:q 39=15) (h10:q 9=3) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart355a0fd6f2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart785357e16d
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,24,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[4096,6144,4096,6144,4096,2048,0,8192],#[4096,6144,4096,6144,4096,2048,0,2048],#[6144,8192,6144,8192,6144,0,(-10240),(-24576)]],(-6),16384,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[(-4096),(-6144),(-8192),(-8192),(-8192),(-8192),(-8192),(-8192)],#[4096,4096,4096,33495,4096,4096,2048,0],#[20942,2048,2048,161263,2048,0,(-2048),14270]],(-26),(-6144),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[(-8092),(-5780),(-3468),(-1156),1156,3468,5780,8092]),(-28),0,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
def bank9:Tariff:=.parity
abbrev donors10:Donors:=EasternCensus.owner56
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[(-295639),(-275159),161792,98304,0,(-275159),(-295639),(-316119)],#[0,20480,32768,36864,32768,20480,0,(-20480)]],(-20),(-279255),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[(-21207),99361,(-37591),(-33495),0,(-37591),(-25303),(-21207)],#[(-12288),0,4096,0,0,4096,0,(-12288)]],(-14),(-33495),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[0,(-24576),(-43008),(-73728),(-30720),8192,(-55296),0],#[69632,(-311296),(-165359),(-187887),(-249327),0,(-342016),(-360448)]],(-12),(-360448),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[449536,443392,457728,388096,418816,437248,443392,449536],#[(-676369),0,(-143360),(-178176),(-479761),(-461329),(-455185),(-449041)]],(-26),(-5649),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[8192,(-8721),(-529),(-8721),(-16913),(-8721),0,8192],#[(-16913),(-8192),0,8192,0,(-8192),40431,(-8192)]],(-14),(-8721),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[282129,273937,265745,257024,257024,265216,265745,273937],#[0,8192,8721,71680,16913,8721,0,(-8192)]],(-14),273937,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[82614,107190,115382,267594,148150,156342,180918,189110],#[(-98304),(-73728),(-65536),(-40960),(-32768),(-24576),0,8192],#[(-57344),(-32768),(-24576),0,83968,16384,40960,49152]],(-28),139958,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[36071,24576,0,(-13874),(-16186),(-49548),(-61044),(-85223)],#[0,(-13874),(-38450),(-49945),(-74521),(-99097),(-110592),(-134772)],#[99097,85223,60647,124135,24576,0,(-11495),(-36071)]],(-14),(-5682),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[59392,0,0,0,0,0,0,59392],#[656384,656384,656384,656384,656384,656384,656384,656384]],(-21),660480,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,59392],#[18432,0,0,18432,18432,0,0,18432]],(-21),4096,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-100352),(-63488),(-38912),(-2048),0,(-38912),(-63488),(-80599)],#[(-803311),(-766447),(-741871),(-729583),(-591839),(-741871),(-766447),(-794129)]],(-7),(-828399),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-38912),(-12288),12288,24576,24576,12288,0,(-24576)],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-36864)]],(-21),(-10752),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[34816,0,0,0,0,0,0,34816],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[927232,927232,927232,927232,927232,927232,927232,927232],#[0,(-34816),(-34816),(-34816),(-34816),(-34816),(-34816),0],#[598016,598016,598016,598016,598016,598016,598016,598016]],(-21),1495040,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-49681),(-24576),0,0,0,(-24576),(-3039),(-49681)],#[0,0,25105,49681,117265,25105,(-24047),8721]],(-7),3072,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[137216,161792,162321,186897,186897,162321,137216,137216],#[24576,25105,49681,49681,49681,25105,0,24576]],(-19),189969,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[531456,521216,531456,521216,511505,521745,531985,531456],#[(-19951),(-20480),(-10240),0,(-9711),(-19951),(-9183),(-19951)]],(-14),511505,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[9711,0,0,(-10240),(-10240),0,(-10240),0],#[0,10240,0,10240,10240,0,0,(-9711)]],(-14),0,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-22528),0,(-22528),(-30720),(-30720),(-22528),6144,(-22528)],#[77824,0,32768,30720,30720,32768,0,77824]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[55296,77824,55296,47104,47104,55296,83968,55296],#[(-55296),(-77824),(-45056),(-47104),(-47104),(-45056),(-77824),0]],(-14),0,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[680663,660183,673792,655360,659456,673792,694272,741376],#[(-51200),(-34816),(-14336),0,4096,(-14336),(-727),(-21207)]],(-14),659456,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[40960,0,(-20480),(-40960),(-40960),(-20480),0,40960],#[(-40960),(-2048),0,25303,25303,0,(-20480),(-40960)]],(-14),(-20480),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[12288,0,12288,0,0,12288,12817,12288],#[(-12288),(-12817),(-12288),0,0,(-12288),0,(-12288)]],(-14),0,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[495616,493039,495616,483328,483328,495616,483328,495616],#[83968,98833,83968,96256,98304,83968,86545,86016]],(-14),579584,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[309248,272384,253952,272384,257057,275489,293921,312353],#[(-36864),(-18432),0,138802,3105,21537,3105,(-15327)]],(-14),275489,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[33759,18432,0,(-21537),(-21537),0,(-2577),18432],#[17903,36335,36864,55296,55296,36864,15327,0]],(-14),33758,2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[225280,24576,6144,(-22528),(-22528),6144,24576,225280],#[(-20480),(-24576),0,22528,22528,(-6144),(-24576),(-20480)]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[0,(-28672),(-53248),(-75776),(-75776),(-53248),(-28672),0],#[0,28672,53248,75776,75776,53248,28672,0]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[20480,0,(-18432),(-49152),(-49152),(-18432),0,20480],#[(-20480),0,18432,49152,49152,18432,0,(-20480)]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[0,(-20480),(-38912),(-69632),(-69632),(-38912),(-20480),0],#[0,20480,38912,69632,69632,38912,20480,0]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[95595,81920,65536,65536,49152,0,(-16384),(-30059)],#[7531,(-6144),(-22528),0,(-88064),(-88064),(-104448),(-118123)]],(-14),(-22528),2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[0,16384,32438,95595,97974,86148,102202,118586],#[(-310140),(-293756),(-277702),(-289528),(-240376),(-223992),(-207938),(-191158)]],(-14),(-191554),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,482304,183296,523396,397312,2150400,164864,3118080,155648,1105920,1105920,1105921,155648,1229824,1105920,957737,1105920,1105920,169984,4887552,1105920,1105920,1105920,656385,145408,6974464,153600,1364068,466944,362496,584704,6773760,32768,379904,449536,4849664,32768,5152768,32768,984593,1441793,282624,32768,7275520,183296,1105920,1105920,1105920,32768,1105922,533504,4963328,1105920,460800,32768,8881152,32768,505856,1648146,1105921],#[0,2885631,1935360,1540096,1540096,1935360,2860526,0,0,1540096,890880,602112,602112,890880,1540096,0,1947648,890880,360448,131072,131072,360448,890880,1947648,0,602112,131072,0,0,131072,602112,1540096,1540096,602112,131072,0,0,131072,602112,1540096,1935360,890880,360448,131072,131072,360448,890880,0,0,1561633,890880,602112,602112,890880,1540625,2909678,0,0,1944873,1540096,1540096,1944873,2869247,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[],#[],#[],#[],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[]⟩
def freeChairs : ℕ := 9006777042259115646
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,4096⟩,⟨1,1,2312⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
def physicalChairList0:List Cell:=[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList1:List Cell:=[24]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[56]
def physicalChairList6:List Cell:=[15]
def physicalChairList7:List Cell:=[57]
def physicalChairList8:List Cell:=[7]
def physicalChairList9:List Cell:=[8]
def physicalChairList10:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers56,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137606+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart785357e16d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart785357e16d
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart785357e16d.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137606+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart785357e16d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart785357e16d
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=8) (h40:q 39=15) (h10:q 9=24) : original q≤550424:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137606 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart785357e16d
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
open Finset FastPhysicalAxes
theorem covers24 : owner24.truth (ownerFrame owner24) 5 := by decide +kernel
theorem covers25 : owner25.truth (ownerFrame owner25) 5 := by decide +kernel
theorem covers26 : owner26.truth (ownerFrame owner26) 5 := by decide +kernel
theorem covers27 : owner27.truth (ownerFrame owner27) 5 := by decide +kernel
theorem covers28 : owner28.truth (ownerFrame owner28) 5 := by decide +kernel
theorem covers29 : owner29.truth (ownerFrame owner29) 5 := by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternCensus
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart439b6b7562
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[(-539),(-385),(-231),(-77),77,231,385,539]),(-83),(-720),2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[(-728),(-520),(-312),(-104),104,312,520,728]),(-103),928,2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[1022,730,438,146,(-146),(-438),(-730),(-1022)]),(-72),(-1314),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),7168,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner25
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 9 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-68),2195,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 9 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-56),(-3073),2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[699235,701283,699235,698364,696316,700345,705674,702325],#[(-16118),(-16989),(-19037),(-15008),(-10980),(-13028),(-8999),(-11047)],#[(-656847),(-654799),(-655670),(-657718),(-659766),(-665910),(-676150),(-690486)]],(-6),25399,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[6144,4096,1115,0,6659,3750,1630,25163],#[(-6144),(-8192),(-2394),52747,(-6490),(-8538),(-10586),(-13566)],#[4096,2048,0,2048,4096,2048,(-4096),(-6144)]],(-26),(-11519),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner37
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 7 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-47),219,2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 7 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-61),6365,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-40),24576,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[(-10304),(-7360),(-4416),(-1472),1472,4416,7360,10304]),(-28),0,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-35),(-1976),2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-49),4170,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner58
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[(-4096),0,13137,22201,22355,18259,6148,2052],#[1866,6988,11084,406835,309702,16206,12110,0],#[(-10244),(-14340),(-26451),(-20480),(-8192),(-4096),0,(-4096)]],(-26),(-4097),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[558,(-3538),0,(-4096),(-11790),(-8252),(-12348),(-24636)],#[25194,21098,8810,48560,38818,558,12288,0],#[(-3538),0,(-4096),(-8192),(-8252),(-12348),(-16444),(-28732)]],(-14),(-2980),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
abbrev donors11:Donors:=EasternCensus.owner62
def exactPhysicalX11:AxisPrices:=⟨donors11,false,(Array.replicate 5 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-35),2121,2^60⟩
def exactPhysicalY11:AxisPrices:=⟨donors11,true,(Array.replicate 5 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-35),2121,2^60⟩
def bank11:Tariff:=.axes exactPhysicalX11 exactPhysicalY11
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
abbrev donors13:Donors:=EasternCensus.owner63
def exactPhysicalX13:AxisPrices:=⟨donors13,false,(Array.replicate 4 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-28),0,2^60⟩
def exactPhysicalY13:AxisPrices:=⟨donors13,true,(Array.replicate 4 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-28),0,2^60⟩
def bank13:Tariff:=.axes exactPhysicalX13 exactPhysicalY13
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[6144,0,(-18432),(-11125),(-67584),(-110592),(-165888),(-233472)],#[239616,221184,190464,180656,119662,24576,6144,0]],(-12),12288,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-215100),0,18486,(-49212),(-18492),(-60),6084,12228],#[(-504762),(-437178),53450,11280,(-308154),(-289722),(-283578),(-277434)]],(-26),(-271350),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[362947,354755,350360,342168,350346,358538,357328,365520],#[(-6982),1210,0,81783,80904,8177,26176,(-4410)]],(-14),358537,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[0,8192,0,(-13054),(-18422),(-10230),1147,12147],#[(-268864),(-257487),(-249295),(-177212),(-181505),(-254663),(-267717),(-259525)]],(-14),(-259525),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[0,24576,32768,57344,65536,73728,98304,106496],#[0,24576,32768,57344,65536,73728,98304,106496],#[(-24576),0,8192,32768,40960,49152,73728,81920]],(-28),188416,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[80619,72427,47851,36383,24576,0,(-8192),(-32768)],#[(-80619),(-88811),(-116663),(-124855),(-139939),(-164515),(-172707),(-197283)],#[10802,(-666),(-25242),(-33434),0,(-73093),(-81285),(-105861)]],(-14),(-109138),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-4589),8083,(-3326),(-1570),(-691),(-691),572,1835],#[(-2911),(-3405),(-1648),0,878,493,1757,67359],#[13496,(-3898),(-2526),(-878),0,0,878,24950]],(-21),(-1),2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-5270),(-4392),(-3513),(-2635),(-1757),(-1757),0,878],#[(-3513),(-3513),(-2635),(-878),0,0,878,1757],#[(-3513),(-3513),(-2635),(-878),0,0,878,32243]],(-21),(-1174),2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-36864),0,24576,71733,36864,24576,0,(-36864)],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-61440)]],(-7),(-23040),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-133200),(-96336),(-56813),(-59472),0,(-53402),(-65690),(-90266)],#[(-36864),0,24576,36864,200306,24576,0,6070]],(-21),(-51866),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[979311,980425,981538,982534,983413,984472,985586,986645],#[(-4102),(-3224),(-2110),11609,0,878,1938,3051],#[679180,680239,681117,682168,683771,684341,689789,690399]],(-21),1669137,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[14450,15563,17302,17709,18823,19937,20996,22029],#[0,(-20996),(-19937),(-18769),(-5014),(-16677),(-15563),(-14450)],#[(-3260),(-2092),(-1032),0,1114,2227,5877,4374]],(-21),4607,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-368),24208,49152,73728,73728,49152,0,4938],#[(-407130),(-382186),(-357610),(-266343),(-267222),(-357610),(-406762),(-400070)]],(-7),(-330330),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[147893,175588,200164,222261,222261,197685,148533,160765],#[(-73728),(-24576),0,94937,86156,(-12345),(-61497),(-39399)]],(-19),163836,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[(-21250),(-11010),9961,(-11118),(-10240),0,(-10240),(-6964)],#[0,3276,(-6964),3276,4155,(-6085),4046,14286]],(-14),(-6964),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[(-10566),0,10240,0,(-7694),20717,(-7201),3039],#[(-3365),6875,(-2872),7368,(-326),(-10566),0,10240]],(-14),(-326),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-1347),21181,0,7830,8708,3042,32593,3042],#[58423,(-23406),0,(-6544),(-5666),2164,(-19017),71161]],(-14),2164,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[1032448,1057869,1032448,1037496,1038376,1032711,1062261,1084789],#[0,29550,52078,46413,47293,55338,29813,131423]],(-14),1084789,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[804874,784394,758534,738054,775470,755880,794580,815060],#[(-56526),(-17826),2654,41154,29745,0,(-20480),(-46341)]],(-14),758533,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[9424,(-21411),(-41891),(-62371),(-24018),(-35747),0,23028],#[0,62529,56227,90485,82851,62371,41891,21411]],(-14),20480,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[(-20864),(-12179),0,(-12288),(-11410),878,(-11410),(-6578)],#[0,4832,(-7456),4832,5710,(-6578),5601,16334]],(-14),(-6578),2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[591503,603791,630353,600514,592820,630978,592820,605108],#[155714,168002,155714,170050,160308,148020,157031,169319]],(-14),760822,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[382044,382131,363699,358864,340432,358864,405972,424404],#[(-42273),4835,23267,157419,23267,18432,0,86]],(-14),382130,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[16358,0,(-18432),(-35702),(-54134),(-40329),(-21897),(-3465)],#[0,18432,36864,201141,32237,84487,(-3465),(-19823)]],(-14),(-3465),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[79,16529,0,(-28672),(-27794),(-7752),20920,12819],#[(-12819),(-20920),9762,27794,28672,0,(-16529),(-79)]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-20477),3275,(-25397),(-41925),(-41047),(-21005),7667,0],#[0,(-7667),22137,41047,41925,25397,(-3275),20477]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[0,(-8126),(-38846),(-66052),(-65174),(-34454),(-3734),12740],#[(-77914),(-61440),(-30720),0,878,(-24060),(-57048),(-65174)]],(-14),(-65174),2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[1026079,1025256,998049,967329,968207,998927,1029647,1046556],#[729302,746211,780549,807651,808529,777809,750603,749779]],(-14),1775858,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-63487),(-69056),0,11414,(-35654),(-27159),0,0,(-42526),236320,405887,416859,(-52038),(-65146),0,(-148187),(-131803),607779,844484,854576,(-65146),(-48762),(-32378),(-98449),(-200128),(-216512),1143785,1153877,845889,(-65146),3748,(-108688),0,800909,1131790,1141881,834048,0,(-7215),(-178222),152137,558044,792114,802468,593555,216506,0,0,(-174946),(-167360),0,0,(-92391),(-70214),(-78796),0,0,(-174946),(-112686),(-109410),(-141543),(-144332),0],#[0,(-391821),(-400667),(-331611),(-368714),(-367264),(-383648),0,0,(-414262),(-417051),74276,36732,(-374850),(-367264),0,(-479798),(-463414),(-466203),512874,474448,(-391234),(-380372),(-363988),(-430060),11117,481294,812175,773749,514279,71169,(-327862),(-440299),0,469299,800179,761754,0,(-342082),(-338825),(-509832),(-493448),226433,460504,422341,(-342082),(-115104),0,0,(-441020),(-182874),(-456770),(-51624),(-146738),(-407618),(-410407),0,0,(-506556),(-444296),(-489538),(-473154),(-475943),0],0,0,(-542210)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140523,254968,157251,1186672,184899,512092,393721,590694,166467,3118080,157251,683121,1186674,1050999,153047,1186674,1186674,1302802,1186673,560173,1186673,4887552,1186673,1186673,1186675,1186678,175449,6974464,1186673,1186676,463353,357077,578345,6773760,32768,392180,445945,4849664,32768,5152768,32768,998391,1186676,356973,32768,7275520,184899,1136596,443310,1186674,32768,1186676,527145,4963328,1186673,433965,32768,8881152,32768,1186673,1186678,921911],#[0,2878693,1932760,1539865,1541187,1933285,2856082,0,0,1551778,890262,597875,598754,893520,1550163,0,1920065,891140,356211,131072,131072,358845,895747,1954151,1539431,597875,131072,0,0,131072,602266,1559906,1541187,598753,131072,0,0,131226,603144,1560938,1942398,893304,358845,131072,131225,361479,898735,0,0,1574362,895422,602266,603144,898681,1557898,2910858,0,0,1959990,1560298,1553483,1960516,2872031,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[11],#[],#[13],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[11,22],#[23],#[],#[5,25],#[13,26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3,11],#[17],#[5,7],#[],#[],#[19],#[3,13],#[],#[],#[],#[],#[4,11,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,13,26],#[],#[3,6,9,18,27],#[5,11],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744069397807095,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9006777042275892862
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,154⟩,⟨1,1,208⟩),(4,⟨1,1,(-292)⟩,⟨1,1,2048⟩),(5,⟨1,1,878⟩,⟨1,1,878⟩),(7,⟨1,1,878⟩,⟨1,1,878⟩),(8,⟨1,1,4096⟩,⟨1,1,2944⟩),(9,⟨1,1,878⟩,⟨1,1,878⟩),(11,⟨1,1,878⟩,⟨1,1,878⟩),(13,⟨1,1,878⟩,⟨1,1,878⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠24 ∧ s≠32) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠24 ∧ s≠32 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9) s
def physicalChairList0:List Cell:=[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList1:List Cell:=[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[56]
def physicalChairList6:List Cell:=[15]
def physicalChairList7:List Cell:=[57]
def physicalChairList8:List Cell:=[7]
def physicalChairList9:List Cell:=[8]
def physicalChairList10:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.axes 3 exactPhysicalX3 exactPhysicalY3 ((codes.lookup 3).map fun p=>p.1) ((codes.lookup 3).map fun p=>p.2) rfl rfl rfl EasternCensus.covers4,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers15,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers25,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.axes 7 exactPhysicalX7 exactPhysicalY7 ((codes.lookup 7).map fun p=>p.1) ((codes.lookup 7).map fun p=>p.2) rfl rfl rfl EasternCensus.covers37,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers46,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers58,
BoundBooks.axes 11 exactPhysicalX11 exactPhysicalY11 ((codes.lookup 11).map fun p=>p.1) ((codes.lookup 11).map fun p=>p.2) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
BoundBooks.axes 13 exactPhysicalX13 exactPhysicalY13 ((codes.lookup 13).map fun p=>p.1) ((codes.lookup 13).map fun p=>p.2) rfl rfl rfl EasternCensus.covers63,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.ordinary 32 bank32]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137611+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart439b6b7562
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart439b6b7562
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart439b6b7562.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137611+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart439b6b7562
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart439b6b7562
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=8) (h40:q 39=15) (omit10:q 9≠3 ∧ q 9≠24 ∧ q 9≠32) : original q < 4*137612:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 apply lt_of_le_of_lt (b := (4 : ℤ)*137611)
 · exact actualBothBound chart freeChairs actualChairs 137611 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
 · decide
end OriginalBoard8.Tariffs.ActualChart439b6b7562
end OriginalDelacorteEightLiteral24At48
end
section

namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternForcedTen
open OriginalDelacorteEightLiteral24At48.OriginalBoard8
/-- Four disjoint salary proofs yield a stronger statement than their common
137617 upper endpoint: the sole remaining chair for 10 above 137612 is 3. -/
theorem cornerFortyAt15 (q : Board) (p60:q 59=0) (p30:q 29=63) (p48:q 47=7)
    (p36:q 35=56) (p24:q 23=48) (p12:q 11=47) (p42:q 41=57) (p56:q 55=8)
    (p40:q 39=15) : original q ≤ 4*137615 ∧ (4*137612 < original q → q 9=3) := by
  by_cases e:q 9=3
  · have h:=ActualChart355a0fd6f2.actual q p60 p30 p48 p36 p24 p12 p42 p56 p40 e
    exact ⟨h,fun _=>e⟩
  have b : original q ≤ 4*137612 := by
    by_cases t:q 9=32
    · exact ActualChartbf7daa8374.actual q p60 p30 p48 p36 p24 p12 p42 p56 p40 t
    by_cases u:q 9=24
    · exact le_trans (ActualChart785357e16d.actual q p60 p30 p48 p36 p24 p12 p42 p56 p40 u) (by decide)
    exact le_of_lt (ActualChart439b6b7562.actual q p60 p30 p48 p36 p24 p12 p42 p56 p40 ⟨e,u,t⟩)
  exact ⟨le_trans b (by decide),fun ht=>False.elim ((not_lt_of_ge b) ht)⟩

theorem upperBandRulesOutFortyAt15 (q : Board) (p60:q 59=0) (p30:q 29=63) (p48:q 47=7)
    (p36:q 35=56) (p24:q 23=48) (p12:q 11=47) (p42:q 41=57) (p56:q 55=8)
    (near:4*137615<original q) : q 39≠15 := by
  intro t
  exact (not_lt_of_ge (cornerFortyAt15 q p60 p30 p48 p36 p24 p12 p42 p56 t).1) near
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternForcedTen

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ChairTemplates
open Finset Invoices ActualAxisWheels SharedBank
/-- The mask on a fixed label is immaterial: only the pinned chair survives; on other
labels the raw mask and the common free mask completely determine the seat list. -/
def key (c:Sheet) (i:Cell) : Sum Cell ℕ :=
 if i∈c.frame.pinned then .inl (c.frame.pos i) else .inr (c.allowedSeats[i.val]?.getD (2^64-1))
def allowed (k:Sum Cell ℕ) (m:ℕ) (s:Cell) : Bool :=
 match k with | .inl t=>decide (s=t) | .inr a=>mb m s && a.testBit s.val
theorem trueChairTest (c:Sheet)(m:ℕ)(i s:Cell) :
 allowed (key c i) m s=c.quickAllow m i s := by
 by_cases h:i∈c.frame.pinned <;> simp [key,allowed,Sheet.quickAllow,Sheet.extra,h]
def decoded(k:Sum Cell ℕ)(m:ℕ):List Cell:=(List.finRange 64).filter (allowed k m)
theorem allForKey(c:Sheet)(m:ℕ)(i:Cell):decoded (key c i) m=allOriginalSeats c m i := by
 have eq:allowed (key c i) m=c.quickAllow m i:=funext (trueChairTest c m i)
 simp only [decoded,allOriginalSeats,eq]
/-- The index for each printed label need only refer to an authentic, fully decoded
room type, not to an additional table of sixty-four enumerated physical seats. -/
theorem fibreLookup {n:ℕ}(c:Sheet)(m:ℕ)(types:Fin n→Sum Cell ℕ)(menus:Fin n→List Cell)
 (address:Cell→Fin n)(seats:Cell→List Cell)
 (keyOf:∀i,key c i=types (address i))(menuOf:∀j,menus j=decoded (types j) m)
 (lookup:∀i,seats i=menus (address i)) (i:Cell):seats i=allOriginalSeats c m i:=by
 rw [lookup,menuOf,←keyOf,allForKey]

def payEveryListedChair(c:Sheet)(ss:Cell→List Cell)(i:Cell):Bool:=
 (ss i).all fun s=>decide (c.salary i s≤c.row i+c.col s)
theorem surviving(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(i:Cell)(h:payEveryListedChair c ss i=true):
 survivingRow c m ss i=true:=by
 apply List.all_eq_true.mpr
 intro s hs
 have a:=List.all_eq_true.mp h s hs
 by_cases b:c.quickAllow m i s=true
 · simpa only [b,if_true] using a
 · exact if_neg b
def page(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(b:Array BoundBooks.PaidFamily)(j:Fin 8):Bool:=
 ((List.finRange 8).all fun k=>payEveryListedChair c ss (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;let e:=BoundBooks.get b d;
   decide (e.divisorNumber=d) && e.bill c.frame m (c.rate d) ss)
theorem full(c:Sheet)(m:ℕ)(ss:Cell→List Cell)(b:Array BoundBooks.PaidFamily)(j:Fin 8)
 (h:page c m ss b j=true):BoundBooks.verify c m ss b j=true:=by
 obtain ⟨rows,rest⟩:=Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr
 exact ⟨List.all_eq_true.mpr (fun k hk=>surviving c m ss (tile j k) (List.all_eq_true.mp rows k hk)),rest⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ChairTemplates

end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart671d4739c9
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[(-113856),(-115104),(-117152),(-118400),(-120448),(-117152),(-123744),(-124992)],#[113856,112608,110560,109312,107264,106016,103968,102721],#[0,(-1248),(-3296),169059,(-6592),(-12736),(-22976),(-37312)]],(-6),(-4544),2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[4544,0,(-2048),0,0,(-2048),(-4096),(-6144)],#[(-4544),(-6592),(-8640),(-8640),(-6592),(-8640),(-10688),(-12736)],#[6144,4096,2048,4096,6144,4096,0,(-2048)]],(-26),(-10688),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[2002,1430,858,286,(-286),(-858),(-1430),(-2002)]),(-42),(-2002),2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[(-10017),(-7155),(-4293),(-1431),1431,4293,7155,10017]),(-42),10017,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-8015),(-5725),(-3435),(-1145),1145,3435,5725,8015]),(-35),(-7624),2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[79872,73728,90112,49152,30720,0,55296,(-49152)],#[18432,0,(-30720),(-49152),(-79872),(-98304),(-104448),(-110592)]],(-12),(-24576),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-215040),(-147456),(-92160),(-18432),(-18432),0,6144,16868],#[278044,(-469432),0,(-36864),(-122880),(-321976),(-311252),(-305108)]],(-26),(-298964),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[16384,8192,8192,0,(-44),8148,16340,24532],#[(-51398),(-43206),(-35014),43735,41444,(-35058),0,(-43250)]],(-14),(-26866),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[(-472256),(-480448),(-488596),(-496788),(-496788),(-488596),(-488596),(-480404)],#[(-8192),0,0,8192,8192,0,(-8148),(-12244)]],(-14),(-488596),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-653350),(-645158),(-620582),(-612390),(-587814),(-579622),(-555046),(-546854)],#[(-32768),(-8192),0,24576,49152,57344,81920,90112],#[(-81920),(-57344),(-49152),(-24576),0,8192,32768,40960]],(-28),(-538662),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[40960,32768,8192,0,(-1630),(-26206),(-34398),33605],#[81920,73728,49152,40960,32768,8192,0,(-24576)],#[40960,32768,8192,0,(-8192),(-32768),(-40960),(-65536)]],(-14),57344,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-4704),(-4704),(-4704),(-4704),(-4704),(-4704),(-4704),(-4704)],#[65344,4704,4704,4704,4704,4704,4704,65344],#[19680,0,0,0,0,0,0,19680]],(-21),4096,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[60640,0,0,0,0,0,0,0],#[19680,0,0,0,0,0,0,24260]],(-21),0,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-1069969),(-1045393),(-1020817),(-972707),(-972949),(-1020817),(-1045393),(-1074865)],#[(-2848),21728,46304,58592,58592,46304,21728,0]],(-7),(-1009841),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-19680),17184,41760,90912,54048,41760,24576,0],#[(-19680),17184,41760,54048,54048,41760,17184,0]],(-21),55584,2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,0,0,12288,0,0,0,23776],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[182368,182368,182368,182368,182368,182368,182368,182368],#[(-23744),(-47520),(-47520),(-47520),(-35232),(-47520),(-47520),(-47520)],#[(-139456),(-139456),(-139456),(-139456),(-139456),(-139456),(-139456),(-134876)]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[(-1130204),(-1081052),(-1048284),(-986844),(-986844),(-1048284),(-1069248),(-1102016)],#[(-81920),206958,0,16384,212463,0,(-32768),(-53732)]],(-21),(-1083584),2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[0,49152,81920,143360,143360,81920,65536,32768],#[(-925),0,134287,258400,255538,32768,0,(-16384)]],(-21),83968,2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-49152),0,24576,49152,49152,40476,(-4580),(-49152)],#[(-24576),0,49152,73728,73728,49152,43206,(-40608)]],(-7),27648,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-649408),(-600256),(-575680),(-551104),(-571100),(-571100),(-595676),(-644828)],#[(-65140),(-24576),0,0,114732,(-73728),(-73728),(-69148)]],(-19),(-641756),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[(-206016),(-216256),(-206016),(-216256),(-216256),(-206016),(-210597),(-206016)],#[(-10240),(-5660),(-10240),0,4580,(-10240),0,(-10240)]],(-14),(-216257),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[0,0,(-2048),(-10240),(-10240),0,(-5660),4580],#[(-14820),(-4580),(-10240),0,0,(-8192),(-10240),(-10240)]],(-14),(-10240),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[215648,244320,215648,223840,223840,215648,244320,215648],#[0,(-22528),0,(-8192),(-8192),0,(-22528),62688]],(-14),215648,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[(-8192),14336,(-8192),0,0,(-8192),14336,(-8192)],#[0,(-22528),0,(-8192),(-8192),0,(-22528),0]],(-14),(-8192),2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[35579,(-12772),0,0,(-20480),0,(-12772),35579],#[(-782528),(-762048),(-774821),(-754341),(-774821),(-774821),(-762048),(-782528)]],(-14),(-774821),2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[27872,0,8192,(-7708),(-7708),12772,0,20480],#[(-12288),8192,(-4580),15900,28672,0,8192,(-12288)]],(-14),8192,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[7708,0,0,(-12288),(-12288),0,(-4580),7708],#[(-676032),(-663744),(-668325),(-651456),(-656037),(-668325),(-668325),(-676032)]],(-14),(-668325),2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[7708,(-4580),0,(-12288),(-12288),0,0,12288],#[0,12288,12288,24576,24576,12288,16868,4580]],(-14),12288,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[18432,0,(-18432),(-36864),(-18432),0,18432,36864],#[(-1391984),(-1373552),(-1355120),(-1336688),(-1163328),(-1336688),(-1355120),(-1373552)]],(-14),(-1355120),2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[73486,55054,36622,16142,0,18432,36864,55296],#[(-218938),(-200506),(-182074),(-163642),0,(-198216),(-218696),(-237128)]],(-14),(-163642),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],(-5),(-7)⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[210304,221792,193120,164448,164448,193120,221792,429888],#[(-86016),(-57344),(-28672),0,0,(-28672),(-57344),(-45856)]],(-14),164448,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-16068),0,(-28672),(-57344),(-57344),(-28672),0,(-11488)],#[11488,0,40960,57344,57344,40960,0,16068]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[152800,(-30720),(-61440),(-92160),(-92160),(-61440),(-30720),0],#[0,30720,61440,92160,92160,61440,30720,17632]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[350848,167328,136608,105888,105888,136608,167328,355428],#[(-180416),(-167328),(-136608),(-105888),(-105888),(-136608),(-167328),(-175836)]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-29553),(-15988),50782,0,16384,5770,0,0,(-264),288489,0,0,320861,(-16384),9866,(-79233),259156,661798,896503,901832,694169,318570,16384,(-37216),0,867170,1200179,1205509,899542,0,53821,(-61220),374990,(-216780),1176176,0,(-88923),0,(-23387),(-134860),203530,606171,840877,846206,638543,(-23387),0,0,(-134860),201240,370409,(-135256),233611,(-39771),(-23387),0,0,(-134860),(-68090),(-62761),(-102488),(-88923),0],#[0,(-487960),(-474395),(-407625),(-402296),(-442023),(-458407),0,0,(-504344),(-169918),(-749),4580,(-425639),(-380825),(-458407),(-569880),(-520728),203391,438096,0,235762,(-139837),(-442023),(-495623),(-59414),408763,0,0,441135,0,(-404586),(-519627),(-83417),384760,717769,0,0,(-24003),(-428590),(-593267),(-254877),(-553496),(-491175),387799,180136,(-195463),0,0,(-560499),(-257167),(-573095),(-82669),(-224796),(-523943),(-481133),0,0,(-593267),(-526497),(-521168),(-560895),(-547330),0],0,0,(-576883)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,361056,183296,506237,396893,602912,164864,3118080,155648,741158,361056,361059,146848,361056,361056,361056,361056,361056,361056,4887552,425984,598332,868733,1040164,361056,6974464,298400,1379261,460800,361056,577312,6773760,32768,361056,443392,1930548,32768,5152768,32768,976672,1405314,299008,32768,7275520,183296,361056,443392,361056,32768,361060,526112,4963328,361056,409600,32768,8881152,32768,361056,1581056,830742],#[0,2870449,1944800,1547488,1547488,1944800,2846357,0,0,1547488,897024,602112,602112,897024,1565914,2852743,1940219,897024,360448,131072,131072,360448,897024,1949380,1547488,602112,131072,0,0,131072,602112,1552068,1547488,602112,131072,0,0,131072,602112,1552068,1940220,897024,360448,131072,131072,360448,897024,0,0,1565678,897024,602112,602112,897024,1547488,2907400,0,0,1944800,1547488,1547488,1944800,2870537,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[9],#[],#[],#[],#[],#[14],#[15],#[8,16],#[17],#[6,9,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[8,20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,9,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518847,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9006777042275925630
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-572)⟩,⟨1,1,2862⟩),(9,⟨1,1,2290⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=39 → s≠15) → chart.extra i s=true:=by
 have blocked39:∀s:Cell,s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h39
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq39) s
def physicalChairList0:List Cell:=[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList1:List Cell:=[47]
def physicalChairList2:List Cell:=[48]
def physicalChairList3:List Cell:=[63]
def physicalChairList4:List Cell:=[56]
def physicalChairList5:List Cell:=[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62]
def physicalChairList6:List Cell:=[57]
def physicalChairList7:List Cell:=[7]
def physicalChairList8:List Cell:=[8]
def physicalChairList9:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers44,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.axes 20 exactPhysicalX20 exactPhysicalY20 ((codes.lookup 20).map fun p=>p.1) ((codes.lookup 20).map fun p=>p.2) rfl rfl rfl EasternCensus.covers73,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.ordinary 32 bank32]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart671d4739c9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart671d4739c9
open Finset Invoices ActualAxisWheels ChairTemplates
def keyList:Array (Sum Cell ℕ):=#[.inr 18446744073709551615,.inl 47,.inl 48,.inl 63,.inl 56,.inr 18446744073709518847,.inl 57,.inl 7,.inl 8,.inl 0]
def keyFor (j:Fin 10):Sum Cell ℕ:=keyList[j.val]?.getD (.inr 0)
def addressList:Array (Fin 10):=#[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,4,0,0,0,5,0,6,0,0,0,0,0,7,0,0,0,0,0,0,0,8,0,0,0,9,0,0,0,0]
def which (i:Cell):Fin 10:=addressList[i.val]?.getD 0
def menuList:Array (List Cell):=#[physicalChairList0,physicalChairList1,physicalChairList2,physicalChairList3,physicalChairList4,physicalChairList5,physicalChairList6,physicalChairList7,physicalChairList8,physicalChairList9]
def menuFor (j:Fin 10):List Cell:=menuList[j.val]?.getD []
theorem keysExact:∀i:Cell, key chart i=keyFor (which i):=by decide +kernel
theorem menusExact:∀j:Fin 10,menuFor j=decoded (keyFor j) freeChairs:=by decide +kernel
theorem menusMapped:∀i:Cell,actualChairs i=menuFor (which i):=by decide +kernel
theorem cheaperChairCover (i:Cell):actualChairs i=allOriginalSeats chart freeChairs i:=fibreLookup chart freeChairs keyFor menuFor which actualChairs keysExact menusExact menusMapped i
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart671d4739c9
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart671d4739c9
open Finset Invoices ActualAxisWheels ChairTemplates
theorem originalRegionalLedger : ActualChart671d4739c9.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact cheaperChairCover
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart671d4739c9
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart671d4739c9
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=8) (omit40:q 39≠15) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart671d4739c9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternForcedTen
open OriginalDelacorteEightLiteral24At48.OriginalBoard8
/-- No additional pin or omission on 40, 35, 10, or any of the remaining labels. -/
theorem full56at8 (q:Board) (p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)
 (p24:q 23=48)(p12:q 11=47)(p42:q 41=57)(p56:q 55=8):
 original q≤4*137617 ∧ (4*137615<original q→q 39≠15) := by
 refine ⟨?_,upperBandRulesOutFortyAt15 q p60 p30 p48 p36 p24 p12 p42 p56⟩
 by_cases h:q 39=15
 · exact le_trans (cornerFortyAt15 q p60 p30 p48 p36 p24 p12 p42 p56 h).1 (by decide)
 · exact ActualChart671d4739c9.actual q p60 p30 p48 p36 p24 p12 p42 p56 h
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternForcedTen

end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart609e275ec9
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,4,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-83),792,2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-103),512,2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner13
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 10 #[(-4571),(-3265),(-1959),(-653),653,1959,3265,4571]),(-64),(-3918),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 10 #[(-6909),(-4935),(-2961),(-987),987,2961,4935,6909]),(-70),0,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner18
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-70),0,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 9 #[1673,1195,717,239,(-239),(-717),(-1195),(-1673)]),(-62),239,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[482799,483803,481755,482759,480711,481715,464327,456503],#[(-430207),(-429203),(-431251),(-430247),(-432295),(-431291),(-448679),(-456503)],#[2088,3092,1044,2048,0,(-6144),(-16384),(-30720)]],(-6),54640,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[(-24501),(-26549),(-29320),(-27954),0,(-28637),(-26549),(-29320)],#[34138,35504,33456,34821,82247,34138,32090,29320],#[0,1365,7509,9557,7509,1365,(-2771),(-4819)]],(-26),2047,2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[10318,7370,4422,1474,(-1474),(-4422),(-7370),(-10318)]),(-32),4422,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),14336,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-371),(-265),(-159),(-53),53,159,265,371]),(-35),1112,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-1386),(-990),(-594),(-198),198,594,990,1386]),(-49),2724,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner55
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[0,(-4096),0,48410,20763,24859,25762,21666],#[(-21666),(-25762),(-21666),(-9378),(-903),3193,4096,0],#[(-21666),(-25762),(-24859),(-16384),1905,0,4096,0]],(-28),0,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[(-466146),(-462050),(-466146),(-453858),(-466146),(-478434),(-482530),(-494818)],#[0,4096,0,12288,0,(-4096),(-16384),(-28672)],#[(-6341),(-2245),(-6341),(-2245),0,(-18629),(-22725),(-26821)]],(-20),(-497063),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[0,(-6144),(-12288),(-25740),(-25740),21507,(-159744),(-7875)],#[(-492396),(-498540),(-504684),(-364945),(-304811),(-596844),(-652140),(-533915)]],(-2),(-498540),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[1348,(-17084),909,(-41660),(-18432),0,6144,0],#[(-41660),(-18432),0,156076,702097,(-18432),(-24576),(-43008)]],(-12),(-35516),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[(-5743),(-13935),(-22127),(-31840),(-7266),926,0,9431],#[(-8192),0,(-926),84358,31840,23648,13935,5743]],(-14),0,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[105489,113681,105489,89939,88912,97104,99300,107492],#[(-17553),(-9361),(-7165),63408,0,(-8192),(-23742),(-15550)]],(-14),89939,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-88912),(-77224),(-52648),(-24576),0,11688,36264,44456],#[88912,113488,125176,166136,190712,202399,226975,235167],#[(-146256),(-121680),(-109992),(-12042),37127,(-32768),(-8192),0]],(-28),133367,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[(-8192),(-16384),(-33573),(-41765),(-58955),(-67147),(-84336),(-101525)],#[8192,0,(-17189),31788,(-42571),(-59760),(-67952),(-85141)],#[(-403357),(-411549),(-428738),(-436930),(-446733),(-471309),(-479501),(-496079)]],(-14),(-496691),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[777826,777791,777771,777791,777791,777771,777716,777716],#[179,145,110,75,75,20,0,20],#[507903,490002,490022,508111,508150,489982,489947,507703]],(-21),1271889,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[269287,20,0,20,20,0,20,110],#[637403,576942,576923,576942,576942,576923,577012,636056],#[1348,0,(-20),0,0,(-20),0,0]],(-21),581018,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-13824),11189,35765,88507,90490,35765,11189,13042],#[(-49589),(-24576),0,108532,12288,0,147673,(-61440)]],(-7),0,2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-14528),12288,36864,98478,49152,36864,24576,0],#[(-695178),(-658314),(-633738),(-621450),(-621450),(-633738),(-658314),(-670602)]],(-21),(-619914),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[160,0,0,0,0,0,(-40),(-199)],#[559242,537151,537151,537151,549404,536992,536952,558764],#[(-40),2600,2600,(-40),0,0,(-239),(-239)]],(-21),541520,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[11274,(-12253),(-12253),0,0,(-12253),(-12253),(-12253)],#[1556,0,0,0,0,0,0,208]],(-21),(-7645),2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[0,49152,81920,98304,124645,81920,49152,0],#[(-284622),(-235470),(-202702),0,(-186318),(-202702),(-235470),(-284622)]],(-21),(-184270),2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-81920),(-32768),0,41439,50725,0,(-16384),(-44348)],#[(-276917),(-227765),(-194997),0,13383,(-194997),(-222961),(-239345)]],(-21),(-220913),2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-12921),24576,49152,73728,73728,49152,0,6704],#[(-170309),(-145733),(-108236),65,0,(-108236),(-157388),(-231116)]],(-7),(-93509),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-101870),(-59671),(-35095),(-35095),(-40774),(-40774),(-65350),(-103217)],#[(-1794),37868,62444,166384,225860,0,0,(-5678)]],(-19),(-37702),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[8447,0,10041,(-199),(-199),10041,(-199),9474],#[(-9474),199,(-10041),199,199,(-10041),0,(-8447)]],(-14),0,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[356078,357042,356235,345995,344490,385634,344490,354730],#[(-61486),(-51246),(-61486),(-51246),(-52747),(-62991),(-63798),(-62833)]],(-14),293244,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[0,22528,0,8027,8027,0,28672,0],#[479,(-83053),(-60325),(-68552),(-68552),(-60485),(-83053),0]],(-14),(-60525),2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[43173,20645,(-8027),0,0,(-8027),20645,300872],#[62439,(-22528),0,(-8027),(-8027),0,(-22528),(-51200)]],(-14),(-8027),2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[548969,508208,487728,467248,467248,487638,508009,528489],#[0,20480,40850,79530,61241,40761,20281,(-199)]],(-14),528488,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[66155,18496,(-1984),(-15566),4914,0,20959,41439],#[(-41439),(-20480),0,(-4914),15566,1984,(-18496),(-38976)]],(-14),0,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[328842,329394,352913,318148,318148,330436,318148,329869],#[(-1027),10694,(-1594),10694,12742,(-1594),(-552),0]],(-14),328842,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[12130,0,12288,0,(-1505),10783,(-1505),10783],#[(-99629),(-87341),(-99629),(-87341),(-88846),(-101134),(-88846),(-100976)]],(-14),(-88846),2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[125083,106651,55296,0,54098,109394,127826,146258],#[(-226052),(-207620),(-152324),(-98227),0,(-98227),(-153523),(-204877)]],(-14),(-79795),2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[39575,21143,2711,(-21219),(-42237),(-23805),(-5373),13059],#[(-86282),(-67850),(-49418),113914,138115,0,(-94365),(-112797)]],(-14),(-73223),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[0,9325,(-19347),(-35856),(-35856),(-3128),9325,215257],#[495167,523839,552671,569020,569020,552511,523839,533164]],(-14),533164,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-9891),0,(-28632),(-45181),(-45181),(-28632),0,(-11239)],#[(-33942),(-45181),(-16549),0,0,(-16549),(-45181),(-35289)]],(-14),(-45181),2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[725459,710207,697755,673054,673054,697595,710207,724980],#[(-51926),(-37153),(-24541),0,0,(-24701),(-37153),(-52405)]],(-14),673054,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[51838,37153,24741,0,0,24741,37153,50490],#[(-50490),(-37153),(-24741),0,0,(-24741),(-37153),(-51838)]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[16384,0,(-22148),18458,(-22148),(-69674),(-86058),(-108205)],#[102442,86058,63910,47526,0,16384,0,(-22148)]],(-14),(-5764),2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-16384),0,10511,30177,46561,62945,73456,89840],#[(-26895),(-10511),0,16384,36050,52434,62945,79329]],(-14),62945,2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140348,255444,156365,933439,183296,509008,392312,2150400,164864,3118080,155648,677123,933441,908780,933439,933443,183296,933441,933441,933440,145408,4887552,933441,933439,933444,935222,160752,6974464,933440,1504611,460865,933440,579235,6773760,32768,933440,443457,1453196,32768,5152768,32768,933441,1441000,238648,32768,7275520,183296,1132203,933439,933441,32768,933445,528035,4963328,502298,933439,32768,8881152,32768,399071,1496252,933442],#[0,2878758,1928891,1545804,0,1932388,2850087,0,2871524,1548402,897059,602112,602112,897059,1550077,2862230,1926068,897059,360448,131072,131072,360448,897059,1938542,1547240,602112,131072,0,0,131072,602112,1545892,1547239,602112,131072,0,0,131072,602112,1545892,1950838,896899,360448,131072,131072,360448,896969,0,0,1569900,896859,602112,602112,896859,1545364,0,0,0,1950358,1546830,1545326,1942558,2860259,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,26],#[],#[3,6,9,18,27],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 8970748245256961902
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,(-40)⟩,⟨1,1,0⟩),(4,⟨1,1,1306⟩,⟨1,1,1974⟩),(5,⟨1,1,0⟩,⟨1,1,(-478)⟩),(8,⟨1,1,(-2948)⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,106⟩,⟨1,1,396⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
def physicalChairList0:List Cell:=[1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList1:List Cell:=[4]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[56]
def physicalChairList6:List Cell:=[57]
def physicalChairList7:List Cell:=[7]
def physicalChairList8:List Cell:=[55]
def physicalChairList9:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList6,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.axes 3 exactPhysicalX3 exactPhysicalY3 ((codes.lookup 3).map fun p=>p.1) ((codes.lookup 3).map fun p=>p.2) rfl rfl rfl EasternCensus.covers4,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers13,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers18,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers44,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers55,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.axes 20 exactPhysicalX20 exactPhysicalY20 ((codes.lookup 20).map fun p=>p.1) ((codes.lookup 20).map fun p=>p.2) rfl rfl rfl EasternCensus.covers73,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137601+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart609e275ec9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart609e275ec9
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart609e275ec9.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137601+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart609e275ec9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart609e275ec9
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h10:q 9=4) : original q≤550404:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137601 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart609e275ec9
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb79aa77ce6
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,34,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
abbrev donors4:Donors:=EasternCensus.owner13
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 10 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-64),(-6144),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 10 #[(-8960),(-6400),(-3840),(-1280),1280,3840,6400,8960]),(-70),(-512),2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner21
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[(-14336),(-10240),(-6144),(-2048),2048,6144,10240,14336]),(-70),28672,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-56),0,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[19283,3686,1638,1229,819,410,0,(-410)],#[2458,2048,0,(-410),(-819),(-1229),(-1638),(-2048)],#[10650,10240,8192,6144,0,(-10240),(-24576),(-40172)]],(-6),14336,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[1218456,1215998,1213950,1218046,1220094,1213950,1215998,1218456],#[317728,315680,313632,317728,315680,313632,315680,309536],#[(-2048),0,(-2048),2048,4096,2048,(-4096),(-6144)]],(-26),1523486,2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner38
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 6 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-37),(-35328),2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 6 #[17920,12800,7680,2560,(-2560),(-7680),(-12800),(-17920)]),(-39),6656,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[23296,16640,9984,3328,(-3328),(-9984),(-16640),(-23296)]),(-32),7424,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),14336,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-2835),(-2025),(-1215),(-405),405,1215,2025,2835]),(-35),(-1704),2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-3619),(-2585),(-1551),(-517),517,1551,2585,3619]),(-49),4638,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner55
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[12010,(-18166),(-30454),512,(-3584),512,0,(-4096)],#[(-14582),(-18678),12288,0,12288,16384,220527,11776],#[(-26358),(-30454),(-30966),(-16384),(-4096),0,4096,0]],(-28),(-18678),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[289726,285630,287076,328036,289035,284939,280843,276747],#[(-263768),(-267864),(-261809),(-260363),(-264459),(-268555),(-272651),(-276747)],#[8883,6746,10842,12288,8192,4096,0,8883]],(-22),21171,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[18432,0,(-18432),(-36864),(-67584),(-110592),(-165888),(-94208)],#[335795,317363,298931,437604,488804,206771,151475,83891]],(-2),323507,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-116736),(-73728),(-30720),0,18432,24576,30720,24576],#[(-92160),(-86016),(-43008),0,30720,49152,55296,524621]],(-12),(-61440),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[19968,11776,(-2939),(-3451),0,8192,0,8192],#[(-6211),0,(-8192),79952,79142,2939,71322,(-19968)]],(-14),0,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[848996,857188,848996,840804,840804,848996,861284,881119],#[(-20480),(-8192),0,73099,72066,0,(-8192),0]],(-14),848996,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-85972),(-512),(-49019),(-8704),0,12378,36954,45146],#[230455,255031,267408,291851,316427,328804,353380,361572],#[(-36954),(-12378),0,28628,53204,61396,85972,94164]],(-28),369764,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[18522,10330,0,(-8192),(-16384),(-2138),(-12467),29274],#[18522,10330,0,84058,(-16384),(-26714),(-34906),(-45235)],#[26714,18522,8192,0,(-8192),(-18522),(-26714),(-37043)]],(-14),0,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,2048,0,0,59392],#[83456,0,0,14981,22528,0,0,18432]],(-21),0,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,59392],#[0,0,0,0,0,0,0,3451]],(-21),4096,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[12494,84165,61440,114287,73728,61440,83398,0],#[12494,36864,61440,73728,73728,61440,36864,0]],(-7),87758,2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[0,36864,61440,137781,134700,61924,49636,25060],#[(-231289),(-194425),(-169849),(-157561),0,(-169849),(-194425),(-206228)]],(-21),(-130965),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[1512548,1512548,1512548,1512548,1512548,1512548,1512548,1731684],#[0,0,0,0,0,0,0,34816],#[1194084,1200228,1198692,1194084,1198180,1198692,1194084,1194084]],(-21),2711240,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[1322084,1287268,1287268,1291364,1287268,1287268,1287268,1287268],#[0,1536,0,0,0,0,0,0]],(-21),1291876,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[0,83612,81920,98304,127956,81920,49152,0],#[(-75441),(-32768),0,16384,16384,0,(-32768),(-81920)]],(-21),18432,2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-65536),43008,16384,32768,69210,16384,0,(-16384)],#[0,49152,81920,298863,98304,81920,65536,49152]],(-21),83968,2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-32389),3451,0,11776,7035,(-17541),(-54784),(-102912)],#[93396,100431,108244,226399,217396,108244,174827,(-14636)]],(-7),103503,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[706282,755434,780010,794724,794724,770148,770148,745572],#[(-38469),0,24576,166529,0,0,(-24576),(-9861)]],(-19),773220,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[512,(-4741),(-14981),(-10240),(-4741),5499,(-4741),0],#[512,5253,(-4987),5253,10752,15493,5253,0]],(-14),512,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[(-1403),2181,25221,(-6144),(-10240),0,(-10240),0],#[2181,12421,2181,14981,8325,(-1915),0,3584]],(-14),2181,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[1542244,1571139,1542244,1550436,1550436,1542467,1564995,1542467],#[5921,(-16607),5921,(-2048),0,6144,(-16384),67361]],(-14),1548388,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[(-223),22305,0,7969,7969,0,22528,309248],#[1452132,1368164,1390692,1382723,1382723,1390692,1368387,1390915]],(-14),1390692,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[40960,20480,0,6144,6144,(-12065),(-7926),12554],#[(-58033),15695,(-33413),0,(-51622),(-45478),(-65958),(-86438)]],(-14),(-45479),2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[6410,(-14070),(-18166),0,0,(-5878),14602,35082],#[0,20480,40960,66650,70746,53248,49152,28672]],(-14),35082,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[(-1536),(-13824),(-1536),(-13824),(-6277),17408,0,0],#[663908,688996,657898,672234,677732,665444,679780,665444]],(-14),663908,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[1102058,1113188,1129572,1095780,1091684,1130596,1091684,1105508],#[0,12288,0,12288,8192,(-4096),(-9216),1915]],(-14),1103972,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[790033,808465,790033,808465,811750,827106,845538,870228],#[(-114338),(-95906),(-77474),120174,(-58834),33039,(-58834),(-40402)]],(-14),749631,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[82441,64009,45577,18432,0,18306,36738,75209],#[27271,45703,64135,82441,64009,45577,18432,0]],(-14),82441,2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[18432,22528,(-6144),(-28449),(-26401),0,28672,0],#[70656,(-34816),(-6144),20257,22305,0,(-28672),(-24576)]],(-14),(-6144),2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[44833,50977,22528,0,0,26401,55073,257825],#[0,28672,57344,83745,83745,61217,32768,38912]],(-14),83745,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[302815,24799,0,(-30497),(-28449),223,30943,223],#[(-223),(-30943),(-223),28449,30497,0,(-24799),(-45279)]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[0,(-18432),(-43008),(-73728),(-73728),(-43008),(-14336),0],#[1216835,1231171,1259843,1290563,1290563,1259843,1235267,1216835]],(-14),1216835,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[82567,70034,49476,33092,16708,33092,16708,0],#[341784,325400,308692,325076,308692,292308,275924,259216]],(-14),341783,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-57668),(-41284),(-34906),(-51290),(-16384),0,6378,22762],#[(-57668),(-41284),(-34906),40960,46592,0,6378,22762]],(-14),(-34906),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,251136,163840,1695845,205312,509440,394745,2150400,164864,3118080,155648,659037,1695844,928860,151552,1695848,1695844,1695846,1695845,568320,1695844,4887552,424202,1695845,1695846,1695846,219136,6974464,174303,1695845,460800,356352,2124800,6773760,32768,1695844,443392,1695845,32768,5152768,32768,1004933,1439900,1695844,32768,7275520,205312,1120950,443392,1695845,32768,1695850,539648,4963328,1695844,458529,32768,8881152,32768,1695844,1695846,1695845],#[0,2870594,1926656,0,0,1930240,2844393,0,2859597,1553920,897024,602112,602112,897024,1555363,2856350,1920133,897024,360448,131072,131072,360448,897024,1939456,1546240,602112,131072,0,0,131072,606208,1546242,1550336,604160,131072,0,0,131072,608256,1553787,1951321,897024,364544,131072,131072,360448,897247,0,0,1568344,897024,613376,608256,897024,1546240,0,0,0,1953278,1550336,1546240,1946533,2860688,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[9],#[],#[],#[],#[],#[7,14],#[5,15],#[4,8,16],#[17],#[6,9,18],#[19],#[4,5,10,20],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,9,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,9,21],#[4,8,16,32]],#[]⟩
def freeChairs : ℕ := 8970748245256961894
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,2048⟩,⟨1,1,2560⟩),(5,⟨1,1,4096⟩,⟨1,1,(-4096)⟩),(7,⟨1,1,12288⟩,⟨1,1,(-5120)⟩),(8,⟨1,1,(-6656)⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,810⟩,⟨1,1,1034⟩)]
theorem extraOK:∀i s:Cell,chart.extra i s=true:=by
 have normal:∀i:Cell,chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i) s
def physicalChairList0:List Cell:=[1,2,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList1:List Cell:=[3]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[4]
def physicalChairList6:List Cell:=[56]
def physicalChairList7:List Cell:=[57]
def physicalChairList8:List Cell:=[7]
def physicalChairList9:List Cell:=[55]
def physicalChairList10:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList6,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers13,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers21,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.axes 7 exactPhysicalX7 exactPhysicalY7 ((codes.lookup 7).map fun p=>p.1) ((codes.lookup 7).map fun p=>p.2) rfl rfl rfl EasternCensus.covers38,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers44,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers55,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.axes 20 exactPhysicalX20 exactPhysicalY20 ((codes.lookup 20).map fun p=>p.1) ((codes.lookup 20).map fun p=>p.2) rfl rfl rfl EasternCensus.covers73,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137590+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartb79aa77ce6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb79aa77ce6
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChartb79aa77ce6.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137590+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartb79aa77ce6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb79aa77ce6
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h35:q 34=4) (h10:q 9=3) : original q≤550360:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,34,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137590 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartb79aa77ce6
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.MaskCensus
open Finset Invoices ActualAxisWheels ChairTemplates
def physicalMask (k:Sum Cell ℕ) (m:ℕ) : ℕ := match k with
 | .inl t => 2^t.val
 | .inr a => m &&& a
theorem singleChair : ∀ t s:Cell, (2^t.val : ℕ).testBit s.val=decide (s=t) := by decide +kernel
theorem decodesRealChair (c:Sheet)(m:ℕ)(i s:Cell) :
 (physicalMask (key c i) m).testBit s.val=c.quickAllow m i s := by
 rw [←trueChairTest]
 cases k:key c i with
 | inl t=>exact singleChair t s
 | inr a=>simp [physicalMask,allowed,mb,Nat.testBit_and]
def listed (m:ℕ):List Cell:=(List.finRange 64).filter (fun s=>m.testBit s.val)
structure Menu where
 mask:ℕ
 seats:List Cell
 checked:seats=listed mask
def zero:Menu:=⟨0,[],by decide +kernel⟩
def atLabel (a:Array Menu)(i:Cell):Menu:=a[i.val]?.getD zero
theorem physicalList (c:Sheet)(m:ℕ)(i:Cell)(a:Menu)(h:a.mask=physicalMask (key c i) m):
 a.seats=allOriginalSeats c m i := by
 rw [a.checked,h]
 have e:(fun s : Cell=>(physicalMask (key c i) m).testBit s.val)=c.quickAllow m i := funext (decodesRealChair c m i)
 simp only [listed,allOriginalSeats,e]
theorem wholeTable(c:Sheet)(m:ℕ)(a:Array Menu)(h:∀i:Cell,(atLabel a i).mask=physicalMask (key c i) m)
 (i:Cell):(atLabel a i).seats=allOriginalSeats c m i:=physicalList c m i (atLabel a i) (h i)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.MaskCensus

end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.TinyCentroids
/-- For at most three free owners the only nontrivial intermediate layer has
fifteen physical coordinate sums. The last-layer target is the required floor
minus the real quadratic tax, not a numerically guessed distance. -/
def price (n:ℕ)(rows:Table)(middle:Array ℤ)(r sh target:ℤ)(j z:ℕ):ℤ:=
 if j=0 then 0 else if j=1 then get rows 0 z else if j=n then target-tax r sh z else look middle z
def honest (rows:Table)(n:ℕ)(middle:Array ℤ)(r sh target large:ℤ):Prop:=
 (n=2 ∨ n=3) ∧
 (∀j:Fin (n+1),∀z:Fin (7*j.val+1),price n rows middle r sh target j.val z.val≤large) ∧
 (∀j:Fin n,∀z:Fin (7*j.val+1),∀k:Fin 8,
   price n rows middle r sh target (j.val+1) (z.val+k.val)≤
   price n rows middle r sh target j.val z.val+get rows j.val k.val)
instance(rows:Table)(n:ℕ)(mid:Array ℤ)(r sh target large:ℤ):Decidable (honest rows n mid r sh target large):=by unfold honest;infer_instance
theorem sound (rows:Table)(n:ℕ)(mid:Array ℤ)(r sh target large:ℤ)
 (good:honest rows n mid r sh target large):finalCheck n r sh target large rows=true:=by
 obtain ⟨len,cap,steps⟩:=good
 apply ordinaryFinalCheckOfPotentials rows large 1 n (price n rows mid r sh target) r sh target (by decide)
 · simp [price]
 · intro j hj z hz
   simpa only [one_mul] using cap ⟨j,by omega⟩ ⟨z,by change z < 7*j+1; omega⟩
 · intro j hj z hz k
   simpa only [one_mul] using steps ⟨j,hj⟩ ⟨z,by change z < 7*j+1; omega⟩ k
 · intro z hz
   have h0:n≠0:=by omega
   have h1:n≠1:=by omega
   simp only [price,h0,h1,if_false,if_true,one_mul]
   omega
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.TinyCentroids

end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.ExplicitOriginalPrefix
/-- Each prefix is provided explicitly, but both adjacent entries are checked against
each actual original eight-coordinate row; no cumulative prices are trusted. -/
def pot (offset:Array ℤ)(a:ℤ)(j z:ℕ):ℤ:=look offset j+a*(z:ℤ)
def test(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Prop:=
  0<d ∧ look v 0≤0 ∧
  (∀j:Fin (n+1),look v j.val+max 0 (a*((7*j.val:ℕ):ℤ))≤d*large) ∧
  (∀j:Fin n,∀c:Fin 8,look v (j.val+1)+a*(c.val:ℤ)≤look v j.val+d*get rows j.val c.val) ∧
  (∀z:Fin (7*n+1),d*floor≤d*tax rate shift z.val+pot v a n z.val)
instance(rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ):Decidable (test rows n d a rate shift floor large v):=by unfold test;infer_instance
theorem sound (rows:Table)(n:ℕ)(d a rate shift floor large:ℤ)(v:Array ℤ)
 (ok:test rows n d a rate shift floor large v):finalCheck n rate shift floor large rows=true:=by
 obtain ⟨hd,h0,hmax,hstep,hend⟩:=ok
 apply ordinaryFinalCheckOfPotentials rows large d n (pot v a) rate shift floor hd
 · simpa only [pot,Nat.cast_zero,mul_zero,add_zero] using h0
 · intro j hj z hz
   have base:=hmax ⟨j,by omega⟩
   have bound:a*(z:ℤ) ≤ max 0 (a*((7*j:ℕ):ℤ)):=by
    rcases le_total 0 a with ha|ha
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) ha) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)) (le_max_left _ _)
   dsimp only at base
   unfold pot
   linarith only [base,bound]
 · intro j hj z _ c
   have step:=hstep ⟨j,hj⟩ c
   dsimp only at step
   simp only [pot,Nat.cast_add,mul_add]
   linarith
 · intro z hz
   exact hend ⟨z,by omega⟩
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.SelfPaid.RationalMinorant.ExplicitOriginalPrefix

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.PrefixBooks
open Finset Invoices SharedBank FastPhysicalAxes ActualAxisWheels BoundBooks
open RealPhysicalAxis8.SelfPaid.RationalMinorant
inductive Law where
 | ordinary (w:Option Wheel)
 | straight (den slope:ℤ)(offsets:Array ℤ)
 | tiny (mid:Array ℤ)
def bill (v:AxisPrices)(f:Frame)(r:ℤ)(l:Law):Bool:=match l with
 | .ordinary w=>numericalOnly v f r w
 | .straight d a b=>decide (shiftPaid v f ∧ ExplicitOriginalPrefix.test v.rows v.p.unpinned.size d a r v.shift v.floor v.large b)
 | .tiny mid=>decide (shiftPaid v f ∧ TinyCentroids.honest v.rows v.p.unpinned.size mid r v.shift v.floor v.large)
theorem trueBill (v:AxisPrices)(f:Frame)(r:ℤ)(l:Law)(h:bill v f r l=true):v.numerics f r:=by
 cases l with
 | ordinary w=>exact numericalTrue v f r w h
 | straight d a b=>
  obtain ⟨hs,hp⟩:=of_decide_eq_true h
  exact ⟨hs,ExplicitOriginalPrefix.sound _ _ _ _ _ _ _ _ _ hp⟩
 | tiny mid=>
  obtain ⟨hs,hp⟩:=of_decide_eq_true h
  exact ⟨hs,TinyCentroids.sound _ _ _ _ _ _ _ hp⟩
def axes (d:ℕ)(x y:AxisPrices)(u v:Law)(dx:x.a=false)(dy:y.a=true)(both:y.p=x.p)
 (original:x.p.truth (ownerFrame x.p) d) : PaidFamily where
 divisorNumber:=d
 tariff:=.axes x y
 bill:=fun f _ r _=>(decide (∀j∈range x.p.pinned.size,x.p.frozen j∈f.pinned) && bill x f r u) && bill y f r v
 sound:=by
  intro f m r seats h
  obtain ⟨l,yr⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨inc,xr⟩:=Bool.and_eq_true_iff.mp l
  have one:=sameOwners x.p d f original (of_decide_eq_true inc)
  have two:y.p.truth f d:=both.symm ▸ one
  exact decide_eq_true ⟨dx,dy,one,trueBill x f r u xr,two,trueBill y f r v yr⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.PrefixBooks

end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m0:MaskCensus.Menu:=⟨6809020417676672636,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m1:MaskCensus.Menu:=⟨2147483648,[31],by decide +kernel⟩
def m2:MaskCensus.Menu:=⟨140737488355328,[47],by decide +kernel⟩
def m3:MaskCensus.Menu:=⟨2305843009213693952,[61],by decide +kernel⟩
def m4:MaskCensus.Menu:=⟨281474976710656,[48],by decide +kernel⟩
def m5:MaskCensus.Menu:=⟨9223372036854775808,[63],by decide +kernel⟩
def m6:MaskCensus.Menu:=⟨4294967296,[32],by decide +kernel⟩
def m7:MaskCensus.Menu:=⟨72057594037927936,[56],by decide +kernel⟩
def m8:MaskCensus.Menu:=⟨36028797018963968,[55],by decide +kernel⟩
def m9:MaskCensus.Menu:=⟨256,[8],by decide +kernel⟩
def m10:MaskCensus.Menu:=⟨128,[7],by decide +kernel⟩
def m11:MaskCensus.Menu:=⟨2,[1],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m12:MaskCensus.Menu:=⟨1,[0],by decide +kernel⟩
def m13:MaskCensus.Menu:=⟨6809020421971639916,[2,3,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m14:MaskCensus.Menu:=⟨16,[4],by decide +kernel⟩
def m15:MaskCensus.Menu:=⟨6809020421971639924,[2,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m16:MaskCensus.Menu:=⟨8,[3],by decide +kernel⟩
def m17:MaskCensus.Menu:=⟨6809020421969280636,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m18:MaskCensus.Menu:=⟨2097152,[21],by decide +kernel⟩
def m19:MaskCensus.Menu:=⟨262144,[18],by decide +kernel⟩
def m20:MaskCensus.Menu:=⟨6809020417674313316,[2,5,6,9,10,11,12,13,14,15,16,17,19,20,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m21:MaskCensus.Menu:=⟨6809020421971377788,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m22:MaskCensus.Menu:=⟨6809020417676410468,[2,5,6,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m23:MaskCensus.Menu:=⟨6809020147093732988,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m36:MaskCensus.Menu:=⟨549755813888,[39],by decide +kernel⟩
def m37:MaskCensus.Menu:=⟨6809020424119123580,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m38:MaskCensus.Menu:=⟨6809019872215826044,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m39:MaskCensus.Menu:=⟨9114862883576938108,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m40:MaskCensus.Menu:=⟨6809019874363244156,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m41:MaskCensus.Menu:=⟨65536,[16],by decide +kernel⟩
def m42:MaskCensus.Menu:=⟨9114863433332751996,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m43:MaskCensus.Menu:=⟨6809020424119058044,[2,3,4,5,6,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,62],by decide +kernel⟩
def m44:MaskCensus.Menu:=⟨9114863433332817532,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,57,58,59,60,61,62],by decide +kernel⟩
def m45:MaskCensus.Menu:=⟨9006777042275925628,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m46:MaskCensus.Menu:=⟨144115188075855872,[57],by decide +kernel⟩
def m47:MaskCensus.Menu:=⟨9150892230351781500,[2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m84:MaskCensus.Menu:=⟨9150892230351781438,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
def m85:MaskCensus.Menu:=⟨9006777042275925630,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m86:MaskCensus.Menu:=⟨4539206211924393534,[1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m87:MaskCensus.Menu:=⟨4611686018427387904,[62],by decide +kernel⟩
def m88:MaskCensus.Menu:=⟨4539206211924360830,[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m89:MaskCensus.Menu:=⟨32768,[15],by decide +kernel⟩
def m90:MaskCensus.Menu:=⟨4539206211924393598,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m91:MaskCensus.Menu:=⟨4539206211924360766,[1,2,3,4,5,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m92:MaskCensus.Menu:=⟨9150892230351781502,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61,62],by decide +kernel⟩
def m93:MaskCensus.Menu:=⟨4395091023848537660,[2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61],by decide +kernel⟩
def m94:MaskCensus.Menu:=⟨9006777037980925566,[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m95:MaskCensus.Menu:=⟨9006777042275892854,[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m96:MaskCensus.Menu:=⟨9006777042259115646,[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m97:MaskCensus.Menu:=⟨9006777042275892862,[1,2,3,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m98:MaskCensus.Menu:=⟨9006777037964148342,[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m99:MaskCensus.Menu:=⟨8970748245256961902,[1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m100:MaskCensus.Menu:=⟨8970748245256961894,[1,2,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m101:MaskCensus.Menu:=⟨8970748245256929134,[1,2,3,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m102:MaskCensus.Menu:=⟨8970748245256929126,[1,2,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m103:MaskCensus.Menu:=⟨8970748245256961910,[1,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m104:MaskCensus.Menu:=⟨8970748245256929142,[1,2,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m105:MaskCensus.Menu:=⟨4359062226829541246,[1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61],by decide +kernel⟩
def m106:MaskCensus.Menu:=⟨4359062226829541222,[1,2,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61],by decide +kernel⟩
def m107:MaskCensus.Menu:=⟨8970748245256929150,[1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart43c25f2ed3
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[140,100,60,20,(-20),(-60),(-100),(-140)]),(-83),792,2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[0,0,0,0,0,0,0,0]),(-103),512,2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-62),0,2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-56),(-7168),2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner29
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[(-35),(-25),(-15),(-5),5,15,25,35]),(-68),60,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[1925,1375,825,275,(-275),(-825),(-1375),(-1925)]),(-48),2200,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[31709,30520,28472,27283,31429,19091,30520,15855],#[0,(-1189),(-3237),(-4426),37763,(-12618),(-13807),(-15855)],#[1189,0,2048,0,(-5285),(-11429),(-21669),(-36005)]],(-6),28472,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[4176,2128,0,(-2048),2128,0,(-2048),(-4176)],#[(-440928),(-442976),(-445104),(-440928),(-442976),(-445104),(-447152),(-449280)],#[(-866904),(-869032),(-864936),(-862888),(-864936),(-871080),(-873208),(-862968)]],(-26),(-1318312),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner38
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 6 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-37),(-35328),2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 6 #[14385,10275,6165,2055,(-2055),(-6165),(-10275),(-14385)]),(-39),5646,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[10283,7345,4407,1469,(-1469),(-4407),(-7345),(-10283)]),(-30),(-2938),2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[19404,13860,8316,2772,(-2772),(-8316),(-13860),(-19404)]),(-14),37360,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-14),(-10),(-6),(-2),2,6,10,14]),(-35),1520,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-210),(-150),(-90),(-30),30,90,150,210]),(-49),1716,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner58
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[6853,2757,(-1339),6104,10200,44517,4096,0],#[(-1339),(-5435),(-7443),0,330277,0,(-4096),(-8192)],#[(-5435),(-7443),(-11539),(-4096),0,(-4096),(-8192),(-12288)]],(-26),(-9531),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[349456,351514,355610,351514,352613,356709,352613,340325],#[(-332093),(-336189),(-348477),(-330994),(-343282),(-347378),(-343282),(-340325)],#[(-213004),(-208908),(-206850),(-201256),(-186510),(-201256),(-209848),(-222136)]],(-14),(-204773),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[44416,25984,19840,4126,0,35665,(-43313),(-56400)],#[116736,110592,92160,216893,270151,0,453887,(-122880)]],(-2),142720,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-116736),(-22598),6129,(-24576),(-6144),0,1318,(-4826)],#[(-604939),(-603621),(-585189),(-389679),60236,(-263223),(-168121),9816]],(-12),(-603621),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[10207,(-3190),(-7413),(-15605),(-7413),0,(-8192),2294],#[(-476179),(-456393),(-476179),(-468766),(-402431),(-468766),(-472988),(-481180)]],(-14),(-476179),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[14478,16384,8192,0,8192,16384,19787,27979],#[(-25343),(-17151),(-13748),(-5556),2636,(-5556),(-13748),0]],(-14),2636,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[131072,155648,163840,239876,229376,237568,262144,270336],#[(-131072),(-106496),(-98304),(-57344),(-32768),(-24576),0,8192],#[(-98304),(-73728),(-65536),(-24576),0,8192,32768,40960]],(-28),180224,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[54317,47134,38942,30750,22558,15375,7183,0],#[54317,47134,38942,31759,89702,15375,7183,0],#[(-377341),(-384524),(-392716),(-338020),(-392716),(-416283),(-424475),(-431658)]],(-14),(-323024),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[85,65,(-20),0,0,(-20),(-105),(-125)],#[56705,105,125,2028,105,20,0,20],#[519421,519335,519355,534840,519335,519250,519230,534640]],(-21),523431,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[50481,50481,50461,50481,50481,50461,50535,50481],#[(-54557),(-54557),(-54577),(-54557),(-52634),(-54577),(-54502),0],#[1818,60,0,20,20,0,20,20]],(-21),0,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[12288,36864,61440,107720,73728,61440,36864,0],#[(-93459),(-68883),(-44307),80856,90197,0,(-68883),(-75249)]],(-7),(-18195),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[0,36864,61440,144347,174244,98304,86016,61440],#[0,36864,61440,73728,249114,61440,36864,61440]],(-21),136704,2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[(-4208),(-4408),(-4408),(-4408),(-4408),(-4408),(-4408),(-4608)],#[31949,0,0,5934,14096,(-200),(-200),31469],#[0,0,0,0,4146,0,(-200),(-200)]],(-21),0,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[0,40,0,0,0,0,0,25895],#[1798,0,0,0,0,0,0,0]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[13637,38213,38213,38213,38213,13637,(-35515),(-72030)],#[0,0,0,105115,24576,0,(-49152),(-85701)]],(-7),41285,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-63693),(-24576),0,24576,24576,0,7502,(-24506)],#[(-673471),(-625199),(-600623),(-499340),(-495838),(-581899),(-649705),(-625129)]],(-19),(-622057),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[2473,200,29771,(-7338),825,10240,0,2543],#[(-10200),0,(-17897),(-8482),(-320),(-10560),(-7857),(-10130)]],(-14),(-7658),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[386360,385256,414787,378927,378378,388618,378378,388618],#[(-29264),(-19024),(-29264),(-16976),(-19573),(-29813),(-25903),(-27006)]],(-14),359353,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-663619),(-634967),(-663619),(-661571),(-661571),(-663619),(-630871),(-359586)],#[608343,641091,663819,661571,661571,663714,641091,719865]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[1787050,1509511,1476763,1482907,1482907,1480859,1513607,1536135],#[(-59372),(-26624),0,(-6144),(-6144),0,(-22528),(-55276)]],(-14),1476763,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[64872,20076,135,3832,11984,0,19826,40306],#[0,20480,40306,28322,81141,40171,20230,(-250)]],(-14),40306,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[36504,19326,0,(-20480),0,1648,22128,42608],#[(-20480),0,20480,22128,42608,22128,2802,(-5245)]],(-14),22128,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[367539,371595,395417,355680,363842,376130,363842,367609],#[(-3766),0,(-12288),0,8162,(-4126),(-7752),(-3696)]],(-14),363842,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[(-4306),(-11739),25985,(-11739),(-12288),0,(-12288),0],#[(-13787),(-1499),(-13787),(-1499),0,(-14336),(-2048),(-9481)]],(-14),(-13787),2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[187048,168356,132222,150654,154795,150499,168931,187363],#[(-36709),(-18277),155,(-4141),0,18432,0,(-36134)]],(-14),150654,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[2215,(-13239),(-31671),(-36141),(-36750),(-18318),(-18432),0],#[(-18318),114,0,173046,17823,13353,(-5079),(-20533)]],(-14),(-18318),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[1027544,825411,796739,772163,772163,800835,829507,823983],#[(-23147),(-28672),0,28672,28672,6239,(-24576),(-23627)]],(-14),800835,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-5405),(-4096),(-28672),(-57344),(-57344),(-28672),0,(-7203)],#[7203,0,28672,57344,57344,28672,4096,5405]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[54442,30815,95,(-30625),(-30625),4191,34911,53962],#[(-53962),(-34911),105,30625,30625,0,(-30815),(-54442)]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[795336,772069,741349,710629,710629,745445,776165,793538],#[480453,497826,532642,563362,563362,532642,501922,478655]],(-14),1273991,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[(-345095),(-359239),(-375623),(-356302),(-416818),(-433202),(-447346),(-463730)],#[46912,30528,16384,0,22228,(-41195),(-57579),(-71723)]],(-14),(-416818),2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-37411),(-21027),(-6883),0,16384,32768,46912,63296],#[(-30528),(-14144),0,16384,74028,39651,53795,70179]],(-14),32768,2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140348,250900,156480,510696,207885,518525,393240,964697,164884,3118080,155668,664586,849884,1222318,206109,964701,174300,964700,964699,964696,964696,4887552,448729,964696,964697,964699,964695,6974464,964696,964702,462768,303843,2124800,6773760,32768,410444,445360,4849664,32768,5152768,32768,964699,964705,964696,32768,7275520,207885,964702,964695,1016306,32768,978184,532337,4963328,506636,438292,32768,8881152,32768,964695,978181,964702],#[0,2872535,1932669,1541506,0,1938265,2863466,0,2874571,1545560,895156,602092,602092,895156,1548921,0,1920879,895196,360428,131072,131072,360428,895156,1942790,1543183,602092,131072,0,0,131072,606188,1541385,1547289,602092,131072,0,0,131072,606188,1549547,1928213,894996,360456,131072,131072,360428,895051,0,0,1545955,894956,610298,606188,894956,1541064,0,0,0,1932739,1541574,1541025,1938334,2858288,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[7],#[4,8],#[3,9],#[5,10],#[],#[],#[],#[7,14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,7,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[],#[],#[],#[19],#[3],#[],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[7],#[5,10,25],#[3,17],#[4,26],#[],#[3,6,9,18,27],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,7,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256929134
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,(-40)⟩,⟨1,1,0⟩),(4,⟨1,1,0⟩,⟨1,1,2048⟩),(5,⟨1,1,10⟩,⟨1,1,(-550)⟩),(7,⟨1,1,12288⟩,⟨1,1,(-4110)⟩),(8,⟨1,1,(-2938)⟩,⟨1,1,(-5544)⟩),(9,⟨1,1,4⟩,⟨1,1,60⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m101,m101,m101,m101,m101,m101,m101,m101,m101,m102,m101,m2,m101,m101,m101,m101,m101,m101,m101,m101,m101,m101,m101,m4,m101,m101,m101,m101,m101,m5,m101,m101,m101,m101,m14,m7,m101,m101,m101,m89,m101,m46,m101,m101,m101,m101,m101,m10,m101,m101,m101,m101,m101,m101,m101,m8,m101,m101,m101,m12,m101,m101,m101,m101]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
PrefixBooks.axes 3 exactPhysicalX3 exactPhysicalY3 (.straight 1 (-40) #[0,140,280,420,560,700,840,980,1120,1260,1400,1540,1680,1820,1960]) (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 exactPhysicalX4 exactPhysicalY4 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 exactPhysicalX5 exactPhysicalY5 (.straight 1 10 #[0,(-35),(-70),(-105),(-140),(-175),(-210),(-245),(-280)]) (.straight 1 (-550) #[0,1925,3850,5775,7700,9625,11550,13475,15400]) rfl rfl rfl EasternCensus.covers29,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[31709,30520,28472,27283,25235,19091,17902,15854,14665,12617,6473,5284,3236,2048,0]) (.tiny #[(-436752),(-438800),(-440928),(-442976),(-445104),(-447152),(-442976),(-445104),(-447152),(-449280),(-451328),(-447152),(-449280),(-451328),(-453456)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 exactPhysicalX7 exactPhysicalY7 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040),(-258048)]) (.straight 1 (-4110) #[0,14385,28770,43155,57540,71925,86310]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 (-2938) #[0,10283,20566,30849,41132]) (.straight 1 (-5544) #[0,19404,38808,58212,77616]) rfl rfl rfl EasternCensus.covers46,
PrefixBooks.axes 9 exactPhysicalX9 exactPhysicalY9 (.straight 1 4 #[0,(-14),(-28),(-42),(-56),(-70),(-84)]) (.straight 1 60 #[0,(-210),(-420),(-630),(-840),(-1050),(-1260)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.tiny #[5514,1418,(-2678),(-6774),(-8782),(-1339),2757,(-1339),(-5435),(-9531),(-2088),2008,0,(-4096),(-8192)]) (.tiny #[17363,13267,979,3037,6174,2078,4136,8232,4136,(-8152),9331,(-2957),(-7053),(-2957),0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 exactPhysicalX15 exactPhysicalY15 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[0,24576,32768,57344,65536,106496,131072,139264,163840,172032,212992,237568,245760,270336,278528]) (.tiny #[108634,101451,93259,85067,76875,69692,61500,54317,46125,37933,29741,22558,14366,7183,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.tiny #[56790,190,170,85,105,105,85,0,(-20),0,0,(-85),(-105),(-125),(-105)]) (.tiny #[(-4076),(-4076),(-4096),(-4096),(-4116),(-4096),(-4096),(-4116),(-4096),(-4096),(-4116),(-4042),(-4096),(-4021),50481]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.tiny #[27741,(-4208),(-4408),(-4408),(-4408),(-4408),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4808),(-4808),26861]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137614+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart43c25f2ed3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart43c25f2ed3
open Finset Invoices ActualAxisWheels ChairTemplates
theorem salaryRowChecks : ∀j:Fin 8,((List.finRange 8).all fun k=>payEveryListedChair chart actualChairs (tile j k))=true:=by intro j; fin_cases j <;> decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart43c25f2ed3
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart43c25f2ed3
open Finset Invoices ActualAxisWheels ChairTemplates
theorem actualDivisorChecks : ∀j:Fin 8,((List.finRange 4).all fun k=>let d:=divisor j k;let e:=BoundBooks.get boundFamilies d;decide (e.divisorNumber=d) && e.bill chart.frame freeChairs (chart.rate d) actualChairs)=true:=by intro j; fin_cases j <;> decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart43c25f2ed3
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart43c25f2ed3
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart43c25f2ed3.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   exact Bool.and_eq_true_iff.mpr ⟨salaryRowChecks j,actualDivisorChecks j⟩
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137614+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart43c25f2ed3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart43c25f2ed3
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h35:q 34=4) (h40:q 39=15) (omit10:q 9≠3 ∧ q 9≠4) : original q≤550456:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137614 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart43c25f2ed3
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7967a409f2
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,34,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,4,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
abbrev donors2:Donors:=EasternCensus.owner0
def exactPhysicalX2:AxisPrices:=⟨donors2,false,(Array.replicate 24 #[(-1218),(-870),(-522),(-174),174,522,870,1218]),(-148),(-3480),2^60⟩
def exactPhysicalY2:AxisPrices:=⟨donors2,true,(Array.replicate 24 #[(-245),(-175),(-105),(-35),35,105,175,245]),(-166),(-70),2^60⟩
def bank2:Tariff:=.axes exactPhysicalX2 exactPhysicalY2
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[224,160,96,32,(-32),(-96),(-160),(-224)]),(-83),960,2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[1197,855,513,171,(-171),(-513),(-855),(-1197)]),(-103),(-514),2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner13
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 10 #[(-1218),(-870),(-522),(-174),174,522,870,1218]),(-64),(-1044),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 10 #[(-1876),(-1340),(-804),(-268),268,804,1340,1876]),(-70),0,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner28
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 9 #[2702,1930,1158,386,(-386),(-1158),(-1930),(-2702)]),(-70),(-2702),2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 9 #[5803,4145,2487,829,(-829),(-2487),(-4145),(-5803)]),(-62),829,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[14336,12288,10240,8192,6372,0,(-2048),1269],#[17163,15115,13067,11019,8971,2827,779,(-1269)],#[8192,6144,4096,2048,0,(-6144),(-16384),(-30720)]],(-6),33547,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[(-2048),(-6740),(-8788),(-7729),(-6670),(-8718),(-7678),(-9726)],#[2048,0,(-4692),(-3633),(-2574),(-4622),(-6670),(-11362)],#[(-153118),(-152078),(-150030),0,(-150030),(-154057),(-156105),(-160796)]],(-26),(-172159),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner38
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 6 #[(-43008),(-30720),(-18432),(-6144),6144,18432,30720,43008]),(-37),(-35328),2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 6 #[9604,6860,4116,1372,(-1372),(-4116),(-6860),(-9604)]),(-39),4280,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[14840,10600,6360,2120,(-2120),(-6360),(-10600),(-14840)]),(-32),6216,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),14336,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-1862),(-1330),(-798),(-266),266,798,1330,1862]),(-49),3132,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner57
def exactPhysicalX10:AxisPrices:=⟨donors10,false,(Array.replicate 4 #[3885,2775,1665,555,(-555),(-1665),(-2775),(-3885)]),(-28),0,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,(Array.replicate 4 #[42,30,18,6,(-6),(-18),(-30),(-42)]),(-28),0,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
abbrev donors11:Donors:=EasternCensus.owner62
def exactPhysicalX11:AxisPrices:=⟨donors11,false,(Array.replicate 5 #[2065,1475,885,295,(-295),(-885),(-1475),(-2065)]),(-35),2265,2^60⟩
def exactPhysicalY11:AxisPrices:=⟨donors11,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-35),2560,2^60⟩
def bank11:Tariff:=.axes exactPhysicalX11 exactPhysicalY11
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
abbrev donors13:Donors:=EasternCensus.owner63
def exactPhysicalX13:AxisPrices:=⟨donors13,false,(Array.replicate 4 #[2065,1475,885,295,(-295),(-885),(-1475),(-2065)]),(-28),0,2^60⟩
def exactPhysicalY13:AxisPrices:=⟨donors13,true,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-28),0,2^60⟩
def bank13:Tariff:=.axes exactPhysicalX13 exactPhysicalY13
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[135265,116833,98401,73728,43008,0,(-55296),(-122880)],#[(-587877),(-612550),(-630982),(-528150),(-481230),(-486022),(-778438),(-846022)]],(-2),(-489573),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-222868),(-179860),(-96800),(-130708),0,(-106132),(-99988),(-106132)],#[(-178984),(-172840),(-154408),0,553857,(-62248),(-56104),399336]],(-12),(-278972),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[14877,234,(-4295),(-9687),(-10385),(-2193),0,9971],#[(-8192),0,2193,77886,77187,4295,(-234),(-8426)]],(-14),0,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[9385,3391,(-3332),(-11524),(-10422),(-2230),0,13803],#[(-10422),(-2230),0,8192,9294,1102,(-5621),(-11615)]],(-14),(-2230),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-24576),0,8192,32768,40960,44504,69080,77272],#[(-24576),0,8192,32768,40960,44504,69080,77272],#[(-57344),(-32768),(-24576),0,90112,11736,36312,44504]],(-28),97200,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[34032,25840,8192,0,(-17648),(-25840),(-43488),(-61136)],#[156303,148111,130463,122271,161504,86975,78783,61136],#[0,(-8192),(-25840),(-34032),5201,(-69328),(-77520),(-95167)]],(-14),95167,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-282904),(-283550),(-284675),(-284611),(-284675),(-286157),(-285847),(-286738)],#[284842,284421,283296,283360,282940,282061,281169,332753],#[20015,0,(-590),(-590),2470,(-2361),(-2717),9143]],(-21),(-1),2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[289,0,289,289,289,0,289,289],#[289,0,(-289),0,0,0,(-289),0],#[15364,0,0,289,289,0,0,12706]],(-21),4096,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-96071),(-71495),(-53118),(-4760),0,(-29354),(-77694),(-114558)],#[(-21627),(-3250),21326,33614,33614,21326,(-3250),0]],(-7),(-60921),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-61440),(-24576),0,12288,12288,0,(-12288),(-36864)],#[(-36864),0,24576,36864,167304,24576,0,(-12288)]],(-21),1536,2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[221895,0,0,0,0,(-2318),(-2318),(-4777)],#[0,(-36688),(-36688),(-28284),(-25636),(-41465),(-41465),(-25220)],#[5539,8355,0,0,0,0,(-4777),(-4777)]],(-21),(-36857),2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[220198,557,0,0,0,(-1046),(-2093),(-2650)],#[3696,2650,2650,2650,13702,1046,0,19862],#[3627,557,557,557,0,(-1046),(-2093),(-2093)]],(-21),5165,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[(-17230),0,32768,92837,97022,32768,0,(-17243)],#[0,49152,81920,238705,247130,172331,64677,31909]],(-21),83109,2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-783436),(-701317),(-777784),(-745016),(-728632),(-728632),(-745016),(-777784)],#[(-81920),(-32768),0,16384,16384,0,(-32768),0]],(-21),(-759352),2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-330978),(-306402),(-288192),(-288192),(-297420),(-321996),(-371148),(-427310)],#[40170,30942,49152,73728,146968,49152,0,(-56162)]],(-7),(-254178),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-41122),12753,27712,52288,54475,27712,0,(-24576)],#[(-173672),(-124520),(-99944),0,(-124520),(-149096),(-176808),(-152232)]],(-19),(-121448),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[71991,71423,64194,53954,56845,95808,56845,62923],#[(-5367),0,(-10240),0,2891,(-7349),(-14578),(-15146)]],(-14),56845,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[5890,(-4350),1504,(-8736),(-10240),0,(-10240),0],#[(-4350),5890,(-4350),5890,4385,(-5855),0,(-10240)]],(-14),(-4351),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-47728),(-25200),(-45126),(-43078),(-43078),(-45056),(-22528),256057],#[0,22528,45056,43078,43078,48620,25200,95436]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[(-290496),(-267968),(-290496),(-288517),(-288448),(-290496),(-267968),(-290496)],#[352162,267968,290496,288448,288517,290856,267968,343972]],(-14),0,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[81281,34887,16710,(-3770),0,20480,37310,75928],#[(-61559),(-41079),(-24250),3400,0,(-20480),(-38656),(-59136)]],(-14),(-3770),2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[34697,15267,0,(-15589),(-14830),5650,23619,68664],#[(-491248),(-470768),(-452799),(-432319),(-431559),(-447148),(-462416),(-481845)]],(-14),(-447149),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[9067,4791,(-3239),(-15527),(-12288),0,(-12288),0],#[4791,17079,4791,17427,20318,8030,0,(-4277)]],(-14),4790,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[49423,36682,40876,28588,27619,39907,31593,43881],#[(-7199),5089,(-3225),9063,8895,(-4193),0,(-12288)]],(-14),36682,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[132772,114340,59044,0,55296,100441,118873,137305],#[(-222941),(-204509),(-159364),0,4760,(-104068),10193,(-218408)]],(-14),(-85636),2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[92160,73728,55296,0,35479,31530,49962,121637],#[(-18432),0,18432,31530,49962,31530,(-23766),(-42198)]],(-14),49962,2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[28672,0,(-21951),(-43100),(-42752),(-23186),5486,(-7862)],#[7862,(-5486),23186,42752,43100,21951,0,(-28672)]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-509),0,(-21419),(-43657),(-46470),(-21059),2116,(-8351)],#[8351,(-2116),21059,46470,43657,21419,0,509]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[171200,(-13831),(-33170),(-69984),(-69636),(-41879),(-9419),0],#[0,11159,41879,69636,69984,39264,13831,(-14237)]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[182429,0,(-26280),(-56710),(-56640),(-25920),2116,16225],#[120455,134565,162601,193321,193391,162961,136681,105961]],(-14),136680,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[29637,13253,0,16384,0,(-26086),(-39339),(-55723)],#[55723,39339,26086,67187,(-16384),0,(-13253),(-29637)]],(-14),0,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-98164),(-81780),(-68293),6771,(-29870),(-13486),0,16384],#[(-114548),(-98164),(-84677),(-9613),(-46254),(-29870),(-16384),0]],(-14),(-98164),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,115176,140769,247516,158459,479685,207328,512318,391760,607104,165750,3118080,156534,654564,838249,994903,(-128738),1209117,182462,639037,639036,639033,(-188165),4887552,464994,639033,989684,652168,152117,6974464,151857,1468060,460947,639034,2124800,6773760,32768,371564,443539,1960080,32768,5152768,32768,986144,1441755,639034,32768,7275520,207328,639038,442065,1027123,32768,1532265,530589,4963328,504657,448846,32768,8881152,32768,639035,1495240,1288691],#[0,2892683,1942763,1549834,0,1943613,2862920,0,2888441,1553270,899025,602946,603016,897999,1551206,2862814,1941754,899301,361282,131072,131072,360447,897003,1939954,1549669,603503,131136,0,0,131072,605619,1540087,1548136,603851,131072,0,0,131072,606315,1543084,1941348,896751,358966,131072,131141,358677,896811,0,0,1557482,895987,610172,607428,896557,1535461,0,0,0,1934442,1539073,1538174,1935293,2856834,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[2],#[3],#[2,4],#[5],#[2,3,6],#[7],#[2,4,8],#[3,9],#[2,5,10],#[11],#[],#[13],#[2,7,14],#[3,5,15],#[2,4,8,16],#[17],#[2,3,6,9,18],#[19],#[2,4,5,10,20],#[3,7,21],#[2,11,22],#[23],#[],#[5,25],#[2,13,26],#[3,9,27],#[2,4,7,14,28],#[29],#[],#[31],#[2,4,8,16,32],#[3,11],#[2,17],#[],#[],#[],#[2,19],#[3,13],#[2,4,5,8,10,20],#[],#[],#[],#[2,4,11,22],#[3,5,9,15],#[2,23],#[],#[],#[7],#[2,5,10,25],#[3,17],#[2,4,13,26],#[],#[2,3,6,9,18,27],#[5,11],#[],#[3,19],#[2,29],#[],#[],#[],#[2,31],#[3,7,9,21],#[2,4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518847,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256961902
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(2,⟨1,1,348⟩,⟨1,1,70⟩),(3,⟨1,1,(-64)⟩,⟨1,1,(-342)⟩),(4,⟨1,1,348⟩,⟨1,1,536⟩),(5,⟨1,1,(-772)⟩,⟨1,1,(-1658)⟩),(7,⟨1,1,12288⟩,⟨1,1,(-2744)⟩),(8,⟨1,1,(-4240)⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,0⟩,⟨1,1,532⟩),(10,⟨1,1,(-1110)⟩,⟨1,1,(-12)⟩),(11,⟨1,1,(-590)⟩,⟨1,1,0⟩),(13,⟨1,1,(-590)⟩,⟨1,1,0⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → (i=39 → s≠15) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have blocked39:∀s:Cell,s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9 h39
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9 eq39) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m99,m99,m99,m99,m99,m99,m99,m99,m99,m100,m99,m2,m99,m99,m99,m99,m99,m99,m99,m99,m99,m99,m99,m4,m99,m99,m99,m99,m99,m5,m99,m99,m99,m99,m14,m7,m99,m99,m99,m101,m99,m46,m99,m99,m99,m99,m99,m10,m99,m99,m99,m99,m99,m99,m99,m8,m99,m99,m99,m12,m99,m99,m99,m99]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
PrefixBooks.axes 2 exactPhysicalX2 exactPhysicalY2 (.straight 1 348 #[0,(-1218),(-2436),(-3654),(-4872),(-6090),(-7308),(-8526),(-9744),(-10962),(-12180),(-13398),(-14616),(-15834),(-17052),(-18270),(-19488),(-20706),(-21924),(-23142),(-24360),(-25578),(-26796),(-28014),(-29232)]) (.straight 1 70 #[0,(-245),(-490),(-735),(-980),(-1225),(-1470),(-1715),(-1960),(-2205),(-2450),(-2695),(-2940),(-3185),(-3430),(-3675),(-3920),(-4165),(-4410),(-4655),(-4900),(-5145),(-5390),(-5635),(-5880)]) rfl rfl rfl EasternCensus.covers0,
PrefixBooks.axes 3 exactPhysicalX3 exactPhysicalY3 (.straight 1 (-64) #[0,224,448,672,896,1120,1344,1568,1792,2016,2240,2464,2688,2912,3136]) (.straight 1 (-342) #[0,1197,2394,3591,4788,5985,7182,8379,9576,10773,11970,13167,14364,15561,16758]) rfl rfl rfl EasternCensus.covers4,
PrefixBooks.axes 4 exactPhysicalX4 exactPhysicalY4 (.straight 1 348 #[0,(-1218),(-2436),(-3654),(-4872),(-6090),(-7308),(-8526),(-9744),(-10962),(-12180)]) (.straight 1 536 #[0,(-1876),(-3752),(-5628),(-7504),(-9380),(-11256),(-13132),(-15008),(-16884),(-18760)]) rfl rfl rfl EasternCensus.covers13,
PrefixBooks.axes 5 exactPhysicalX5 exactPhysicalY5 (.straight 1 (-772) #[0,2702,5404,8106,10808,13510,16212,18914,21616,24318]) (.straight 1 (-1658) #[0,5803,11606,17409,23212,29015,34818,40621,46424,52227]) rfl rfl rfl EasternCensus.covers28,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[31499,29451,27403,25355,23307,17163,15115,13067,11019,8971,2827,779,(-1269),(-3317),0]) (.tiny #[0,(-4692),(-6740),(-11432),(-13480),(-12421),(-11362),(-13410),(-18102),(-20150),(-19091),(-18032),(-20080),(-19040),(-21088)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 exactPhysicalX7 exactPhysicalY7 (.straight 1 12288 #[0,(-43008),(-86016),(-129024),(-172032),(-215040),(-258048)]) (.straight 1 (-2744) #[0,9604,19208,28812,38416,48020,57624]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 (-4240) #[0,14840,29680,44520,59360,74200]) (.straight 1 (-4096) #[0,14336,28672,43008,57344,71680]) rfl rfl rfl EasternCensus.covers44,
PrefixBooks.axes 9 exactPhysicalX9 exactPhysicalY9 (.straight 1 0 #[0,0,0,0,0,0,0]) (.straight 1 532 #[0,(-1862),(-3724),(-5586),(-7448),(-9310),(-11172)]) rfl rfl rfl EasternCensus.covers50,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.straight 1 (-1110) #[0,3885,7770,11655,15540]) (.straight 1 (-12) #[0,42,84,126,168]) rfl rfl rfl EasternCensus.covers57,
PrefixBooks.axes 11 exactPhysicalX11 exactPhysicalY11 (.straight 1 (-590) #[0,2065,4130,6195,8260,10325]) (.straight 1 0 #[0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers62,
BoundBooks.ordinary 12 bank12,
PrefixBooks.axes 13 exactPhysicalX13 exactPhysicalY13 (.straight 1 (-590) #[0,2065,4130,6195,8260]) (.straight 1 0 #[0,0,0,0,0]) rfl rfl rfl EasternCensus.covers63,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 exactPhysicalX15 exactPhysicalY15 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[(-49152),(-24576),(-16384),8192,16384,19928,44504,52696,77272,85464,89008,113584,121776,146352,154544]) (.tiny #[190335,182143,164495,156303,138655,121007,112815,95167,86975,69327,61135,43487,25839,17647,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.tiny #[1938,1292,167,(-254),(-1379),(-1315),(-1736),(-2861),(-3506),(-3442),(-4096),(-4988),(-4678),(-5569),46015]) (.tiny #[578,289,0,(-289),0,0,0,(-289),0,0,0,(-289),0,0,289]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.tiny #[221895,0,(-36688),(-36688),(-36688),(-36688),(-41465),(-41465),(-41465),(-41465),(-43783),(-43783),(-46242),(-46242),(-29997)]) (.tiny #[223894,4253,3207,2650,2650,2650,1603,557,0,0,0,(-1047),(-2093),(-2650),17212]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 exactPhysicalX20 exactPhysicalY20 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137604+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart7967a409f2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart7967a409f2
open Finset Invoices ActualAxisWheels ChairTemplates
theorem salaryRowChecks : ∀j:Fin 8,((List.finRange 8).all fun k=>payEveryListedChair chart actualChairs (tile j k))=true:=by intro j; fin_cases j <;> decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart7967a409f2
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart7967a409f2
open Finset Invoices ActualAxisWheels ChairTemplates
theorem actualDivisorChecks : ∀j:Fin 8,((List.finRange 4).all fun k=>let d:=divisor j k;let e:=BoundBooks.get boundFamilies d;decide (e.divisorNumber=d) && e.bill chart.frame freeChairs (chart.rate d) actualChairs)=true:=by intro j; fin_cases j <;> decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.ActualChart7967a409f2
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7967a409f2
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h35:q 34=4) (omit10:q 9≠3 ∧ q 9≠4) (omit40:q 39≠15) : original q≤550416:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,34,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10) (fun hi=>by subst i; exact omit40)
 have chairsOK : chart.frame.matches freeChairs:=by decide +kernel
 have menuOK : decide chart.exactMenu=true:=by decide +kernel
 have goalOK : chart.total<chart.scale*(4*(137604+1)):=by decide +kernel
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=
  BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j)
   (ChairTemplates.full _ _ _ _ _ (Bool.and_eq_true_iff.mpr ⟨salaryRowChecks j,actualDivisorChecks j⟩))
 have allSeats(i:Cell):q i∈actualChairs i:=by
  rw [smallerActualSeatCertificate]
  exact actuallyPermitted chart freeChairs chairsOK q f h i
 exact actualBothBound chart freeChairs actualChairs 137604 q all chairsOK menuOK (by decide) goalOK f h allSeats
end OriginalBoard8.Tariffs.ActualChart7967a409f2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7abc11c0cf
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{9,11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,3,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
abbrev donors4:Donors:=EasternCensus.owner13
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 10 #[(-3584),(-2560),(-1536),(-512),512,1536,2560,3584]),(-64),(-3072),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 10 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),0,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
def bank5:Tariff:=.parity
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[8192,2048,0,2048,0,0,0,8192],#[(-8192),(-6144),(-8192),(-10240),32768,(-10240),(-16384),(-47104)],#[0,2048,0,(-2048),(-8192),(-14336),(-24576),(-38912)]],(-6),(-6144),2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[83214,81166,77225,79196,81166,79118,81089,89165],#[(-83214),(-81244),(-83292),(-81321),(-79350),(-81398),(-83446),(-87388)],#[(-708202),(-706232),(-704184),(-702136),(-702136),(-704184),(-710328),(-712376)]],(-26),(-714502),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-32),6144,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[22183,15845,9507,3169,(-3169),(-9507),(-15845),(-22183)]),(-28),19941,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
def bank9:Tariff:=.parity
abbrev donors10:Donors:=EasternCensus.owner55
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[0,(-4096),0,20480,47104,36864,32768,28672],#[(-28672),(-32768),(-28672),(-8192),4096,8192,4096,0],#[(-28672),(-32768),(-36864),(-16384),(-4096),0,4096,0]],(-28),0,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[(-212808),(-216904),(-216557),(-218605),(-224749),(-230545),(-234641),(-242485)],#[17736,9892,13988,9892,4096,0,(-7844),(-11940)],#[17736,13640,7844,11940,7844,0,(-4096),(-8192)]],(-22),(-220653),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[435113,425482,419338,400906,370186,327178,420362,435113],#[(-295936),(-302080),(-311711),(-183711),(-123295),(-93599),0,(-526751)]],(-2),129546,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[25600,(-63903),(-33183),(-8453),(-8607),0,6144,27455],#[(-70047),(-61440),(-55296),568513,196801,0,(-6144),495790]],(-12),(-63903),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[8192,0,(-8192),6337,6337,14529,12674,19475],#[(-4753),0,(-1855),86209,86209,20866,12674,4482]],(-14),12674,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[13138,21330,13138,155,0,8192,6801,14993],#[(-350904),(-342712),(-344103),(-269022),(-269177),(-344257),(-357241),(-349049)]],(-14),(-335911),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-122880),(-98304),(-90112),(-55315),(-52243),(-32768),(-8192),0],#[122880,147456,166931,180224,236544,212992,276480,245760],#[(-90112),(-65536),(-46061),53267,(-8192),0,24576,32768]],(-28),155648,2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[234873,226681,213060,204868,191246,177625,222701,155812],#[0,(-8192),(-21813),(-30005),(-43626),(-57247),(-65439),(-74655)],#[74655,66463,52842,44650,31029,17408,9216,0]],(-14),230467,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[0,12288,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[678410,678410,678410,678410,678410,678410,678410,682660]],(-21),682506,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-728586),(-716298),(-728586),(-728586),(-728586),(-728586),(-728586),(-728586)],#[744970,744970,744970,744970,744970,744970,744970,812360],#[(-20480),(-20480),(-20480),0,(-20480),(-20480),(-20480),5951]],(-21),0,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-49152),(-24576),0,55296,12288,0,(-24576),(-61440)],#[(-61440),(-36864),(-12288),0,0,(-12288),(-36864),(-73728)]],(-7),(-47616),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-121180),(-84316),(-59740),(-47452),0,(-55644),(-67932),(-92508)],#[(-61440),(-24576),0,162140,12288,0,(-24576),(-32768)]],(-21),(-78684),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[922634,922634,922634,922634,922634,922634,922634,922634],#[0,0,0,0,0,0,0,28827],#[0,0,0,0,0,0,0,0]],(-21),927242,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608)],#[40960,0,0,12288,0,0,0,42815],#[0,0,0,0,0,0,0,1855]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[(-81920),(-32768),0,16384,16384,0,(-32768),(-79022)],#[(-256348),(-207196),(-174428),9216,0,(-174428),(-207196),(-253450)]],(-21),(-235018),2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-81920),(-32768),0,16384,56996,0,(-16384),(-40322)],#[(-41598),7554,40322,246030,255961,40322,16384,0]],(-21),18432,2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-65691),(-5101),8037,24576,24576,0,(-49152),(-31377)],#[(-65691),(-49152),0,95058,24576,0,(-49152),(-122880)]],(-7),(-38043),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-32420),5101,29677,29677,29522,4946,0,(-24576)],#[(-45017),0,24576,186561,0,(-4946),(-29522),(-29677)]],(-19),3072,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[(-12481),(-22721),0,(-31106),(-31106),0,(-22721),(-12481)],#[0,10240,8385,19649,18625,42177,10240,1372]],(-14),(-12481),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[560012,553482,576203,541541,541387,551627,551627,561867],#[(-1855),8385,8385,18625,18471,8231,6530,0]],(-14),560012,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-8192),14336,(-8192),0,0,(-8192),20480,(-8192)],#[75776,(-14336),8192,0,0,8192,(-14336),75776]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[51200,28672,0,8192,8192,0,22528,317247],#[(-45056),(-22528),0,(-8192),(-8192),0,(-22528),(-51200)]],(-14),0,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[83775,34816,14336,0,(-6144),14336,34816,83775],#[(-20480),0,20480,47104,34816,20480,0,(-20480)]],(-14),34816,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[47104,0,(-20480),(-36516),(-36671),(-20480),0,48959],#[(-57151),(-36671),(-16191),0,(-155),(-16191),(-36671),(-29368)]],(-14),(-36671),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[0,(-2048),(-2048),(-14336),(-12288),30913,(-12288),0],#[83978,96266,83978,96266,98314,86026,86026,83978]],(-14),83978,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[12133,1700,34661,0,(-155),12133,1700,13988],#[(-12288),0,(-10433),7323,5120,(-10588),0,(-10433)]],(-14),1700,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[265738,247306,236216,254648,254648,280074,298506,316938],#[(-51200),(-32768),(-7342),11090,11090,29522,18432,0]],(-14),265738,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[43858,25426,6994,(-18277),(-36864),(-18432),0,45713],#[0,18432,36864,55296,204993,18277,(-6994),(-25426)]],(-14),18432,2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[0,(-28672),(-57344),(-73728),(-73728),(-45056),(-28672),0],#[0,28672,45056,73728,73728,57344,28672,0]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-18239),0,(-28672),(-45056),(-45056),(-28672),0,(-16384)],#[(-28672),(-45056),(-16384),0,0,(-16384),(-45056),(-26817)]],(-14),(-45056),2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[(-595272),(-603464),(-628040),(-658760),(-658760),(-634184),(-603464),(-595272)],#[595272,603464,634184,658760,658760,628040,603464,595272]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[0,(-6337),(-37057),(-61633),(-61633),(-30913),(-6337),1855],#[(-1855),6337,30913,61633,61633,37057,6337,0]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[46061,29677,(-19),0,16384,0,(-16384),(-46080)],#[46080,29696,0,(-16384),0,19,(-16365),(-46061)]],(-14),0,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-479899),(-463515),(-453777),(-374407),(-356651),(-399486),(-389748),(-373364)],#[(-80413),(-64029),(-54291),25078,(-16384),0,9738,26122]],(-14),(-453777),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,255488,155648,559374,183296,512167,391168,2150400,164864,3118080,155648,1101323,847892,1101325,(-572938),1101322,1101322,1101323,954561,1101322,145408,4887552,440320,597861,1101323,1084864,122880,6974464,(-441865),1101324,460800,1101322,572416,6773760,32768,408576,443392,1718132,32768,5152768,32768,1006467,1101325,307200,32768,7275520,183296,1101323,1101322,1101323,32768,1101325,521216,4963328,495616,438272,32768,8881152,32768,1101321,1557546,1362492],#[0,2885435,1935166,0,1552384,1941156,2855913,0,2890401,1554239,897024,602112,602112,897024,1557503,2872297,1931264,897024,360448,131072,131072,360448,897024,1947454,1552384,602112,131072,0,0,131072,602112,1554239,1552384,602112,131072,0,0,131072,602112,1554239,1968128,897024,360448,131072,131072,360448,897024,0,0,1577809,897024,602112,602112,897024,1552384,0,0,0,1958234,1552539,1552384,1950390,2865148,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551599,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256961910
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,1024⟩,⟨1,1,2048⟩),(8,⟨1,1,(-4096)⟩,⟨1,1,(-6338)⟩)]
theorem extraOK:∀i s:Cell,(i=34 → s≠4) → chart.extra i s=true:=by
 have blocked34:∀s:Cell,s≠4 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h34
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m103,m103,m103,m103,m103,m103,m103,m103,m103,m16,m103,m2,m103,m103,m103,m103,m103,m103,m103,m103,m103,m103,m103,m4,m103,m103,m103,m103,m103,m5,m103,m103,m103,m103,m100,m7,m103,m103,m103,m103,m103,m46,m103,m103,m103,m103,m103,m10,m103,m103,m103,m103,m103,m103,m103,m8,m103,m103,m103,m12,m103,m103,m103,m103]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 exactPhysicalX4 exactPhysicalY4 (.straight 1 1024 #[0,(-3584),(-7168),(-10752),(-14336),(-17920),(-21504),(-25088),(-28672),(-32256),(-35840)]) (.straight 1 2048 #[0,(-7168),(-14336),(-21504),(-28672),(-35840),(-43008),(-50176),(-57344),(-64512),(-71680)]) rfl rfl rfl EasternCensus.covers13,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[0,(-6144),(-8192),(-6144),(-8192),(-10240),(-8192),(-38912),(-45056),(-47104),(-45056),(-47104),(-47104),(-47104),(-38912)]) (.tiny #[0,(-2048),(-5989),(-4019),(-6067),(-4096),(-2126),(-4174),(-6222),(-10163),(-8192),(-6222),(-8270),(-6299),1777]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 (-4096) #[0,14336,28672,43008,57344,71680]) (.straight 1 (-6338) #[0,22183,44366,66549,88732,110915]) rfl rfl rfl EasternCensus.covers44,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.tiny #[(-28672),(-32768),(-36864),(-32768),(-28672),(-8192),4096,0,(-4096),0,20480,32768,36864,32768,28672]) (.tiny #[(-195072),(-202916),(-207012),(-206665),(-208713),(-214857),(-220653),(-224749),(-232593),(-228497),(-232593),(-238389),(-242485),(-250329),(-254425)]) rfl rfl rfl EasternCensus.covers55,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 exactPhysicalX15 exactPhysicalY15 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[0,24576,32768,57344,70637,90112,114688,122880,147456,155648,180224,193517,212992,237568,245760]) (.tiny #[234873,226681,213060,204868,191246,177625,169433,155812,147620,133999,120378,112186,98565,90373,81157]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.straight 1 0 #[0,0,0,678410]) (.straight 1 0 #[0,(-728586),16384,(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.straight 1 0 #[0,922634,922634,922634]) (.straight 1 0 #[0,(-4608),(-4608),(-4608)]) rfl rfl rfl EasternCensus.covers72,
PrefixBooks.axes 20 exactPhysicalX20 exactPhysicalY20 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers73,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137609+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart7abc11c0cf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7abc11c0cf
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart7abc11c0cf.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137609+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart7abc11c0cf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart7abc11c0cf
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h10:q 9=3) (omit35:q 34≠4) : original q≤550436:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({9,11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h10
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137609 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart7abc11c0cf
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartba021d01bc
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,34,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,3,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[(-1141),(-815),(-489),(-163),163,489,815,1141]),(-62),(-163),2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-9044),(-6460),(-3876),(-1292),1292,3876,6460,9044]),(-56),(-9580),2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner29
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[0,0,0,0,0,0,0,0]),(-68),0,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[7084,5060,3036,1012,(-1012),(-3036),(-5060),(-7084)]),(-50),6072,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[23757,22118,20070,18432,22528,17384,0,11059],#[0,11059,(-3686),24776,(-7373),(-9011),(-11059),0],#[38093,36454,38502,36454,30720,102139,14336,0]],(-6),56524,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[8099,1185,(-4959),9508,(-5325),(-3550),(-1775),0],#[0,1775,3550,5325,3184,4959,6734,(-8099)],#[0,6144,8192,6144,3184,1136,(-5008),5232]],(-26),(-9874),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
abbrev donors7:Donors:=EasternCensus.owner38
def exactPhysicalX7:AxisPrices:=⟨donors7,false,(Array.replicate 6 #[(-22890),(-16350),(-9810),(-3270),3270,9810,16350,22890]),(-37),(-18084),2^60⟩
def exactPhysicalY7:AxisPrices:=⟨donors7,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-41),1536,2^60⟩
def bank7:Tariff:=.axes exactPhysicalX7 exactPhysicalY7
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-30),(-4096),2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[26026,18590,11154,3718,(-3718),(-11154),(-18590),(-26026)]),(-14),48712,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
def bank9:Tariff:=.parity
abbrev donors10:Donors:=EasternCensus.owner58
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[1745,(-826),(-3398),1047,5143,2572,0,(-4096)],#[(-3398),698,448663,2572,0,(-2572),(-5143),(-9239)],#[(-826),(-1873),(-5969),(-1524),2572,0,(-2572),(-6668)]],(-26),(-10066),2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[80754,87341,99629,87341,85653,124923,85653,73365],#[(-65976),(-78264),(-90552),(-43169),(-79952),(-92240),(-79952),(-73365)],#[7389,13975,18071,57417,18071,16384,12288,0]],(-14),6585,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[73728,55296,49152,35677,0,(-43008),(-98304),(-165888)],#[(-108099),(-114243),(-132675),0,(-181827),46662,164773,(-347715)]],(-2),(-52803),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[497433,503577,497433,619903,480898,499330,505474,499330],#[(-644742),(-626310),(-620166),0,(-374734),(-642845),(-636701),(-642845)]],(-12),(-139268),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[13999,5807,2223,(-5969),570,8192,0,13999],#[(-79651),(-71459),(-79651),(-72029),(-11881),(-73681),0,(-85457)]],(-14),(-71459),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[374006,378056,374786,366594,365151,373343,383001,391193],#[(-33780),(-24122),(-15930),62406,(-9181),(-17373),(-20643),0]],(-14),357413,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-24576),0,8192,32768,40960,49152,73728,81920],#[(-188416),(-163840),(-155648),(-115223),(-122880),(-114688),(-90112),(-81920)],#[(-65536),(-40960),(-32768),(-8192),0,8192,32768,40960]],(-28),(-65536),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[239717,238204,230012,233654,220307,244558,210603,202411],#[(-165104),(-166617),(-174809),(-183001),(-191193),(-192706),(-200898),(-202411)],#[37306,35793,27601,35793,27601,9705,1513,0]],(-14),74612,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[57207,0,0,0,326,0,0,0],#[0,0,0,0,0,0,0,16247]],(-21),4096,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[(-4096),8588,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096)],#[0,0,0,0,0,0,0,57207],#[24346,0,0,0,0,0,0,16247]],(-21),0,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-75075),(-14355),(-13635),(-1347),(-1347),0,(-38211),(-75075)],#[(-210788),(-173924),(-149348),(-137060),(-137060),(-149348),0,(-210788)]],(-7),(-210599),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-73728),(-36864),(-12288),0,43539,(-6817),(-19105),(-43681)],#[(-30047),6817,31393,43681,205407,31393,6817,0]],(-21),1536,2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[0,(-198),(-396),(-198),0,(-396),5946,(-396)],#[32631,0,198,6074,12614,0,0,32631],#[198,198,198,198,4294,198,0,198]],(-21),4410,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[1031784,1031784,1031586,1031784,1031784,1031586,1031586,1031388],#[198,0,0,3468,0,0,(-198),26557],#[8099,198,198,3468,0,0,0,0]],(-21),1036194,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-24576),0,0,8483,8483,(-16093),(-65245),(-70353)],#[(-8483),0,0,87517,87517,0,(-49152),(-122880)]],(-7),3072,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-70202),(-21050),3526,28102,28102,24576,0,(-24576)],#[(-24436),0,24576,184180,0,(-24576),(-28102),(-3526)]],(-19),3072,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[(-11878),(-22118),2686,(-35046),(-30950),0,(-25003),(-14763)],#[(-7354),2886,(-1408),8832,15046,2688,0,(-10240)]],(-14),(-22118),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[18339,8099,3665,(-6575),(-12928),30217,0,10240],#[214926,225166,227854,238396,231740,221500,217067,206827]],(-14),225165,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-915874),(-893346),(-915874),(-924392),(-924066),(-915874),(-893346),(-915874)],#[915874,893346,926440,924066,924392,915874,893346,975129]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[2374,24902,2374,0,0,8192,43404,8192],#[50970,(-38912),0,(-8192),(-8192),0,(-33094),42871]],(-14),(-8192),2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[806341,785861,767405,773390,779929,767405,785861,806341],#[0,20480,38935,82467,82467,38935,20480,0]],(-14),806340,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[33571,13091,0,9452,8009,6074,26554,47034],#[0,20480,40960,39025,37582,47034,33943,13463]],(-14),47034,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[12288,4992,36061,0,6214,35302,4992,7994],#[4294,7296,(-4992),6074,12288,0,7296,0]],(-14),12288,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[614518,614332,644642,604011,596249,608537,596249,608537],#[(-4527),7761,(-4527),7761,0,(-12288),(-10321),(-10508)]],(-14),604010,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[18432,0,18432,0,6540,(-198),18234,36666],#[(-18234),198,18630,11892,18432,0,18432,0]],(-14),18432,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[(-23366),(-4934),(-23366),(-33199),(-36666),(-36864),(-18432),0],#[(-215291),(-196859),(-178427),0,(-182093),(-191926),(-210358),(-191926)]],(-14),(-215292),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[(-1911),0,(-26554),(-49082),(-48756),(-22528),6144,34816],#[(-34816),(-6144),22528,48756,49082,26554,0,1911]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[1065119,1067356,1040802,1018274,1018274,1044502,1073174,1057020],#[10336,(-5818),22854,49082,49082,26554,0,2237]],(-14),1067356,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[0,(-22665),(-47566),(-78286),(-77961),(-47241),(-16521),0],#[(-47566),(-31046),0,30394,30720,0,(-24902),(-47566)]],(-14),(-47567),2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[188186,0,(-24902),(-55622),(-55622),(-24902),5818,14240],#[(-14240),(-5818),24902,55622,55622,24902,0,(-22339)]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[12835,0,(-16384),0,(-16384),(-40064),(-56448),(-69283)],#[45603,32768,16384,0,(-23680),(-7296),(-23680),(-36515)]],(-14),(-23680),2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[133589,149973,162808,146424,178866,195250,208085,224469],#[(-224469),(-208085),(-195250),(-134264),(-126701),(-162808),(-149973),(-133589)]],(-14),0,2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249939,158684,496381,193106,514317,390772,686739,164864,3118080,155648,1214487,1214487,1214487,151552,1217600,1214486,1214488,944987,555543,(-770466),4887552,1214487,1214488,810750,689625,1214486,6974464,144550,1214487,460404,355956,2124800,6773760,32768,408180,442996,4849664,32768,5152768,32768,1214488,1348445,1214486,32768,7275520,193106,1205269,442996,1019996,32768,1546865,528136,4963328,503747,452142,32768,8881152,32768,460404,1587215,1214488],#[0,2890084,1944356,0,1544452,1944345,2865433,0,2882301,1555238,897420,602508,602508,897420,1557133,0,1930555,900106,360448,131072,131072,360448,897420,1950164,1552550,602508,131072,0,0,131072,608326,1544453,1556646,602834,131072,0,0,131072,608652,1550992,1936525,897420,360448,131072,131072,360448,897420,0,0,1557750,897420,608652,608652,897420,1544254,0,0,0,1942344,1547919,1544452,1942334,2859628,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[5],#[6],#[7],#[4,8],#[],#[5,10],#[],#[],#[],#[7,14],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[7,21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,7,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[7],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[7,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256929142
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,326⟩,⟨1,1,2584⟩),(5,⟨1,1,0⟩,⟨1,1,(-2024)⟩),(7,⟨1,1,6540⟩,⟨1,1,0⟩),(8,⟨1,1,(-4096)⟩,⟨1,1,(-7436)⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m104,m104,m104,m104,m104,m104,m104,m104,m104,m102,m104,m2,m104,m104,m104,m104,m104,m104,m104,m104,m104,m104,m104,m4,m104,m104,m104,m104,m104,m5,m104,m104,m104,m104,m16,m7,m104,m104,m104,m89,m104,m46,m104,m104,m104,m104,m104,m10,m104,m104,m104,m104,m104,m104,m104,m8,m104,m104,m104,m12,m104,m104,m104,m104]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 exactPhysicalX4 exactPhysicalY4 (.straight 1 326 #[0,(-1141),(-2282),(-3423),(-4564),(-5705),(-6846),(-7987),(-9128),(-10269)]) (.straight 1 2584 #[0,(-9044),(-18088),(-27132),(-36176),(-45220),(-54264),(-63308),(-72352),(-81396)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 exactPhysicalX5 exactPhysicalY5 (.straight 1 0 #[0,0,0,0,0,0,0,0,0]) (.straight 1 (-2024) #[0,7084,14168,21252,28336,35420,42504,49588,56672]) rfl rfl rfl EasternCensus.covers29,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[23757,22118,20070,18432,16384,14745,0,11059,(-3686),7373,(-7373),(-9011),(-11059),0,11059]) (.tiny #[8099,1185,(-4959),(-3184),(-5325),(-3550),(-1775),0,(-6914),(-13058),1409,(-13424),(-11649),(-9874),(-8099)]) rfl rfl rfl EasternCensus.covers34,
PrefixBooks.axes 7 exactPhysicalX7 exactPhysicalY7 (.straight 1 6540 #[0,(-22890),(-45780),(-68670),(-91560),(-114450),(-137340)]) (.straight 1 0 #[0,0,0,0,0,0,0]) rfl rfl rfl EasternCensus.covers38,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 (-4096) #[0,14336,28672,43008,57344]) (.straight 1 (-7436) #[0,26026,52052,78078,104104]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.tiny #[(-1653),(-4224),(-6796),(-2700),1745,(-827),(-3398),(-7494),(-10065),(-12637),(-8192),(-4096),(-6668),(-9239),(-13335)]) (.tiny #[14778,2490,(-9798),(-3211),802,(-11486),(-4899),7389,(-4899),(-17187),5701,(-6587),(-18875),(-6587),0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 exactPhysicalX15 exactPhysicalY15 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[(-212992),(-188416),(-180224),(-155648),(-147456),(-139264),(-114688),(-106496),(-81920),(-73728),(-65536),(-40960),(-32768),(-8192),0]) (.tiny #[74613,73100,64908,56716,48524,47011,38819,37306,29114,27601,19409,11218,9705,1513,0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,(-4096),(-4096),(-4096)]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.tiny #[32631,0,(-198),(-396),(-198),0,(-396),(-396),(-396),(-198),(-396),(-396),(-396),(-396),32235]) (.tiny #[1031982,1031784,1031784,1031586,1031586,1031784,1031586,1031586,1031388,1031388,1031586,1031388,1031388,1031190,1057945]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137615+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartba021d01bc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartba021d01bc
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChartba021d01bc.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137615+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartba021d01bc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartba021d01bc
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h40:q 39=15) (h35:q 34=3) (omit10:q 9≠3 ∧ q 9≠4) : original q≤550460:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,34,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h35
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137615 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartba021d01bc
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart91a739d712
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,44,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,62,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
abbrev donors4:Donors:=EasternCensus.owner15
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 9 #[0,0,0,0,0,0,0,0]),(-62),0,2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 9 #[(-20265),(-14475),(-8685),(-2895),2895,8685,14475,20265]),(-56),(-24007),2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner27
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 8 #[3619,2585,1551,517,(-517),(-1551),(-2585),(-3619)]),(-54),1034,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 8 #[9387,6705,4023,1341,(-1341),(-4023),(-6705),(-9387)]),(-44),16092,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[2572,4620,2572,7193,7193,0,(-2048),2572],#[(-2048),0,(-2048),2572,524,(-4620),(-6668),(-2048)],#[(-2048),0,(-2048),70985,(-2048),(-8192),(-18432),(-32768)]],(-6),524,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[11729,4096,2048,4164,0,2048,4096,2048],#[0,(-7633),(-5517),(-5585),(-7633),(-7633),(-9681),(-11729)],#[0,2048,4096,6144,163278,0,(-2048),152]],(-26),(-7633),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[0,0,0,0,0,0,0,0]),(-30),0,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[34482,24630,14778,4926,(-4926),(-14778),(-24630),(-34482)]),(-14),63208,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
def bank9:Tariff:=.parity
abbrev donors10:Donors:=EasternCensus.owner58
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[655554,626193,649001,637322,638356,659406,630044,625948],#[29362,0,21050,403047,12164,33214,9677,(-244)],#[8312,4216,0,4096,75156,12164,8068,10381]],(-26),638112,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[915,12288,16384,12288,12288,16384,12288,0],#[35534,915,(-11373),(-7277),4096,(-11373),0,4096],#[0,11373,15469,15469,19565,15469,11373,(-915)]],(-14),5011,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[20977,4897,(-1247),11565,11565,27319,0,0],#[(-190342),(-196486),(-212566),(-61440),0,(-16083),(-360022),(-427606)]],(-2),(-185445),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[6516,(-11916),(-5772),(-11916),(-14598),0,6144,0],#[(-14598),0,6144,158475,(-2683),272882,(-2683),(-21115)]],(-12),(-8455),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
def bank15:Tariff:=.one ⟨#[29,44,59],7,5⟩ 14
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-114688),(-90112),(-65536),(-301),(-32768),(-24576),0,8192],#[(-122880),(-98304),(-90112),(-65536),(-19003),(-32768),(-8192),0],#[(-190596),(-166020),(-157828),(-133252),(-82747),(-100484),(-75908),(-67716)]],(-28),(-182404),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[6121,8192,0,(-2372),(-6121),(-4050),(-12242),(-20434)],#[0,2071,(-6121),21220,(-12242),(-20434),(-28626),(-26556)],#[0,2071,(-6121),(-14313),(-18062),(-20434),(-28626),(-26556)]],(-14),(-20435),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[0,12288,0,0,0,0,0,0],#[0,0,0,0,0,0,0,54730],#[13770,0,0,0,0,0,0,13770]],(-21),4096,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[885745,885745,885745,885745,885745,885745,885745,885745],#[827343,798705,798705,801387,798705,798705,798705,817661]],(-21),1688546,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[0,34907,59483,71771,86936,59483,34907,0],#[(-59483),(-24576),0,12288,12288,0,(-24576),(-27443)]],(-7),13824,2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-163285),(-114133),(-77269),3591,(-40405),(-40405),(-52693),(-77269)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),12288]],(-21),(-75733),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[(-4491),(-4608),(-4491),(-4491),(-4491),(-4608),(-4608),(-4608)],#[117,0,0,117,12288,0,0,30037],#[0,0,0,0,0,0,(-117),0]],(-21),0,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[(-4608),(-4725),(-4608),(-4608),(-4608),(-4725),(-4725),(-4843)],#[32734,0,0,2800,117,0,0,(-117)],#[14985,235,2800,2800,117,117,0,5304]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-45384),1320,6211,30787,30787,18375,0,(-45384)],#[(-419726),(-372531),(-368131),(-343555),(-257539),(-368131),(-417283),(-419726)]],(-7),(-385867),2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[238901,288053,312629,312629,320258,288053,263477,249274],#[(-10373),38779,63355,159683,157001,24576,0,0]],(-19),315701,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[0,10240,0,524,524,10764,5343,0],#[244400,239057,233635,243875,243875,244400,234160,244400]],(-14),244399,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[0,(-10085),10799,(-11661),(-20134),10799,(-19921),(-9681)],#[0,10240,213,10453,1980,(-8260),404,(-9681)]],(-14),(-9681),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-8192),20480,(-8192),0,0,(-8192),14336,(-8192)],#[0,(-79306),(-56778),(-64970),(-64970),(-56778),(-79306),0]],(-14),(-64970),2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[1096689,1125361,1096689,1104881,1104881,1096689,1125361,1096689],#[1071512,977339,999867,991675,991675,999867,977339,1061831]],(-14),2096556,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[26858,6378,(-10385),0,1034,(-7282),11550,34099],#[(-20480),0,18832,10515,11550,21935,5172,(-15308)]],(-14),11549,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[39911,15115,0,5812,(-12432),8048,28528,49008],#[(-13413),7067,27547,48027,61022,35595,20480,0]],(-14),35595,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[0,(-7391),(-6867),(-19155),(-19155),5722,(-12288),0],#[0,12288,6867,19155,19155,6867,7391,0]],(-14),0,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[21735,9602,2683,(-9605),(-12288),0,(-235),12053],#[(-12053),235,0,18079,9605,(-2683),(-9602),(-21735)]],(-14),0,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[32763,14331,(-23853),0,(-23853),(-5421),13011,34360],#[0,18432,36864,55296,36864,55296,36864,(-1320)]],(-14),31443,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[44076,31845,13413,0,(-18432),0,18432,36864],#[(-196680),(-178248),(-159816),0,(-159816),(-173229),(-191661),(-203892)]],(-14),(-159816),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[0,5578,(-23094),(-39478),(-39478),(-23094),5578,0],#[0,(-5578),23094,39478,39478,23094,(-5578),0]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[1074203,1084967,1056295,1039911,1039911,1068583,1084967,1113639],#[(-39436),(-10764),5620,34292,34292,17908,(-10764),0]],(-14),1074203,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[(-786875),(-805873),(-836593),(-867313),(-867313),(-836593),(-805873),(-628263)],#[786875,805873,836593,867313,867313,836593,805873,786875]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[0,(-13812),(-44532),(-75252),(-75252),(-44532),(-13812),(-9681)],#[(-65570),(-61440),(-30720),0,0,(-30720),(-61440),(-75252)]],(-14),(-75252),2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[96137,79753,61564,79301,32768,16384,0,(-18189)],#[96137,79753,61564,45180,28796,16384,0,(-18189)]],(-14),77948,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-70396),(-52207),(-35823),0,16384,0,18189,34573],#[(-88585),(-70396),(-54012),(-70396),22473,(-18189),0,16384]],(-14),(-54012),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,264331,161105,484876,183296,505771,391168,1242098,164864,3118080,155648,692001,825822,921191,155648,1242098,174080,1292512,1242097,568879,1242097,4887552,438974,596535,845300,1242100,1242097,6974464,(-657893),1328002,460800,1242097,578262,6773760,32768,408576,443392,4849664,32768,5152768,32768,1242097,4319232,1242097,32768,7275520,183296,1191522,1242097,1030926,32768,1651553,534300,4963328,506539,438314,32768,8881152,32768,1242097,1242097,1242097],#[0,2885628,1935356,1544261,1541578,1944680,2868119,0,2883671,1556076,897024,602112,602112,897024,1546240,0,1913223,897024,360565,131072,131072,360448,897024,1963203,1556446,602112,131072,0,0,131072,602112,1546765,1556446,602112,131072,0,0,131072,602112,1546765,1925387,897024,360448,131072,131072,360448,897024,0,0,1554756,897024,602112,602112,897024,1541344,0,0,0,1943910,1544261,1541578,1953234,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[],#[14],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[],#[],#[],#[],#[],#[4,22],#[],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 4359062226829541246
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,0⟩,⟨1,1,5790⟩),(5,⟨1,1,(-1034)⟩,⟨1,1,(-2682)⟩),(8,⟨1,1,0⟩,⟨1,1,(-9852)⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → (i=34 → s≠3 ∧ s≠4) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 34 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → i≠34 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9 h34
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9 eq34) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m105,m105,m105,m105,m105,m105,m105,m105,m105,m106,m105,m2,m105,m105,m105,m105,m105,m105,m105,m105,m105,m105,m105,m4,m105,m105,m105,m105,m105,m5,m105,m105,m105,m105,m106,m7,m105,m105,m105,m89,m105,m46,m105,m105,m87,m105,m105,m10,m105,m105,m105,m105,m105,m105,m105,m8,m105,m105,m105,m12,m105,m105,m105,m105]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
PrefixBooks.axes 4 exactPhysicalX4 exactPhysicalY4 (.straight 1 0 #[0,0,0,0,0,0,0,0,0,0]) (.straight 1 5790 #[0,(-20265),(-40530),(-60795),(-81060),(-101325),(-121590),(-141855),(-162120),(-182385)]) rfl rfl rfl EasternCensus.covers15,
PrefixBooks.axes 5 exactPhysicalX5 exactPhysicalY5 (.straight 1 (-1034) #[0,3619,7238,10857,14476,18095,21714,25333,28952]) (.straight 1 (-2682) #[0,9387,18774,28161,37548,46935,56322,65709,75096]) rfl rfl rfl EasternCensus.covers27,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[524,2572,524,2572,524,(-2048),(-4096),(-2048),(-4096),524,(-4620),(-6668),(-8716),(-4096),524]) (.tiny #[11729,4096,(-3537),(-5585),(-3469),(-7633),(-5585),(-5585),(-7633),(-9681),(-9681),(-11729),(-9681),(-7633),(-9681)]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 0 #[0,0,0,0,0]) (.straight 1 (-9852) #[0,34482,68964,103446,137928]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.tiny #[684916,655554,626193,647243,637322,638356,659406,630044,625948,646998,637078,638112,639721,629800,625704]) (.tiny #[36449,1830,(-10458),(-6362),5011,(-10458),915,5011,915,(-11373),(-7277),915,(-11373),0,4096]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
BoundBooks.ordinary 15 bank15,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[(-237568),(-212992),(-204800),(-180224),(-155648),(-147456),(-122880),(-114688),(-90112),(-81920),(-57344),(-32768),(-24576),0,8192]) (.tiny #[6121,8192,0,(-2372),(-6121),(-14313),(-22505),(-20435),(-28626),(-30998),(-34747),(-32677),(-40868),(-49060),(-46990)]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.straight 1 0 #[0,0,0,0]) (.straight 1 0 #[0,0,885745,1684450]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.tiny #[(-4374),(-4491),(-4608),(-4608),(-4491),(-4491),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),(-4608),25429]) (.tiny #[28126,(-4608),(-4725),(-4725),(-4608),(-4608),(-4725),(-4725),(-4843),(-4843),(-4725),(-4726),(-4843),(-4843),(-4960)]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137617+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart91a739d712
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart91a739d712
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart91a739d712.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137617+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart91a739d712
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart91a739d712
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h40:q 39=15) (h45:q 44=62) (omit10:q 9≠3 ∧ q 9≠4) (omit35:q 34≠3 ∧ q 34≠4) : original q≤550468:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,44,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h45
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10) (fun hi=>by subst i; exact omit35)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137617 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart91a739d712
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4573a1c743
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,39,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,15,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[836096,829440,827392,833536,823125,812715,802304,800085],#[(-836096),(-838144),(-844800),(-846848),(-805888),(-859477),(-869888),(-880299)],#[15360,13312,7168,4608,147456,(-8192),(-18432),(-32768)]],(-6),0,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[4096,2048,0,1536,1536,0,(-2048),(-4096)],#[12288,10240,11776,9728,10240,8192,6144,4096],#[4096,2048,512,2560,156672,0,(-2048),(-4096)]],(-26),6144,2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner46
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 4 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-30),(-4096),2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 4 #[25088,17920,10752,3584,(-3584),(-10752),(-17920),(-25088)]),(-14),47104,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
def bank9:Tariff:=.parity
abbrev donors10:Donors:=EasternCensus.owner58
def exactPhysicalX10:AxisPrices:=⟨donors10,false,#[#[(-1536),0,4608,512,512,4096,2560,0],#[0,1536,3072,512,2048,2560,2560,(-1536)],#[0,(-1536),2048,6144,2048,2560,4096,0]],(-26),1024,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,#[#[(-2048),(-512),0,(-2048),(-1536),0,(-4096),(-2560)],#[16896,12800,512,2048,3584,512,1024,2560],#[(-2048),2048,0,10240,10240,0,(-4096),(-16384)]],(-14),(-1536),2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[632832,626688,620544,602112,608256,528384,620544,405504],#[(-100352),(-106496),(-112640),0,61440,(-204800),277504,(-327680)]],(-2),526336,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[24576,6144,(-24576),0,0,6144,12288,24576],#[(-36864),(-30720),(-24576),137216,0,258048,(-24576),(-55296)]],(-12),(-24576),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[487424,479232,487424,479232,479232,487424,487424,487424],#[(-8192),(-8192),(-8192),63488,63488,(-8192),0,(-8192)]],(-14),479232,2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[0,1024,0,(-8192),(-8192),0,(-8192),0],#[(-121856),(-113664),(-121856),(-113664),(-113664),(-121856),(-122880),(-121856)]],(-14),(-121856),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-32768),(-8192),0,62976,67072,73728,98304,106496],#[(-116736),(-92160),(-83968),0,53248,(-10240),14336,22528],#[(-139264),(-114688),(-106496),(-43520),(-40960),(-32768),(-8192),0]],(-28),(-10240),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[312320,309760,301568,293376,290816,282624,274432,362496],#[(-322048),(-324608),(-332800),(-340992),(-343552),(-351744),(-359936),(-362496)],#[10752,8192,0,8192,0,(-18944),(-27136),(-29696)]],(-14),(-39424),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[1016832,1016832,1016832,1016832,1016832,1016832,1016832,1082368],#[24576,0,0,0,0,0,0,24576]],(-21),1020928,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[0,12288,0,0,0,0,0,65536],#[0,(-65536),(-65536),(-65536),(-65536),(-65536),(-65536),0],#[888832,864256,864256,864256,864256,864256,864256,888832]],(-21),802816,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[11776,36864,61440,114688,73728,61440,36864,0],#[(-25088),0,24576,161280,36864,24576,0,(-36864)]],(-7),50176,2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-73728),(-36864),(-12288),40960,0,(-8704),(-20992),(-45568)],#[(-73728),(-36864),(-12288),154112,0,(-12288),(-36864),(-45568)]],(-21),(-44032),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[927744,927744,927744,927744,940032,927744,927744,968704],#[0,0,0,0,0,0,0,0]],(-21),932352,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[28672,28672,28672,28672,28672,28672,28672,28672],#[(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),0],#[812032,812032,812032,812032,812032,812032,812032,812032]],(-21),816640,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
def bank20:Tariff:=.one ⟨#[39,59],(-12),0⟩ 19
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[24576,49152,49152,73728,73728,117248,0,(-73728)],#[(-49152),(-24576),(-24576),0,67584,(-24576),80896,(-89600)]],(-7),27648,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[228352,277504,302080,326656,326656,320512,295936,277504],#[10240,24576,49152,141312,141312,6144,0,24576]],(-19),329728,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[19456,10240,10240,0,0,10240,9216,19456],#[325632,335872,334848,345088,345088,334848,334848,325632]],(-14),345088,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[0,(-10240),14336,(-19456),(-19456),(-9216),(-10240),0],#[(-19456),(-9216),(-10240),0,0,(-10240),(-9216),(-19456)]],(-14),(-19456),2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-22528),0,(-22528),(-14336),(-14336),(-22528),0,(-22528)],#[1076224,986112,1008640,1000448,1000448,1008640,986112,1076224]],(-14),986112,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[1176576,1199104,1176576,1184768,1184768,1176576,1199104,1176576],#[67584,(-22528),0,(-8192),(-8192),0,(-22528),0]],(-14),1176576,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[53248,0,(-20480),(-40960),(-8192),(-20480),0,20480],#[(-67584),(-47104),(-26624),0,4096,(-26624),(-47104),(-67584)]],(-14),(-47104),2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[922624,887808,881664,861184,861184,881664,902144,922624],#[(-61440),(-40960),(-20480),0,0,(-20480),(-26624),(-47104)]],(-14),861184,2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[12288,13312,11776,0,0,45056,9216,12288],#[297984,301056,297984,312320,310272,298496,296960,297984]],(-14),310272,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[0,(-12288),19456,(-12288),(-12288),0,(-12288),0],#[(-12288),0,(-12288),2048,2048,(-12288),0,(-12288)]],(-14),(-12288),2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[505856,487424,468992,487424,468992,481280,499712,523264],#[(-36864),(-18432),0,12288,(-6144),12288,(-6144),(-24576)]],(-14),481280,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[0,18432,0,(-18432),(-18432),0,5120,17408],#[0,12288,17408,35840,35840,17408,(-1024),17408]],(-14),17408,2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[258048,45056,16384,0,0,28672,45056,258048],#[(-73728),(-45056),(-28672),0,0,(-16384),(-45056),(-28672)]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[1094656,1111040,1082368,1065984,1065984,1082368,1111040,1094656],#[(-12288),(-28672),0,16384,16384,0,(-28672),(-12288)]],(-14),1082368,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[69632,61440,30720,0,0,30720,61440,69632],#[(-38912),(-30720),0,30720,30720,0,(-30720),(-38912)]],(-14),30720,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[0,(-8192),(-38912),(-69632),(-69632),(-38912),(-8192),0],#[(-8192),0,30720,61440,61440,30720,0,(-8192)]],(-14),(-8192),2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[49664,33280,16384,0,(-49152),(-44544),(-60928),(-77824)],#[127488,111104,94208,98816,82432,33280,16896,0]],(-14),49664,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-16384),0,0,78848,56832,40448,40448,74240],#[(-100352),(-83968),(-83968),(-100352),(-59904),(-43520),(-43520),(-9728)]],(-14),(-43520),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,1307648,183296,522752,391168,596480,164864,3118080,155648,1312768,1307648,1307648,155648,464384,211968,1307648,1307648,572416,1307648,4887552,1307648,598016,1307648,1305600,1307648,6974464,215040,1003520,460800,1307648,572416,6773760,32768,1307648,443392,4849664,32768,5152768,32768,1307648,1307648,1307648,32768,7275520,183296,1052672,1307648,1307648,32768,1844736,521216,4963328,1307648,380928,32768,8881152,32768,466944,1586176,1307648],#[0,2897920,1947648,1552384,1552384,1947648,2880512,0,2908160,1553408,897024,602112,602112,897024,1553408,0,1947648,897024,360448,131072,131072,360448,897024,1947648,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,1552384,1948160,897024,360448,131072,131072,360448,897024,0,0,1565696,897024,602112,602112,897024,1552384,0,0,0,1947648,1552384,1552384,1947648,2832896,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[10],#[],#[],#[],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[],#[],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,13835058055282163711,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256929150
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-4096)⟩,⟨1,1,(-7168)⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → (i=34 → s≠3 ∧ s≠4) → (i=44 → s≠62) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 34 s=true:=by decide +kernel
 have blocked44:∀s:Cell,s≠62 → chart.extra 44 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → i≠34 → i≠44 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9 h34 h44
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq44:i=44
 · subst i; exact blocked44 s (h44 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9 eq34 eq44) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m107,m107,m107,m107,m107,m107,m107,m107,m107,m102,m107,m2,m107,m107,m107,m107,m107,m107,m107,m107,m107,m107,m107,m4,m107,m107,m107,m107,m107,m5,m107,m107,m107,m107,m102,m7,m107,m107,m107,m89,m107,m46,m107,m107,m105,m107,m107,m10,m107,m107,m107,m107,m107,m107,m107,m8,m107,m107,m107,m12,m107,m107,m107,m107]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
PrefixBooks.axes 6 exactPhysicalX6 exactPhysicalY6 (.tiny #[0,(-6656),(-8704),(-15360),(-17408),(-23381),(-33792),(-44203),(-50859),(-52907),(-46763),(-57174),(-67584),(-77995),(-80214)]) (.tiny #[16384,14336,12288,10240,11776,9728,10240,8192,6144,4096,5632,5632,4096,2048,0]) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
PrefixBooks.axes 8 exactPhysicalX8 exactPhysicalY8 (.straight 1 (-4096) #[0,14336,28672,43008,57344]) (.straight 1 (-7168) #[0,25088,50176,75264,100352]) rfl rfl rfl EasternCensus.covers46,
BoundBooks.ordinary 9 bank9,
PrefixBooks.axes 10 exactPhysicalX10 exactPhysicalY10 (.tiny #[(-1536),0,1536,(-1024),512,1024,1024,(-3072),(-1536),3072,(-1024),(-1024),2560,1024,(-1536)]) (.tiny #[14848,10752,(-1536),0,512,(-1536),(-1024),512,(-3584),(-2048),(-512),(-3584),(-3072),(-1536),0]) rfl rfl rfl EasternCensus.covers58,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
PrefixBooks.axes 14 exactPhysicalX14 exactPhysicalY14 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers65,
PrefixBooks.axes 15 exactPhysicalX15 exactPhysicalY15 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers67,
PrefixBooks.axes 16 exactPhysicalX16 exactPhysicalY16 (.tiny #[(-149504),(-124928),(-116736),(-92160),(-83968),(-43008),(-18432),(-10240),14336,22528,63488,88064,96256,120832,129024]) (.tiny #[(-9728),(-12288),(-20480),(-28672),(-31232),(-39424),(-47616),(-50176),(-58368),(-66560),(-69120),(-77312),(-85504),(-88064),0]) rfl rfl rfl EasternCensus.covers68,
PrefixBooks.axes 17 exactPhysicalX17 exactPhysicalY17 (.straight 1 0 #[0,0,1016832,1016832]) (.straight 1 0 #[0,0,(-65536),798720]) rfl rfl rfl EasternCensus.covers70,
PrefixBooks.axes 18 exactPhysicalX18 exactPhysicalY18 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers71,
PrefixBooks.axes 19 exactPhysicalX19 exactPhysicalY19 (.straight 1 0 #[0,0,927744,927744]) (.straight 1 0 #[0,28672,0,812032]) rfl rfl rfl EasternCensus.covers72,
BoundBooks.ordinary 20 bank20,
PrefixBooks.axes 21 exactPhysicalX21 exactPhysicalY21 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers74,
PrefixBooks.axes 22 exactPhysicalX22 exactPhysicalY22 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers75,
PrefixBooks.axes 23 exactPhysicalX23 exactPhysicalY23 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
PrefixBooks.axes 25 exactPhysicalX25 exactPhysicalY25 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers77,
PrefixBooks.axes 26 exactPhysicalX26 exactPhysicalY26 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers78,
PrefixBooks.axes 27 exactPhysicalX27 exactPhysicalY27 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
PrefixBooks.axes 29 exactPhysicalX29 exactPhysicalY29 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
PrefixBooks.axes 31 exactPhysicalX31 exactPhysicalY31 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers82,
PrefixBooks.axes 32 exactPhysicalX32 exactPhysicalY32 (.tiny #[]) (.tiny #[]) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137605+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart4573a1c743
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4573a1c743
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart4573a1c743.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137605+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart4573a1c743
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart4573a1c743
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (h40:q 39=15) (omit10:q 9≠3 ∧ q 9≠4) (omit35:q 34≠3 ∧ q 34≠4) (omit45:q 44≠62) : original q≤550420:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,39,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h40
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit45)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137605 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart4573a1c743
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6b4e7220ab
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
abbrev donors3:Donors:=EasternCensus.owner4
def exactPhysicalX3:AxisPrices:=⟨donors3,false,(Array.replicate 14 #[98,70,42,14,(-14),(-42),(-70),(-98)]),(-83),708,2^60⟩
def exactPhysicalY3:AxisPrices:=⟨donors3,true,(Array.replicate 14 #[98,70,42,14,(-14),(-42),(-70),(-98)]),(-103),428,2^60⟩
def bank3:Tariff:=.axes exactPhysicalX3 exactPhysicalY3
abbrev donors4:Donors:=EasternCensus.owner13
def exactPhysicalX4:AxisPrices:=⟨donors4,false,(Array.replicate 10 #[0,0,0,0,0,0,0,0]),(-64),0,2^60⟩
def exactPhysicalY4:AxisPrices:=⟨donors4,true,(Array.replicate 10 #[(-392),(-280),(-168),(-56),56,168,280,392]),(-70),0,2^60⟩
def bank4:Tariff:=.axes exactPhysicalX4 exactPhysicalY4
abbrev donors5:Donors:=EasternCensus.owner23
def exactPhysicalX5:AxisPrices:=⟨donors5,false,(Array.replicate 10 #[343,245,147,49,(-49),(-147),(-245),(-343)]),(-70),0,2^60⟩
def exactPhysicalY5:AxisPrices:=⟨donors5,true,(Array.replicate 10 #[819,585,351,117,(-117),(-351),(-585),(-819)]),(-70),0,2^60⟩
def bank5:Tariff:=.axes exactPhysicalX5 exactPhysicalY5
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[0,2048,0,2048,0,(-2048),(-4096),(-2048)],#[(-2048),0,(-2048),0,36818,(-4096),(-6144),(-4096)],#[(-2048),0,(-2048),0,162121,(-8192),162848,(-3814)]],(-6),(-2048),2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[365702,363654,361606,367319,363654,361606,363654,357510],#[(-341300),(-351366),(-353414),(-349318),(-351366),(-353414),(-351366),(-357510)],#[0,(-2048),0,113187,(-2048),(-4096),(-6144),(-8192)]],(-26),2048,2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
abbrev donors8:Donors:=EasternCensus.owner44
def exactPhysicalX8:AxisPrices:=⟨donors8,false,(Array.replicate 5 #[13440,9600,5760,1920,(-1920),(-5760),(-9600),(-13440)]),(-32),5760,2^60⟩
def exactPhysicalY8:AxisPrices:=⟨donors8,true,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),14336,2^60⟩
def bank8:Tariff:=.axes exactPhysicalX8 exactPhysicalY8
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-133),(-95),(-57),(-19),19,57,95,133]),(-35),1384,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-224),(-160),(-96),(-32),32,96,160,224]),(-49),1728,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
abbrev donors10:Donors:=EasternCensus.owner57
def exactPhysicalX10:AxisPrices:=⟨donors10,false,(Array.replicate 4 #[84,60,36,12,(-12),(-36),(-60),(-84)]),(-28),0,2^60⟩
def exactPhysicalY10:AxisPrices:=⟨donors10,true,(Array.replicate 4 #[(-28),(-20),(-12),(-4),4,12,20,28]),(-28),0,2^60⟩
def bank10:Tariff:=.axes exactPhysicalX10 exactPhysicalY10
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner65
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[73728,55296,49152,30720,0,111140,(-98304),(-165888)],#[0,(-6144),(-24576),121992,183310,196362,390824,(-239616)]],(-2),55296,2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[39520,21088,51808,70240,88672,107104,113248,131017],#[0,18432,36864,67584,280619,315435,425083,67584]],(-12),113248,2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[17193,2582,2446,(-5746),(-5740),2452,8715,17395],#[(-607797),(-599605),(-593341),(-520689),(-585144),(-593336),(-593472),(-601664)]],(-14),(-590890),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[14225,9601,1409,(-8737),(-8708),(-516),0,14742],#[(-8192),0,516,72622,72587,545,(-9601),(-14225)]],(-14),0,2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-91127),(-66551),(-15090),(-12417),(-8699),0,24576,33275],#[(-115703),(-91127),(-82427),(-57851),(-33275),(-24576),0,8699],#[(-105202),(-80626),(-71927),(-47351),0,(-14075),10501,19200]],(-28),(-63735),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[8192,0,(-13476),(-21668),(-29860),(-43335),(-51527),(-65003)],#[38052,29860,16384,8192,0,(-13476),(-21668),(-35143)],#[(-62413),(-70605),(-84081),0,(-100465),(-113940),(-122132),(-135608)]],(-14),(-89365),2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[(-402566),(-402566),(-402566),(-402566),(-402566),(-402566),(-402566),(-402566)],#[60918,0,0,0,0,0,0,0],#[418313,398470,398470,417823,417823,398470,398470,417823]],(-21),0,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[(-60226),(-60226),(-60226),(-60226),(-60226),(-60226),(-60226),0],#[1034,0,0,206,0,0,0,0]],(-21),(-56130),2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-49152),(-24576),0,49143,12288,0,(-24576),(-47856)],#[(-815935),(-791359),(-766783),(-754495),(-754495),(-766783),(-791359),(-828223)]],(-7),(-802111),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-108735),(-71871),(-47295),0,(-35007),(-47295),(-68637),(-93213)],#[(-61440),(-24576),0,12288,12288,0,(-24576),(-45918)]],(-21),(-79389),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[243,0,99,99,99,0,0,(-45)],#[(-23264),(-23362),(-23362),(-11219),(-11247),(-23507),(-23507),0],#[346,0,(-99),0,0,0,(-243),(-144)]],(-21),(-18899),2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[87,(-99),0,0,0,(-99),(-243),(-284)],#[24714,87,87,185,12230,0,(-58),23478],#[342057,341209,341209,341209,341167,341110,340924,341023]],(-21),345618,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[(-511041),(-426022),(-429121),(-412737),(-365418),(-428656),(-445040),(-477808)],#[(-33234),15918,48686,210246,214179,145611,15918,0]],(-21),(-410690),2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-194333),(-145181),(-112413),120,0,(-63261),(-79645),(-112413)],#[(-1167273),(-1118121),(-1009356),(-875897),(-871921),(-1085353),(-1118121),(-1085353)]],(-21),(-1179334),2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-49152),0,24576,30749,30749,6173,(-42979),(-116707)],#[(-6173),0,49152,73728,155795,81524,0,(-6925)]],(-7),27648,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-59874),(-24576),0,20478,20272,(-4304),(-28880),(-60119)],#[(-176675),(-127523),(-102947),0,(-127523),(-158762),(-183338),(-163066)]],(-19),(-159994),2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[692,4819,29795,(-4436),(-4465),29709,(-4465),0],#[(-144622),(-140157),(-150397),(-140157),(-140186),(-150426),(-149441),(-145314)]],(-14),(-144622),2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[269809,264343,274583,264343,264108,274348,264108,268573],#[(-4465),0,(-10240),0,(-235),(-10475),(-235),(-5701)]],(-14),264108,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-542825),(-520297),(-542825),(-534633),(-534633),(-542825),(-520297),(-497769)],#[497769,520297,542825,534633,534633,542825,520297,605100]],(-14),0,2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[311318,22528,0,8192,8192,0,22528,310082],#[63510,(-22528),0,(-8192),(-8192),0,(-22528),(-45056)]],(-14),0,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[443421,422941,402737,410078,410055,403059,423291,443771],#[(-283986),(-228351),(-243274),(-212432),(-250293),(-242952),(-263156),(-283636)]],(-14),159785,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[33716,12409,(-7547),0,(-27409),(-6929),13551,34031],#[(-61440),(-40960),(-20480),0,(-20480),(-19862),(-39818),(-60298)]],(-14),(-27409),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[692,(-11596),(-9806),(-22094),(-22123),(-9835),(-12288),0],#[(-183341),(-171053),(-173506),(-161218),(-159199),(-173535),(-171745),(-184033)]],(-14),(-183341),2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[261867,249579,251031,238743,238508,288239,248343,260631],#[(-11052),1236,(-1217),11071,12884,(-1452),0,(-12288)]],(-14),249579,2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[19928,1496,(-39047),(-20615),(-20746),(-3634),14798,33230],#[(-53844),(-35412),(-16980),162252,0,60476,0,(-40543)]],(-14),(-20615),2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[55805,37373,18941,0,(-55296),0,18432,36864],#[(-207126),(-188694),(-133398),(-114966),0,(-188694),(-207635),(-226067)]],(-14),(-170262),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
def bank28:Tariff:=.one ⟨#[55],5,7⟩ 27
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[0,11074,(-17598),(-33982),(-33982),(-17598),11074,39746],#[(-39746),(-11074),17598,33982,33982,17623,(-11074),0]],(-14),0,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[(-409326),(-398252),(-410540),(-443308),(-443308),(-426924),(-398252),(-410562)],#[410562,398252,426924,443308,443308,426924,398252,409326]],(-14),0,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[13502,0,(-30720),(-61440),(-61440),(-30720),0,183106],#[(-12810),0,30720,61440,61440,36890,0,(-13502)]],(-14),0,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[864384,680041,649321,618601,618601,649321,680041,692307],#[331904,344169,374889,405609,405609,374889,344169,330668]],(-14),1024210,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[27728,11344,0,43633,(-59145),(-42761),(-54105),(-70489)],#[27728,11344,0,43633,0,(-42761),(-54105),(-70489)]],(-14),(-42761),2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,#[#[(-516630),(-500246),(-488902),(-413013),(-430605),(-446989),(-435645),(-419261)],#[(-27728),(-11344),0,(-16384),25529,41913,53257,69641]],(-14),(-446989),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140344,250137,156048,841835,183297,515433,391248,602821,164865,3118080,155649,843292,841836,920808,(-246917),841843,183297,841836,932240,841839,(-389225),4887552,841837,841836,841838,1469475,(-235625),6974464,841834,841837,460773,296127,577261,6773760,32768,385162,443365,841840,32768,5152768,32768,841836,841853,841834,32768,7275520,183297,841835,841835,841836,32768,841838,526061,4963328,841833,841835,32768,8881152,32768,841834,1492183,1240776],#[0,2882668,1943038,1547999,1547765,1943139,2859811,0,2881109,1552127,897163,602111,602111,897079,1552452,2863091,1942814,897163,360546,131072,131072,360447,897023,1942369,1548431,602111,131072,0,0,131072,602111,1547106,1548310,602111,131072,0,0,131072,602111,1547078,1946384,897079,360447,131072,131072,360447,897049,0,0,1565468,897023,602111,602111,897023,1546709,0,0,0,1942346,1547313,1547079,1942449,2865311,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[3],#[4],#[5],#[3,6],#[],#[4,8],#[3,9],#[5,10],#[],#[],#[],#[14],#[3,5,15],#[4,8,16],#[17],#[3,6,9,18],#[19],#[4,5,10,20],#[3,21],#[22],#[23],#[],#[5,25],#[26],#[3,9,27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[3],#[17],#[5],#[],#[],#[19],#[3],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[3,5,9,15],#[23],#[],#[],#[],#[5,10,25],#[3,17],#[4,26],#[],#[3,6,9,18,27],#[5],#[],#[3,19],#[29],#[],#[],#[],#[31],#[3,9,21],#[4,8,16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551591,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551599,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709518847,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 8970748245256961918
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(3,⟨1,1,(-28)⟩,⟨1,1,(-28)⟩),(4,⟨1,1,0⟩,⟨1,1,112⟩),(5,⟨1,1,(-98)⟩,⟨1,1,(-234)⟩),(8,⟨1,1,(-3840)⟩,⟨1,1,(-4096)⟩),(9,⟨1,1,38⟩,⟨1,1,64⟩),(10,⟨1,1,(-24)⟩,⟨1,1,8⟩)]
theorem extraOK:∀i s:Cell,(i=9 → s≠3 ∧ s≠4) → (i=34 → s≠4) → (i=39 → s≠15) → chart.extra i s=true:=by
 have blocked9:∀s:Cell,s≠3 ∧ s≠4 → chart.extra 9 s=true:=by decide +kernel
 have blocked34:∀s:Cell,s≠4 → chart.extra 34 s=true:=by decide +kernel
 have blocked39:∀s:Cell,s≠15 → chart.extra 39 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠9 → i≠34 → i≠39 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h9 h34 h39
 by_cases eq9:i=9
 · subst i; exact blocked9 s (h9 rfl)
 by_cases eq34:i=34
 · subst i; exact blocked34 s (h34 rfl)
 by_cases eq39:i=39
 · subst i; exact blocked39 s (h39 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq9 eq34 eq39) s
def physicalChairList0:List Cell:=[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList1:List Cell:=[1,2,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList2:List Cell:=[47]
def physicalChairList3:List Cell:=[48]
def physicalChairList4:List Cell:=[63]
def physicalChairList5:List Cell:=[1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList6:List Cell:=[56]
def physicalChairList7:List Cell:=[1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62]
def physicalChairList8:List Cell:=[57]
def physicalChairList9:List Cell:=[7]
def physicalChairList10:List Cell:=[55]
def physicalChairList11:List Cell:=[0]
def physicalMenus:Array (List Cell):=#[physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList1,physicalChairList0,physicalChairList2,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList3,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList4,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList5,physicalChairList6,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList7,physicalChairList0,physicalChairList8,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList9,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList10,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList11,physicalChairList0,physicalChairList0,physicalChairList0,physicalChairList0]
abbrev actualChairs(i:Cell):List Cell:=physicalMenus[i.val]?.getD []
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.axes 3 exactPhysicalX3 exactPhysicalY3 ((codes.lookup 3).map fun p=>p.1) ((codes.lookup 3).map fun p=>p.2) rfl rfl rfl EasternCensus.covers4,
BoundBooks.axes 4 exactPhysicalX4 exactPhysicalY4 ((codes.lookup 4).map fun p=>p.1) ((codes.lookup 4).map fun p=>p.2) rfl rfl rfl EasternCensus.covers13,
BoundBooks.axes 5 exactPhysicalX5 exactPhysicalY5 ((codes.lookup 5).map fun p=>p.1) ((codes.lookup 5).map fun p=>p.2) rfl rfl rfl EasternCensus.covers23,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.axes 8 exactPhysicalX8 exactPhysicalY8 ((codes.lookup 8).map fun p=>p.1) ((codes.lookup 8).map fun p=>p.2) rfl rfl rfl EasternCensus.covers44,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.axes 10 exactPhysicalX10 exactPhysicalY10 ((codes.lookup 10).map fun p=>p.1) ((codes.lookup 10).map fun p=>p.2) rfl rfl rfl EasternCensus.covers57,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers65,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.axes 20 exactPhysicalX20 exactPhysicalY20 ((codes.lookup 20).map fun p=>p.1) ((codes.lookup 20).map fun p=>p.2) rfl rfl rfl EasternCensus.covers73,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.ordinary 28 bank28,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChart6b4e7220ab
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6b4e7220ab
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChart6b4e7220ab.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · intro j; fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChart6b4e7220ab
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChart6b4e7220ab
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (h56:q 55=55) (omit10:q 9≠3 ∧ q 9≠4) (omit35:q 34≠4) (omit40:q 39≠15) : original q≤550448:=by
 have f:chart.frame.holds q:=by
  intro i hi
  change i∈({11,23,29,35,41,47,55,59}:Finset Cell) at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
  · subst i; exact h12
  · subst i; exact h24
  · subst i; exact h30
  · subst i; exact h36
  · subst i; exact h42
  · subst i; exact h48
  · subst i; exact h56
  · subst i; exact h60
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit10) (fun hi=>by subst i; exact omit35) (fun hi=>by subst i; exact omit40)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChart6b4e7220ab
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
open MaskCensus
def m108:MaskCensus.Menu:=⟨8970748245256961918,[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m109:MaskCensus.Menu:=⟨9006777042275925886,[1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,58,59,60,61,62],by decide +kernel⟩
def m110:MaskCensus.Menu:=⟨8970748245256961662,[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,58,59,60,61,62],by decide +kernel⟩
def m111:MaskCensus.Menu:=⟨4539206211924360822,[1,2,4,5,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m112:MaskCensus.Menu:=⟨4539206211924361078,[1,2,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m113:MaskCensus.Menu:=⟨4539206211924393846,[1,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m114:MaskCensus.Menu:=⟨4539206211924393838,[1,2,3,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,58,59,60,61],by decide +kernel⟩
def m115:MaskCensus.Menu:=⟨3098054329018317950,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,61],by decide +kernel⟩
def m116:MaskCensus.Menu:=⟨1152921504606846976,[60],by decide +kernel⟩
def m117:MaskCensus.Menu:=⟨512,[9],by decide +kernel⟩
def m118:MaskCensus.Menu:=⟨4250975833625164926,[1,2,3,4,5,6,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
def m119:MaskCensus.Menu:=⟨4250975831477673086,[1,2,3,4,5,6,10,11,12,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,37,38,39,40,41,42,43,44,45,46,49,50,51,52,53,54,55,57,59,60,61],by decide +kernel⟩
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.SharedEasternMenus
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb0bf77f97c
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,57,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
abbrev donors6:Donors:=EasternCensus.owner34
def exactPhysicalX6:AxisPrices:=⟨donors6,false,#[#[351671,349623,347575,349623,349623,341431,349623,312759],#[(-370103),(-372151),(-374199),(-376247),(-378295),(-380343),(-394679),(-409015)],#[24576,22528,20480,18432,16384,10240,0,19017]],(-6),0,2^60⟩
def exactPhysicalY6:AxisPrices:=⟨donors6,true,#[#[4096,2048,0,0,2048,0,2048,0],#[2048,4096,2048,4096,4096,2048,0,(-2048)],#[(-2048),0,2048,0,0,(-2048),(-4096),(-6144)]],(-26),(-2048),2^60⟩
def bank6:Tariff:=.axes exactPhysicalX6 exactPhysicalY6
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
abbrev donors9:Donors:=EasternCensus.owner50
def exactPhysicalX9:AxisPrices:=⟨donors9,false,(Array.replicate 6 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-35),368,2^60⟩
def exactPhysicalY9:AxisPrices:=⟨donors9,true,(Array.replicate 6 #[(-1022),(-730),(-438),(-146),146,438,730,1022]),(-49),2412,2^60⟩
def bank9:Tariff:=.axes exactPhysicalX9 exactPhysicalY9
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-7)⟩
def bank13:Tariff:=.parity
abbrev donors14:Donors:=EasternCensus.owner64
def exactPhysicalX14:AxisPrices:=⟨donors14,false,#[#[155063,148919,176421,136631,118199,112055,148919,155063],#[24576,18432,12288,6144,0,(-18432),(-24576),(-30720)],#[(-143945),(-150089),(-131657),0,(-131657),(-150089),(-180809),(-199241)]],(-14),(-19602),2^60⟩
def exactPhysicalY14:AxisPrices:=⟨donors14,true,#[#[(-67584),0,32768,(-6144),(-6144),0,0,12288],#[(-658871),(-652727),(-652727),(-622007),(-603575),(-591287),(-585143),(-585143)],#[(-1019026),(-1025170),(-994450),(-765952),(-963730),(-957586),(-957586),(-951442)]],(-26),(-1610313),2^60⟩
def bank14:Tariff:=.axes exactPhysicalX14 exactPhysicalY14
abbrev donors15:Donors:=EasternCensus.owner67
def exactPhysicalX15:AxisPrices:=⟨donors15,false,#[#[32768,16384,8192,0,0,9655,17847,32768],#[(-616302),(-608110),(-598455),(-526775),(-590263),(-598455),(-606647),(-614839)]],(-14),(-590263),2^60⟩
def exactPhysicalY15:AxisPrices:=⟨donors15,true,#[#[17847,1463,(-6729),(-14921),(-14921),(-6729),0,17847],#[(-14921),(-6729),0,8192,8192,0,(-8192),(-16384)]],(-14),(-6729),2^60⟩
def bank15:Tariff:=.axes exactPhysicalX15 exactPhysicalY15
abbrev donors16:Donors:=EasternCensus.owner68
def exactPhysicalX16:AxisPrices:=⟨donors16,false,#[#[(-163694),(-141751),(-133559),(-111616),(-103424),(-100498),(-78555),(-70363)],#[(-22967),(-1024),7168,29111,37303,40229,62171,70363],#[(-507465),(-485522),(-477330),(-455387),(-447195),(-444270),(-422327),(-414135)]],(-28),(-507466),2^60⟩
def exactPhysicalY16:AxisPrices:=⟨donors16,true,#[#[21943,13751,(-8192),(-11118),(-38327),(-62903),(-71095),(-95671)],#[87479,79287,57344,49152,24576,0,(-8192),(-30135)],#[8192,0,(-21943),(-30135),(-54711),(-79287),(-87479),(-109422)]],(-14),0,2^60⟩
def bank16:Tariff:=.axes exactPhysicalX16 exactPhysicalY16
abbrev donors17:Donors:=EasternCensus.owner70
def exactPhysicalX17:AxisPrices:=⟨donors17,false,#[#[610743,610743,610743,610743,610743,610743,610743,610743],#[594359,532919,532919,532919,532919,532919,532919,532919],#[0,(-20480),(-20480),(-20480),(-20480),(-20480),(-20480),0]],(-21),1127278,2^60⟩
def exactPhysicalY17:AxisPrices:=⟨donors17,true,#[#[61440,61440,61440,61440,61440,61440,61440,61440],#[0,(-61440),(-61440),(-61440),(-61440),(-61440),(-61440),(-61440)],#[425399,404919,404919,404919,404919,404919,404919,425399]],(-21),409015,2^60⟩
def bank17:Tariff:=.axes exactPhysicalX17 exactPhysicalY17
abbrev donors18:Donors:=EasternCensus.owner71
def exactPhysicalX18:AxisPrices:=⟨donors18,false,#[#[(-96841),(-72265),(-52078),0,1755,(-52078),(-51200),(-113518)],#[(-44763),(-24576),0,12288,181979,0,(-24576),(-61440)]],(-7),(-83017),2^60⟩
def exactPhysicalY18:AxisPrices:=⟨donors18,true,#[#[(-61440),(-24576),0,49737,49445,0,30135,(-36864)],#[(-73728),(-36864),(-12288),0,0,(-12288),(-36864),(-49152)]],(-21),(-35328),2^60⟩
def bank18:Tariff:=.axes exactPhysicalX18 exactPhysicalY18
abbrev donors19:Donors:=EasternCensus.owner72
def exactPhysicalX19:AxisPrices:=⟨donors19,false,#[#[1092974,1092974,1092974,1092974,1092974,1092974,1092974,1092974],#[0,(-24576),(-24576),(-12288),(-12288),(-24576),(-24576),0],#[328119,328119,328119,328119,328119,328119,328119,328119]],(-21),1401125,2^60⟩
def exactPhysicalY19:AxisPrices:=⟨donors19,true,#[#[(-448439),(-448439),(-448439),(-448439),(-448439),(-448439),(-448439),(-448439)],#[443831,443831,443831,456119,456119,443831,443831,468407],#[0,0,0,0,0,0,0,0]],(-21),0,2^60⟩
def bank19:Tariff:=.axes exactPhysicalX19 exactPhysicalY19
abbrev donors20:Donors:=EasternCensus.owner73
def exactPhysicalX20:AxisPrices:=⟨donors20,false,#[#[(-523849),(-474697),(-441929),(-379319),(-425545),(-409161),(-458313),(-491081)],#[(-69047),(-49152),73728,0,0,(-16384),(-49152),(-65536)]],(-21),(-489033),2^60⟩
def exactPhysicalY20:AxisPrices:=⟨donors20,true,#[#[(-144530),(-95378),(-62610),0,0,(-62610),(-78994),(-111762)],#[(-1135323),(-1086171),(-1053403),(-835145),(-1037019),(-963291),(-1086171),(-1102555)]],(-21),(-1146733),2^60⟩
def bank20:Tariff:=.axes exactPhysicalX20 exactPhysicalY20
abbrev donors21:Donors:=EasternCensus.owner74
def exactPhysicalX21:AxisPrices:=⟨donors21,false,#[#[(-55296),(-24576),0,6144,6144,(-18432),(-24576),(-55296)],#[(-6144),0,30720,55296,55296,30720,(-18432),(-8192)]],(-7),3072,2^60⟩
def exactPhysicalY21:AxisPrices:=⟨donors21,true,#[#[(-30720),0,24576,30720,30720,6144,0,(-30720)],#[0,33061,57637,149504,33061,20773,(-3803),2341]],(-19),29989,2^60⟩
def bank21:Tariff:=.axes exactPhysicalX21 exactPhysicalY21
abbrev donors22:Donors:=EasternCensus.owner75
def exactPhysicalX22:AxisPrices:=⟨donors22,false,#[#[0,(-10240),0,(-10240),(-10240),0,0,0],#[0,0,0,10240,10240,0,10240,0]],(-14),0,2^60⟩
def exactPhysicalY22:AxisPrices:=⟨donors22,true,#[#[10240,10240,10240,0,0,28672,0,10240],#[0,10240,0,10240,10240,0,0,0]],(-14),10240,2^60⟩
def bank22:Tariff:=.axes exactPhysicalX22 exactPhysicalY22
abbrev donors23:Donors:=EasternCensus.owner76
def exactPhysicalX23:AxisPrices:=⟨donors23,false,#[#[(-51200),(-22528),(-51200),(-43008),(-43008),(-51200),(-22528),0],#[(-28672),0,22528,14336,14336,22528,0,86016]],(-14),(-28672),2^60⟩
def exactPhysicalY23:AxisPrices:=⟨donors23,true,#[#[725431,754103,725431,733623,733623,725431,747959,725431],#[22528,0,22528,14336,14336,22528,0,86016]],(-14),747959,2^60⟩
def bank23:Tariff:=.axes exactPhysicalX23 exactPhysicalY23
def bank24:Tariff:=.frozen ⟨#[23,47],(-2),0⟩
abbrev donors25:Donors:=EasternCensus.owner77
def exactPhysicalX25:AxisPrices:=⟨donors25,false,#[#[462409,441929,421449,429641,409161,421449,441929,462409],#[(-337481),(-317001),(-296521),(-284233),(-304713),(-296521),(-317001),(-337481)]],(-14),124928,2^60⟩
def exactPhysicalY25:AxisPrices:=⟨donors25,true,#[#[0,(-20480),(-40082),(-31890),(-52370),(-40082),(-19602),878],#[(-20480),0,20480,51200,12288,20480,878,(-19602)]],(-14),(-19602),2^60⟩
def bank25:Tariff:=.axes exactPhysicalX25 exactPhysicalY25
abbrev donors26:Donors:=EasternCensus.owner78
def exactPhysicalX26:AxisPrices:=⟨donors26,false,#[#[22528,12288,11410,0,0,12288,10240,22528],#[0,12288,10240,24576,22528,11118,10240,0]],(-14),22528,2^60⟩
def exactPhysicalY26:AxisPrices:=⟨donors26,true,#[#[22528,10240,12288,0,0,12288,10240,22528],#[(-208457),(-196169),(-198217),(-183881),(-185929),(-198217),(-196169),(-208457)]],(-14),(-185929),2^60⟩
def bank26:Tariff:=.axes exactPhysicalX26 exactPhysicalY26
abbrev donors27:Donors:=EasternCensus.owner79
def exactPhysicalX27:AxisPrices:=⟨donors27,false,#[#[(-1024),(-19456),(-37888),(-35840),(-36133),(-17701),731,19163],#[(-18432),0,18432,204507,36571,38619,20187,1755]],(-14),731,2^60⟩
def exactPhysicalY27:AxisPrices:=⟨donors27,true,#[#[57929,36864,18432,0,585,19017,18725,55881],#[(-202459),(-184027),(-184320),0,(-293),(-183735),(-202167),(-220599)]],(-14),(-165303),2^60⟩
def bank27:Tariff:=.axes exactPhysicalX27 exactPhysicalY27
abbrev donors28:Donors:=EasternCensus.owner80
def exactPhysicalX28:AxisPrices:=⟨donors28,false,#[#[(-7607),(-19895),(-56759),(-61440),0,36864,49152,52955],#[(-60562),(-56759),4681,41545,173202,49152,36864,0]],(-14),(-7607),2^60⟩
def exactPhysicalY28:AxisPrices:=⟨donors28,true,#[#[(-2341),0,(-12288),31890,13458,(-108544),(-96256),(-108544)],#[0,(-12288),0,(-12288),(-49152),(-96256),(-108544),(-106203)]],(-14),(-108544),2^60⟩
def bank28:Tariff:=.axes exactPhysicalX28 exactPhysicalY28
abbrev donors29:Donors:=EasternCensus.owner81
def exactPhysicalX29:AxisPrices:=⟨donors29,false,#[#[872887,663991,635319,618935,618935,635319,663991,651703],#[0,(-12288),16384,32768,32768,16384,(-12288),0]],(-14),651703,2^60⟩
def exactPhysicalY29:AxisPrices:=⟨donors29,true,#[#[0,12288,(-16384),(-32768),(-32768),(-16384),12288,0],#[397751,385463,414135,430519,430519,414135,385463,397751]],(-14),397751,2^60⟩
def bank29:Tariff:=.axes exactPhysicalX29 exactPhysicalY29
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
abbrev donors31:Donors:=EasternCensus.owner82
def exactPhysicalX31:AxisPrices:=⟨donors31,false,#[#[641463,629175,598455,573879,573879,604599,629175,641463],#[354743,367031,391607,422327,422327,397751,367031,354743]],(-14),996206,2^60⟩
def exactPhysicalY31:AxisPrices:=⟨donors31,true,#[#[43008,30720,0,(-24576),(-24576),0,30720,43008],#[(-43008),(-30720),0,24576,24576,0,(-30720),(-43008)]],(-14),0,2^60⟩
def bank31:Tariff:=.axes exactPhysicalX31 exactPhysicalY31
abbrev donors32:Donors:=EasternCensus.owner83
def exactPhysicalX32:AxisPrices:=⟨donors32,false,#[#[76069,59685,45934,29550,(-2633),13751,0,(-16384)],#[62318,45934,32183,73728,65536,0,(-13751),(-30135)]],(-14),45934,2^60⟩
def exactPhysicalY32:AxisPrices:=⟨donors32,true,(Array.replicate 2 #[(-117614),(-101230),(-87479),(-16677),(-46519),(-30135),(-16384),0]),(-14),(-117614),2^60⟩
def bank32:Tariff:=.axes exactPhysicalX32 exactPhysicalY32
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,827831,183296,499712,392336,602112,164864,3118080,155648,827832,850359,827834,827831,827833,827831,827834,935937,576512,827831,4887552,827831,624640,827833,827833,827831,6974464,827831,1405369,460800,827831,576512,6773760,32768,827831,443392,827834,32768,5152768,32768,996353,827833,344064,32768,7275520,183296,827832,827831,827833,32768,1663125,525312,827835,827831,827831,32768,8881152,32768,827831,1640308,827833],#[0,2893529,1943551,1548288,1548288,1943551,2866613,0,2866616,1548288,897024,602112,602112,897024,1548288,2871000,1943551,897024,360448,131072,131072,360448,897024,1944429,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,1548288,1944428,897024,360448,131072,131072,360448,897024,0,0,1564962,897024,602112,602112,897024,1548288,2870123,0,0,1944427,1548288,1548288,1944427,2870123,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[],#[],#[],#[],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[20],#[21],#[22],#[23],#[],#[25],#[26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[],#[20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[25],#[17],#[26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18410715276690587391,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : ℕ := 9006777042275925886
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,292⟩,⟨1,1,292⟩)]
theorem extraOK:∀i s:Cell,(i=55 → s≠8 ∧ s≠55) → chart.extra i s=true:=by
 have blocked55:∀s:Cell,s≠8 ∧ s≠55 → chart.extra 55 s=true:=by decide +kernel
 have normal:∀i:Cell,i≠55 → chart.allowedSeats[i.val]?.getD (2^64-1)=2^64-1:=by decide +kernel
 intro i s h55
 by_cases eq55:i=55
 · subst i; exact blocked55 s (h55 rfl)
 exact FastPhysicalAxes.noPhysicalSeatExclusion chart i (normal i eq55) s
open MaskCensus SharedEasternMenus
def checkedChairEntries:Array MaskCensus.Menu:=#[m109,m109,m109,m109,m109,m109,m109,m109,m109,m109,m109,m2,m109,m109,m109,m109,m109,m109,m109,m109,m109,m109,m109,m4,m109,m109,m109,m109,m109,m5,m109,m109,m109,m109,m109,m7,m109,m109,m109,m109,m109,m46,m109,m109,m109,m109,m109,m10,m109,m109,m109,m109,m109,m109,m109,m110,m109,m109,m109,m12,m109,m109,m109,m109]
abbrev actualChairs(i:Cell):List Cell:=(MaskCensus.atLabel checkedChairEntries i).seats
theorem smallerActualSeatCertificate:∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i:=MaskCensus.wholeTable chart freeChairs checkedChairEntries (by decide +kernel)
def boundFamilies : Array BoundBooks.PaidFamily := #[BoundBooks.ordinary 0 .parity,
BoundBooks.ordinary 1 .parity,
BoundBooks.ordinary 2 bank2,
BoundBooks.ordinary 3 bank3,
BoundBooks.ordinary 4 bank4,
BoundBooks.ordinary 5 bank5,
BoundBooks.axes 6 exactPhysicalX6 exactPhysicalY6 ((codes.lookup 6).map fun p=>p.1) ((codes.lookup 6).map fun p=>p.2) rfl rfl rfl EasternCensus.covers34,
BoundBooks.ordinary 7 bank7,
BoundBooks.ordinary 8 bank8,
BoundBooks.axes 9 exactPhysicalX9 exactPhysicalY9 ((codes.lookup 9).map fun p=>p.1) ((codes.lookup 9).map fun p=>p.2) rfl rfl rfl EasternCensus.covers50,
BoundBooks.ordinary 10 bank10,
BoundBooks.ordinary 11 bank11,
BoundBooks.ordinary 12 bank12,
BoundBooks.ordinary 13 bank13,
BoundBooks.axes 14 exactPhysicalX14 exactPhysicalY14 ((codes.lookup 14).map fun p=>p.1) ((codes.lookup 14).map fun p=>p.2) rfl rfl rfl EasternCensus.covers64,
BoundBooks.axes 15 exactPhysicalX15 exactPhysicalY15 ((codes.lookup 15).map fun p=>p.1) ((codes.lookup 15).map fun p=>p.2) rfl rfl rfl EasternCensus.covers67,
BoundBooks.axes 16 exactPhysicalX16 exactPhysicalY16 ((codes.lookup 16).map fun p=>p.1) ((codes.lookup 16).map fun p=>p.2) rfl rfl rfl EasternCensus.covers68,
BoundBooks.axes 17 exactPhysicalX17 exactPhysicalY17 ((codes.lookup 17).map fun p=>p.1) ((codes.lookup 17).map fun p=>p.2) rfl rfl rfl EasternCensus.covers70,
BoundBooks.axes 18 exactPhysicalX18 exactPhysicalY18 ((codes.lookup 18).map fun p=>p.1) ((codes.lookup 18).map fun p=>p.2) rfl rfl rfl EasternCensus.covers71,
BoundBooks.axes 19 exactPhysicalX19 exactPhysicalY19 ((codes.lookup 19).map fun p=>p.1) ((codes.lookup 19).map fun p=>p.2) rfl rfl rfl EasternCensus.covers72,
BoundBooks.axes 20 exactPhysicalX20 exactPhysicalY20 ((codes.lookup 20).map fun p=>p.1) ((codes.lookup 20).map fun p=>p.2) rfl rfl rfl EasternCensus.covers73,
BoundBooks.axes 21 exactPhysicalX21 exactPhysicalY21 ((codes.lookup 21).map fun p=>p.1) ((codes.lookup 21).map fun p=>p.2) rfl rfl rfl EasternCensus.covers74,
BoundBooks.axes 22 exactPhysicalX22 exactPhysicalY22 ((codes.lookup 22).map fun p=>p.1) ((codes.lookup 22).map fun p=>p.2) rfl rfl rfl EasternCensus.covers75,
BoundBooks.axes 23 exactPhysicalX23 exactPhysicalY23 ((codes.lookup 23).map fun p=>p.1) ((codes.lookup 23).map fun p=>p.2) rfl rfl rfl EasternCensus.covers76,
BoundBooks.ordinary 24 bank24,
BoundBooks.axes 25 exactPhysicalX25 exactPhysicalY25 ((codes.lookup 25).map fun p=>p.1) ((codes.lookup 25).map fun p=>p.2) rfl rfl rfl EasternCensus.covers77,
BoundBooks.axes 26 exactPhysicalX26 exactPhysicalY26 ((codes.lookup 26).map fun p=>p.1) ((codes.lookup 26).map fun p=>p.2) rfl rfl rfl EasternCensus.covers78,
BoundBooks.axes 27 exactPhysicalX27 exactPhysicalY27 ((codes.lookup 27).map fun p=>p.1) ((codes.lookup 27).map fun p=>p.2) rfl rfl rfl EasternCensus.covers79,
BoundBooks.axes 28 exactPhysicalX28 exactPhysicalY28 ((codes.lookup 28).map fun p=>p.1) ((codes.lookup 28).map fun p=>p.2) rfl rfl rfl EasternCensus.covers80,
BoundBooks.axes 29 exactPhysicalX29 exactPhysicalY29 ((codes.lookup 29).map fun p=>p.1) ((codes.lookup 29).map fun p=>p.2) rfl rfl rfl EasternCensus.covers81,
BoundBooks.ordinary 30 bank30,
BoundBooks.axes 31 exactPhysicalX31 exactPhysicalY31 ((codes.lookup 31).map fun p=>p.1) ((codes.lookup 31).map fun p=>p.2) rfl rfl rfl EasternCensus.covers82,
BoundBooks.axes 32 exactPhysicalX32 exactPhysicalY32 ((codes.lookup 32).map fun p=>p.1) ((codes.lookup 32).map fun p=>p.2) rfl rfl rfl EasternCensus.covers83]
theorem actualFamilyTariffs(j:Fin 8)(k:Fin 4):chart.purse (divisor j k)=(BoundBooks.get boundFamilies (divisor j k)).tariff:=BoundBooks.originalTariffAt _ _ (by apply Array.toList_inj.mp; rw [Array.toList_map]; rfl) _
abbrev allMeasuredOriginalSalaryAndDivisorFacts : Prop :=
 (chart.frame.matches freeChairs) ∧ (decide chart.exactMenu=true) ∧ (chart.total<chart.scale*(4*(137612+1))) ∧ (∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i) ∧ (∀j:Fin 8,BoundBooks.verify chart freeChairs actualChairs boundFamilies j=true)
end OriginalBoard8.Tariffs.ActualChartb0bf77f97c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb0bf77f97c
open Finset Invoices ActualAxisWheels
theorem originalRegionalLedger : ActualChartb0bf77f97c.allMeasuredOriginalSalaryAndDivisorFacts := by
 refine ⟨?_,?_,?_,?_,?_⟩
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact smallerActualSeatCertificate
 · intro j
   apply ChairTemplates.full
   fin_cases j <;> decide +kernel
theorem chairsOK : chart.frame.matches freeChairs := originalRegionalLedger.1
theorem menuOK : decide chart.exactMenu=true := originalRegionalLedger.2.1
theorem goalOK : chart.total<chart.scale*(4*(137612+1)) := originalRegionalLedger.2.2.1
theorem coversActualChairs : ∀i:Cell,actualChairs i=allOriginalSeats chart freeChairs i := originalRegionalLedger.2.2.2.1
theorem actualSitsInOwnMenu (q:Board)(f:chart.frame.holds q)(h:∀i,chart.extra i (q i)=true)(i:Cell):q i∈actualChairs i:=by rw [coversActualChairs i]; exact actuallyPermitted chart freeChairs chairsOK q f h i
end OriginalBoard8.Tariffs.ActualChartb0bf77f97c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.ActualChartb0bf77f97c
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=48) (h12:q 11=47) (h42:q 41=57) (omit56:q 55≠8 ∧ q 55≠55) : original q≤550448:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (fun hi=>by subst i; exact omit56)
 have all(j:Fin 8):doublyScopedPage chart freeChairs actualChairs j=true:=BoundBooks.genuine _ _ _ boundFamilies _ (actualFamilyTariffs j) (originalRegionalLedger.2.2.2.2 j)
 exact actualBothBound chart freeChairs actualChairs 137612 q all chairsOK menuOK (by decide) goalOK f h (actualSitsInOwnMenu q f h)
end OriginalBoard8.Tariffs.ActualChartb0bf77f97c
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternOriginalShapeExplicit
/-- Necessary alternatives only; the price upper bounds do not assert either is attained. -/
def nearGeometry(q:Board):Prop:=(q 55=8 ∧ q 39≠15) ∨ (q 55=55 ∧ q 39=15 ∧ q 44=62 ∧ q 9≠3 ∧ q 9≠4 ∧ q 34≠3 ∧ q 34≠4)
private theorem pricedBranch0(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=8):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 obtain ⟨b,h⟩:=EasternForcedTen.full56at8 q p60 p30 p48 p36 p24 p12 p42 p56
 exact ⟨b, fun high=>Or.inl ⟨p56,h high⟩⟩
private theorem pricedBranch1a(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p10:q 9=4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550404:=ActualChart609e275ec9.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1baa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p35:q 34=4) (p10:q 9=3):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550360:=ActualChartb79aa77ce6.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1baba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p35:q 34=4) (p40:q 39=15) (o10:q 9≠3 ∧ q 9≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550456:=ActualChart43c25f2ed3.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1babb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p35:q 34=4) (o10:q 9≠3 ∧ q 9≠4) (o40:q 39≠15):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550416:=ActualChart7967a409f2.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1bab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p35:q 34=4) (o10:q 9≠3 ∧ q 9≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 39=15
 · exact pricedBranch1baba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch1babb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
private theorem pricedBranch1ba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p35:q 34=4) (o10:q 9≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 9=3
 · exact pricedBranch1baa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch1bab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind)
private theorem pricedBranch1bba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p10:q 9=3) (o35:q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550436:=ActualChart7abc11c0cf.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1bbbaa(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p40:q 39=15) (p35:q 34=3) (o10:q 9≠3 ∧ q 9≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550460:=ActualChartba021d01bc.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1bbbaba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p40:q 39=15) (p45:q 44=62) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠3 ∧ q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550468:=ActualChart91a739d712.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind) (by grind)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 exact Or.inr ⟨p56,p40,p45,o10.1,o10.2,o35.1,o35.2⟩
private theorem pricedBranch1bbbabb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p40:q 39=15) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠3 ∧ q 34≠4) (o45:q 44≠62):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550420:=ActualChart4573a1c743.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by grind) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1bbbab(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p40:q 39=15) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠3 ∧ q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 44=62
 · exact pricedBranch1bbbaba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind) (by grind)
 · exact pricedBranch1bbbabb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by grind) (by omega)
private theorem pricedBranch1bbba(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (p40:q 39=15) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 34=3
 · exact pricedBranch1bbbaa q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega) (by grind)
 · exact pricedBranch1bbbab q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by grind)
private theorem pricedBranch1bbbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠4) (o40:q 39≠15):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550448:=ActualChart6b4e7220ab.actual q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind) (by omega) (by omega)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
private theorem pricedBranch1bbb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (o10:q 9≠3 ∧ q 9≠4) (o35:q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 39=15
 · exact pricedBranch1bbba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by grind) (by omega)
 · exact pricedBranch1bbbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind) (by omega) (by omega)
private theorem pricedBranch1bb(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (o10:q 9≠4) (o35:q 34≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 9=3
 · exact pricedBranch1bba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch1bbb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by grind) (by omega)
private theorem pricedBranch1b(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55) (o10:q 9≠4):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 34=4
 · exact pricedBranch1ba q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
 · exact pricedBranch1bb q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega) (by omega)
private theorem pricedBranch1(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (p56:q 55=55):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e:q 9=4
 · exact pricedBranch1a q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
 · exact pricedBranch1b q p60 p30 p48 p36 p24 p12 p42 (by omega) (by omega)
private theorem pricedBranchother(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57) (o56:q 55≠8 ∧ q 55≠55):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 have actualUpper: original q≤550448:=ActualChartb0bf77f97c.actual q p60 p30 p48 p36 p24 p12 p42 (by grind)
 refine ⟨le_trans actualUpper (by decide),?_⟩
 intro high
 omega
theorem wholeOriginalSelective57(q:Board)(p60:q 59=0)(p30:q 29=63)(p48:q 47=7)(p36:q 35=56)(p24:q 23=48)(p12:q 11=47)(p42:q 41=57):original q≤550468 ∧ (4*137615<original q → nearGeometry q):=by
 by_cases e0:q 55=8
 · exact pricedBranch0 q p60 p30 p48 p36 p24 p12 p42 (by omega)
 by_cases e1:q 55=55
 · exact pricedBranch1 q p60 p30 p48 p36 p24 p12 p42 (by omega)
 exact pricedBranchother q p60 p30 p48 p36 p24 p12 p42 (by grind)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternOriginalShapeExplicit
end
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := fun q a b c d e f g => (OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.EasternOriginalShapeExplicit.wholeOriginalSelective57 q a b c d e f g).1
