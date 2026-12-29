import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2
/- The normalized Delacorte score follows @thehalvo and @sbkoth; Pavlovsky reported the value for the 8 by 8 board. We certify every original board by sparse assignment prices and exact joint centroid bounds. -/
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
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.Invoices.Premiums
def feeRow(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(good:Cell→Cell→Bool)(B:ℤ)(i:Cell):Bool:=
 (seats i).all fun s=>if c.quickAllow m i s then decide (c.salary i s+(if good i s then 0 else B)≤c.row i+c.col s)else true
def feePage(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(good:Cell→Cell→Bool)(B:ℤ)(j:Fin 8)(codes:WheelPages.Codes):Bool:=
 ((List.finRange 8).all fun k=>feeRow c m seats good B (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;WheelPages.fast (c.purse d) c.frame m d (c.rate d) seats codes)
theorem noOutside(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(good:Cell→Cell→Bool)(B:ℤ)(codes:WheelPages.Codes)(q:Board)
 (all:∀j:Fin 8,feePage c m seats good B j codes=true) (valid:c.frame.matches m)
 (men:decide c.exactMenu=true)(pos:0<c.scale)(pay:0≤B)(low:c.total-B<c.scale*550472)
 (f:c.frame.holds q)(h:∀i,c.extra i (q i)=true)(board:∀i,q i∈seats i)(high:550468<original q):
 ∀i,good i (q i)=true:=by
 intro mark
 by_contra off
 have outside:good mark (q mark)=false:=by cases e:good mark (q mark) <;> simp_all
 let row:=fun i:Cell=>c.row i-(if i=mark then B else 0)
 have cor:c.scale*original q≤((∑i,row i)+∑s,c.col s)-∑d∈Icc 1 32,c.low d:=by
   apply wholeOriginalBoardCeiling q c.scale c.pay (fun i s=>s=q i) (fun _=>rfl) row c.col c.low
   · intro i s ih
     subst s
     let j:Fin 8:=⟨i.val/8,by omega⟩
     let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
     obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
     have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
     have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
     change feeRow c m seats good B (tile j k)=true at ok
     rw [index] at ok
     have sm:=List.all_eq_true.mp ok (q i) (board i)
     have allowed:c.quickAllow m i (q i)=true:=(c.allowCorrect m valid i _).symm.trans (c.permitted q f h i)
     have priced:c.salary i (q i)+(if good i (q i) then 0 else B)≤c.row i+c.col (q i):=of_decide_eq_true (by simpa only [allowed,if_true] using sm)
     rw [c.trueSalary i _ men]
     by_cases eq:i=mark
     · have bad:good i (q i)=false:=by simpa only [eq] using outside
       simp only [bad,Bool.false_eq_true,if_false] at priced
       simp only [row,if_pos eq]
       omega
     · simp only [row,if_neg eq,sub_zero]
       split at priced <;> omega
   · intro d hd
     obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
     let j:Fin 8:=⟨(d-1)/4,by omega⟩
     let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
     obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
     have paid0:=List.all_eq_true.mp bills k (List.mem_finRange k)
     have index:divisor j k=d:=by dsimp [divisor,j,k];omega
     dsimp only at paid0
     rw [index] at paid0
     have paid:=WheelPages.sound _ _ _ _ _ _ _ paid0
     have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
     have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
     have nonnegative:0≤c.rate d:=by rw [rate];positivity
     have b:=ActualNumberedPairScope.paid (c.purse d) c.frame m valid q d (c.rate d) seats nonnegative f board paid
     change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
     rw [←mul_assoc,←rate]
     exact b
 have total:((∑i,row i)+∑s,c.col s)-∑d∈Icc 1 32,c.low d = c.total-B:=by
   simp only [row,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Sheet.total];ring
 rw [total] at cor
 have bound:550472≤original q:=OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q high
 exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bound (le_of_lt pos))) (lt_of_le_of_lt cor low)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.Invoices.Premiums
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.WesternSurcharge
open Finset Invoices
def words:Array ℕ:=#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]
def good(i s:Cell):Bool:=(words[i.val]?.getD 0).testBit s.val
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.WesternSurcharge
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8
namespace AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard31
open Tariffs
theorem covers
 (low:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 41=1 ∨ q 41=6 ∨ q 41=15 ∨ q 41=55),original q≤550464)
 (at8rest:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=8) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=6 ∨ q 55=15 ∨ q 55=48 ∨ q 55=55 ∨ q 55=62),original q≤550392)
 (hard:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=8) (_h56:q 55=1) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true),original q≤550468)
 (at48a:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=48) (_h56:q 55=1) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=1),original q≤550464)
 (at48rest:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=48) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=6 ∨ q 55=8 ∨ q 55=15 ∨ q 55=55 ∨ q 55=62),original q≤550468)
 (at62left:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=62) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=1 ∨ q 55=6 ∨ q 55=8 ∨ q 55=15),original q≤550468)
 (at62right:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=31) (_h42:q 41=62) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=48 ∨ q 55=55),original q≤550436)
 (q:Board)(A:q 59=0)(B:q 29=63)(C:q 47=7)(D:q 35=56)(X:q 23=57)(Y:q 11=31)(held:∀i,Tariffs.WesternSurcharge.good i (q i)=true):original q≤550468:=by
 have seven(i:Cell)(hi:i=41 ∨ i=55)(away:q i≠57):q i=1 ∨ q i=6 ∨ q i=8 ∨ q i=15 ∨ q i=48 ∨ q i=55 ∨ q i=62:=by
  have t:∀k p:Cell,(k=41 ∨ k=55) → Tariffs.WesternSurcharge.good k p=true → p≠57 → p=1 ∨ p=6 ∨ p=8 ∨ p=15 ∨ p=48 ∨ p=55 ∨ p=62:=by decide +kernel
  exact t i _ hi (held i) away
 have neq (i j:Cell)(u:i≠j):q i≠q j:=fun e=>u (q.injective e)
 have w42:=seven 41 (Or.inl rfl) (by rw [←X];exact neq _ _ (by decide))
 have w56:=seven 55 (Or.inr rfl) (by rw [←X];exact neq _ _ (by decide))
 have ab:q 55≠q 41:=neq _ _ (by decide)
 by_cases z:q 41=1 ∨ q 41=6 ∨ q 41=15 ∨ q 41=55
 · have paid:=low q A B C D X Y held z
   omega
 by_cases eight:q 41=8
 · by_cases one:q 55=1
   · have paid:=hard q A B C D X Y eight one held
     omega
   · have paid:=at8rest q A B C D X Y eight held (by grind only)
     omega
 by_cases forty:q 41=48
 · by_cases one:q 55=1
   · have paid:=at48a q A B C D X Y forty one held one
     omega
   · have paid:=at48rest q A B C D X Y forty held (by grind only)
     omega
 have last:q 41=62:=by grind only
 by_cases first:q 55=1 ∨ q 55=6 ∨ q 55=8 ∨ q 55=15
 · have paid:=at62left q A B C D X Y last held first
   omega
 · have paid:=at62right q A B C D X Y last held (by grind only)
   omega
end AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard31
end OriginalDelacorteEightLiteral24At48.OriginalBoard8
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,41,53],#[11,23,29,35,47,59],#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[6045,(-888),1999,0,0,1999,4047,6045],#[(-6934),(-4935),(-4935),17592186044416,40787,(-4047),(-1999),0],#[(-10980),(-8932),17592186044416,17592186044416,17592186044416,17592186044416,(-6045),17592186044416],#[(-271200),(-269152),17592186044416,0,(-268263),(-266265),(-266265),(-258270)]],(-22),(-282180),2^60⟩ ⟨donors6,true,#[#[0,(-10191),(-12239),(-6045),(-6045),(-12239),(-10191),0],#[(-767371),(-777561),(-781633),(-736503),(-736503),(-781633),(-742918),(-800015)],#[17592186044416,832660,17592186044416,17592186044416,17592186044416,17592186044416,820397,810206],#[0,(-10191),17592186044416,17592186044416,17592186044416,17592186044416,(-22405),(-32645)]],(-26),8191,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[1036,740,444,148,(-148),(-444),(-740),(-1036)]),(-35),2424,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[(-114195),(-114195),(-81427),(-114195),(-114195),(-81427),(-114195),(-114195)],#[32768,0,0,0,0,0,0,0],#[120339,118291,17592186044416,17592186044416,17592186044416,17592186044416,120339,118291],#[(-4096),0,(-4096),0,45130,(-4096),12214,(-4096)]],(-28),0,2^60⟩ ⟨donors10,true,#[#[11795,11795,44563,11795,11795,44563,11795,11795],#[0,17592186044416,0,0,0,0,18235,0],#[(-1623645),(-1619549),17592186044416,17592186044416,17592186044416,17592186044416,(-1631343),(-1631343)],#[0,32842,0,4096,16458,0,4096,0]],(-28),(-1619548),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,139264,126976,126976,126976,126976,139264,17592186044416],#[(-102400),(-102400),(-102400),(-102400),(-102400),(-102400),(-94208),(-102400)],#[0,(-24576),(-24576),(-4096),(-4096),(-24576),(-24576),0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,0,0,0,24576,0,0],#[4096,0,0,0,0,0,0,4096],#[(-8266),(-74),(-8266),0,0,(-8266),(-8266),(-8266)]],(-28),(-20554),2^60⟩
def donors14:Donors:=⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[24292,6144,6144,0,0,32694,18358,24292],#[(-30227),(-24292),(-12078),17592186044416,0,0,(-6144),(-210)],#[1619240,1631454,17592186044416,17592186044416,17592186044416,17592186044416,1643323,17592186044416],#[(-1643323),(-1637388),17592186044416,17592186044416,17592186044416,17592186044416,(-1619240),(-1613306)]],(-28),(-1),2^60⟩ ⟨donors14,true,#[#[(-179200),(-185344),(-170798),(-203492),(-203492),(-170798),(-199803),(-179200)],#[(-3874),(-9882),(-185),17592186044416,17592186044416,0,(-22035),(-34039)],#[17592186044416,213374,17592186044416,17592186044416,17592186044416,17592186044416,195362,189218],#[30165,24157,17592186044416,17592186044416,17592186044416,17592186044416,12004,0]],(-28),6144,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-592),(-296),(-296),7822,0,0,0,(-296),0,0,0,0,(-296),0,0,0,0,0,0,0,0,7822,(-296),0,0,0,0,0,0,0,(-296),0,0,0,0,0,0,(-296),888,0,0,0,0,0,0,7822,0,7822,0,0,0,0,7822,0,0,0,7822,(-6712),(-296),7822,0,0],#[0,(-3677),(-7822),0,0,(-1480),(-16014),0,(-16014),0,0,0,0,0,0,(-9080),(-7822),0,0,0,0,0,0,(-888),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-7896),0,0,0,0,0,0,5379,0,0,592,0,0,592,(-7600),0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,0,0,(-4170),20406,28598],#[(-81772),(-57196),(-49004),37086,17592186044416,(-20406),4170,12362],#[(-118858),(-94282),(-86090),0,17592186044416,(-57492),(-32916),(-24724)]],(-28),(-77898),2^60⟩ ⟨donors16,true,#[#[28598,20406,(-4170),0,0,(-4170),17592186044416,17592186044416],#[(-28598),(-36790),(-61366),17592186044416,17592186044416,(-135094),(-143286),(-167862)],#[139264,137068,106496,17592186044416,17592186044416,32768,24576,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,339968,339968,339968,339968,339968,352256,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-24576),(-24576),(-4096),(-4096),(-24576),(-24576),0]],(-21),319488,2^60⟩ ⟨donors17,true,#[#[17592186044416,12288,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),0]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-12288),0,0,(-12288),(-24576),0,0,(-20455),0,0,0,0,4688,0,(-27956),0,0,0,0,0,0,4688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16976,0,0,0,0,0,0,0,4688,0,0,0,0,0,0,4688,0,0,0,(-56752),0,0,(-19888),0,0],#[0,(-53840),0,0,0,0,(-53840),0,(-78416),0,0,0,0,0,0,(-28697),0,0,0,0,0,0,0,0,(-90704),0,0,0,0,0,0,0,233151,0,0,0,0,0,0,0,192463,0,0,0,0,0,0,45821,(-135168),0,0,0,0,0,0,(-36864),0,0,0,0,0,0,(-61440),0],7,(-7),3072⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,(-40960),(-40960),(-40960),(-40960),(-40960),(-40960),17592186044416],#[40960,0,0,0,12288,0,0,40960],#[0,0,0,0,0,0,0,0]],(-21),(-36352),2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-28672),(-28672),(-28672),(-28672),(-28672),(-28672),(-28672)],#[0,0,0,0,0,0,0,0]],(-21),(-24064),2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-102474),0,0,(-102474),(-118858),0,(-205368),0,0,0,0,0,0,(-54877),(-156216),0,0,0,0,0,0,(-69706),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-69706),0,0,0,0,0,0,(-69706),(-61514),0,0,0,0,0,0,(-102474),0,0,(-69706),(-53322),0,(-69706),(-86090),0],#[0,(-81920),0,0,0,0,0,0,11795,0,0,0,0,0,0,32768,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16384,0,0,0,0,0,0,37357,0,0,0,0,0,0,32768,0],(-7),(-7),32693⟩
def donors21:Donors:=⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[20024,61156,65400,89976,89976,77614,72013,20024],#[(-41133),0,17592186044416,17592186044416,17592186044416,17592186044416,(-8118),17592186044416],#[(-72568),(-47672),0,17592186044416,17592186044416,0,(-39554),(-51916)]],(-21),(-1),2^60⟩ ⟨donors21,true,#[#[(-550776),(-521956),(-493186),(-480824),(-480824),(-498614),(-524695),(-550776)],#[17592186044416,(-4397192),17592186044416,17592186044416,17592186044416,17592186044416,(-4379253),(-4405334)],#[(-1105636),(-1068402),(-1043826),17592186044416,17592186044416,(-1043826),(-1086341),(-1097222)]],(-21),(-5988722),2^60⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,0,24576,0,0,0,0,0,49078,24576,0,0,0,0,24576,10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49078,24576,0,0,0,0,24576,10240,0,12214,24576,0,0,24576,(-6218),0,0,0,49078,0,0,49078,0,0],#[0,0,(-10240),6218,6218,(-10240),0,0,0,6218,0,0,0,0,(-12214),0,(-10240),0,0,0,0,0,0,(-10240),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6218,(-10240),0,0,0,0,0,0,(-10240),0,18432,0,0,0,0,0,0,0,0,(-10240),6218,6218,(-10240),0,0],0,0,0⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,6144,6144,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,0,(-22528),0,0,(-22528),6144,0,0,6144,(-22528),0,0,(-22528),6144,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,16384,16384,0,0,0,0,4096,(-16384),0,0,(-16384),4096,0,0,(-16384),0,0,0,0,(-16384),0,16384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,(-16384),(-16384),0,0,0],#[0,0,(-20480),12362,0,(-20480),0,0,0,(-20480),0,0,0,0,(-20480),0,(-20480),0,0,0,0,0,0,(-20480),12362,0,0,0,0,0,0,0,(-32768),0,0,0,0,0,0,(-32768),(-20480),0,0,0,0,0,0,(-20480),0,(-20480),0,0,0,0,(-20480),0,0,0,(-20480),12362,0,(-20480),0,0],0,0,(-16384)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,44982,0,0,12288,0,0,0,(-12288),32768,0,0,8192,(-12288),0,12288,32768,0,0,0,0,32768,44982,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,32768,0,0,0,0,32768,12288,0,4022,24576,0,0,0,(-74),0,0,0,44982,0,0,12288,0,0],#[0,0,(-20554),(-8266),(-8266),(-20554),0,0,0,(-8192),0,0,0,0,0,0,(-20554),0,0,0,0,0,0,(-20554),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-20554),0,0,0,0,0,0,(-20554),0,4022,0,0,0,0,8118,0,0,0,(-20554),(-8266),(-8266),(-20554),0,0],0,0,(-8266)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-296022),0,0,0,0,0,0,(-307940),0,0,0,0,0,0,(-307940),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-294542),0,0,0,0,0,0,(-294542),0,(-294246),0,0,0,0,(-298342),0,0,0,(-293950),(-349542),(-306164),(-293950),0,0],#[0,3800,0,0,0,0,(-296),0,3800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-55296),0,0,0,0,0,0,210500,(-147456),0,0,0,0,0,0,31830,(-276480),0,0,0,0,0,0,13398,0,0,0,0,0,0,13398,0],0,0,(-276110)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,(-56147),(-68435),0,0,(-98723),(-61859),0,(-80723),0,0,0,0,0,0,(-37283),(-93011),0,0,0,0,0,0,(-49571),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30165,(-104522),0,0,0,0,0,0,(-61082),(-92234),0,0,0,0,0,0,(-48794),0,0,(-85473),0,0,(-85658),(-73370),0],#[0,24576,0,0,0,0,24391,0,0,0,0,0,0,0,0,43440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-11511),0,0,0,0,0,0,31929,0,0,0,0,0,0,7353,0],0,0,(-48794)⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,16384,0,0,16384,0,0,0,49152,4096,20480,(-28672),(-12288),16384,0,0,0,(-28672),0,0,20480,0,0,0,0,(-28672),0,0,20480,0,0,0,16384,(-12288),(-28672),20480,(-12288),49152,0,0,0,49152,0,0,16384,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-28672),(-28672),0,0,0,0,0,(-16384),0,0,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,16384,0,0,0,0,0,0,0,(-28672),0,0,0,0,0,0,(-28672),0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,(-28672),16384,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,16384,(-8192),(-8192),32768,0,0,0,32768,(-14336),0,0,4096,32768,0,0,(-8192),0,0,0,0,(-8192),0,0,(-8192),0,0,0,0,(-8192),0,0,16384,(-14336),0,0,(-14336),16384,0,0,0,32768,(-8192),(-8192),32768,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-16384),8192,8192,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,(-22528),8192,0,0,0,0,8192,0,(-22528),8192,0,0,0,0,8192,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),8192,8192,(-16384),0,0,0,0,0,(-22528),0,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,71532,81920,0,0,155648,139264,0,26131,102474,0,0,0,0,0,172032,16384,0,0,0,0,0,0,155648,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-12214),0,0,0,0,0,0,127050,(-28598),(-38641),0,0,0,0,0,117304,0,0,(-12214),0,0,61514,84536,0],#[0,65536,81920,0,0,155648,165691,0,26131,96478,0,0,0,0,0,172032,16384,0,0,0,0,0,0,155648,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-12214),0,0,0,0,0,0,127050,(-28598),0,0,0,0,0,0,117304,0,0,(-12214),0,0,61514,84536,0],0,0,143434⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,470016,183296,495616,391908,495616,164864,2688000,270336,495616,828120,933814,495616,495616,142336,1314816,495616,572416,122880,4887552,409600,495616,495616,1387742,196608,6974464,215040,1323304,460800,356352,572416,6773760,32768,379904,418816,495616,32768,495617,32768,988234,1443470,329728,32768,7275520,183296,1122378,414720,999350,32768,1608260,521216,495616,495616,409600,32768,8881152,32768,444416,495616,1454080],#[0,2873122,1941430,1552384,1552384,1941430,2860785,0,2860489,1552384,897024,602112,602112,897024,1552384,2873764,1941430,897024,360448,131072,131072,360448,897024,1941430,1552384,602112,131072,0,0,131072,602112,0,1552384,602112,131072,0,0,131072,602112,1552384,1941430,897024,360448,131072,131072,360448,897024,1941430,2867126,1564598,897024,602112,602112,897024,1560502,2880401,0,0,1941430,1552384,1552384,1941430,2873764,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[],#[],#[13],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[10,20],#[],#[6,14,21],#[],#[22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,36028797018996802,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007199252593508222
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,(-296)⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=41 → s=1 ∨ s=6 ∨ s=15 ∨ s=55) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
open Finset Invoices ActualAxisWheels
theorem allPaid (j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
 have p0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 fin_cases j
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
end OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 41=1 ∨ q 41=6 ∨ q 41=15 ∨ q 41=55) : original q≤550464:=by
 have f:chart.frame.holds q:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
 exact actualBothBound chart freeChairs seats 137616 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western31WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[0,(-4096),(-2048),0,0,(-2048),(-4096),0],#[(-8088),(-6040),652,17592186044416,2048,0,(-2048),0],#[(-14232),(-12288),17592186044416,0,0,75293,(-8192),2048]],(-20),(-16280),2^60⟩ ⟨donors6,true,#[#[2048,0,2048,2048,2048,2048,0,2048],#[46282,2048,0,0,0,2048,2048,0],#[2048,0,17592186044416,17592186044416,17592186044416,17592186044416,0,0]],(-26),2048,2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[17577,12555,7533,2511,(-2511),(-7533),(-12555),(-17577)]),(-42),(-926),2^60⟩ ⟨donors8,true,(Array.replicate 6 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-40),4096,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[504558,506267,541422,504558,504558,541422,504558,504558],#[(-500801),(-500801),(-502197),(-501453),(-500801),(-502849),(-502197),(-504558)],#[0,652,17592186044416,17592186044416,17592186044416,17592186044416,(-1709),0],#[(-47482),(-44965),(-48135),(-652),0,(-48878),(-48135),(-47482)]],(-28),(-47483),2^60⟩ ⟨donors10,true,#[#[0,0,35155,0,0,0,(-652),0],#[652,17592186044416,0,0,0,0,0,(-652)],#[652,652,17592186044416,17592186044416,17592186044416,17592186044416,0,0],#[(-6790),32501,(-7442),40040,40040,(-7442),30387,(-7442)]],(-28),(-7442),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,0,0,0,30250,6522,0],#[20480,0,0,20480,20480,0,0,20480],#[(-10618),(-5466),(-10618),0,0,(-10618),(-10618),(-10618)]],(-28),(-22906),2^60⟩ ⟨donors13,true,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[504558,504558,504558,504558,504558,534900,504558,504558],#[0,0,0,0,0,0,0,0],#[(-10618),26,(-10618),0,(-10618),(-10618),(-10618),(-10618)]],(-28),493940,2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[0,(-76937),(-35494),0,(-20819),(-12288),(-6144),0],#[(-196673),(-188964),(-181998),17592186044416,0,(-85690),(-119736),(-113592)],#[(-8531),0,17592186044416,17592186044416,17592186044416,17592186044416,68406,75372]],(-26),(-128267),2^60⟩ ⟨donors14,true,#[#[0,6144,(-12288),0,0,8531,14675,20819],#[0,6144,12288,17592186044416,17592186044416,33107,53378,45395],#[0,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,39251,47782]],(-28),66214,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,279924,274158,274158,279924,0,0,0,277328,0,0,0,0,275215,0,279924,0,0,0,0,0,0,275215,274158,0,0,0,0,0,0,0,274158,0,0,0,0,0,0,274158,279180,0,0,0,0,0,0,279924,0,271393,0,0,0,0,282689,0,0,0,271393,274158,274158,279924,0,0],#[0,(-8531),(-339),0,0,10136,0,0,0,0,0,0,0,0,0,0,10136,0,0,0,0,0,0,404,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4370,0,0,0,0,0,0,(-339),(-3822),0,0,0,0,0,0,(-5935),0,0,(-339),0,0,(-339),(-5935),0],0,0,279584⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,147352,182363,180120,204696,212888],#[(-352243),(-317231),(-319475),(-225919),17592186044416,(-245747),(-221171),(-212888)],#[(-126324),(-85064),(-93556),0,17592186044416,(-19828),4748,12940]],(-28),(-126415),2^60⟩ ⟨donors16,true,#[#[3170,(-5022),(-10618),0,0,1670,17592186044416,17592186044416],#[(-3170),(-11362),(-19554),17592186044416,17592186044416,(-44130),(-49687),(-57918)],#[54748,49152,40960,17592186044416,17592186044416,16384,8192,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,(-4096),(-4096),(-4096),(-4096),(-4096),8192,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,0,0,20480,20480,0,0,0]],(-21),0,2^60⟩ ⟨donors17,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[663278,663278,663278,683758,683758,663278,663278,663278]],(-21),667374,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-189173),(-127354),(-127354),(-189173),(-158348),0,0,(-217571),0,0,0,0,(-195212),0,(-242147),0,0,0,0,0,0,(-195212),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-137490),0,0,0,0,0,0,0,(-195212),0,0,0,0,0,0,(-126911),0,0,0,(-256652),0,0,(-197260),0,0],#[0,36864,0,0,0,0,36864,0,0,0,0,0,0,0,0,59222,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67688,(-61440),0,0,0,0,0,0,55400,(-110592),0,0,0,0,0,0,30824,0,0,0,0,0,0,22424,0],7,(-7),(-106125)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[36864,0,0,0,0,0,0,36864],#[606958,606958,611054,606958,606958,611054,606958,606958]],(-21),611566,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[36864,0,0,0,0,0,0,36864],#[0,0,4096,0,0,0,0,0]],(-21),4608,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-72058),0,0,(-72058),(-65810),0,0,0,0,0,0,0,0,(-40856),(-71315),0,0,0,0,0,0,(-69358),0,0,0,0,0,0,0,0,(-652),0,0,0,0,0,0,652,(-71406),0,0,0,0,0,0,(-69358),(-117453),0,0,0,0,0,0,(-87477),0,0,(-68301),3757,3757,(-68301),(-63384),0],#[0,(-63762),0,0,0,0,(-34099),0,0,0,0,0,0,0,0,(-1331),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-31307),0,0,0,0,0,0,(-1331),0,0,0,0,0,0,(-274),0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,48911,146158,122639,122639,0,0,0,149328,0,0,0,0,147215,0,131444,0,0,0,0,0,0,132096,50750,0,0,0,0,0,0,0,72430,0,0,0,0,0,0,146158,130700,0,0,0,0,0,0,82292,0,121582,0,0,0,0,154689,0,0,0,121582,146158,146158,131444,0,0],#[0,(-209711),(-358772),0,0,(-211316),(-201180),0,0,0,0,0,0,0,0,(-176878),(-309620),0,0,0,0,0,0,(-152302),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-235892),0,0,0,0,0,0,(-226030),(-205002),0,0,0,0,0,0,(-204350),0,0,(-162816),0,0,(-162816),(-202511),0],(-5),(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,46726,0,0,46726,0,0,0,3170,28672,0,0,28672,(-8570),0,46726,28672,0,0,0,0,28672,47378,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10240,28672,0,0,0,0,28672,10240,0,0,28672,0,0,28672,8531,0,0,0,10240,0,0,46726,0,0],#[0,0,(-10240),8570,0,(-10240),0,0,0,11740,0,0,0,0,9627,0,(-10240),0,0,0,0,0,0,(-10240),8570,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8570,(-10984),0,0,0,0,0,0,(-10240),0,8570,0,0,0,0,(-3170),0,0,0,(-10240),0,8570,(-10240),0,0],0,0,0⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,983790,989934,0,0,0,0,0,969454,961262,961262,953070,0,0,0,983790,961262,0,0,961262,983790,0,0,989934,961262,0,0,961262,989934,0,0,0,969454,961262,961262,953070,0,0,0,0,0,989934,989934,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,983790⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,12288,12288,0,0,0,0,15458,(-16384),(-8192),0,(-16384),4096,0,0,(-17780),0,0,0,0,(-16384),0,12288,0,0,0,0,0,0,0,12288,0,0,0,0,0,(-8192),12288,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,(-8192),(-16384),0,0,0,0,0,12288,12288,0,0,0],#[0,0,8192,0,0,8192,0,0,0,8192,0,0,0,0,8192,0,8192,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,(-652),0,0,0,0,0,0,0,8192,0,0,0,0,0,0,9588,0,8192,0,0,0,0,18836,0,0,0,8192,0,0,8192,0,0],0,0,12288⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,42630,0,0,12288,0,0,0,(-12288),36864,0,0,6522,26,0,42630,36864,0,0,0,0,36864,13032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11636,6614,0,0,0,0,6614,12288,0,(-6522),30342,0,0,0,2009,0,0,0,12288,0,0,12288,0,0],#[0,0,93288,105576,116195,93288,0,0,0,103567,0,0,0,0,112099,0,93288,0,0,0,0,0,0,93941,105576,0,0,0,0,0,0,0,105576,0,0,0,0,0,0,105576,92545,0,0,0,0,0,0,93288,0,105550,0,0,0,0,117864,0,0,0,93288,105576,116195,93288,0,0],0,0,105576⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,3170,0,0,0,0,0,0,3170,0,0,0,0,0,0,9862,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-65197),0,0,0,0,0,0,8531,0,0,0,9862,0,0,8531,0,0],#[0,(-279245),0,0,0,0,(-270714),0,0,0,0,0,0,0,0,(-270714),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-280576),(-352973),0,0,0,0,0,0,(-262144),(-481997),0,0,0,0,0,0,(-273884),0,0,0,0,0,0,(-273884),0],0,0,(-252282)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,124719,145434,0,0,124615,86016,0,0,0,0,0,0,0,0,110592,143047,0,0,0,0,0,0,98304,0,0,0,0,0,0,0,0,45395,0,0,0,0,0,0,0,45995,0,0,0,0,0,0,(-86016),58635,0,0,0,0,0,0,13892,0,0,62353,0,0,41534,(-232559),0],#[0,0,0,0,0,0,(-74641),0,0,0,0,0,0,0,0,(-58283),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-110592),0,0,0,0,0,0,(-149295),0,0,0,0,0,0,(-124719),0],0,0,0⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,926446,910062,910062,959214,0,0,0,959214,914158,930542,930542,897774,959214,0,0,910062,930542,0,0,930542,910062,0,0,910062,930542,0,0,930542,910062,0,0,926446,897774,881390,881390,897774,959214,0,0,0,959214,910062,910062,959214,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-40960),0,0,0,0,0,0,(-28672),(-12288),(-12288),(-28672),0,0,0,(-28672),0,0,0,0,(-28672),0,0,(-12288),0,0,0,0,(-12288),0,(-40960),(-12288),0,0,0,0,(-12288),0,0,(-28672),0,0,0,0,(-28672),0,0,0,(-28672),(-12288),(-12288),(-28672),0,0,0,0,0,0,(-40960),0,0,0],0,0,897774⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,40960,0,0,40960,0,0,0,40960,12288,0,0,0,40960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40960,12288,0,0,(-6144),24576,0,0,0,24576,0,0,24576,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-12288),(-12288),0,0,0,0,(-9118),(-24576),0,0,(-24576),(-11231),0,0,(-24576),0,0,0,0,(-24576),0,(-12288),0,0,0,0,0,0,0,(-12288),0,0,0,0,0,0,(-12288),0,(-30720),0,0,0,0,(-24576),0,0,0,(-24576),0,0,(-24576),0,0,0,0,0,(-12288),(-12288),0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,47300,63775,0,0,100639,84164,0,0,30916,0,0,0,0,0,116932,16475,0,0,0,0,0,0,100548,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-42930),0,0,0,0,0,0,41234,(-59314),(-73193),0,0,0,0,0,24759,0,0,(-40425),0,0,(-3561),11010,0],#[0,46608,61179,0,0,98043,114427,0,0,30224,0,0,0,0,0,116932,16475,0,0,0,0,0,0,100548,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-42930),0,0,0,0,0,0,41234,(-59314),0,0,0,0,0,0,24759,0,0,(-42930),0,0,(-6066),10318,0],0,0,57618⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,476160,183296,519337,391168,1106670,164864,2688000,143360,678912,1106670,1106671,151552,1106670,183296,818111,1106670,576512,1106670,4887552,409600,1106670,806912,1441107,1106670,6974464,223232,1106670,460800,356352,576512,6773760,32768,408576,443392,1964169,32768,5152768,32768,994682,1460498,329728,32768,7275520,183296,1106670,1106670,1106671,32768,1704960,525312,2068011,1106670,397312,32768,8881152,32768,436224,1448758,1390507],#[0,2850203,1934982,1548288,1548288,1934982,2858734,0,0,1551458,897024,602112,602112,897024,1549345,2883036,1934982,897024,360448,131072,131072,360448,897024,1935634,1548288,602112,131072,0,0,131072,602112,0,1548288,602112,131072,0,0,131072,602112,1548288,1934238,897024,360448,131072,131072,360448,897024,1934982,2854912,1548288,897024,602112,602112,897024,1556819,2855565,0,0,1934982,1548288,1548288,1934982,2857404,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[10],#[],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,18,27],#[],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4647996290423095360,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007199252593507966
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-5022)⟩,⟨1,1,(-4096)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137598+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=6 ∨ s=15 ∨ s=48 ∨ s=55 ∨ s=62) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
theorem allPaid (j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
 have p0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 fin_cases j
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
end OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=8) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=6 ∨ q 55=15 ∨ q 55=48 ∨ q 55=55 ∨ q 55=62) : original q≤550392:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
 exact actualBothBound chart freeChairs seats 137598 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western31WithPrinted42At8AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
open Finset
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.Invoices.Joint
def supplementRow(c:Sheet)(seats:Cell→List Cell)(extra:Cell→Cell→ℤ)(i:Cell):Bool:=
 (seats i).all fun s=>decide (c.salary i s+extra i s≤c.row i+c.col s)
def bundlePage(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(extra:Cell→Cell→ℤ)(j:Fin 8)(codes:WheelPages.Codes):Bool:=
 ((List.finRange 8).all fun k=>supplementRow c seats extra (tile j k)) &&
 ((List.finRange 4).all fun k=>let d:=divisor j k;WheelPages.fast (c.purse d) c.frame m d (c.rate d) seats codes)
def cash(c:Sheet)(special:Finset ℕ)(L:ℤ):ℤ:=((∑i,c.row i)+∑s,c.col s)-((∑d∈Icc 1 32\special,c.low d)+L)
theorem originalBound(c:Sheet)(m:ℕ)(seats:Cell→List Cell)(extra:Cell→Cell→ℤ)(codes:WheelPages.Codes)(special:Finset ℕ)(floor:ℤ)(q:Board)
 (inside:special⊆Icc 1 32)(all:∀j:Fin 8,bundlePage c m seats extra j codes=true) (valid:c.frame.matches m)
 (men:decide c.exactMenu=true)(pos:0<c.scale)(low:cash c special floor<c.scale*550472)
 (f:c.frame.holds q)(board:∀i,q i∈seats i)
 (together:floor≤(∑d∈special,bank c.scale c.pay q d)+∑i,extra i (q i)):original q≤550468:=by
 have one(i:Cell):prize c.scale c.pay i (q i)+extra i (q i)≤c.row i+c.col (q i):=by
   let j:Fin 8:=⟨i.val/8,by omega⟩
   let k:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
   obtain ⟨rows,_⟩:=Bool.and_eq_true_iff.mp (all j)
   have ok:=List.all_eq_true.mp rows k (List.mem_finRange k)
   have index:tile j k=i:=Fin.ext (by dsimp [tile,j,k];omega)
   change supplementRow c seats extra (tile j k)=true at ok
   rw [index] at ok
   rw [c.trueSalary i _ men]
   exact of_decide_eq_true (List.all_eq_true.mp ok (q i) (board i))
 have regular(d:ℕ)(hd:d∈Icc 1 32):c.low d≤bank c.scale c.pay q d:=by
   obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hd
   let j:Fin 8:=⟨(d-1)/4,by omega⟩
   let k:Fin 4:=⟨(d-1)%4,Nat.mod_lt _ (by decide)⟩
   obtain ⟨_,bills⟩:=Bool.and_eq_true_iff.mp (all j)
   have paid0:=List.all_eq_true.mp bills k (List.mem_finRange k)
   have index:divisor j k=d:=by dsimp [divisor,j,k];omega
   dsimp only at paid0
   rw [index] at paid0
   have paid:=WheelPages.sound _ _ _ _ _ _ _ paid0
   have phi:(d.totient:ℤ)=fastPhi d:=trueTotients ⟨d,by omega⟩
   have rate:c.rate d=c.scale*(d.totient:ℤ):=by simp [Sheet.rate,phi]
   have nonnegative:0≤c.rate d:=by rw [rate];positivity
   have b:=ActualNumberedPairScope.paid (c.purse d) c.frame m valid q d (c.rate d) seats nonnegative f board paid
   change c.low d≤c.scale*((d.totient:ℤ)*physicalSquare d q)+∑i,c.pay d i (q i)
   rw [←mul_assoc,←rate]
   exact b
 have rb:=Finset.sum_le_sum (s:=(univ:Finset Cell)) (fun i _=>one i)
 rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp q c.col] at rb
 have db:=Finset.sum_le_sum (s:=Icc 1 32\special) (fun d hd=>regular d (Finset.mem_sdiff.mp hd).1)
 have cover: (∑d∈Icc 1 32\special,bank c.scale c.pay q d)+(∑d∈special,bank c.scale c.pay q d)=∑d∈Icc 1 32,bank c.scale c.pay q d:=sum_sdiff inside
 have paid:c.scale*original q≤cash c special floor:=by
   rw [exactPayroll q c.scale c.pay];unfold cash;omega
 by_contra! high
 have next:=OriginalGridArithmetic.strictHighReallyPaysNextWholeScore q high
 exact (not_lt_of_ge (mul_le_mul_of_nonneg_left next (le_of_lt pos))) (lt_of_le_of_lt paid low)
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.Tariffs.Invoices.Joint
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[3584,0,512,2560,2560,512,0,6656],#[0,2048,8704,17592186044416,54784,14848,12800,14848],#[(-729088),(-718848),17592186044416,(-710144),(-528896),(-710144),(-716288),(-716288)]],(-20),(-713728),2^60⟩ ⟨donors6,true,#[#[0,(-2048),(-1536),(-1024),(-1024),(-1536),(-2048),0],#[23552,2560,512,0,0,512,57856,(-1024)],#[24064,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,(-512),0]],(-26),(-1536),2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[7168,5120,3072,1024,(-1024),(-3072),(-5120),(-7168)]),(-35),7680,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[32768,36864,73728,31744,31744,73728,36864,35840],#[1024,1024,(-31744),(-4096),0,(-28672),(-29696),(-33792)],#[(-3072),(-2048),17592186044416,17592186044416,17592186044416,17592186044416,(-4096),0],#[(-36864),(-4096),(-33792),(-32768),0,(-36864),7168,(-33792)]],(-28),(-37888),2^60⟩ ⟨donors10,true,#[#[0,(-5120),31744,(-1024),(-1024),0,(-5120),0],#[(-45056),17592186044416,(-53248),0,(-49152),(-53248),(-48128),(-53248)],#[66560,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,62464,58368],#[(-4096),0,(-4096),0,0,(-4096),(-8192),(-4096)]],(-28),0,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),(-12288),17592186044416],#[0,0,0,0,0,32768,0,0],#[(-23552),(-23552),(-23552),(-3072),(-3072),(-23552),(-23552),0],#[0,0,0,0,0,0,2048,0]],(-28),(-35840),2^60⟩ ⟨donors13,true,#[#[17592186044416,(-950272),(-962560),(-962560),(-962560),(-962560),(-962560),17592186044416],#[0,0,32768,0,0,0,0,0],#[777216,777216,777216,777216,777216,777216,777216,777216],#[185344,199680,185344,193536,185344,185344,197632,185344]],(-28),0,2^60⟩
def bank14:Tariff:=.two ⟨13,27,#[41,55],#[0,0,550912,518144,518144,550912,0,0,0,518144,0,0,0,0,518144,0,553984,0,0,0,0,0,0,553984,518144,0,0,0,0,0,0,0,518144,0,0,0,0,0,0,518144,287744,579584,0,0,0,0,521216,553984,0,373760,579584,0,0,579584,527360,0,0,0,435200,521216,521216,553984,0,0],#[0,0,(-622592),0,0,409600,(-438272),0,0,0,0,0,0,0,0,263168,547840,0,0,0,0,0,0,117760,0,0,0,0,0,0,0,0,430080,0,0,0,0,0,0,0,(-471040),0,0,0,0,0,0,(-140288),232448,0,0,0,0,0,0,(-174080),0,0,(-281600),0,0,(-189440),(-174080),0],(-12),(-12),359424⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,240640,246784,246784,254976,0,0,0,246784,0,0,0,0,246784,0,254976,0,0,0,0,0,0,258048,246784,0,0,0,0,0,0,0,246784,0,0,0,0,0,0,246784,254976,0,0,0,0,0,0,258048,0,258048,0,0,0,0,241664,0,0,0,258048,249856,249856,258048,0,0],#[0,0,(-258048),0,0,(-258048),(-266240),0,0,0,0,0,0,0,0,(-263168),(-250880),0,0,0,0,0,0,(-254976),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-258048),0,0,0,0,0,0,(-254976),(-254976),0,0,0,0,0,0,(-254976),0,0,(-254976),0,0,(-240640),(-204800),0],0,0,0⟩
def bank16:Tariff:=.parity
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,0,0,20480,20480,0,0,3072]],(-21),4096,2^60⟩ ⟨donors17,true,#[#[17592186044416,(-745472),(-757760),(-757760),(-757760),(-757760),(-757760),17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[753664,753664,753664,774144,774144,753664,753664,753664]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-57856),0,0,(-57856),(-82432),0,0,(-2560),0,0,0,0,(-57856),0,(-82432),0,0,0,0,0,0,(-57856),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-45568),0,0,0,0,0,0,0,(-57856),0,0,0,0,0,0,(-49152),0,0,0,(-55296),0,0,(-82432),0,0],#[0,0,0,0,0,0,(-12800),0,0,0,0,0,0,0,0,(-12800),0,0,0,0,0,0,0,0,(-49664),0,0,0,0,0,0,0,0,0,0,0,0,0,0,24064,(-74240),0,0,0,0,0,0,11776,239616,0,0,0,0,0,0,(-12800),0,0,0,0,0,0,14336,0],7,(-7),(-18432)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,(-825344),(-825344),(-825344),(-825344),(-825344),(-825344),17592186044416],#[825344,788480,788480,788480,800768,788480,788480,828416],#[0,0,4096,0,0,0,0,3072]],(-21),(-32256),2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[24576,0,0,0,0,0,0,0],#[697344,697344,697344,697344,697344,697344,697344,697344]],(-21),701952,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-49152),0,0,(-49152),(-65536),0,0,0,0,0,0,0,0,(-11264),(-93184),0,0,0,0,0,0,(-16384),0,0,0,0,0,0,0,0,13312,0,0,0,0,0,0,0,(-44032),0,0,0,0,0,0,(-16384),(-19456),0,0,0,0,0,0,(-49152),0,0,(-11264),5120,5120,(-11264),(-27648),0],#[0,0,0,0,0,0,(-91136),0,0,0,0,0,0,0,0,(-58368),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-69632),0,0,0,0,0,0,(-58368),0,0,0,0,0,0,(-53248),0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,377856,390144,390144,377856,0,0,0,267264,0,0,0,0,390144,0,380928,0,0,0,0,0,0,380928,390144,0,0,0,0,0,0,0,390144,0,0,0,0,0,0,390144,377856,0,0,0,0,0,0,284672,0,401408,0,0,0,0,333824,0,0,0,380928,393216,393216,375808,0,0],#[0,0,(-561152),0,0,(-406528),(-455680),0,0,0,0,0,0,0,0,(-423936),(-399360),0,0,0,0,0,0,(-399360),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-438272),0,0,0,0,0,0,(-393216),(-444416),0,0,0,0,0,0,(-420864),0,0,(-389120),0,0,(-389120),(-438272),0],(-5),(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,630784,620544,620544,630784,0,0,0,620544,649216,0,0,649216,620544,0,672768,649216,0,0,0,0,649216,672768,620544,0,0,0,0,0,0,0,620544,0,0,0,0,0,0,620544,630784,620544,0,0,0,0,649216,672768,0,617472,649216,0,0,649216,629760,0,0,0,672768,623616,623616,633856,0,0],#[0,0,194560,210944,210944,194560,0,0,0,198656,0,0,0,0,210944,0,197632,0,0,0,0,0,0,197632,210944,0,0,0,0,0,0,0,210944,0,0,0,0,0,0,210944,187392,0,0,0,0,0,0,197632,0,207872,0,0,0,0,207872,0,0,0,197632,214016,214016,197632,0,0],0,0,828416⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,(-861184),(-867328),0,0,0,0,0,(-881664),(-889856),(-889856),(-881664),0,0,0,(-867328),(-889856),0,0,(-889856),(-861184),0,0,(-861184),(-889856),0,0,(-889856),(-861184),0,0,0,(-881664),(-889856),(-889856),(-898048),0,0,0,0,0,(-861184),(-867328),0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,875520,867328,867328,875520,0,0,0,875520,912384,0,0,912384,875520,0,0,867328,0,0,0,0,867328,0,0,867328,0,0,0,0,867328,0,0,875520,912384,0,0,912384,875520,0,0,0,875520,867328,867328,875520,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,799744,799744,0,0,0,0,791552,771072,787456,787456,771072,791552,0,0,771072,0,0,0,0,771072,0,799744,771072,0,0,0,0,787456,0,771072,787456,0,0,0,0,787456,799744,0,771072,0,0,0,0,771072,0,0,0,771072,787456,787456,771072,0,0,0,0,0,802816,802816,0,0,0],#[0,0,87040,75776,119808,87040,0,0,0,87040,0,0,0,0,87040,0,87040,0,0,0,0,0,0,87040,119808,0,0,0,0,0,0,0,87040,0,0,0,0,0,0,87040,87040,0,0,0,0,0,0,90112,0,87040,0,0,0,0,87040,0,0,0,87040,119808,119808,87040,0,0],0,0,878592⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,12288,0,0,0,0,4096,0,0,36864,0,0,12288,36864,0,0,0,0,36864,48128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,4096,0,0,0,0,4096,12288,0,7168,4096,0,0,36864,9216,0,0,0,15360,3072,3072,15360,0,0],#[0,0,(-20480),(-8192),0,(-20480),0,0,0,(-14336),0,0,0,0,(-12288),0,(-17408),0,0,0,0,0,0,(-17408),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-20480),0,0,0,0,0,0,(-17408),0,(-5120),0,0,0,0,(-5120),0,0,0,(-17408),(-5120),3072,(-17408),0,0],0,0,(-5120)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,385024,0,0,0,0,0,0,385024,0,0,0,0,0,0,390144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,405504,0,0,0,0,0,0,408576,0,406528,0,0,0,0,224256,0,0,0,412672,400384,400384,130048,0,0],#[0,0,0,0,0,0,(-16384),0,0,0,0,0,0,0,0,4608,0,0,0,0,0,0,0,0,228864,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,126464,0,0,0,0,0,0,67584,(-294912),0,0,0,0,0,0,5120,0,0,0,0,0,0,5120,0],0,0,408576⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,1016832,1000448,1000448,1016832,0,0,0,1016832,988160,1020928,1020928,1004544,1049600,0,0,1000448,1020928,0,0,1020928,1000448,0,0,1000448,1020928,0,0,1020928,1000448,0,0,1049600,988160,971776,971776,988160,1016832,0,0,0,1049600,1000448,1000448,1016832,0,0,0,0,0,0,0,0,0,0],#[0,0,0,12288,12288,0,0,0,0,0,(-16384),0,0,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,12288,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,(-28672),0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,15360,(-28672),0,0,0],0,0,1000448⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,(-736256),(-760832),(-760832),(-719872),0,0,0,(-719872),(-766976),0,0,(-748544),(-736256),0,0,(-760832),0,0,0,0,(-760832),0,0,(-760832),0,0,0,0,(-760832),0,0,(-736256),(-766976),0,0,(-766976),(-736256),0,0,0,(-719872),(-760832),(-760832),(-719872),0,0,0,0,0,0,0,0,0,0],#[0,0,0,730112,748544,0,0,0,0,748544,736256,760832,760832,736256,748544,0,0,736256,0,0,0,0,736256,0,748544,760832,0,0,0,0,760832,0,748544,760832,0,0,0,0,760832,748544,0,736256,0,0,0,0,736256,0,0,0,736256,760832,760832,736256,0,0,0,0,0,751616,751616,0,0,0],0,0,0⟩
def bank32:Tariff:=.parity
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,476672,183296,1197056,396288,633856,164864,2688000,(-819200),1197056,1079296,1197056,(-602112),1249280,(-642048),1287168,1350656,1197056,(-744448),4887552,1197056,602112,1197056,1272832,1197056,6974464,(-537600),1197056,460800,356352,576512,6773760,32768,1197056,1197056,1197056,32768,5152768,32768,1197056,1197056,1197056,32768,7275520,183296,1197056,1197056,1197056,32768,1197056,525312,4963328,1197056,409600,32768,8881152,32768,1197056,1197056,1318912],#[0,0,1937408,1548288,1548288,1937408,2863104,0,0,1548288,897024,602112,602112,897024,1548288,2892800,1940480,897024,360448,131072,131072,360448,897024,1940480,1548288,602112,131072,0,0,131072,602112,0,1548288,602112,131072,0,0,131072,602112,1548288,1937408,897024,360448,131072,131072,360448,897024,1940480,2862080,1559552,897024,602112,602112,897024,1557504,2885632,0,0,1940480,1551360,1551360,1940480,2910208,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[],#[],#[13],#[14],#[15],#[],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[],#[],#[17],#[],#[],#[],#[19],#[13],#[10,20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007199252593507964
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,(-2048)⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel

theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1) → chart.extra i s=true:=by decide +kernel
def exceptional:Finset ℕ:={8,16,32}
theorem cashOK:Joint.cash chart exceptional 0<chart.scale*550472:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills
open Finset
def seatSum(cs:ℕ→Fin 8)(j:ℕ):ℕ:=∑k∈range j,(cs k).val
def audit(n:ℕ)(floor:ℤ)(rows pot:Table)(charge:ℕ→ℕ→ℤ):Bool:=
 ((List.range n).all fun j=>(List.range (7*j+1)).all fun z=>(List.range 8).all fun c=>
   decide (get pot (j+1) (z+c)≤get pot j z+get rows j c+charge (j+1) (z+c))) &&
 ((List.range (7*n+1)).all fun z=>decide (floor≤get pot n z-get pot 0 0+charge 0 0))
theorem pays(n:ℕ)(floor:ℤ)(rows pot:Table)(charge:ℕ→ℕ→ℤ)(ok:audit n floor rows pot charge=true)(cs:ℕ→Fin 8):
 floor≤charge 0 0+∑k∈range n,(get rows k (cs k).val+charge (k+1) (seatSum cs (k+1))):=by
 obtain ⟨stepOK,endOK⟩:=Bool.and_eq_true_iff.mp ok
 have zs(j:ℕ):seatSum cs (j+1)=seatSum cs j+(cs j).val:=Finset.sum_range_succ _ _
 have small(j:ℕ):seatSum cs j≤7*j:=by
  induction j with
  | zero=>simp [seatSum]
  | succ j ih=>rw [zs];have h:=(cs j).isLt;omega
 have inv:∀j≤n,get pot j (seatSum cs j)≤get pot 0 0+∑k∈range j,(get rows k (cs k).val+charge (k+1) (seatSum cs (k+1))):=by
  intro j
  induction j with
  | zero=>intro _;simp [seatSum]
  | succ j ih=>
    intro h
    have old:=ih (by omega)
    have t:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp stepOK j (List.mem_range.mpr (by omega))) (seatSum cs j)
     (List.mem_range.mpr (by have := small j;omega))) (cs j).val (List.mem_range.mpr (cs j).isLt)
    have valid:get pot (j+1) (seatSum cs j+(cs j).val)≤get pot j (seatSum cs j)+get rows j (cs j).val+charge (j+1) (seatSum cs j+(cs j).val):=of_decide_eq_true t
    rw [Finset.sum_range_succ,zs]
    linarith only [old,valid]
 have last:=List.all_eq_true.mp endOK (seatSum cs n) (List.mem_range.mpr (by have := small n;omega))
 have final:floor≤get pot n (seatSum cs n)-get pot 0 0+charge 0 0:=of_decide_eq_true last
 linarith only [final,inv n le_rfl]
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills
end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills.Physical31At8And1.X
open Finset
def rows:Table:=#[#[34816,72704,37888,75776,17592186044416,34816,41984,37888],#[(-69632),(-31744),(-66560),0,17592186044416,(-69632),(-62464),(-66560)],#[17592186044416,17592186044416,17592186044416,0,0,(-4096),19456,31744],#[(-4096),0,4096,32768,4096,4096,0,(-1024)],#[1024,5120,17592186044416,17592186044416,17592186044416,17592186044416,0,7168]]
def pot:Table:=#[#[0],#[34816,72704,37888,75776,17592186044416,34816,41984,37888],#[768000,592896,377856,268288,118784,30720,(-11264),(-31744),(-8192),36864,112640,234496,377856,565248,774144],#[17592188418048,17592188021760,17592187601920,1759232,1412096,1041408,792576,520192,325632,193536,99328,41984,(-3072),(-4096),0,31744,101376,218112,397312,614400,891904,1207296],#[17592188413952,17592188017664,17592187597824,1755136,1408000,1037312,788480,516096,321536,189440,95232,37888,(-7168),(-8192),(-4096),0,1024,0,(-3072),(-4096),(-5120),(-1024),30720,100352,217088,396288,613376,890880,1206272],#[17592190221312,17592189657088,17592189077504,3083264,2592768,2086912,1711104,1319936,1014784,780288,591872,448512,325632,254976,197632,148480,104448,66560,29696,8192,0,0,5120,16384,33792,61440,97280,146432,206848,300032,439296,633856,899072,1210368,1590272,2016256]]
def tariff(n z:ℕ):ℤ:=match n with
 | 2=> 4096*((-14)+2*(z:ℤ))^2
 | 3=> 2048*((-28)+2*(z:ℤ))^2
 | 5=> 1024*((-42)+2*(z:ℤ))^2
 | _=>0
theorem integerPaid:audit 5 0 rows pot tariff=true:=by decide +kernel
theorem allFive(q:ℕ→Fin 8): 0≤tariff 0 0+∑k∈range 5,(get rows k (q k).val+tariff (k+1) (seatSum q (k+1))):=pays _ _ _ _ _ integerPaid q
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills.Physical31At8And1.X
end
section
namespace OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills.Physical31At8And1.Y
open Finset
def rows:Table:=#[#[(-226304),(-218112),(-226304),17592186044416,17592186044416,(-226304),(-218112),(-226304)],#[0,8192,0,17592186044416,17592186044416,0,8192,0],#[287744,279552,254976,259072,259072,193536,17592186044416,17592186044416],#[664576,685056,701440,701440,701440,701440,697344,693248],#[(-783360),17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,(-758784),(-762880)]]
def pot:Table:=#[#[0],#[(-226304),(-218112),(-226304),17592186044416,17592186044416,(-226304),(-218112),(-226304)],#[576512,371712,183296,44032,(-78848),(-160768),(-201728),(-226304),(-201728),(-160768),(-78848),44032,183296,371712,576512],#[1265664,954368,675840,462848,282624,159744,94208,61440,61440,61440,106496,122880,172032,286720,434176,638976,901120,1196032,1556480,1949696,17592187800576,17592188226560],#[1930240,1618944,1340416,1127424,947200,824320,758784,726016,726016,726016,746496,762880,762880,758784,754688,754688,754688,799744,816128,865280,979968,1127424,1332224,1594368,1889280,2249728,2642944,17592188493824,17592188919808],#[2625536,2162688,1740800,1392640,1085440,843776,667648,532480,438272,352256,294912,241664,180224,114688,65536,28672,0,0,4096,0,0,8192,28672,57344,139264,200704,303104,479232,696320,978944,1327104,1716224,2179072,2682880,17592188652544,17592189205504]]
def tariff(n z:ℕ):ℤ:=match n with
 | 2=> 4096*((-14)+2*(z:ℤ))^2
 | 3=> 2048*((-14)+2*(z:ℤ))^2
 | 5=> 1024*((-38)+2*(z:ℤ))^2
 | _=>0
theorem integerPaid:audit 5 0 rows pot tariff=true:=by decide +kernel
theorem allFive(q:ℕ→Fin 8): 0≤tariff 0 0+∑k∈range 5,(get rows k (q k).val+tariff (k+1) (seatSum q (k+1))):=pays _ _ _ _ _ integerPaid q
end OriginalDelacorteEightLiteral24At48.RealPhysicalAxis8.NestedBills.Physical31At8And1.Y
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.CoupledWestern31At8And1
open Finset RealPhysicalAxis8.NestedBills.Physical31At8And1 RealPhysicalAxis8.NestedBills RealPhysicalAxis8
def five(a b c d e:Fin 8)(k:ℕ):Fin 8:=match k with | 0=>a | 1=>b | 2=>c | 3=>d | _=>e
theorem chargedX(a b c d e:Fin 8):0≤4096*((0:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7))^2+2048*((-7:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7)+(2*(c.val:ℤ)-7))^2+1024*((-7:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7)+(2*(c.val:ℤ)-7)+(2*(d.val:ℤ)-7)+(2*(e.val:ℤ)-7))^2 + get X.rows 0 a.val + get X.rows 1 b.val + get X.rows 2 c.val + get X.rows 3 d.val + get X.rows 4 e.val:=by
 have h:=X.allFive (five a b c d e)
 norm_num [Finset.sum_range_succ,seatSum,X.tariff,five] at h
 push_cast at h
 linarith only [h]
theorem chargedY(a b c d e:Fin 8):0≤4096*((0:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7))^2+2048*((7:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7)+(2*(c.val:ℤ)-7))^2+1024*((-3:ℤ)+(2*(a.val:ℤ)-7)+(2*(b.val:ℤ)-7)+(2*(c.val:ℤ)-7)+(2*(d.val:ℤ)-7)+(2*(e.val:ℤ)-7))^2 + get Y.rows 0 a.val + get Y.rows 1 b.val + get Y.rows 2 c.val + get Y.rows 3 d.val + get Y.rows 4 e.val:=by
 have h:=Y.allFive (five a b c d e)
 norm_num [Finset.sum_range_succ,seatSum,Y.tariff,five] at h
 push_cast at h
 linarith only [h]
end OriginalBoard8.CoupledWestern31At8And1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern31At8And1
open Finset RealPhysicalAxis8 RealPhysicalAxis8.NestedBills.Physical31At8And1 SharedBank
def fee (j:ℕ)(s:Cell):ℤ := get X.rows j (coordinate false s).val+get Y.rows j (coordinate true s).val
def which8 (k:ℕ):Cell:= match k with
 | 0=>7
 | 1=>15
 | 2=>23
 | 3=>31
 | 4=>39
 | 5=>47
 | 6=>55
 | _=>63
theorem fiber8 (v:Cell→ℤ):(∑i∈labels 8,v i)=v 7+v 15+v 23+v 31+v 39+v 47+v 55+v 63:=by
 have u:=listedSum 8 8 0 which8 (fun _=>0) (by decide +kernel) (by decide +kernel) (by unfold separate;decide +kernel) (by unfold separate;decide +kernel) v
 simpa [sum_range_succ,which8] using u
def which16 (k:ℕ):Cell:= match k with
 | 0=>15
 | 1=>31
 | 2=>47
 | _=>63
theorem fiber16 (v:Cell→ℤ):(∑i∈labels 16,v i)=v 15+v 31+v 47+v 63:=by
 have u:=listedSum 16 4 0 which16 (fun _=>0) (by decide +kernel) (by decide +kernel) (by unfold separate;decide +kernel) (by unfold separate;decide +kernel) v
 simpa [sum_range_succ,which16] using u
def which32 (k:ℕ):Cell:= match k with
 | 0=>31
 | _=>63
theorem fiber32 (v:Cell→ℤ):(∑i∈labels 32,v i)=v 31+v 63:=by
 have u:=listedSum 32 2 0 which32 (fun _=>0) (by decide +kernel) (by decide +kernel) (by unfold separate;decide +kernel) (by unfold separate;decide +kernel) v
 simpa [sum_range_succ,which32] using u
theorem physical (q:Board)(h24:q 23=57)(h48:q 47=7)(h56:q 55=1):
 0≤256*(scatter 8 q+scatter 16 q+scatter 32 q)+fee 0 (q 31)+fee 1 (q 63)+fee 2 (q 15)+fee 3 (q 7)+fee 4 (q 39):=by
 have hx:=chargedX (coordinate false (q 31)) (coordinate false (q 63)) (coordinate false (q 15)) (coordinate false (q 7)) (coordinate false (q 39))
 have hy:=chargedY (coordinate true (q 31)) (coordinate true (q 63)) (coordinate true (q 15)) (coordinate true (q 7)) (coordinate true (q 39))
 have Xs(s:Cell):2*((coordinate false s).val:ℤ)-7=x s:= (signedIsCoordinate false s).symm
 have Ys(s:Cell):2*((coordinate true s).val:ℤ)-7=y s:=(signedIsCoordinate true s).symm
 simp only [Xs] at hx
 simp only [Ys] at hy
 have ph8:Nat.totient 8=4:=by decide +kernel
 have ph16:Nat.totient 16=8:=by decide +kernel
 have ph32:Nat.totient 32=16:=by decide +kernel
 have x57:x 57=7:=by decide +kernel
 have y57:y 57=-5:=by decide +kernel
 have x7:x 7=-7:=by decide +kernel
 have y7:y 7=7:=by decide +kernel
 have x1:x 1=-7:=by decide +kernel
 have y1:y 1=-5:=by decide +kernel
 simp only [scatter,fiber8,fiber16,fiber32,ph8,ph16,ph32, h24,h48,h56,x57,x7,x1,y57,y7,y1,fee] 
 push_cast
 linear_combination hx+hy
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern31At8And1
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
def addOn(i s:Cell):ℤ:=(if i=31 then CoupledWestern31At8And1.fee 0 s else 0)+(if i=63 then CoupledWestern31At8And1.fee 1 s else 0)+(if i=15 then CoupledWestern31At8And1.fee 2 s else 0)+(if i=7 then CoupledWestern31At8And1.fee 3 s else 0)+(if i=39 then CoupledWestern31At8And1.fee 4 s else 0)
theorem exactlyThose(q:Board):(∑i,addOn i (q i))=CoupledWestern31At8And1.fee 0 (q 31)+CoupledWestern31At8And1.fee 1 (q 63)+CoupledWestern31At8And1.fee 2 (q 15)+CoupledWestern31At8And1.fee 3 (q 7)+CoupledWestern31At8And1.fee 4 (q 39):=by
 simp [addOn,Finset.sum_add_distrib]
theorem noFee8 (i s:Cell):chart.pay 8 i s=0:=rfl
theorem noFee16 (i s:Cell):chart.pay 16 i s=0:=rfl
theorem noFee32 (i s:Cell):chart.pay 32 i s=0:=rfl
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid0:Joint.bundlePage chart freeChairs seats addOn 0 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid1:Joint.bundlePage chart freeChairs seats addOn 1 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid2:Joint.bundlePage chart freeChairs seats addOn 2 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid3:Joint.bundlePage chart freeChairs seats addOn 3 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid4:Joint.bundlePage chart freeChairs seats addOn 4 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid5:Joint.bundlePage chart freeChairs seats addOn 5 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid6:Joint.bundlePage chart freeChairs seats addOn 6 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid7:Joint.bundlePage chart freeChairs seats addOn 7 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=8) (h56:q 55=1) (held:∀i, WesternSurcharge.good i (q i)=true):original q≤550468:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact h56)
 have actualSeats:=actuallyPermitted chart freeChairs chairsOK q f h
 have bills(j:Fin 8):Joint.bundlePage chart freeChairs seats addOn j codes=true:=by
  fin_cases j
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
 apply Joint.originalBound chart freeChairs seats addOn codes exceptional 0 q (by decide +kernel) bills chairsOK menuOK (by decide) cashOK f actualSeats
 have S:=CoupledWestern31At8And1.physical q h24 h48 h56
 rw [exactlyThose]
 have unroll (r:ℕ→ℤ):(∑d∈exceptional,r d)=r 8+r 16+r 32:=by
  unfold exceptional
  rw [Finset.sum_insert (by decide : (8:ℕ)∉({16,32}:Finset ℕ)), Finset.sum_insert (by decide : (16:ℕ)∉({32}:Finset ℕ)),Finset.sum_singleton];ring
 rw [unroll]
 simp only [bank,noFee8,noFee16,noFee32,Finset.sum_const_zero,add_zero]
 have scaleOK:chart.scale=256:=rfl
 rw [scaleOK]
 linear_combination S
end OriginalBoard8.Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 10 #[896,640,384,128,(-128),(-384),(-640),(-896)]),(-78),(-1024),2^60⟩ ⟨donors4,true,(Array.replicate 10 #[0,0,0,0,0,0,0,0]),(-80),0,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[768,0,(-2048),0,0,(-2048),0,7424],#[3584,2816,1536,17592186044416,1536,768,(-1280),(-7424)],#[(-190848),(-188800),17592186044416,(-190848),0,(-193664),(-184192),(-152192)]],(-10),(-189312),2^60⟩ ⟨donors6,true,#[#[504448,502400,500352,503680,503680,500352,502400,504448],#[(-40704),(-42752),(-44800),0,(-42752),(-44800),(-46848),(-48896)],#[(-724352),17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,(-740224),(-742272)]],(-26),(-284672),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 5 #[(-9856),(-7040),(-4224),(-1408),1408,4224,7040,9856]),(-42),9856,2^60⟩ ⟨donors8,true,(Array.replicate 5 #[0,0,0,0,0,0,0,0]),(-38),0,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[376448,376448,373803,375253,376704,413312,387200,383104],#[(-50517),(-49067),(-47616),47787,0,(-47360),12928,(-50005)],#[(-197547),(-201643),17592186044416,17592186044416,17592186044416,17592186044416,(-190891),(-189440)],#[(-135552),(-129152),(-125056),(-120960),(-122155),(-124800),(-123349),(-127445)]],(-28),0,2^60⟩ ⟨donors10,true,#[#[(-256),0,26112,0,0,26112,0,(-256)],#[(-278699),17592186044416,(-286891),(-238763),(-282795),(-286891),(-282795),(-282539)],#[3840,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,4096,0],#[(-47701),(-43605),(-43349),0,0,(-43349),(-47445),(-51541)]],(-28),(-330496),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,(-322176),(-334464),(-334464),(-334464),(-334464),(-322176),17592186044416],#[377472,388736,413312,376448,376448,413312,391808,376448],#[0,0,0,0,0,0,0,6656],#[(-41984),(-41984),(-41984),(-41984),(-41984),(-41984),(-41984),(-41216)]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[0,0,0,0,0,14848,0,0],#[0,(-20480),(-20480),0,0,(-20480),(-20480),0],#[0,0,0,7936,7936,0,4352,0]],(-28),(-20480),2^60⟩
def bank14:Tariff:=.two ⟨13,27,#[41,55],#[0,0,(-43008),0,30720,51712,0,0,0,67840,0,0,0,0,76288,0,(-141312),0,0,0,0,0,0,76288,67840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67840,107264,129280,0,0,0,0,129280,18432,0,89344,129280,0,0,129280,81664,0,0,0,112384,74496,0,112384,0,0],#[0,0,593152,0,0,408832,(-152960),0,(-355712),0,0,0,0,0,0,233856,550656,0,0,0,0,0,0,120576,0,0,0,0,0,0,0,0,430080,0,0,0,0,0,0,0,293632,0,0,0,0,0,0,(-171648),0,0,0,0,0,0,0,(-171392),0,0,4352,0,0,(-179968),(-173952),0],(-2),(-12),(-91520)⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-10624),0,0,(-10624),0,0,0,0,0,0,0,0,8448,0,(-4480),0,0,0,0,0,0,14592,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14848,0,0,0,0,0,0,13824,0,14848,0,0,0,0,13824,0,0,0,14848,(-7296),(-7296),896,0,0],#[0,0,(-469120),0,0,(-469120),(-491264),0,(-490240),0,0,0,0,0,0,(-491264),(-476416),0,0,0,0,0,0,(-462976),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-482816),0,0,0,0,0,0,(-463744),0,0,0,0,0,0,0,(-471936),0,0,(-457600),0,0,(-457600),(-465792),0],0,0,(-468224)⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,2560,0,0,24576,32768],#[(-57344),(-32768),(-24576),0,17592186044416,32768,57344,65536],#[(-109824),(-85248),(-77056),0,17592186044416,(-19712),4864,13056]],(-28),(-11520),2^60⟩ ⟨donors16,true,#[#[33792,25600,1024,0,0,(-32768),17592186044416,17592186044416],#[(-33792),(-41984),(-66560),17592186044416,17592186044416,(-100352),(-108544),(-133120)],#[99328,91136,66560,17592186044416,17592186044416,32768,24576,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,12288,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-20480),(-20480),0,0,(-20480),(-20480),6656]],(-21),(-16384),2^60⟩ ⟨donors17,true,#[#[17592186044416,822912,822912,822912,822912,822912,822912,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,0,0,0,0,0,0,0]],(-21),827008,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-63232),(-50944),(-8192),(-63232),(-87808),0,0,(-7424),0,0,0,0,5120,0,(-87808),0,0,0,0,0,0,(-50944),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-50944),0,0,0,0,0,0,(-50944),0,0,0,(-112384),0,0,(-40704),0,0],#[0,0,0,0,0,0,(-104448),0,(-129024),0,0,0,0,0,0,(-92160),0,0,0,0,0,0,0,0,135552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-55296),161408,0,0,0,0,0,0,(-5504),0,0,0,0,0,0,0,(-92160),0,0,0,0,0,0,(-104448),0],7,(-7),(-103168)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-24576),(-24576),(-24576),(-12288),(-24576),(-24576),6656],#[0,0,4096,0,0,0,0,6656]],(-21),(-19968),2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[619136,594560,594560,606848,606848,594560,594560,594560],#[0,0,0,0,0,0,0,0]],(-21),599168,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-73216),0,0,(-106837),(-83072),0,(-87339),0,0,0,0,0,0,(-69675),(-142336),0,0,0,0,0,0,(-73813),(-109568),0,0,0,0,0,0,0,(-61525),0,0,0,0,0,0,(-57685),(-76885),0,0,0,0,0,0,(-74069),0,0,0,0,0,0,0,(-106837),0,0,(-60416),(-44032),0,(-60416),(-76800),0],#[0,0,0,0,0,0,(-15104),0,0,0,0,0,0,0,0,17664,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17664,0,0,0,0,0,0,31317,0],(-7),(-7),26880⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-42752),(-30720),(-30720),(-55296),0,0,0,(-30720),0,0,0,0,(-22272),0,(-36608),0,0,0,0,0,0,(-36608),(-30720),0,0,0,0,0,0,0,(-30720),0,0,0,0,0,0,(-30720),(-36352),0,0,0,0,0,0,(-37376),0,(-9216),0,0,0,0,(-16896),0,0,0,(-31232),(-24064),(-24064),(-41472),0,0],#[0,0,6656,0,0,6656,(-38400),0,(-37376),0,0,0,0,0,0,(-23552),30848,0,0,0,0,0,0,(-49152),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31104,0,0,0,0,0,0,30080,0,0,0,0,0,0,0,0,0,0,(-172032),0,0,(-24576),(-24576),0],5,(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,42752,(-6656),(-6656),42752,0,0,0,(-16896),22016,0,0,22016,(-17920),0,48896,22016,0,0,0,0,22016,48896,(-6656),0,0,0,0,0,0,0,(-6656),0,0,0,0,0,0,(-6656),3584,(-6656),0,0,0,0,22016,3584,0,(-10240),22016,0,0,22016,7168,0,0,0,54272,0,0,54272,0,0],#[0,0,(-24576),(-8448),(-8448),(-24576),0,0,0,(-8192),0,0,0,0,256,0,(-17920),0,0,0,0,0,0,(-17920),(-7680),0,0,0,0,0,0,0,(-17920),0,0,0,0,0,0,(-7424),(-16896),0,0,0,0,0,0,(-17920),0,14592,0,0,0,0,2560,0,0,0,(-16896),0,0,(-11264),0,0],0,0,(-14336)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),0,0,0,6144,(-22528),0,0,(-22528),0,0,0,0,(-30720),(-22528),(-22528),(-14336),0,0,0,0,0,6144,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,657024,648832,648832,657024,0,0,0,657024,693888,0,0,693888,657024,0,0,648832,0,0,0,0,648832,0,0,648832,0,0,0,0,648832,0,0,657024,693888,0,0,693888,657024,0,0,0,657024,648832,648832,657024,0,0,0,0,0,0,0,0,0,0],0,0,648832⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,20480,20480,0,0,0,0,20480,(-8192),0,8192,(-8192),12288,0,0,(-8192),0,0,0,0,(-8192),0,20480,8192,0,0,0,0,0,0,20480,8192,0,0,0,0,(-21931),20480,0,(-8192),0,0,0,0,(-8192),0,0,0,(-8192),8192,0,(-8192),0,0,0,0,0,27136,27136,0,0,0],#[0,0,6741,0,0,6741,0,0,0,37205,0,0,0,0,49493,0,6741,0,0,0,0,0,0,6741,33109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38144,6741,0,0,0,0,0,0,6741,0,6741,0,0,0,0,49067,0,0,0,6741,(-1451),(-1451),6741,0,0],0,0,19029⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,11264,(-1024),(-1024),11264,0,0,0,(-12288),24576,0,0,9728,(-13312),0,12288,0,0,0,0,0,0,14592,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,12288,0,(-5632),21504,0,0,6656,(-1536),0,0,0,56832,6656,6656,18944,0,0],#[0,0,(-12288),0,0,(-12288),0,0,0,8192,0,0,0,0,12288,0,(-5632),0,0,0,0,0,0,(-5632),8704,0,0,0,0,0,0,0,8960,0,0,0,0,0,0,8960,(-4608),0,0,0,0,0,0,(-5632),0,19968,0,0,0,0,18944,0,0,0,(-4608),7680,7680,(-4608),0,0],0,0,6656⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-6656),0,0,0,0,0,0,(-6656),0,0,0,0,0,0,(-6656),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,11264,0,14848,0,0,0,0,7168,0,0,0,14848,0,0,(-66560),0,0],#[0,0,0,0,0,0,51712,0,59392,0,0,0,0,0,0,54272,0,0,0,0,0,0,0,0,55296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73216,(-92160),0,0,0,0,0,0,91648,0,0,0,0,0,0,0,73216,0,0,0,0,0,0,73216,0],0,0,84992⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-12288),(-28672),(-28672),20480,0,0,0,20480,(-40960),(-57344),(-57344),(-40960),20480,0,0,(-28672),(-8192),0,0,(-8192),(-28672),0,0,(-28672),(-8192),0,0,(-8192),(-28672),0,0,20480,(-24576),(-8192),(-8192),(-24576),(-12288),0,0,0,20480,(-28672),(-28672),(-12288),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,12288,28672,28672,12288,0,0,0,12288,0,0,0,0,12288,0,40960,28672,0,0,0,0,28672,0,40960,28672,0,0,0,0,28672,40960,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,47616,0,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,12288,(-12288),(-12288),12288,0,0,0,28672,0,0,0,0,12288,0,0,(-12288),0,0,0,0,(-12288),0,0,(-12288),0,0,0,0,(-12288),0,0,28672,0,0,0,0,12288,0,0,0,28672,(-12288),(-12288),12288,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-12288),12288,12288,(-12288),8448,0,0,(-12288),0,0,0,0,(-12288),0,0,12288,0,0,0,0,12288,0,0,12288,0,0,0,0,12288,0,0,(-12288),0,0,0,0,(-12288),0,0,0,(-12288),12288,12288,(-12288),0,0,0,0,0,6656,6656,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,0,28416,0,0,62208,45824,0,(-36224),46080,0,0,0,0,0,76928,(-36096),0,0,0,0,0,0,63232,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-100864),0,0,0,0,0,0,(-2560),0,(-35328),0,0,0,0,0,(-2432),0,0,(-100864),0,0,(-67072),(-16000),0],#[0,0,80896,0,0,114688,117120,0,16256,48128,0,0,0,0,0,129408,16384,0,0,0,0,0,0,114688,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-49408),0,0,0,0,0,0,49920,0,0,0,0,0,0,0,50048,0,0,(-48384),0,0,(-14592),36480,0],0,0,13824⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,250496,155648,978560,183296,502016,391168,978560,164864,2688000,(-178816),746752,832512,944384,978560,1194752,183296,978560,929792,569856,122880,4887552,417792,978560,800256,1272704,167936,6974464,210944,1283840,460800,356352,576512,6773760,32768,978560,422912,1795029,32768,5152768,32768,978560,978560,978560,32768,7275520,183296,978561,422912,978560,32768,978560,525312,4963328,499712,438272,32768,8881152,32768,448512,1620864,1416960],#[0,0,1937664,1548288,1548288,1937664,2849408,0,2850432,1548288,897024,602112,602112,897024,1556736,2864256,1943808,897024,360448,131072,131072,360448,897024,1943808,1548288,602112,131072,0,0,131072,602112,0,1548288,602112,131072,0,0,131072,602112,1548288,1944064,897024,360448,131072,131072,360448,897024,1943040,0,1569792,897024,602112,602112,897024,1562112,2887808,0,0,1949184,1554944,1554944,1949184,2909568,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9006917777616797564
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-256)⟩,⟨1,1,0⟩),(8,⟨1,1,2816⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
open Finset Invoices ActualAxisWheels
theorem allPaid (j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
 have p0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 fin_cases j
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=48) (h56:q 55=1) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=1) : original q≤550464:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
 exact actualBothBound chart freeChairs seats 137616 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[(-3493),(-2495),(-1497),(-499),499,1497,2495,3493]),(-78),499,2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-3493),(-2495),(-1497),(-499),499,1497,2495,3493]),(-82),2495,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[6144,4096,6144,12288,12288,6144,4096,6144],#[(-2048),(-4096),(-4096),17592186044416,0,(-2048),(-4096),(-6144)],#[(-181213),(-179165),17592186044416,0,24576,(-179165),(-183261),(-189405)]],(-10),(-177117),2^60⟩ ⟨donors6,true,#[#[(-2034688),(-2036736),(-2034688),(-2028544),(-2028544),(-2034688),(-2036736),(-2034688)],#[(-44897),(-46945),(-47890),0,0,(-44897),(-17999),(-48993)],#[(-3251200),(-3253248),17592186044416,17592186044416,17592186044416,17592186044416,(-3253248),(-3255296)]],(-26),(-5336929),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[8680,6200,3720,1240,(-1240),(-3720),(-6200),(-8680)]),(-42),0,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[6090,4350,2610,870,(-870),(-2610),(-4350),(-6090)]),(-40),1740,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[0,0,32768,0,0,32768,12341,0],#[36864,40077,0,0,0,0,4096,0],#[(-3568508),(-3572604),17592186044416,17592186044416,17592186044416,17592186044416,(-3564412),(-3568508)],#[(-39698),(-35602),(-35602),16384,0,(-35602),(-31506),(-35460)]],(-28),(-3608206),2^60⟩ ⟨donors10,true,#[#[0,0,4096,0,0,4096,0,0],#[(-43008),17592186044416,(-47104),998,0,(-47104),(-43008),(-43008)],#[43008,47104,17592186044416,17592186044416,17592186044416,17592186044416,47104,43008],#[0,4096,4096,51844,39698,7089,47863,0]],(-28),0,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,9454,29934,0,0,0,21795,0],#[4096,(-20480),(-20480),0,0,(-20480),(-20480),4096],#[0,1916,0,0,2048,0,3769,0]],(-28),(-32768),2^60⟩ ⟨donors13,true,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[0,2834,0,0,0,0,0,0],#[0,(-4096),(-4096),(-4096),(-4096),(-4096),(-4096),0],#[(-2559055),(-2556734),(-2559055),(-2559055),(-2559055),(-2559055),(-2559055),(-2559055)]],(-28),(-2563151),2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[21464,15320,10732,6983,0,39910,(-15400),21464],#[(-82425),(-62438),(-27065),17592186044416,0,(-113145),(-117734),(-123878)],#[41452,35308,17592186044416,17592186044416,17592186044416,17592186044416,4588,0]],(-16),(-67106),2^60⟩ ⟨donors14,true,#[#[14482,6144,13299,0,0,7155,14310,21464],#[(-103398),(-96243),(-89088),17592186044416,17592186044416,9256,27688,34842],#[(-55296),17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,75789,82944]],(-28),(-1),2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-9975),(-15334),(-15334),(-7142),0,0,0,(-15334),0,0,0,0,(-23526),0,(-9975),0,0,0,0,0,0,(-7142),(-15334),0,0,0,0,0,0,0,(-15334),0,0,0,0,0,0,(-15334),(-6983),0,0,0,0,0,0,(-327),0,(-2993),0,0,0,0,(-327),0,0,0,(-2993),(-15334),(-15334),0,0,0],#[0,(-7865),8024,0,0,7142,(-5199),0,(-7865),0,0,0,0,0,0,(-1209),7142,0,0,0,0,0,0,7142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7142,0,0,0,0,0,0,9975,0,0,0,0,0,0,0,7142,0,0,7142,0,0,9975,7142,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-1483),0,(-2454),24241,30314],#[1483,26801,34251,124584,17592186044416,107979,134674,140747],#[(-73728),(-48410),(-40960),0,17592186044416,32768,57344,65536]],(-28),97333,2^60⟩ ⟨donors16,true,#[#[(-2459454),(-2467646),(-2483783),(-2483094),(-2482353),(-2557511),17592186044416,17592186044416],#[2459454,2451262,2435125,17592186044416,17592186044416,2361397,2353205,2337068],#[122386,114194,98057,17592186044416,17592186044416,24329,16137,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,12288,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-1971200),(-1975296),(-1975296),(-1975296),(-1975296),(-1975296),(-1975296),(-1971200)]],(-21),(-1971200),2^60⟩ ⟨donors17,true,#[#[17592186044416,16384,16384,16384,16384,16384,16384,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[4096,(-20480),(-20480),0,0,(-20480),(-20480),4096]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-2800640),(-2788352),(-2788352),(-2800640),(-2802794),0,0,(-2800640),0,0,0,0,(-2760139),0,(-2825216),0,0,0,0,0,0,(-2790506),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2741407),0,0,0,0,0,0,0,(-2790506),0,0,0,0,0,0,(-2753298),0,0,0,(-2851946),0,0,(-2789561),0,0],#[0,36864,0,0,0,0,36864,0,12288,0,0,0,0,0,0,46998,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-24576),0,0,0,0,0,0,83862,310025,0,0,0,0,0,0,71574,0,0,0,0,0,0,0,46998,0,0,0,0,0,0,22422,0],7,(-7),(-2701418)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-1920000),(-1960960),(-1960960),(-1960960),(-1960960),(-1960960),(-1960960),(-1920000)],#[0,0,0,0,0,0,0,0]],(-21),(-1956352),2^60⟩ ⟨donors19,true,#[#[17592186044416,(-40960),(-40960),(-40960),(-40960),(-40960),(-40960),17592186044416],#[40960,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),(-36352),2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-53248),0,0,(-53248),(-58174),0,(-59065),0,0,0,0,0,0,(-53248),(-20480),0,0,0,0,0,0,(-20480),50988,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43008,(-20480),0,0,0,0,0,0,(-20480),0,0,0,0,0,0,0,7194,0,0,(-16384),0,0,(-16384),(-14027),0],#[0,(-31020),0,0,0,0,(-24647),0,(-22087),0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,0],(-7),(-7),49152⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-2533376),(-2508800),(-2508800),(-2520929),0,0,0,(-2508800),0,0,0,0,(-2508800),0,(-2523922),0,0,0,0,0,0,(-2516939),(-2508800),0,0,0,0,0,0,0,(-2508800),0,0,0,0,0,0,(-2508800),(-2520929),0,0,0,0,0,0,(-2513946),0,(-2496459),0,0,0,0,(-2493793),0,0,0,(-2516939),(-2508800),(-2508800),(-2513946),0,0],#[0,(-68582),(-19430),0,0,(-19430),(-64159),0,(-147456),0,0,0,0,0,0,(-147456),(-139317),0,0,0,0,0,0,(-2993),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-213045),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-24576),0,0,(-209055),0,0,0,(-61599),0],5,(-7),(-2502656)⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,0,24576,0,0,0,(-10240),0,10240,24576,0,0,0,0,24576,53301,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49311,24576,0,0,0,0,24576,10240,0,12341,24576,0,0,24576,15007,0,0,0,53301,0,0,10240,0,0],#[0,0,(-10240),7980,6983,(-10240),0,0,0,(-15007),0,0,0,0,12156,0,(-10240),0,0,0,0,0,0,(-10240),7980,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10240),0,0,0,0,0,0,(-10240),0,16331,0,0,0,0,14009,0,0,0,(-10240),0,0,(-10240),0,0],0,0,0⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-14336),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),6144,0,0,6144,(-22528),0,0,(-22528),0,0,0,0,(-14336),(-22528),(-22528),(-30720),0,0,0,0,0,6144,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,4237,16384,0,0,0,0,1351,(-19129),0,(-4096),(-16384),(-36864),0,0,(-19129),0,0,0,0,(-16384),0,0,0,0,0,0,0,0,0,16384,0,0,0,0,0,0,16384,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,(-8333),(-16384),0,0,0,0,0,0,16384,0,0,0],#[0,0,12288,4237,16384,12288,0,0,0,47890,0,0,0,0,12288,0,12288,0,0,0,0,0,0,12288,0,0,0,0,0,0,0,0,16384,0,0,0,0,0,0,16384,15281,0,0,0,0,0,0,15033,0,56135,0,0,0,0,15033,0,0,0,12288,0,12147,15033,0,0],0,0,16384⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,42222,0,0,12288,0,0,0,(-12288),23314,0,0,23314,(-12288),0,12288,0,0,0,0,0,2834,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,29934,0,0,0,0,32768,12288,0,(-12288),10973,0,0,10973,(-6788),0,0,0,49205,0,0,52198,0,0],#[0,0,(-19271),3046,2048,(-19271),0,0,0,(-194),0,0,0,0,5305,0,(-19271),0,0,0,0,0,0,(-19271),3046,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6983),(-19271),0,0,0,0,0,0,(-19271),0,5305,0,0,0,0,5305,0,0,0,(-19271),(-6983),(-4935),(-19271),0,0],0,0,(-6983)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-24558),0,0,0,0,0,0,0,0,0,0,0,0,0,9454,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12341,0,0,0,0,0,0,19430,0,12341,0,0,0,0,15007,0,0,0,16437,0,0,15007,0,0],#[0,(-109895),0,0,0,0,(-107229),0,(-109895),0,0,0,0,0,0,(-107229),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-104342),(-261773),0,0,0,0,0,0,(-12244),0,0,0,0,0,0,0,(-73684),0,0,0,0,0,0,(-70329),0],0,0,(-76456)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,114650,102362,0,0,32236,(-11602),0,101817,0,0,0,0,0,0,(-30605),89529,0,0,0,0,0,0,(-147456),0,0,0,0,0,0,0,0,120249,0,0,0,0,0,0,0,175609,0,0,0,0,0,0,37369,0,0,0,0,0,0,0,49152,0,0,172032,0,0,(-12288),24576,0],#[0,0,0,0,0,0,(-184320),0,(-49152),0,0,0,0,0,0,(-169401),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-101817),0,0,0,0,0,0,(-114650),0],0,0,0⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,20480,(-28672),(-28672),(-12288),0,0,0,20480,(-40960),(-8192),(-57344),(-40960),(-12288),0,0,(-28672),(-8192),0,0,(-8192),(-28672),0,0,(-28672),(-57344),0,0,(-8192),(-28672),0,0,(-12288),(-40960),(-57344),(-8192),(-40960),(-12288),0,0,0,(-12288),(-28672),(-28672),(-12288),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,12288,28672,28672,12288,0,0,0,12288,0,0,0,0,12288,0,0,28672,0,0,0,0,28672,0,0,28672,0,0,0,0,28672,45056,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,0,45056,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,24576,0,0,40960,0,0,0,40960,(-6144),0,0,(-6144),40960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40960,12288,0,0,12288,40960,0,0,0,40960,0,0,24576,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-8192),(-8192),0,0,0,0,(-8192),(-24576),0,0,(-24576),(-26),0,0,(-24576),0,0,0,0,(-24576),0,(-8192),0,0,0,0,0,0,0,(-8192),0,0,0,0,0,0,(-8192),0,(-24576),0,0,0,0,(-24576),0,0,0,(-24576),0,0,(-24576),0,0,0,0,0,(-8192),(-8192),0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,55614,71998,0,0,150943,134559,0,22846,39230,0,0,0,0,0,134559,16384,0,0,0,0,0,0,150943,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-49902),0,0,0,0,0,0,84657,0,(-75388),0,0,0,0,0,78195,0,0,(-49902),0,0,29043,45427,0],#[0,6241,22625,0,0,101570,110671,0,(-26527),(-10143),0,0,0,0,0,110671,(-32989),0,0,0,0,0,0,101570,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-99275),0,0,0,0,0,0,35284,0,0,0,0,0,0,0,44959,0,0,(-99275),0,0,(-20330),(-3946),0],0,0,51667⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252850,155648,(-1552384),183296,501176,391168,598016,164864,2688000,143360,696281,813083,(-1552380),172032,(-1552384),142336,1318808,(-1552384),572416,122880,4887552,409600,598016,802816,1430450,167936,6974464,223232,3902194,460800,356352,572416,6773760,32768,(-1552384),418816,(-1552384),32768,5152768,32768,986008,1454700,329728,32768,7275520,183296,1126401,(-1552384),(-1552382),32768,(-1552383),521216,2043823,495616,438272,32768,8881152,32768,436224,1585178,1440542],#[0,2856667,1938670,1552384,1552384,1941663,2859335,0,2856667,1552384,897024,602112,602112,897024,1560550,2869467,1938670,897024,360448,131072,131072,360448,897024,1945653,1552384,602112,131072,0,0,131072,602112,0,1552384,602112,131072,0,0,131072,602112,1552384,1941663,897024,360448,131072,131072,360448,897024,1948646,0,1564725,897024,602112,602112,897024,1567391,2898918,0,0,1945654,1552384,1552384,1948646,2873602,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4647714815446384960,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9006917777616797566
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,998⟩,⟨1,1,998⟩),(8,⟨1,1,(-2480)⟩,⟨1,1,(-1740)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=6 ∨ s=8 ∨ s=15 ∨ s=55 ∨ s=62) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
theorem allPaid (j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
 have p0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 fin_cases j
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=48) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=6 ∨ q 55=8 ∨ q 55=15 ∨ q 55=55 ∨ q 55=62) : original q≤550468:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
 exact actualBothBound chart freeChairs seats 137617 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western31WithPrinted42At48AndPhysical56Sector126
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[1239,885,531,177,(-177),(-531),(-885),(-1239)]),(-78),(-177),2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-266),(-190),(-114),(-38),38,114,190,266]),(-82),190,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[697281,691137,691137,689089,689089,691137,691137,697281],#[4096,69521,2048,17592186044416,0,(-2048),(-2048),0],#[4096,4096,17592186044416,4096,0,(-6144),(-12288),17592186044416]],(-8),697281,2^60⟩ ⟨donors6,true,#[#[6144,0,0,(-2048),(-2048),0,0,0],#[(-44095),(-50239),(-56383),0,0,(-52161),(-64575),(-72767)],#[0,(-22528),17592186044416,17592186044416,17592186044416,17592186044416,(-34816),(-45056)]],(-14),(-87103),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[(-1239),(-885),(-531),(-177),177,531,885,1239]),(-42),0,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[266,190,114,38,(-38),(-114),(-190),(-266)]),(-40),76,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[(-4096),0,0,(-4096),(-4096),28672,(-2478),(-4096)],#[6574,6574,4096,6574,6928,4096,50846,0],#[(-817240),(-821336),17592186044416,17592186044416,17592186044416,17592186044416,(-823814),17592186044416],#[2478,45056,4096,57344,4096,0,4096,0]],(-28),(-821336),2^60⟩ ⟨donors10,true,#[#[0,(-1618),32768,0,0,2478,(-1618),0],#[0,17592186044416,(-2478),0,1618,(-2478),1618,0],#[809,1618,17592186044416,17592186044416,17592186044416,17592186044416,4096,0],#[(-6574),420,(-4096),48292,0,(-4096),0,(-4096)]],(-28),(-6574),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,32768,20480,20480,20480,20480,32768,17592186044416],#[0,0,24576,0,0,0,3034,0],#[0,(-20480),(-20480),0,0,(-20480),(-20480),0],#[0,0,0,16738,16561,0,7954,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,(-734145),(-746433),(-746433),(-746433),(-746433),(-734145),17592186044416],#[0,0,22958,0,0,0,9254,0],#[746433,746433,746433,746433,746433,746433,746433,746433],#[0,0,0,15448,0,0,12288,0]],(-28),0,2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[4521,(-1623),6144,0,0,20480,(-4521),4521],#[10665,4521,(-1623),17592186044416,0,(-6144),(-12288),(-3246)],#[(-933590),(-939734),17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416]],(-14),(-947501),2^60⟩ ⟨donors14,true,#[#[4521,9042,22958,0,0,2260,8622,4521],#[0,4521,2260,17592186044416,17592186044416,9042,6781,0],#[(-9042),(-4521),17592186044416,17592186044416,17592186044416,17592186044416,(-2898),(-9042)]],(-16),(-1),2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-228),0,0,0,0,0,0,2898,0,0,0,0,2478,0,0,0,0,0,0,0,0,2478,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5183),0,0,0,0,0,0,(-531),0,(-1618),0,0,0,0,0,0,0,0,(-1618),0,0,(-2478),0,0],#[0,(-5714),2478,0,0,2705,(-6574),0,(-7661),0,0,0,0,0,0,(-3009),1618,0,0,0,0,0,0,5183,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2478),0,0,0,0,0,0,0,(-10670),0,0,0,0,0,0,(-8192),0,0,0,0,0,228,0,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,24576,0,8192,32768,43438],#[28546,53122,61314,85890,17592186044416,121135,145711,156381],#[(-129454),(-104878),(-94208),0,17592186044416,(-34386),(-9810),(-1618)]],(-28),67887,2^60⟩ ⟨donors16,true,#[#[235457,227265,202689,216595,216595,128961,17592186044416,17592186044416],#[(-235457),(-243649),(-268225),17592186044416,17592186044416,(-341953),(-350145),(-374721)],#[139264,131072,106496,17592186044416,17592186044416,32768,24576,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[746433,725953,725953,746433,746433,725953,725953,746433]],(-21),730049,2^60⟩ ⟨donors17,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,0,0,0,0,0,0,0]],(-21),4096,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-89151),(-76863),(-76863),(-89151),(-51731),0,0,(-89151),0,0,0,0,(-76307),0,(-113727),0,0,0,0,0,0,(-64019),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-64019),0,0,0,0,0,0,(-76307),0,0,0,(-137747),0,0,(-100883),0,0],#[0,36864,0,0,0,0,49152,0,12288,0,0,0,0,0,0,61996,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,330284,0,0,0,0,0,0,98860,(-61440),0,0,0,0,0,0,86572,(-86016),0,0,0,0,0,0,61996,0,0,0,0,0,0,0,0],7,(-7),25069⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[24576,0,0,0,0,0,0,0],#[0,0,4096,0,0,0,0,0]],(-21),4608,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[36864,0,0,12288,0,0,0,0],#[669633,669633,673729,669633,669633,669633,669633,669633]],(-21),674241,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-75700),0,0,(-183814),(-216582),0,(-200198),0,0,0,0,0,0,(-67306),(-75700),0,0,0,0,0,0,(-72666),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-531),(-101894),0,0,0,0,0,0,(-75700),(-116938),0,0,0,0,0,0,(-112286),0,0,(-69126),7762,6068,(-69126),0,0],#[0,(-8824),0,0,0,0,(-11302),0,(-88418),0,0,0,0,0,0,(-506),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6498),0,0,0,0,0,0,(-506),0,0,0,0,0,0,0,0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,189212,208833,208833,189440,0,0,0,208833,0,0,0,0,211311,0,184257,0,0,0,0,0,0,191918,208833,0,0,0,0,0,0,0,208833,0,0,0,0,0,0,208833,184257,0,0,0,0,0,0,88001,0,208833,0,0,0,0,208833,0,0,0,186735,208833,208833,61377,0,0],#[0,(-19393),(-68545),0,0,29886,(-19393),0,(-21441),0,0,0,0,0,0,(-43969),0,0,0,0,0,0,0,(-43969),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24702,0,0,0,0,0,0,(-191425),(-49152),0,0,0,0,0,0,(-289729),0,0,(-122652),0,0,27408,0,0],7,5,220160⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,2898,28672,0,0,28672,(-7206),0,10240,28672,0,0,0,0,28672,13274,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7206,28672,0,0,0,0,28672,10240,0,0,28672,0,0,28672,0,0,0,0,10240,0,0,39569,0,0],#[0,0,(-23565),(-13325),0,(-23565),0,0,0,(-13325),0,0,0,0,(-13325),0,(-23565),0,0,0,0,0,0,(-20531),1365,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1188,(-26599),0,0,0,0,0,0,(-23565),0,(-6119),0,0,0,0,1972,0,0,0,(-23565),(-13325),0,(-23565),0,0],0,0,(-13325)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,6220,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),0,0,0,6144,(-22528),0,0,(-22528),0,0,0,0,(-30720),(-22604),(-22528),(-14336),0,0,0,0,0,(-76),6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,76,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,30720,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,43438,43438,0,0,0,0,35246,14766,0,31226,14766,45916,0,0,14766,0,0,0,0,14766,0,43438,31150,0,0,0,0,31150,0,43438,31150,0,0,0,0,31150,43438,0,14766,0,0,0,0,14766,0,0,0,14766,31150,31150,14766,0,0,0,0,0,43438,43438,0,0,0],#[0,0,8192,0,48292,8420,0,0,0,8192,0,0,0,0,8192,0,8192,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,53248,0,0,0,0,0,0,50770,8192,0,0,0,0,0,0,8192,0,46254,0,0,0,0,8192,0,0,0,8192,2478,50770,8192,0,0],0,0,43438⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,14766,0,0,12288,0,0,0,2898,13906,0,0,36864,(-9254),0,12288,12288,0,0,0,0,3034,15853,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32768,36864,0,0,0,0,27610,12288,0,(-3034),10872,0,0,33830,(-12288),0,0,0,12288,0,0,35473,0,0],#[0,0,(-12288),0,15373,(-12288),0,0,0,12288,0,0,0,0,5765,0,(-12288),0,0,0,0,0,0,(-9254),0,0,0,0,0,0,0,0,531,0,0,0,0,0,0,0,(-15322),0,0,0,0,0,0,(-12288),0,9254,0,0,0,0,(-2898),0,0,0,(-12288),2478,17850,(-12288),0,0],0,0,0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-15534),0,0,0,0,0,0,58194,0,0,0,0,0,0,59392,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55296,0,0,0,0,0,0,58861,0,55296,0,0,0,0,55296,0,0,0,55296,0,55296,55296,0,0],#[0,(-804990),0,0,0,0,(-804990),0,(-804990),0,0,0,0,0,0,(-804990),0,0,0,0,0,0,0,0,(-808555),0,0,0,0,0,0,0,(-863851),0,0,0,0,0,0,(-587371),(-609343),0,0,0,0,0,0,(-708734),(-693311),0,0,0,0,0,0,(-807888),0,0,0,0,0,0,0,0],0,0,(-731262)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,(-551721),(-103214),0,0,(-109995),(-124321),0,(-112635),0,0,0,0,0,0,(-399613),(-88666),0,0,0,0,0,0,(-85632),0,0,0,0,0,0,0,0,531,0,0,0,0,0,0,0,(-109353),0,0,0,0,0,0,(-104701),(-97065),0,0,0,0,0,0,(-92413),0,0,(-89303),0,0,(-96084),0,0],#[0,0,0,0,0,0,(-1623),0,8617,0,0,0,0,0,0,13269,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,(-83796)⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,989121,972737,972737,1021889,0,0,0,989121,960449,993217,993217,960449,989121,0,0,972737,993217,0,0,993217,972737,0,0,972737,944065,0,0,993217,972737,0,0,989121,960449,943989,944065,976833,1021889,0,0,0,1021889,972737,972737,1021889,0,0,0,0,0,0,0,0,0,0],#[0,0,0,12288,12288,0,0,0,0,0,(-16384),0,76,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,(-28672),0,0,0,0,0,0,0,12288,0,0,0,0,0,0,(-28672),0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,0,0,0,0,0],0,0,972737⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,40960,0,0,40960,0,0,0,24576,(-6144),0,0,(-6144),24576,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24576,12288,0,0,(-6144),24576,0,0,0,40960,0,0,24576,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-12288),(-12288),0,0,0,0,(-9390),(-24576),0,76,(-24576),(-9810),0,0,(-24576),0,0,0,0,(-24576),0,(-12288),0,0,0,0,0,0,0,(-12288),0,0,0,0,0,0,(-12288),0,(-24576),0,0,0,0,(-24576),0,0,0,(-24576),0,0,(-24576),0,0,0,0,0,(-12288),(-12288),0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-3236),13148,0,0,87103,103361,0,(-38482),43858,0,0,0,0,0,105965,(-53248),0,0,0,0,0,0,89581,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-117166),0,0,0,0,0,0,25663,(-133550),(-51630),0,0,0,0,0,9279,0,0,(-117166),0,0,(-43210),0,0],#[0,68975,85257,0,0,159213,142829,0,34159,115967,0,0,0,0,0,178075,16384,0,0,0,0,0,0,159213,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-47534),0,0,0,0,0,0,95295,(-63918),0,0,0,0,0,0,80529,0,0,(-45056),0,0,28900,0,0],0,0,42047⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,250703,155648,1169345,183296,499712,391168,598016,164864,2688000,(-570305),683433,832512,1169345,155648,1169345,183296,1325398,1169345,576512,122880,4887552,440750,602112,862208,1395801,1169345,6974464,223232,1169345,460800,356352,576512,6773760,32768,408576,1169345,1169345,32768,5152768,32768,987389,1457746,329728,32768,7275520,183296,1164882,1169345,1028362,32768,1169345,525312,1169344,1169345,409600,32768,8881152,32768,436224,1633406,1458176],#[0,2855873,1930076,1548288,1548288,1930304,2855873,0,2853825,1551186,897024,602112,602188,897024,1550766,2858477,1929216,897024,360448,131072,131072,360448,897024,1932781,1548288,602112,131072,0,0,131072,602112,0,1548288,602112,131072,0,0,131072,602112,1548288,1925120,897024,360448,131072,131072,360448,897024,1928685,2850816,1548288,897024,602112,602112,897024,1548288,2855999,0,0,1927598,1548288,1548288,1927826,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,33090,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 4395513234166120318
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-354)⟩,⟨1,1,76⟩),(8,⟨1,1,354⟩,⟨1,1,(-76)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1 ∨ s=6 ∨ s=8 ∨ s=15) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=62) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=1 ∨ q 55=6 ∨ q 55=8 ∨ q 55=15) : original q≤550468:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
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
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[0,0,0,0,0,0,0,0]),(-78),0,2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-3073),(-2195),(-1317),(-439),439,1317,2195,3073]),(-82),2195,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[8485,5266,2048,0,0,2048,5266,8485],#[0,(-3218),(-6437),17592186044416,(-11703),(-14921),8192,(-16969)],#[11703,9655,17592186044416,3218,0,(-3218),(-9362),17592186044416]],(-8),7314,2^60⟩ ⟨donors6,true,#[#[1432064,1425920,1422702,1423579,1423579,1422702,1425920,1344000],#[88064,81920,75776,119077,119077,67291,103863,0],#[(-1415680),(-1434112),17592186044416,17592186044416,17592186044416,17592186044416,(-1505792),(-1516032)]],(-14),0,2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-42),0,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[17409,12435,7461,2487,(-2487),(-7461),(-12435),(-17409)]),(-40),4096,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[0,4096,38034,0,0,38034,1170,0],#[0,122880,(-2926),0,0,(-2926),(-2926),(-7022)],#[11118,7022,17592186044416,17592186044416,17592186044416,17592186044416,4096,17592186044416],#[(-1170),31305,0,36864,0,(-4096),0,(-1170)]],(-28),0,2^60⟩ ⟨donors10,true,#[#[(-314880),(-316050),(-311954),(-314880),(-314880),(-282112),(-316050),(-314880)],#[(-46811),17592186044416,(-49737),878,0,(-49737),(-45641),(-46811)],#[361691,365787,17592186044416,17592186044416,17592186044416,17592186044416,377783,361691],#[(-5559),8777,(-2633),0,40667,0,(-1463),4681]],(-28),(-5559),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],(-1),(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[0,0,31890,0,0,0,0,0],#[0,0,0,20480,20480,0,0,0],#[0,0,0,8192,2048,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,314880,302592,302592,302592,302592,314880,17592186044416],#[(-314880),(-314880),(-314880),(-314880),(-314880),(-278016),(-314880),(-314880)],#[(-156160),(-156160),(-156160),(-135680),(-135680),(-156160),(-156160),(-156160)],#[(-729600),(-729600),(-729600),(-724041),(-724919),(-729600),(-729600),(-729600)]],(-28),(-898048),2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[30720,24576,32768,0,0,28672,15799,30720],#[(-177298),(-183442),(-165595),17592186044416,0,(-281746),100352,(-404626)],#[17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,152722,17592186044416]],(-14),0,2^60⟩ ⟨donors14,true,#[#[(-391680),(-407479),(-387877),(-422400),(-422400),(-437321),(-413330),(-391680)],#[114103,138094,99182,17592186044416,17592186044416,0,0,(-14921)],#[0,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,(-129024)]],(-16),(-422400),2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,3511,0,0,8192,0,0,0,8192,0,0,0,0,2926,0,8192,0,0,0,0,0,0,22821,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,14336,0,0,0,0,0,0,14336,0,0,0,9947,0,0,12581,0,0],#[0,(-1168896),(-1158949),0,0,(-1156315),(-1147831),0,(-1175333),0,0,0,0,0,0,(-1160997),(-1160704),0,0,0,0,0,0,(-1146075),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1172114),0,0,0,0,0,0,(-1154560),(-1163922),0,0,0,0,0,0,(-1169189),0,0,(-1160997),0,0,(-1156315),0,0],0,0,(-1152805)⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,139264,192512,188416,212992,237568],#[(-139264),(-108837),(-90112),0,17592186044416,(-16384),8192,32768],#[(-73728),(-49152),(-24576),0,17592186044416,49152,73728,98304]],(-28),180224,2^60⟩ ⟨donors16,true,#[#[1048064,1039872,1021147,1027584,1031680,947419,17592186044416,17592186044416],#[(-1048064),(-1056256),(-1074981),17592186044416,17592186044416,(-1148709),(-1103360),(-1175625)],#[127561,119369,100645,17592186044416,17592186044416,26917,18725,0]],(-14),(-1),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,131584,131584,131584,131584,131584,131584,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-135680),(-135680),(-135680),(-115200),(-115200),(-135680),(-135680),(-135680)]],(-21),0,2^60⟩ ⟨donors17,true,#[#[17592186044416,0,0,0,0,0,12288,17592186044416],#[17592186044416,(-69120),(-69120),(-69120),(-69120),(-69120),(-69120),17592186044416],#[(-20480),(-20480),(-20480),0,0,(-20480),(-20480),(-20480)]],(-21),(-85504),2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-1086245),(-1073957),(-1073957),(-1075127),(-1077175),0,0,(-1086245),0,0,0,0,(-1052599),0,(-1110821),0,0,0,0,0,0,(-991159),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-943177),0,0,0,0,0,0,0,(-991159),0,0,0,0,0,0,(-1052599),0,0,0,(-1114039),0,0,(-1058158),0,0],#[0,(-12288),0,0,0,0,49152,0,(-36864),0,0,0,0,0,0,82798,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119662,246345,0,0,0,0,0,0,107374,(-36864),0,0,0,0,0,0,82798,0,0,0,0,0,0,0,0],7,(-7),(-951223)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[12288,(-12288),(-12288),(-12288),0,(-12288),(-12288),12288],#[0,0,4096,0,0,4096,0,0]],(-21),(-7680),2^60⟩ ⟨donors19,true,#[#[17592186044416,(-12288),(-12288),(-12288),(-12288),(-12288),(-12288),17592186044416],#[12288,(-12288),(-12288),0,0,(-12288),(-12288),12288],#[(-212480),(-212480),(-212480),(-212480),(-212480),(-212480),(-212480),(-212480)]],(-21),(-232448),2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-174373),0,0,(-66706),(-46811),0,(-190757),0,0,0,0,0,0,(-165010),(-141605),0,0,0,0,0,0,(-58222),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-66706),(-70802),0,0,0,0,0,0,(-66706),(-108837),0,0,0,0,0,0,(-62610),0,0,(-59685),(-43301),(-43301),(-59685),0,0],#[0,(-154478),0,0,0,0,(-42715),0,(-138094),0,0,0,0,0,0,(-9947),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-35694),0,0,0,0,0,0,(-9947),0,0,0,0,0,0,0,0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-683813),(-673280),(-673280),(-681179),0,0,0,(-664503),0,0,0,0,(-670354),0,(-697856),0,0,0,0,0,0,(-670939),(-673280),0,0,0,0,0,0,0,(-673280),0,0,0,0,0,0,(-673280),(-697856),0,0,0,0,0,0,(-679424),0,(-673280),0,0,0,0,(-658944),0,0,0,(-683813),(-673280),(-673280),(-799671),0,0],#[0,621495,672402,0,0,667136,642560,0,615058,0,0,0,0,0,0,646949,650459,0,0,0,0,0,0,685275,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,650459,0,0,0,0,0,0,470528,626469,0,0,0,0,0,0,623543,0,0,530213,0,0,456485,0,0],7,5,0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,(-279040),(-289280),(-289280),(-279040),0,0,0,(-280503),(-260608),0,0,(-289280),(-294546),0,(-279040),(-289280),0,0,0,0,(-260608),(-225499),(-289280),0,0,0,0,0,0,0,(-289280),0,0,0,0,0,0,(-289280),(-244224),(-260608),0,0,0,0,(-260608),(-279040),0,(-289280),(-260608),0,0,(-260608),(-274944),0,0,0,(-238373),(-289280),(-289280),(-235739),0,0],#[0,0,(-13751),0,(-878),(-13751),0,0,0,(-17847),0,0,0,0,293,0,(-13751),0,0,0,0,0,0,(-5266),(-3511),0,0,0,0,0,0,0,2633,0,0,0,0,0,0,(-3511),(-17847),0,0,0,0,0,0,(-13751),0,1755,0,0,0,0,(-12288),0,0,0,(-13751),0,(-878),(-13751),0,0],0,0,(-292791)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,42496,42496,0,0,0,0,0,11776,19968,19968,11776,0,0,0,42496,19968,0,0,19968,48640,0,0,48640,19968,0,0,19968,42496,0,0,0,11776,19968,19968,11776,0,0,0,0,0,48640,48640,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-34304),(-42496),(-42496),(-34304),0,0,0,(-34304),2560,0,0,(-11776),(-34304),0,0,(-42496),0,0,0,0,(-42496),0,0,(-42496),0,0,0,0,(-42496),0,0,(-34304),2560,0,0,2560,(-34304),0,0,0,(-34304),(-42496),(-42496),(-34304),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,(-110080),(-110080),0,0,0,0,(-101303),(-138752),(-122368),(-122368),(-138752),(-107154),0,0,(-138752),0,0,0,0,(-138752),0,(-110080),(-159232),0,0,0,0,(-159232),0,(-110080),(-122368),0,0,0,0,(-122368),(-110080),0,(-143141),0,0,0,0,(-138752),0,0,0,(-138752),(-122368),(-122368),(-138752),0,0,0,0,0,(-110080),(-110080),0,0,0],#[0,0,(-32475),0,(-40667),(-32475),0,0,0,(-32475),0,0,0,0,(-28087),0,(-32475),0,0,0,0,0,0,(-28087),(-32475),0,0,0,0,0,0,0,4389,0,0,0,0,0,0,(-5851),(-32475),0,0,0,0,0,0,(-32475),0,(-32475),0,0,0,0,(-32475),0,0,0,(-32475),0,(-40667),(-32475),0,0],0,0,(-150748)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,46811,0,0,12581,0,0,0,(-12288),36864,0,0,0,(-7314),0,13166,4974,0,0,0,0,4974,17262,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,12288,0,0,36864,0,0,0,12288,0,0,0,12288,0,0,12581,0,0],#[0,0,(-12288),0,0,(-12288),0,0,0,(-12288),0,0,0,0,5851,0,(-12288),0,0,0,0,0,0,(-12288),0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,(-17262),0,0,0,0,0,0,(-12288),0,7314,0,0,0,0,12288,0,0,0,(-12288),0,0,(-12288),0,0],0,0,0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-589019),0,0,0,0,0,0,(-510903),0,0,0,0,0,0,(-507392),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-519680),0,0,0,0,0,0,(-501248),0,(-519680),0,0,0,0,(-505344),0,0,0,(-536649),(-591945),(-519680),(-505344),0,0],#[0,(-226743),0,0,0,0,(-195438),0,(-226743),0,0,0,0,0,0,(-212407),0,0,0,0,0,0,0,0,(-3218),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-19310),(-378295),0,0,0,0,0,0,(-206263),(-507319),0,0,0,0,0,0,(-216795),0,0,0,0,0,0,0,0],0,0,(-713655)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,(-1165385),(-1109211),0,0,(-1010030),(-1010615),0,(-1140809),0,0,0,0,0,0,(-986039),(-1135835),0,0,0,0,0,0,(-998327),0,0,0,0,0,0,0,0,(-1219511),0,0,0,0,0,0,(-1096631),(-1023781),0,0,0,0,0,0,(-890661),(-1448009),0,0,0,0,0,0,(-1293239),0,0,(-881883),0,0,(-782702),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-154770),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,(-1140809)⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,107008,90624,90624,107008,0,0,0,139776,78336,61952,111104,78336,107008,0,0,90624,111104,0,0,111104,90624,0,0,90624,111104,0,0,111104,90624,0,0,107008,78336,111104,61952,78336,139776,0,0,0,139776,90624,90624,139776,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-28672),12288,0,0,0,0,0,(-16384),0,0,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,(-28672),0,0,0,0,0,0,0,(-28672),0,0,0,0,0,0,(-28672),0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,12288,12288,0,0,0],0,0,90624⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,173568,148992,148992,189952,0,0,0,173568,142848,0,0,142848,189952,0,0,148992,0,0,0,0,148992,0,0,148992,0,0,0,0,148992,0,0,173568,142848,0,0,142848,189952,0,0,0,173568,148992,148992,189952,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-161280),(-161280),0,0,0,0,(-152503),(-173568),(-148992),(-148992),(-173568),(-158354),0,0,(-173568),0,0,0,0,(-173568),0,(-161280),(-148992),0,0,0,0,(-148992),0,(-161280),(-148992),0,0,0,0,(-148992),(-161280),0,(-173568),0,0,0,0,(-173568),0,0,0,(-173568),(-148992),(-148992),(-173568),0,0,0,0,0,(-161280),(-161280),0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,77824,94208,0,0,182857,166473,0,32768,121710,0,0,0,0,0,199241,16384,0,0,0,0,0,0,187246,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-49152),0,0,0,0,0,0,117321,(-65536),16384,0,0,0,0,0,100937,0,0,(-49152),0,0,39497,0,0],#[0,77824,94208,0,0,182857,166473,0,38619,61440,0,0,0,0,0,199241,16384,0,0,0,0,0,0,182857,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-53541),0,0,0,0,0,0,117321,(-65536),0,0,0,0,0,0,100937,0,0,(-49152),0,0,39497,0,0],0,0,133705⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,252051,155648,1906176,183296,516096,391168,287232,164864,2688000,458240,287232,832512,2162176,287232,287232,171008,1269030,287232,287232,165376,4887552,287232,287232,287232,287233,287232,6974464,372224,287232,460800,287232,576512,6773760,32768,384000,287232,2315777,32768,5152768,32768,985674,287232,287232,32768,7275520,183296,1112943,287232,287233,32768,287233,525312,2097298,287232,409600,32768,8881152,32768,287232,2267063,1528394],#[0,2863104,1939163,1548288,1548288,1941797,2884169,0,2856667,1557065,897024,602112,602112,897024,1551214,2888558,1937408,897024,360448,131072,131072,360448,897024,1952037,1548288,602112,131072,0,0,131072,602112,0,1548288,602112,131072,0,0,131072,602112,1548288,1933312,897024,360448,131072,131072,360448,897024,1943552,2868078,1548288,897024,602112,602112,897024,1562624,2865152,0,0,1939163,1548288,1548288,1941797,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,36310271995674624,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 4395513234166120318
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,0⟩,⟨1,1,878⟩),(8,⟨1,1,(-4096)⟩,⟨1,1,(-4974)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137609+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=48 ∨ s=55) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
open Finset Invoices ActualAxisWheels
theorem allPaid (j:Fin 8):doublyScopedPage chart freeChairs seats j=true:=by
 have p0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 have p7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
 fin_cases j
 · exact p0
 · exact p1
 · exact p2
 · exact p3
 · exact p4
 · exact p5
 · exact p6
 · exact p7
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=31) (h42:q 41=62) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=48 ∨ q 55=55) : original q≤550436:=by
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
 have h:∀i,chart.extra i (q i)=true:=fun i=>extraOK i (q i) (held i) (fun hi=>by subst i;exact m56)
 exact actualBothBound chart freeChairs seats 137609 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western31WithPrinted42At62AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalDelacorteEightLiteral24At48.OriginalBoard8
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2.H2 :=by
 intro q A B C D X Y _rank held
 exact AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard31.covers
  Tariffs.Western31WithPrinted42InTheActualLowFourSeats.actual
  Tariffs.Western31WithPrinted42At8AndPhysical56Sector126.actual
  Tariffs.Western31ExceptionalPhysicalCoupledCentroidCard.actual
  Tariffs.Western31WithPrinted42At48AndPhysical56Sector1.actual
  Tariffs.Western31WithPrinted42At48AndPhysical56Sector126.actual
  Tariffs.Western31WithPrinted42At62AndPhysical56Sector15.actual
  Tariffs.Western31WithPrinted42At62AndPhysical56Sector112.actual
  q A B C D X Y held
end
