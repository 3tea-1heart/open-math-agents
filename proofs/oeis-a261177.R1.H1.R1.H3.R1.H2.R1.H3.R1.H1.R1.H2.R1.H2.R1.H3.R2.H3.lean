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
namespace AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard39
open Tariffs
theorem covers
 (low:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 41=1 ∨ q 41=6 ∨ q 41=15 ∨ q 41=55),original q≤550464)
 (at62:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=62) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=1 ∨ q 55=6 ∨ q 55=8 ∨ q 55=15 ∨ q 55=48 ∨ q 55=55),original q≤550468)
 (at8left:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=8) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=1 ∨ q 55=6 ∨ q 55=15),original q≤550468)
 (at8right:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=8) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=48 ∨ q 55=55 ∨ q 55=62),original q≤550376)
 (at48a:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=48) (_h56:q 55=1) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=1),original q≤550464)
 (at48b:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=48) (_h56:q 55=6) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=6),original q≤550396)
 (at48mid:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=48) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true) (_m56:q 55=8 ∨ q 55=15 ∨ q 55=55),original q≤550416)
 (hard:∀ (q:Board) (_h60:q 59=0) (_h30:q 29=63) (_h48:q 47=7) (_h36:q 35=56) (_h24:q 23=57) (_h12:q 11=39) (_h42:q 41=48) (_h56:q 55=62) (_held:∀i, Tariffs.WesternSurcharge.good i (q i)=true),original q≤550468)
 (q:Board)(A:q 59=0)(B:q 29=63)(C:q 47=7)(D:q 35=56)(X:q 23=57)(Y:q 11=39)(held:∀i,Tariffs.WesternSurcharge.good i (q i)=true):original q≤550468:=by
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
 · by_cases first:q 55=1 ∨ q 55=6 ∨ q 55=15
   · have paid:=at8left q A B C D X Y eight held first
     omega
   · have paid:=at8right q A B C D X Y eight held (by grind only)
     omega
 by_cases last:q 41=62
 · have paid:=at62 q A B C D X Y last held (by grind only)
   omega
 have forty:q 41=48:=by grind only
 by_cases one:q 55=1
 · have paid:=at48a q A B C D X Y forty one held one
   omega
 by_cases six:q 55=6
 · have paid:=at48b q A B C D X Y forty six held six
   omega
 by_cases stop:q 55=62
 · have paid:=hard q A B C D X Y forty stop held
   omega
 · have paid:=at48mid q A B C D X Y forty held (by grind only)
   omega
end AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard39
end OriginalDelacorteEightLiteral24At48.OriginalBoard8
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,41,53],#[11,23,29,35,47,59],#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[0,(-6144),(-7008),(-9056),(-9056),(-7008),(-6144),0],#[(-599568),(-599568),(-601616),(-599568),17592186044416,(-596656),(-594608),(-593744)],#[(-4960),(-2912),17592186044416,17592186044416,17592186044416,17592186044416,0,17592186044416],#[(-13152),(-11104),17592186044416,0,0,(-2048),(-8192),(-2048)]],(-20),(-621776),2^60⟩ ⟨donors6,true,#[#[9056,(-1184),(-2048),0,0,(-2048),(-1184),9056],#[(-28448),(-38688),(-48928),(-46880),0,(-48928),(-55936),(-66176)],#[17592186044416,78688,17592186044416,17592186044416,17592186044416,17592186044416,69408,59168],#[0,(-10240),17592186044416,17592186044416,17592186044416,17592186044416,(-19520),(-29760)]],(-26),0,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[1008,720,432,144,(-144),(-432),(-720),(-1008)]),(-35),2400,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-49),1536,2^60⟩
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[(-4096),(-4096),28672,0,0,28672,(-2048),(-4096)],#[(-4096),(-4096),(-6144),(-4096),0,(-2048),37472,(-4096)],#[602912,598816,17592186044416,17592186044416,17592186044416,17592186044416,602912,600864],#[(-592672),(-553984),(-594720),(-537600),(-586528),(-590624),(-549664),(-592672)]],(-28),0,2^60⟩ ⟨donors10,true,#[#[(-4096),0,30720,0,0,2048,0,(-4096)],#[(-742400),17592186044416,(-748544),(-742400),(-738304),(-748544),(-746496),(-746496)],#[754688,756736,17592186044416,17592186044416,17592186044416,17592186044416,752640,754688],#[0,4096,2048,55072,55072,2048,4096,0]],(-28),4096,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,24800,0,0,0,0,0],#[(-16384),(-20480),(-20480),(-20480),0,(-20480),(-20480),(-16384)],#[0,0,0,0,12064,0,224,0]],(-28),(-32768),2^60⟩ ⟨donors13,true,#[#[17592186044416,441344,429056,429056,429056,429056,441344,17592186044416],#[0,0,28896,0,0,28896,7968,0],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),4096],#[0,12288,0,0,12064,0,12288,0]],(-28),408576,2^60⟩
def donors14:Donors:=⟨#[13,27,41,55],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[(-81696),(-102400),(-77600),(-102400),(-102400),(-93984),(-87840),(-81696)],#[(-172032),(-165888),(-157472),17592186044416,0,(-145184),(-151328),(-144992)],#[(-1778784),(-1770560),17592186044416,17592186044416,17592186044416,17592186044416,(-1758080),17592186044416],#[2005664,2011808,17592186044416,17592186044416,17592186044416,17592186044416,2026368,2032704]],(-28),0,2^60⟩ ⟨donors14,true,#[#[0,(-6144),8192,(-20704),(-20704),(-12288),(-6144),0],#[44416,41408,49824,17592186044416,17592186044416,35264,29120,20704],#[17592186044416,6144,17592186044416,17592186044416,17592186044416,17592186044416,(-5280),(-11424)],#[(-9280),(-12288),17592186044416,17592186044416,17592186044416,17592186044416,(-24576),(-32992)]],(-28),0,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-8192),(-12512),(-12512),(-8192),0,0,0,(-24576),0,0,0,0,(-12512),0,(-12288),0,0,0,0,0,0,(-12224),(-12512),0,0,0,0,0,0,(-12512),(-12512),0,0,0,0,0,0,0,(-8192),0,0,0,0,0,0,(-4096),0,(-4096),0,0,0,0,(-4096),0,0,0,(-8192),(-12512),(-12512),(-8192),0,0],#[0,8192,8192,0,0,8192,0,0,(-4096),0,0,0,0,0,0,0,4096,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12224,0,0,0,0,0,0,16320,4320,0,0,0,0,0,0,23360,0,0,12800,0,0,8192,16384,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,0,0,(-7968),16608,24800],#[(-57344),(-32768),(-24576),0,17592186044416,224,24800,32992],#[(-57344),(-27680),(-24576),0,17592186044416,224,24800,32992]],(-28),448,2^60⟩ ⟨donors16,true,#[#[(-332800),(-340992),(-365568),(-357600),(-357600),(-365568),17592186044416,17592186044416],#[332800,324608,300032,17592186044416,17592186044416,275232,267040,242464],#[90336,82144,57568,17592186044416,17592186044416,32768,24576,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,412672,400384,400384,400384,400384,412672,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-16384)]],(-21),384000,2^60⟩ ⟨donors17,true,#[#[17592186044416,16384,16384,16384,16384,16384,16384,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-16384)]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-79328),(-20160),(-67040),(-79328),(-91616),0,0,(-28064),0,0,0,0,(-59456),0,(-103904),0,0,0,0,0,0,(-59456),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-59456),0,0,0,0,0,0,(-5920),0,0,0,(-83136),0,0,(-84032),0,0],#[0,(-225312),0,0,0,0,(-225312),0,(-249888),0,0,0,0,0,0,(-205440),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-168576),0,0,0,0,0,0,0,0,15136,0,0,0,0,0,0,(-180864),(-303744),0,0,0,0,0,0,(-205440),0,0,0,0,0,0,(-230016),0],7,(-7),(-232544)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[28672,0,0,12288,0,0,0,28672],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-28672),(-28672),(-28672),(-16384),(-28672),(-28672),0],#[76800,76800,76800,76800,76800,76800,76800,76800]],(-21),52736,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-63264),0,0,(-63264),(-59712),0,(-68192),0,0,0,0,0,0,(-45056),(-71456),0,0,0,0,0,0,(-63264),4096,0,0,0,0,0,0,8192,0,0,0,0,0,0,0,0,(-71456),0,0,0,0,0,0,(-63264),(-112416),0,0,0,0,0,0,(-79648),0,0,(-63264),4096,0,(-63264),(-63264),0],#[0,(-2886432),0,0,0,0,(-2788128),0,(-2774400),0,0,0,0,0,0,(-2755360),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2788128),0,0,0,0,0,0,(-2755360),0,0,0,0,0,0,(-2755360),0],(-7),(-7),(-2748992)⟩
def donors21:Donors:=⟨#[20,41,62],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3]⟩
def bank21:Tariff:=.axes ⟨donors21,false,#[#[(-20192),0,45568,65824,65824,49664,25088,(-20192)],#[0,45568,17592186044416,17592186044416,17592186044416,17592186044416,37152,17592186044416],#[(-89888),(-53024),(-3872),17592186044416,17592186044416,4256,(-44608),(-68896)]],(-21),0,2^60⟩ ⟨donors21,true,#[#[(-57344),(-12288),12512,28672,28672,4096,(-20704),(-57344)],#[17592186044416,(-12512),17592186044416,17592186044416,17592186044416,17592186044416,0,(-24800)],#[(-6944),42208,66784,17592186044416,17592186044416,66784,29696,(-2848)]],(-21),0,2^60⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,(-10240),24576,0,0,0,(-10240),0,41184,24576,0,0,0,0,24576,45280,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45280,24576,0,0,0,0,24576,49376,0,8416,24576,0,0,24576,(-6144),0,0,0,45280,0,0,45280,0,0],#[0,0,(-20256),0,0,(-20256),0,0,0,0,0,0,0,0,0,0,(-24352),0,0,0,0,0,0,(-20256),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-20256),0,0,0,0,0,0,(-16160),0,8416,0,0,0,0,224,0,0,0,(-20256),0,(-10016),(-20256),0,0],0,0,(-10016)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,6144,6144,0,0,0,0,0,(-14336),(-22528),(-22528),(-14336),0,0,0,6144,(-22528),0,0,(-22528),0,0,0,0,(-22528),0,0,(-22528),0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,0,0,6144,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,0,0,0,0,0,0,(-16384),(-32768),(-16384),(-16384),(-32768),(-12288),0,0,(-36864),0,0,0,0,(-32768),0,0,(-16384),0,0,0,0,(-16384),0,0,(-16384),0,0,0,0,(-16384),0,0,(-32768),0,0,0,0,(-32768),0,0,0,(-32768),(-16384),(-16384),(-32768),0,0,0,0,0,0,0,0,0,0],#[0,0,12288,0,0,12288,0,0,0,12288,0,0,0,0,12288,0,12288,0,0,0,0,0,0,16384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,16384,0,12288,0,0,0,0,16384,0,0,0,12288,0,0,12288,0,0],0,0,0⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,(-13312),(-25600),(-25600),(-13312),0,0,0,(-25600),(-21728),0,0,(-21728),(-33568),0,(-13312),(-17632),0,0,0,0,(-25600),(-13312),(-25600),0,0,0,0,0,0,(-25600),(-25600),0,0,0,0,0,0,0,(-13312),7168,0,0,0,0,(-800),(-9216),0,(-17184),(-21728),0,0,(-21728),(-25152),0,0,0,(-13312),(-25600),(-25600),(-13312),0,0],#[0,0,(-24352),0,(-12064),(-24352),0,0,0,(-12512),0,0,0,0,(-12288),0,(-28448),0,0,0,0,0,0,(-24352),0,0,0,0,0,0,0,0,(-12064),0,0,0,0,0,0,0,(-24352),0,0,0,0,0,0,(-24352),0,(-4096),0,0,0,0,(-4096),0,0,0,(-24352),0,(-12064),(-24352),0,0],0,0,(-37664)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-3232),0,0,0,0,0,0,(-1728),0,0,0,0,0,0,(-1728),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7840,0,0,0,0,0,0,11936,0,7040,0,0,0,0,8128,0,0,0,8416,(-48256),0,8416,0,0],#[0,3808,0,0,0,0,4896,0,3808,0,0,0,0,0,0,4896,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,198336,288,0,0,0,0,0,0,0,(-147456),0,0,0,0,0,0,82400,(-276480),0,0,0,0,0,0,13664,0,0,0,0,0,0,15168,0],0,0,30368⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,78464,80832,0,0,95392,82560,0,56736,0,0,0,0,0,0,99488,67584,0,0,0,0,0,0,87200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36864,0,0,0,0,0,0,87200,49152,0,0,0,0,0,0,91904,0,0,53792,0,0,57888,70176,0],#[0,0,0,0,0,0,4096,0,(-21728),0,0,0,0,0,0,21024,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-29312),0,0,0,0,0,0,13440,0,0,0,0,0,0,(-8288),0],0,0,70176⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-12288),(-28672),(-28672),20480,0,0,0,(-12288),(-40960),(-8192),(-8192),(-24576),20480,0,0,(-28672),(-57344),0,0,(-8192),(-28672),0,0,(-28672),(-8192),0,0,(-8192),(-28672),0,0,(-12288),(-40960),(-8192),(-57344),(-24576),20480,0,0,0,(-12288),(-28672),(-28672),(-12288),0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,12288,28672,28672,12288,0,0,0,12288,0,0,0,0,12288,0,0,28672,0,0,0,0,28672,45056,45056,28672,0,0,0,0,28672,0,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,45056,45056,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,16384,(-8192),(-8192),16384,0,0,0,32768,(-14336),0,0,(-14336),16384,0,0,(-8192),0,0,0,0,(-8192),0,0,(-8192),0,0,0,0,(-8192),0,0,32768,(-14336),0,0,(-14336),16384,0,0,0,32768,(-8192),(-8192),32768,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-16384),8192,8192,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,0,8192,0,0,0,0,8192,0,0,8192,0,0,0,0,8192,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),8192,8192,(-16384),0,0,0,0,0,(-22528),0,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,69632,86016,0,0,110816,124608,0,29888,110368,0,0,0,0,0,139264,16384,0,0,0,0,0,0,110816,0,0,0,0,0,0,0,159744,0,0,0,0,0,0,0,0,(-4320),0,0,0,0,0,0,90112,(-20704),(-4320),0,0,0,0,0,81696,0,0,(-4320),0,0,20480,48928,0],#[0,224,16608,0,0,41408,25024,0,(-44608),35872,0,0,0,0,0,64768,(-53024),0,0,0,0,0,0,41408,0,0,0,0,0,0,0,25024,0,0,0,0,0,0,0,0,(-73728),0,0,0,0,0,0,20704,(-90112),0,0,0,0,0,0,7200,0,0,(-73728),0,0,(-48928),(-20480),0],0,0,37088⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,470016,183296,495616,391888,593920,164864,2688000,572416,572416,815904,572416,572416,572416,183296,572416,964896,572416,122880,4887552,393216,572416,801808,1436032,167936,6974464,215040,1717024,460800,356352,572416,6773760,32768,379904,402432,572416,32768,572416,32768,982016,1459504,329728,32768,7275520,183296,572416,402432,1007616,32768,1698960,521216,4087776,572416,438272,32768,8881152,32768,444416,1593072,1405152],#[0,2868928,1937632,1552384,1552384,1937632,2860736,0,2856352,1552384,897024,602112,602112,897024,1552384,2875392,1933536,897024,360448,131072,131072,360448,897024,1937632,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,0,1937632,897024,360448,131072,131072,360448,897024,1941728,2863328,1560800,897024,602112,602112,897024,1560800,2882368,0,0,1937632,1552384,1552384,1937632,2875392,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[],#[],#[13],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[10,20],#[],#[6,14,21],#[],#[22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,36028797018996802,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007198704985177982
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,(-288)⟩,⟨1,1,0⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=41 → s=1 ∨ s=6 ∨ s=15 ∨ s=55) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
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
end OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 41=1 ∨ q 41=6 ∨ q 41=15 ∨ q 41=55) : original q≤550464:=by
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
end OriginalBoard8.Tariffs.Western39WithPrinted42InTheActualLowFourSeats
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,62,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[2387,1705,1023,341,(-341),(-1023),(-1705),(-2387)]),(-76),341,2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-2387),(-1705),(-1023),(-341),341,1023,1705,2387]),(-82),1705,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[527019,515384,511941,511941,511941,511941,515384,527019],#[0,0,(-2048),(-2048),17592186044416,(-17126),(-33510),(-33510)],#[(-525683),(-520340),17592186044416,(-531174),(-475878),(-547558),(-559193),17592186044416]],(-6),(-13742),2^60⟩ ⟨donors6,true,#[#[15078,6886,3443,0,(-3443),3443,6886,(-23270)],#[(-40930),(-49122),(-52565),0,0,(-67643),(-48529),(-79278)],#[36300,30156,17592186044416,17592186044416,17592186044416,17592186044416,28019,0]],(-14),(-34044),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[(-2387),(-1705),(-1023),(-341),341,1023,1705,2387]),(-42),0,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[2387,1705,1023,341,(-341),(-1023),(-1705),(-2387)]),(-40),682,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[0,2048,33243,(-1024),0,(-2731),(-683),0],#[4096,5120,2389,3413,4096,1365,44908,(-1707)],#[2731,(-1365),17592186044416,17592186044416,17592186044416,17592186044416,(-4096),17592186044416],#[(-60015),(-57967),(-60698),(-1024),0,(-61440),(-16384),(-64794)]],(-28),(-63770),2^60⟩ ⟨donors10,true,#[#[399019,398544,402373,399019,399019,429739,398277,400043],#[(-1766),17592186044416,(-4096),(-742),0,(-4096),(-267),(-742)],#[(-396021),(-396496),17592186044416,17592186044416,17592186044416,17592186044416,(-395205),(-399301)],#[(-52016),(-47920),(-48662),7999,(-48187),(-46614),(-45932),(-50992)]],(-28),(-53040),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,(-399019),(-411307),(-411307),(-411307),(-411307),(-399019),17592186044416],#[399019,399019,399019,399019,412049,399019,399019,399019],#[0,(-4096),(-4096),8192,8192,(-4096),(-4096),0],#[0,2671,0,0,19797,0,0,0]],(-28),(-16384),2^60⟩ ⟨donors13,true,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,0,0,0,0,0,0],#[570027,557739,557739,578219,578219,557739,557739,570027],#[(-12288),0,(-12288),2731,0,(-12288),(-12288),(-10982)]],(-28),533163,2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[333349,323525,317381,315808,315808,299839,293695,333349],#[65120,58976,49152,17592186044416,0,(-6144),(-12288),(-22112)],#[(-1577316),(-1595748),17592186044416,17592186044416,17592186044416,17592186044416,(-1667013),17592186044416]],(-14),(-1278368),2^60⟩ ⟨donors14,true,#[#[6411,267,267,(-11130),(-11130),11398,0,0],#[(-391851),(-391851),(-397995),17592186044416,17592186044416,(-465727),(-465727),(-477125)],#[476858,470714,17592186044416,17592186044416,17592186044416,17592186044416,404020,391584]],(-16),0,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-2048),(-1306),(-1306),0,0,0,0,267,0,0,0,0,0,0,(-4660),0,0,0,0,0,0,15761,(-1306),0,0,0,0,0,0,(-1306),(-1306),0,0,0,0,0,0,0,(-21163),0,0,0,0,0,0,683,0,(-1306),0,0,0,0,683,0,0,0,(-5402),(-1306),(-1306),(-3354),0,0],#[0,(-4838),3354,0,0,5402,17007,0,(-8875),0,0,0,0,0,0,12971,742,0,0,0,0,0,0,21163,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6886),0,0,0,0,0,0,4660,(-8192),0,0,0,0,0,0,16176,0,0,0,0,0,2048,0,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,0,0,(-16384),8192,16384],#[(-109909),(-68474),(-77141),0,17592186044416,(-52565),(-27989),(-19797)],#[(-57344),(-32768),(-24576),0,17592186044416,0,24576,32768]],(-28),(-60757),2^60⟩ ⟨donors16,true,#[#[91819,83627,59051,75435,75435,34475,17592186044416,17592186044416],#[(-91819),(-100011),(-124587),17592186044416,17592186044416,(-149163),(-140971),(-181931)],#[90112,81920,57344,17592186044416,17592186044416,32768,42949,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,1494357,1494357,1494357,1494357,1494357,1494357,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-16384)]],(-21),1477973,2^60⟩ ⟨donors17,true,#[#[17592186044416,(-640683),(-652971),(-652971),(-652971),(-652971),(-640683),17592186044416],#[17592186044416,640683,640683,640683,640683,640683,640683,17592186044416],#[578219,574123,574123,594603,594603,574123,574123,578219]],(-21),565931,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-253269),(-240981),(-240981),(-253269),(-204117),0,0,(-190286),0,0,0,0,(-228693),0,(-266893),0,0,0,0,0,0,(-208124),0,0,0,0,0,0,0,(-159655),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-208124),0,0,0,0,0,0,(-228693),0,0,0,(-224538),0,0,(-207412),0,0],#[0,(-252616),0,0,0,0,(-232047),0,(-277192),0,0,0,0,0,0,(-207471),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-170607),0,0,0,0,0,0,0,0,(-342639),0,0,0,0,0,0,(-182895),46451,0,0,0,0,0,0,(-207471),0,0,0,0,0,0,0,0],7,(-7),(-408516)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[40960,0,0,0,0,0,0,40960],#[501419,501419,501419,501419,501419,501419,501419,501419]],(-21),506027,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[40960,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-187793),0,0,(-78907),(-220561),0,(-204177),0,0,0,0,0,0,(-176529),(-155025),0,0,0,0,0,0,(-66219),0,0,0,0,0,0,0,(-5803),0,0,0,0,0,0,0,0,(-78507),0,0,0,0,0,0,(-78225),(-113174),0,0,0,0,0,0,(-94609),0,0,(-73105),4779,3354,(-73105),0,0],#[0,(-25748),0,0,0,0,(-6619),0,(-27589),0,0,0,0,0,0,3473,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-24175),0,0,0,0,0,0,3473,0,0,0,0,0,0,0,0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,20821,40619,40619,22869,0,0,0,40619,0,0,0,0,41925,0,16043,0,0,0,0,0,0,37205,40619,0,0,0,0,0,0,40619,40619,0,0,0,0,0,0,0,16043,0,0,0,0,0,0,(-56379),0,(-31803),0,0,0,0,42607,0,0,0,16043,40619,40619,(-56379),0,0],#[0,(-74411),(-25259),0,0,623,(-23953),0,(-49835),0,0,0,0,0,0,(-48529),(-6203),0,0,0,0,0,0,(-48529),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-6203),0,0,0,0,0,0,6085,(-55355),0,0,0,0,0,0,(-294289),0,0,0,0,0,2048,0,0],7,5,47386⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,1573,24576,0,0,24576,(-10240),0,10240,24576,0,0,0,0,24576,58027,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36864,24576,0,0,0,0,24576,11546,0,(-10240),24576,0,0,24576,1989,0,0,0,36864,0,0,38912,0,0],#[0,0,(-10240),12971,0,(-10240),0,0,0,16592,0,0,0,0,12911,0,(-11546),0,0,0,0,0,0,(-10240),17067,0,0,0,0,0,0,12288,0,0,0,0,0,0,0,0,(-10240),0,0,0,0,0,0,(-10240),0,18432,0,0,0,0,17007,0,0,0,(-10240),17749,17067,(-10240),0,0],0,0,0⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,0,(-22528),0,0,(-22528),6144,0,0,0,(-22528),0,0,(-22528),0,0,0,0,(-30720),(-22528),(-22528),(-14336),0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,16384,16384,0,0,0,0,4096,(-16384),0,0,(-16384),4096,0,0,(-16384),0,0,0,0,(-16384),0,16384,0,0,0,0,0,(-4096),16384,16384,0,0,0,0,0,0,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,16384,16384,0,0,0],#[0,0,(-48677),(-60965),(-60965),(-48677),0,0,0,(-48677),0,0,0,0,(-7776),0,(-48677),0,0,0,0,0,0,(-48677),(-59941),0,0,0,0,0,0,(-60965),(-60965),0,0,0,0,0,0,0,(-48677),0,0,0,0,0,0,(-48677),0,(-48677),0,0,0,0,(-48677),0,0,0,(-48677),(-56186),0,(-48677),0,0],0,0,(-44581)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,39595,0,0,0,1573,32768,0,0,32768,1306,0,33510,32768,0,0,0,0,0,12288,0,0,0,0,0,0,0,0,(-13030),0,0,0,0,0,0,0,(-742),32768,0,0,0,0,32768,13594,0,(-12288),32768,0,0,32768,(-3680),0,0,0,32768,0,0,12288,0,0],#[0,0,(-17067),(-4779),(-2731),(-17067),0,0,0,(-1098),0,0,0,0,7509,0,(-18373),0,0,0,0,0,0,(-4037),14336,0,0,0,0,0,0,8251,(-4779),0,0,0,0,0,0,0,(-17067),0,0,0,0,0,0,(-17067),0,3413,0,0,0,0,(-6352),0,0,0,(-17067),0,2048,(-17067),0,0],0,0,(-4779)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,84369,0,0,0,0,0,0,158097,0,0,0,0,0,0,194961,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,194219,0,0,0,0,0,0,196207,0,194219,0,0,0,0,196207,0,0,0,194219,194219,140911,196267,0,0],#[0,(-206907),0,0,0,0,(-204919),0,(-206907),0,0,0,0,0,0,(-204919),0,0,0,0,0,0,0,0,(-206907),0,0,0,0,0,0,0,(-262203),0,0,0,0,0,0,0,8756,0,0,0,0,0,0,(-187229),(-483387),0,0,0,0,0,0,(-168797),0,0,0,0,0,0,0,0],0,0,7732⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,(-174347),(-152502),0,0,(-125462),(-83463),0,(-173664),0,0,0,0,0,0,(-64022),(-143983),0,0,0,0,0,0,(-43067),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-117419),0,0,0,0,0,0,(-801),(-96939),0,0,0,0,0,0,7925,0,0,(-84651),0,0,2464,0,0],#[0,0,0,0,0,0,87114,0,6827,0,0,0,0,0,0,119882,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,78774,0,0,0,0,0,0,188416,0,0,0,0,0,0,0,0],0,0,14751⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,49152,0,0,16384,0,0,0,16384,(-12288),(-28672),20480,4096,16384,0,0,0,20480,0,0,20480,0,0,0,0,20480,0,0,(-28672),0,0,0,16384,(-12288),(-28672),(-28672),4096,16384,0,0,0,16384,0,0,16384,0,0,0,0,0,0,0,0,0,0],#[0,0,0,16384,16384,0,0,0,0,0,(-16384),0,0,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,16384,0,0,0,0,0,0,(-28672),16384,0,0,0,0,0,0,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,(-28672),(-28672),0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,40960,0,0,24576,0,0,0,24576,12288,0,0,(-6144),40960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24576,(-6144),0,0,(-6144),24576,0,0,0,24576,0,0,24576,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-8192),(-8192),0,0,0,0,(-6619),(-24576),0,0,(-24576),(-55296),0,0,(-24576),0,0,0,0,(-24576),0,(-8192),0,0,0,0,0,0,(-8192),(-8192),0,0,0,0,0,0,0,0,(-24576),0,0,0,0,(-24576),0,0,0,(-24576),0,0,(-24576),0,0,0,0,0,(-8192),(-8192),0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,49152,65536,0,0,92160,75776,0,(-5936),78240,0,0,0,0,0,108544,(-4037),0,0,0,0,0,0,106496,0,0,0,0,0,0,0,90112,0,0,0,0,0,0,0,0,(-29355),0,0,0,0,0,0,66842,(-45739),(-62123),0,0,0,0,0,68742,0,0,(-29355),0,0,(-2731),0,0],#[0,(-3413),12971,0,0,39595,55979,0,(-58502),(-19797),0,0,0,0,0,55979,(-56602),0,0,0,0,0,0,53931,0,0,0,0,0,0,0,23211,0,0,0,0,0,0,0,0,(-96256),0,0,0,0,0,0,14277,(-98304),0,0,0,0,0,0,16176,0,0,(-81920),0,0,(-55296),0,0],0,0,10240⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,251902,155648,997035,183296,495616,391168,997035,164864,2688000,(-267947),997035,827110,997035,997034,997035,183296,1314419,997035,572416,122880,4887552,409600,997035,997035,997037,196608,6974464,223232,1222998,460800,997035,572416,6773760,32768,408576,997035,1570461,32768,5152768,32768,997038,1456128,329728,32768,7275520,183296,997035,997035,1007619,32768,997036,521216,997036,997035,409600,32768,8881152,32768,436224,1604608,1404929],#[0,2859690,1933995,1552384,1552384,1936043,2880111,0,2854229,1553957,897024,602112,602112,897024,1553690,2882010,1929958,897024,360448,131072,131072,360448,897024,1950379,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,0,1929216,897024,360448,131072,131072,360448,897024,1935301,2854913,1552384,897024,602112,602112,897024,1554373,2879280,0,0,1929216,1552384,1552384,1931264,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,36310271995707714,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 4395512686557790078
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-682)⟩,⟨1,1,682⟩),(8,⟨1,1,682⟩,⟨1,1,(-682)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1 ∨ s=6 ∨ s=8 ∨ s=15 ∨ s=48 ∨ s=55) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=62) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=1 ∨ q 55=6 ∨ q 55=8 ∨ q 55=15 ∨ q 55=48 ∨ q 55=55) : original q≤550468:=by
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At62AndPhysical56Sector127
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,55,63],#[11,23,35,47,59],#[11,11,11,0,11,11,11,1,11,11,11,11,11,11,11,2,11,11,11,3,11,11,11,11,11,11,11,4,11,11,11,5,11,11,11,11,11,11,11,6,11,11,11,7,11,11,11,11,11,11,11,8,11,11,11,9,11,11,11,11,11,11,11,10]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 11 #[4795,3425,2055,685,(-685),(-2055),(-3425),(-4795)]),(-76),685,2^60⟩ ⟨donors4,true,(Array.replicate 11 #[(-714),(-510),(-306),(-102),102,306,510,714]),(-82),510,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[5206,(-796),(-1906),142,142,(-1906),(-796),6927],#[(-5206),(-3158),(-2048),0,17592186044416,(-938),173,1110],#[(-12461),(-10413),17592186044416,206348,0,(-2048),(-8192),(-6144)]],(-18),(-13257),2^60⟩ ⟨donors6,true,#[#[5675,0,(-1110),611,611,(-1110),0,5675],#[0,59719,(-611),0,1110,0,(-2048),(-4096)],#[80699,5206,17592186044416,17592186044416,17592186044416,17592186044416,2048,0]],(-26),0,2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[(-4795),(-3425),(-2055),(-685),685,2055,3425,4795]),(-42),0,2^60⟩ ⟨donors8,true,(Array.replicate 6 #[714,510,306,102,(-102),(-306),(-510),(-714)]),(-40),204,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[3158,3627,33379,0,0,34489,3627,4879],#[(-70027),(-40534),(-101543),(-41891),0,(-104701),(-104701),(-108797)],#[173722,169157,17592186044416,17592186044416,17592186044416,17592186044416,161903,162372],#[(-56733),(-56264),(-60360),0,0,(-63988),(-59892),(-62267)]],(-28),(-1),2^60⟩ ⟨donors10,true,#[#[3158,(-469),32768,0,0,3016,(-469),3158],#[(-2548),17592186044416,(-3016),62316,0,(-3627),469,(-3158)],#[0,4096,17592186044416,17592186044416,17592186044416,17592186044416,3016,(-611)],#[611,4707,3627,7723,7723,3627,37802,0]],(-28),(-1),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,4966,0,0,0,17016,12288,0],#[0,(-10567),(-10567),9913,9913,(-10567),(-10567),1721],#[0,330,0,0,0,0,0,0]],(-28),(-22855),2^60⟩ ⟨donors13,true,#[#[17592186044416,(-644500),(-656788),(-656788),(-656788),(-656788),(-644500),17592186044416],#[0,0,0,0,0,0,4392,0],#[660415,656788,656788,670328,670328,656788,656788,660415],#[0,12288,0,13022,12819,0,1163,0]],(-28),0,2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[(-10077),(-23214),(-2473),(-30207),0,(-1362),(-6993),(-8355)],#[2473,462827,10077,17592186044416,172615,22962,17331,15969],#[(-8975),(-10338),17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416]],(-26),0,2^60⟩ ⟨donors14,true,#[#[(-10077),(-79023),20480,0,0,20480,13137,20130],#[(-20130),(-6993),(-6993),17592186044416,17592186044416,72030,79023,85167],#[17592186044416,(-98304),17592186044416,17592186044416,17592186044416,17592186044416,(-6144),1935]],(-28),0,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,0,0,0,3769,0,0,0,0,0,0,0,0,0,0,(-3485),0,0,0,0,0,0,3158,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5533),0,0,0,0,0,0,1110,0,1721,0,0,0,0,(-5533),0,0,0,(-2375),1721,1721,(-2375),0,0],#[0,(-2659),5533,0,0,6144,(-5817),0,0,0,0,0,0,0,0,18759,(-1110),0,0,0,0,0,0,5533,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3485,(-8192),0,0,0,0,0,0,(-4707),0,0,0,0,0,0,0,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-18105),(-18105),(-32768),(-8192),0],#[(-57344),(-32768),(-24576),0,17592186044416,0,24576,32768],#[(-57344),(-32768),(-24576),0,17592186044416,0,24576,32768]],(-28),(-24576),2^60⟩ ⟨donors16,true,#[#[202033,193841,169265,185649,185649,161073,17592186044416,17592186044416],#[(-202033),(-210225),(-234801),17592186044416,17592186044416,(-259377),(-267569),(-292145)],#[90112,81920,57344,17592186044416,17592186044416,32768,44760,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-24107),(-24107),(-3627),(-3627),(-24107),(-24107),1721]],(-21),(-20011),2^60⟩ ⟨donors17,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[3627,0,0,0,0,0,0,3627]],(-21),4096,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-60657),1110,0,(-60657),(-29610),0,0,(-60657),0,0,0,0,1110,0,(-85233),0,0,0,0,0,0,(-60330),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-60330),0,0,0,0,0,0,14000,0,0,0,(-72507),0,0,(-73117),0,0],#[0,36864,0,0,0,0,36864,0,0,0,0,0,0,0,0,37191,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74055,(-24576),0,0,0,0,0,0,0,(-61440),0,0,0,0,0,0,61767,(-104448),0,0,0,0,0,0,37191,0,0,0,0,0,0,12615,0],7,(-7),28758⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-1721),(-42212),(-42212),(-42212),(-29924),(-42212),(-42212),0],#[593528,593528,593528,593528,593528,593528,593997,595249]],(-21),555924,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[28203,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-49763),0,0,(-49152),(-65536),0,0,0,0,0,0,0,0,(-49152),(-22213),0,0,0,0,0,0,(-16384),814,0,0,0,0,0,0,0,(-39708),0,0,0,0,0,0,0,(-39708),0,0,0,0,0,0,(-16384),(-56092),0,0,0,0,0,0,1555,0,0,(-6940),9444,71557,(-6940),17137,0],#[0,(-217841),0,0,0,0,(-82407),0,0,0,0,0,0,0,0,(-62692),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-69947),0,0,0,0,0,0,(-62692),0,0,0,0,0,0,(-53248),0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,115407,132728,132728,116017,0,0,0,32987,0,0,0,0,132728,0,108763,0,0,0,0,0,0,115407,132728,0,0,0,0,0,0,132728,132728,0,0,0,0,0,0,0,8411,0,0,0,0,0,0,116517,0,32987,0,0,0,0,32987,0,0,0,109873,134449,134449,109873,0,0],#[0,(-21418),27734,0,0,28345,(-24576),0,0,0,0,0,0,0,0,0,21091,0,0,0,0,0,0,27734,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-104948),0,0,0,0,0,0,28845,(-26951),0,0,0,0,0,0,(-21418),0,0,19043,0,0,22201,(-22855),0],(-5),(-7),165169⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,525247,516728,516728,526968,0,0,0,506488,541773,0,0,541773,506488,0,526968,541773,0,0,0,0,541773,526968,516728,0,0,0,0,0,0,516728,516728,0,0,0,0,0,0,0,526968,541773,0,0,0,0,541773,532187,0,508209,541773,0,0,541773,532949,0,0,0,555313,518449,518449,555313,0,0],#[0,0,(-21011),204,0,(-21011),0,0,0,(-25270),0,0,0,0,962,0,(-24508),0,0,0,0,0,0,(-19289),(-19289),0,0,0,0,0,0,3498,(-9049),0,0,0,0,0,0,0,(-19289),0,0,0,0,0,0,(-19289),0,10548,0,0,0,0,1191,0,0,0,(-19289),11511,11307,(-17568),0,0],0,0,507678⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,6144,6348,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),6144,0,0,6144,(-22528),0,0,(-22528),6144,0,0,0,(-14336),(-22732),(-22528),(-30720),0,0,0,0,0,(-204),6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,204,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,15915,15915,0,0,0,0,15915,(-16384),0,0,(-16384),15915,0,0,(-16384),0,0,0,0,(-16384),0,15915,0,0,0,0,0,0,15915,15915,(-5176),0,0,0,0,0,0,0,(-23638),0,0,0,0,(-16384),0,0,0,(-16995),0,0,(-16384),0,0,0,0,0,17636,17636,0,0,0],#[0,0,(-37802),0,0,(-37191),0,0,0,(-37802),0,0,0,0,(-30547),0,(-37802),0,0,0,0,0,0,(-30547),(-49621),0,0,0,0,0,0,(-49010),(-49621),0,0,0,0,0,0,0,(-33064),0,0,0,0,0,0,(-25810),0,7896,0,0,0,0,(-37802),0,0,0,(-37802),(-49621),(-49621),(-37802),0,0],0,0,(-33706)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,531151,491128,491128,503416,0,0,0,486163,519399,0,0,519399,481770,0,503416,524365,0,0,0,0,519973,503416,491128,0,0,0,0,0,0,491128,491128,0,0,0,0,0,0,0,503416,507349,0,0,0,0,502957,515245,0,480561,512077,0,0,512077,490669,0,0,0,505137,492849,492849,525617,0,0],#[0,0,(-12288),0,0,(-12288),0,0,0,2181,0,0,0,0,12288,0,(-22395),0,0,0,0,0,0,(-10567),17741,0,0,0,0,0,0,16316,19111,0,0,0,0,0,0,0,(-10567),0,0,0,0,0,0,(-10567),0,11079,0,0,0,0,35686,0,0,0,(-10567),1721,11307,(-8846),0,0],0,0,492849⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-1721),0,0,0,0,0,0,(-1721),0,0,0,0,0,0,(-1110),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6644,0,0,0,0,0,0,14499,0,0,0,0,0,0,0,0,0],#[0,(-224281),0,0,0,0,(-224281),0,0,0,0,0,0,0,0,(-224281),0,0,0,0,0,0,0,0,(-230924),0,0,0,0,0,0,(-224281),0,0,0,0,0,0,0,0,(-102727),0,0,0,0,0,0,(-138592),(-507404),0,0,0,0,0,0,(-222560),0,0,0,0,0,0,(-222560),0],0,0,(-205849)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,47986,64167,0,0,(-14856),(-42206),0,0,0,0,0,0,0,0,(-482963),66202,0,0,0,0,0,0,(-347795),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58536,0,0,0,0,0,0,(-41543),49152,0,0,0,0,0,0,(-52883),0,0,54723,0,0,(-40595),(-28307),0],#[0,95318,0,0,0,0,0,0,0,0,0,0,0,0,0,17859,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,67011⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-12288),(-28672),(-28468),20480,0,0,0,20480,(-40960),(-8192),(-8192),(-40960),20480,0,0,(-28672),(-8192),0,0,(-8192),(-28672),0,0,(-28672),(-57344),0,0,(-8192),(-28672),0,0,20480,(-24576),(-8192),(-57344),(-40960),20480,0,0,0,20480,(-28672),(-28672),(-12288),0,0,0,0,0,0,0,0,0,0],#[0,0,0,44587,44587,0,0,0,0,0,12288,28672,28672,12288,0,0,0,12288,0,0,0,0,12288,0,44587,28672,0,0,0,0,28672,44587,44587,28672,0,0,0,0,28672,0,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,(-204),0,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,10240,(-30720),(-30516),(-6144),0,0,0,10240,(-18432),0,0,(-18432),10240,0,0,(-30720),0,0,0,0,(-30720),0,0,(-30720),0,0,0,0,(-30720),0,0,10240,(-18432),0,0,(-36864),10240,0,0,0,10240,(-30924),(-30720),(-6144),0,0,0,0,0,0,0,0,0,0],#[0,0,0,22059,22059,0,0,0,0,22059,6144,30720,30924,6144,(-40960),0,0,6144,0,0,0,0,6144,0,22059,30720,0,0,0,0,30720,22059,0,30720,0,0,0,0,30720,0,0,6144,0,0,0,0,6144,0,0,0,6144,30516,30720,6144,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-24576),(-8192),0,0,16995,29610,0,0,17322,0,0,0,0,0,54186,(-80372),0,0,0,0,0,0,16384,(-23638),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-103837),0,0,0,0,0,0,(-7082),(-120221),(-38301),0,0,0,0,0,(-23466),0,0,(-103837),0,0,(-79261),(-62877),0],#[0,(-24576),(-8192),0,0,16995,0,0,0,17322,0,0,0,0,0,32768,(-80372),0,0,0,0,0,0,16384,(-23638),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-103837),0,0,0,0,0,0,(-7082),(-120221),0,0,0,0,0,0,(-23466),0,0,(-103837),0,0,(-79261),(-62877),0],0,0,(-87454)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,253179,155648,476302,183296,496085,391168,601643,164864,2688000,(-513428),665209,828885,1089613,155648,1234389,183296,1271636,1089614,1089613,122880,4887552,409600,1089614,801564,1543176,167936,6974464,192512,1089614,460800,356352,572885,6773760,32768,366364,1089613,2085457,32768,5152768,32768,987383,1454876,329728,32768,7275520,183296,1061476,419285,1025801,32768,1755408,521685,2089670,1089613,438272,32768,8881152,32768,466944,1625557,1381760],#[0,2861697,1936001,1551915,1551915,1936612,2858539,0,0,1551915,897024,602112,602316,897024,1551915,2883115,1929358,897024,360448,131072,131072,360448,897024,1936001,1551915,602112,131072,0,0,131072,602112,1551915,1551915,602112,131072,0,0,131072,602112,0,1930468,897024,360448,131072,131072,360448,897024,1937112,2856164,1553636,897024,602112,602112,897024,1568136,2862807,0,0,1930468,1553636,1553636,1930468,2876347,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[4,8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,32834,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007198704985177726
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-1370)⟩,⟨1,1,204⟩),(8,⟨1,1,1370⟩,⟨1,1,(-204)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137617+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1 ∨ s=6 ∨ s=15) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill0:doublyScopedPage chart freeChairs seats 0=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill1:doublyScopedPage chart freeChairs seats 1=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill2:doublyScopedPage chart freeChairs seats 2=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill3:doublyScopedPage chart freeChairs seats 3=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill4:doublyScopedPage chart freeChairs seats 4=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill5:doublyScopedPage chart freeChairs seats 5=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill6:doublyScopedPage chart freeChairs seats 6=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem bill7:doublyScopedPage chart freeChairs seats 7=true:=WheelPages.genuinePage _ _ _ _ codes (by decide +kernel)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=8) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=1 ∨ q 55=6 ∨ q 55=15) : original q≤550468:=by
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector15
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,8,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[808249,806201,805888,807936,807936,805888,806201,808249],#[(-803840),(-801792),(-801479),(-753050),17592186044416,(-801166),(-801166),(-799118)],#[(-6770),(-4722),17592186044416,71656,0,(-2048),(-4096),(-2048)]],(-18),0,2^60⟩ ⟨donors6,true,#[#[2048,0,(-313),1735,1735,(-313),0,2048],#[(-47803),(-48116),(-49851),(-47803),0,(-48429),(-50164),(-52212)],#[(-1264640),(-1407349),17592186044416,17592186044416,17592186044416,17592186044416,(-1409711),(-1411445)]],(-26),(-1459875),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,55,63],#[23,47],#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 6 #[16863,12045,7227,2409,(-2409),(-7227),(-12045),(-16863)]),(-42),(-722),2^60⟩ ⟨donors8,true,(Array.replicate 6 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-40),4096,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[1301,3373,3951,0,0,36864,(-1036),1301],#[(-96111),(-33949),(-99485),(-99485),0,(-100521),(-100521),(-104472)],#[0,2915,17592186044416,17592186044416,17592186044416,17592186044416,(-2072),0],#[0,2482,(-1614),1301,47128,(-1301),2795,0]],(-28),(-103171),2^60⟩ ⟨donors10,true,#[#[0,0,33491,(-1301),(-1301),33491,(-2602),0],#[1301,17592186044416,0,56621,0,(-1301),1301,(-2602)],#[0,0,17592186044416,17592186044416,17592186044416,17592186044416,(-2602),(-2602)],#[0,0,(-1301),(-1301),(-1301),(-2602),37225,313]],(-28),(-5204),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,0,0,0,0,12288,0],#[20480,0,0,0,0,0,0,20480],#[12288,12288,12288,12288,23853,12288,14240,12288]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[0,0,24576,0,0,24576,0,0],#[0,(-20480),(-20480),(-20480),(-20480),(-20480),(-20480),0],#[0,10385,0,0,0,0,0,0]],(-28),(-32768),2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[(-283271),(-313597),(-341450),(-323018),(-240640),(-293310),(-306634),(-283271)],#[(-205210),(-199066),(-194970),17592186044416,0,(-10336),13027,238893],#[17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,0,6144]],(-26),(-505700),2^60⟩ ⟨donors14,true,#[#[0,12665,21315,42631,42631,72025,73728,82378],#[(-162250),(-153600),(-140935),17592186044416,17592186044416,(-101187),(-88522),(-79872)],#[0,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,73728,99991]],(-28),0,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-389421),(-406480),(-394240),(-398288),0,0,0,(-393782),0,0,0,0,(-393469),0,(-389734),0,0,0,0,0,0,(-389421),(-394240),0,0,0,0,0,0,(-394240),(-394240),0,0,0,0,0,0,0,(-389421),0,0,0,0,0,0,(-389108),0,(-394240),0,0,0,0,(-386506),0,0,0,(-389421),(-394240),(-394240),(-389421),0,0],#[0,381229,389421,0,0,389421,386602,0,0,0,0,0,0,0,0,414672,389108,0,0,0,0,0,0,389421,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,389421,0,0,0,0,0,0,389734,385277,0,0,0,0,0,0,385590,0,0,398288,0,0,398288,389325,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-4819),0,(-2650),21926,30118],#[(-57344),(-32768),(-24576),0,17592186044416,5542,30118,38310],#[(-125940),(-101364),(-93172),0,17592186044416,(-63054),(-38478),(-30286)]],(-28),(-57512),2^60⟩ ⟨donors16,true,#[#[(-3325),(-11517),(-18263),(-6698),(-2602),(-26504),17592186044416,17592186044416],#[3325,0,(-11613),17592186044416,17592186044416,(-85341),(-90208),(-105147)],#[8192,0,(-11613),17592186044416,17592186044416,(-85341),(-92088),(-100280)]],(-14),(-100280),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,12288,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[15360,15360,15360,15360,15360,15360,15360,15360]],(-21),19456,2^60⟩ ⟨donors17,true,#[#[17592186044416,28672,16384,16384,16384,16384,28672,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-20480),(-20480),0,0,(-20480),(-20480),0]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-12288),0,0,(-12288),(-24576),0,0,49441,0,0,0,0,48887,0,(-15589),0,0,0,0,0,0,(-10866),0,0,0,0,0,0,0,1422,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-10866),0,0,0,0,0,0,(-10866),0,0,0,(-72306),0,0,(-17010),0,0],#[0,36864,0,0,0,0,36864,0,0,0,0,0,0,0,0,38286,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,75150,0,0,0,0,0,0,0,0,86715,0,0,0,0,0,0,62862,(-60018),0,0,0,0,0,0,38286,0,0,0,0,0,0,13710,0],7,(-7),78222⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[36864,0,0,0,0,0,0,36864],#[0,771,4096,0,0,0,0,0]],(-21),4608,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-36864),(-36864),(-36864),(-36864),(-36864),(-36864),0],#[0,0,0,0,0,3325,0,0]],(-21),(-32256),2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-151022),0,0,(-73776),(-118254),0,0,0,0,0,0,0,0,(-101870),(-73318),0,0,0,0,0,0,(-69102),0,0,0,0,0,0,0,3903,(-99485),0,0,0,0,0,0,0,(-99485),0,0,0,0,0,0,(-67753),(-115869),0,0,0,0,0,0,(-64379),0,0,(-66717),(-50333),6289,(-65416),(-81800),0],#[0,(-118904),0,0,0,0,(-36984),0,0,0,0,0,0,0,0,(-2915),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-34503),0,0,0,0,0,0,(-2915),0,0,0,0,0,0,(-530),0],(-7),(-7),0⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-619773),(-522240),(-522240),(-537901),0,0,0,(-518867),0,0,0,0,(-521469),0,(-538214),0,0,0,0,0,0,(-537901),(-522240),0,0,0,0,0,0,(-522240),(-522240),0,0,0,0,0,0,0,(-537901),0,0,0,0,0,0,(-546816),0,(-522240),0,0,0,0,(-616038),0,0,0,(-546816),(-522240),(-522240),(-537901),0,0],#[0,458077,516096,0,0,462438,463450,0,0,0,0,0,0,0,0,491520,339558,0,0,0,0,0,0,516096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,393216,0,0,0,0,0,0,516409,368640,0,0,0,0,0,0,462438,0,0,516096,0,0,516096,466173,0],(-5),(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,3373,28672,0,0,28672,771,0,45466,28672,0,0,0,0,28672,45779,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10240,28672,0,0,0,0,28672,46092,0,(-10240),28672,0,0,28672,(-9927),0,0,0,10240,0,0,45779,0,0],#[0,0,(-19757),0,0,(-19757),0,0,0,3373,0,0,0,0,723,0,(-20070),0,0,0,0,0,0,(-19757),0,0,0,0,0,0,0,0,(-9517),0,0,0,0,0,0,0,(-19757),0,0,0,0,0,0,(-19757),0,(-10288),0,0,0,0,(-12890),0,0,0,(-19757),0,0,(-19757),0,0],0,0,(-9517)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,(-14336),(-22528),(-22528),(-14336),0,0,0,0,(-22528),0,0,(-22528),0,0,0,6144,(-22528),0,0,(-22528),6144,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,40960,40960,0,0,0,0,44333,12288,28672,28672,12288,32768,0,0,12288,0,0,0,0,12288,0,40960,28672,0,0,0,0,28672,40960,40960,28672,0,0,0,0,28672,0,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,40960,12288,0,0,0],#[0,0,8192,48429,48429,9493,0,0,0,8192,0,0,0,0,8192,0,8192,0,0,0,0,0,0,8192,45827,0,0,0,0,0,0,45514,0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,8192,0,8192,0,0,0,0,8192,0,0,0,8192,48429,48429,8192,0,0],0,0,40960⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,12288,0,0,0,3373,12288,0,0,12288,771,0,12288,36864,0,0,0,0,36864,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,36864,41996,0,(-12288),0,0,0,0,(-4554),0,0,0,17107,0,0,12288,0,0],#[0,0,(-23853),0,0,(-23853),0,0,0,(-7011),0,0,0,0,723,0,(-24166),0,0,0,0,0,0,(-23853),0,0,0,0,0,0,0,0,(-11565),0,0,0,0,0,0,0,(-23853),0,0,0,0,0,0,(-23853),0,(-12336),0,0,0,0,5783,0,0,0,(-23853),0,0,(-23853),0,0],0,0,(-11565)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-21155),0,0,0,0,0,0,3373,0,0,0,0,0,0,8602,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-65994),0,0,0,0,0,0,7734,0,0,0,8915,(-55296),0,8915,0,0],#[0,(-145384),0,0,0,0,(-137650),0,0,0,0,0,0,0,0,(-137650),0,0,0,0,0,0,0,0,(-71656),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-219112),0,0,0,0,0,0,(-48140),(-348136),0,0,0,0,0,0,(-141023),0,0,0,0,0,0,(-116495),0],0,0,(-119218)⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,86016,98601,0,0,(-21853),15011,0,0,0,0,0,0,0,0,39587,109363,0,0,0,0,0,0,27299,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-74957),0,0,0,0,0,0,(-157021),(-119523),0,0,0,0,0,0,(-201587),0,0,(-345502),0,0,(-451933),(-415069),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-39587),0,0,0,0,0,0,(-110592),0,0,0,0,0,0,(-86016),0],0,0,0⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-4096),(-20480),(-20480),(-4096),0,0,0,28672,(-32768),0,0,(-32768),(-4096),0,0,(-20480),0,0,0,0,(-20480),0,0,(-20480),(-49152),0,0,0,(-20480),0,0,28672,(-32768),0,0,(-20480),28672,0,0,0,28672,(-20480),(-20480),28672,0,0,0,0,0,0,0,0,0,0],#[0,0,0,40960,0,0,0,0,0,0,0,28672,28672,12288,0,0,0,12288,0,0,0,0,12288,0,40960,28672,0,0,0,0,28672,40960,0,28672,0,0,0,0,28672,0,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,40960,0,0,0,0],0,0,8192⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,(-6144),(-30720),(-30720),(-6144),0,0,0,10240,(-18432),0,0,(-36864),(-6144),0,0,(-30720),0,0,0,0,(-30720),0,0,(-30720),0,0,0,0,(-30720),0,0,10240,(-18432),0,0,(-36864),(-6144),0,0,0,10240,(-30720),(-30720),10240,0,0,0,0,0,0,0,0,0,0],#[0,0,0,18432,18432,0,0,0,0,21805,6144,30720,30720,6144,19203,0,0,6144,0,0,0,0,6144,0,0,30720,0,0,0,0,30720,18432,0,30720,0,0,0,0,30720,0,0,6144,0,0,0,0,6144,0,0,0,6144,30720,30720,6144,0,0,0,0,0,18432,18432,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-160515),(-144131),0,0,(-58115),(-69632),0,0,(-176899),0,0,0,0,0,(-17107),(-190705),0,0,0,0,0,0,(-53248),(-207089),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-206053),0,0,0,0,0,0,(-68596),(-222437),(-145384),0,0,0,0,0,(-84980),0,0,(-206053),0,0,(-120037),(-103653),0],#[0,(-87052),(-70668),0,0,15348,(-1036),0,0,(-103436),0,0,0,0,0,31732,(-122109),0,0,0,0,0,0,15348,(-137144),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-137457),0,0,0,0,0,0,0,(-153841),0,0,0,0,0,0,(-16384),0,0,(-132590),0,0,(-46574),(-30190),0],0,0,(-190705)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,1284096,183296,518624,391168,602112,164864,2688000,131072,438272,438272,917917,172032,438272,183296,1220729,438272,576512,122880,4887552,438272,602112,806912,1233463,176128,6974464,192512,1201842,460800,356352,576512,6773760,32768,371712,422912,1960469,32768,5152768,32768,986112,1849598,329728,32768,7275520,183296,1161240,438272,1024001,32768,438274,525312,2071121,499712,438272,32768,8881152,32768,466944,2115886,1206709],#[0,2850863,1934035,1548288,1548288,1934035,2856236,0,0,1551661,897024,602112,602112,897024,1549059,2884306,1933722,897024,360448,131072,131072,360448,897024,1934035,1548288,602112,131072,0,0,131072,602112,1548288,1548288,602112,131072,0,0,131072,602112,0,1934035,897024,360448,131072,131072,360448,897024,1934348,2854911,1548288,897024,602112,602112,897024,1556022,2855225,0,0,1934035,1548288,1548288,1934035,2858960,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[8],#[],#[10],#[],#[],#[13],#[14],#[15],#[8,16],#[17],#[6,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[14,28],#[29],#[],#[31],#[8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[8,10,20],#[],#[],#[],#[22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,18,27],#[],#[8,14,28],#[19],#[29],#[],#[],#[],#[31],#[21],#[8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4647996290423062528,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9007198704985177726
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(8,⟨1,1,(-4818)⟩,⟨1,1,(-4096)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137594+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=48 ∨ s=55 ∨ s=62) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=8) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=48 ∨ q 55=55 ∨ q 55=62) : original q≤550376:=by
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
 exact actualBothBound chart freeChairs seats 137594 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western39WithPrinted42At8AndPhysical56Sector112
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 10 #[1890,1350,810,270,(-270),(-810),(-1350),(-1890)]),(-76),(-1620),2^60⟩ ⟨donors4,true,(Array.replicate 10 #[273,195,117,39,(-39),(-117),(-195),(-273)]),(-80),(-390),2^60⟩
def donors5:Donors:=⟨#[4,9,14,19,24,34,39,44,49,54],#[29,59],#[10,10,10,10,0,10,10,10,10,1,10,10,10,10,2,10,10,10,10,3,10,10,10,10,4,10,10,10,10,10,10,10,10,10,5,10,10,10,10,6,10,10,10,10,7,10,10,10,10,8,10,10,10,10,9,10,10,10,10,10,10,10,10,10]⟩
def bank5:Tariff:=.axes ⟨donors5,false,(Array.replicate 10 #[(-2072),(-1480),(-888),(-296),296,888,1480,2072]),(-70),0,2^60⟩ ⟨donors5,true,(Array.replicate 10 #[(-378),(-270),(-162),(-54),54,162,270,378]),(-70),0,2^60⟩
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[383804,384231,384823,383258,383850,384823,382229,395039],#[(-383804),(-383212),(-384777),(-384185),17592186044416,(-385806),(-385214),(-384622)],#[(-6190),(-5598),17592186044416,0,0,(-8192),1595,(-24576)]],(-8),(-6144),2^60⟩ ⟨donors6,true,#[#[2280,232,824,0,392,824,232,3040],#[(-43944),11962,(-44105),0,0,(-43944),(-43513),(-45561)],#[1617,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,(-431),0]],(-26),(-43713),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 5 #[(-10913),(-7795),(-4677),(-1559),1559,4677,7795,10913]),(-42),10913,2^60⟩ ⟨donors8,true,(Array.replicate 5 #[(-1645),(-1175),(-705),(-235),235,705,1175,1645]),(-38),705,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[257348,257508,297764,258214,258214,295989,270011,264316],#[(-705),32385,1622,0,161,438,58878,438],#[(-217361),(-221457),17592186044416,17592186044416,17592186044416,17592186044416,(-210554),(-206458)],#[(-47393),(-41290),(-37194),0,(-37194),(-36489),(-32393),(-36051)]],(-28),(-1),2^60⟩ ⟨donors10,true,#[#[0,705,26686,705,866,26360,866,0],#[(-44771),17592186044416,(-51038),(-361),0,(-50877),(-45476),(-44771)],#[46076,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,50172,44771],#[(-229370),(-222305),(-224569),(-210927),(-210644),(-224408),(-225272),(-229368)]],(-28),(-230675),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,706854,694566,694566,694566,694566,694566,17592186044416],#[0,8994,38258,0,0,0,9512,0],#[420631,420631,420631,437498,438090,420631,420631,431474],#[(-148026),(-144370),(-148026),(-148026),(-148026),(-148026),(-148026),(-148026)]],(-28),967171,2^60⟩ ⟨donors13,true,#[#[17592186044416,25337,13049,13049,13049,13049,25337,17592186044416],#[0,2218,21464,0,0,0,0,0],#[(-761),(-761),(-761),14765,14765,(-761),(-761),0],#[0,0,0,7318,0,0,0,0]],(-28),12288,2^60⟩
def bank14:Tariff:=.two ⟨13,27,#[41,55],#[0,0,33719,0,0,(-16330),0,0,0,(-145354),0,0,0,0,8246,0,39600,0,0,0,0,0,0,41554,1341,0,0,0,0,0,0,2102,1933,0,0,0,0,0,0,0,40305,66394,0,0,0,0,66394,40525,0,22795,66394,0,0,(-53194),16432,0,0,0,46245,10843,11235,(-34762),0,0],#[0,0,(-779887),0,0,(-613999),(-68503),0,(-873606),0,0,0,0,0,0,(-201085),(-855174),0,0,0,0,0,0,(-540271),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-137216),0,0,0,0,0,0,(-595567),0,0,0,0,0,0,0,(-601711),0,0,(-712303),0,0,(-620143),(-601711),0],(-2),(-12),(-587321)⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,14832,5580,5471,(-2274),0,0,0,5471,0,0,0,0,12908,0,19745,0,0,0,0,0,0,2265,5471,0,0,0,0,0,0,5471,5471,0,0,0,0,0,0,0,18675,0,0,0,0,0,0,18134,0,23213,0,0,0,0,18134,0,0,0,23213,12279,12562,6108,0,0],#[0,0,(-6108),0,0,(-20471),(-31405),0,(-26326),0,0,0,0,0,0,(-17849),(-1194),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2265),0,0,0,0,0,0,(-2805),0,0,0,0,0,0,0,(-13663),0,0,2274,0,0,(-13772),29572,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-78699),(-80684),(-81754),(-57178),(-48986)],#[(-110716),(-86140),(-77948),0,17592186044416,(-46250),(-21674),(-13482)],#[(-57344),(-32768),(-24576),0,17592186044416,7122,31698,39890]],(-28),(-119812),2^60⟩ ⟨donors16,true,#[#[31698,23506,(-1070),0,0,(-32768),17592186044416,17592186044416],#[(-31698),(-39890),(-64466),17592186044416,17592186044416,(-138194),(-138194),(-170962)],#[139264,181449,106496,17592186044416,17592186044416,32768,40120,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,(-12288),(-12288),(-12288),(-12288),0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-1734),(-16867),(-16867),0,0,(-16867),(-16867),9502]],(-21),(-25059),2^60⟩ ⟨donors17,true,#[#[17592186044416,(-511006),(-511006),(-511006),(-511006),(-511006),(-498718),17592186044416],#[17592186044416,506910,506910,506910,506910,506910,506910,17592186044416],#[0,0,0,0,392,0,0,0]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-12288),0,0,(-12288),(-36864),0,0,(-12288),0,0,0,0,51167,0,(-5596),0,0,0,0,0,0,(-2024),0,0,0,0,0,0,0,48043,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2024),0,0,0,0,0,0,(-2024),0,0,0,(-63464),0,0,(-26600),0,0],#[0,0,0,0,0,0,36864,0,12288,0,0,0,0,0,0,47128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,83992,(-2024),0,0,0,0,0,0,0,(-14312),0,0,0,0,0,0,71704,0,0,0,0,0,0,0,47128,0,0,0,0,0,0,34840,0],7,(-7),87064⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,(-42753),(-42753),(-42753),(-42753),(-42753),(-42753),17592186044416],#[31910,0,0,0,12288,0,0,42753],#[358596,358862,367646,358596,359188,367646,367646,369439]],(-21),320451,2^60⟩ ⟨donors19,true,#[#[17592186044416,(-488698),(-488698),(-488698),(-488698),(-488698),(-488698),17592186044416],#[476242,454686,454686,454686,454686,454686,454686,488698],#[1341,0,0,0,0,0,0,2102]],(-21),(-29404),2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-145897),0,0,(-63052),(-113129),0,(-183103),0,0,0,0,0,0,(-96745),(-65712),0,0,0,0,0,0,(-63977),0,0,0,0,0,0,0,(-47593),380,0,0,0,0,0,0,0,(-63977),0,0,0,0,0,0,(-63977),0,0,0,0,0,0,0,(-96745),0,0,(-51936),(-35647),(-35647),(-52031),(-68415),0],#[0,0,0,0,0,0,(-32768),0,(-7037),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11947,0],(-7),(-7),17601⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-26678),(-2102),(-2102),(-13278),0,0,0,(-1836),0,0,0,0,(-98230),0,(-7558),0,0,0,0,0,0,(-80361),(-761),0,0,0,0,0,0,0,(-169),0,0,0,0,0,0,0,(-6853),0,0,0,0,0,0,(-6633),0,(-98230),0,0,0,0,14330,0,0,0,(-913),8741,9133,(-10246),0,0],#[0,0,(-3804),0,0,(-24087),(-69626),0,(-64608),0,0,0,0,0,0,(-55370),(-73239),0,0,0,0,0,0,(-6218),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2782,0,0,0,0,0,0,(-4042),0,0,0,0,0,0,0,(-28618),0,0,(-129098),0,0,8882,(-66594),0],5,(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,5167,0,0,0,(-8899),33626,0,0,33626,8246,0,55984,33626,0,0,0,0,2102,57938,1341,0,0,0,0,0,0,2102,1933,0,0,0,0,0,0,0,12173,33626,0,0,0,0,33626,14669,0,22795,33626,0,0,33626,16432,0,0,0,62629,10843,11235,21475,0,0],#[0,0,(-19373),(-3863),(-3786),(-18981),0,0,0,(-14330),0,0,0,0,5155,0,(-12567),0,0,0,0,0,0,(-10071),(-1132),0,0,0,0,0,0,169,0,0,0,0,0,0,0,0,(-10240),0,0,0,0,0,0,(-9479),0,(-6144),0,0,0,0,11001,0,0,0,(-3065),10762,11232,(-8138),0,0],0,0,2102⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),6144,0,0,6144,(-22528),0,0,(-22528),0,0,0,0,(-14336),(-22528),(-22528),(-30720),0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45165,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,10028,9919,0,0,0,0,9919,(-14173),2102,(-34979),(-14499),(-34979),0,0,(-14657),0,0,0,0,(-15200),0,9919,1135,0,0,0,0,592,9919,9919,543,0,0,0,0,0,0,0,(-17133),0,0,0,0,(-16976),0,0,0,(-17133),(-858),(-967),(-17459),0,0,0,0,0,16727,17011,0,0,0],#[0,0,(-17520),4642,4250,(-17846),0,0,0,9809,0,0,0,0,(-17846),0,(-18003),0,0,0,0,0,0,(-17846),(-24416),0,0,0,0,0,0,(-24419),12778,0,0,0,0,0,0,0,(-19779),0,0,0,0,0,0,(-20323),0,20480,0,0,0,0,16541,0,0,0,(-20480),0,0,(-20806),0,0],0,0,(-14500)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,1053,(-11235),(-11235),34933,0,0,0,(-22182),125,0,0,21589,(-21421),0,2394,(-9894),0,0,0,0,(-7675),4349,(-9894),0,0,0,0,0,0,(-9133),(-9302),0,0,0,0,0,0,0,2986,28364,0,0,0,0,30583,41578,0,(-12680),(-392),0,0,21071,(-4314),0,0,0,25834,(-392),0,47458,0,0],#[0,0,(-26914),(-14626),(-7231),(-26522),0,0,0,(-10312),0,0,0,0,(-1946),0,(-34888),0,0,0,0,0,0,(-17612),(-4577),0,0,0,0,0,0,(-3276),(-3445),0,0,0,0,0,0,0,(-17781),0,0,0,0,0,0,(-17020),0,6795,0,0,0,0,12599,0,0,0,(-15679),0,7787,(-15679),0,0],0,0,(-14626)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-73580),0,0,0,0,0,0,(-10577),0,0,0,0,0,0,(-10577),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8982,0,0,0,0,0,0,(-15003),0,11952,0,0,0,0,5589,0,0,0,11952,0,392,15082,0,0],#[0,0,0,0,0,0,(-1136326),0,(-1109371),0,0,0,0,0,0,(-1133356),0,0,0,0,0,0,0,0,(-844879),0,0,0,0,0,0,(-926494),(-1164667),0,0,0,0,0,0,0,(-947251),0,0,0,0,0,0,(-1095365),0,0,0,0,0,0,0,(-1113797),0,0,0,0,0,0,(-1050794),0],0,0,(-1105942)⟩
def bank28:Tariff:=.one ⟨#[55],(-7),(-5)⟩ 27
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,16384,0,0,16384,0,0,0,49152,4096,20480,20480,4096,16384,0,0,0,20480,0,0,20480,0,0,0,0,(-28672),0,0,20480,0,0,0,49152,(-12288),20480,20480,(-12288),49152,0,0,0,49152,0,0,49152,0,0,0,0,0,0,0,0,0,0],#[0,0,0,7334,7334,0,0,0,0,0,(-16384),0,0,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,8675,0,0,0,0,0,0,9436,9267,0,0,0,0,0,0,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),0,0,(-16384),0,0,0,0,0,18177,18569,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,34953,(-6007),(-6007),18569,0,0,0,18569,6281,0,0,(-12151),34953,0,0,(-6007),0,0,0,0,(-6007),0,0,(-6007),0,0,0,0,(-6007),0,0,18569,6281,0,0,6390,34953,0,0,0,18569,(-6007),(-6007),34953,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-11235),(-11235),0,0,0,0,(-10969),(-18569),6007,6007,(-18569),(-2989),0,0,(-18569),0,0,0,0,(-18569),0,(-9894),6007,0,0,0,0,6007,(-9133),(-9302),6007,0,0,0,0,6007,0,0,(-18569),0,0,0,0,(-18569),0,0,0,(-18569),6007,6007,(-18569),0,0,0,0,0,(-392),0,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,0,80410,0,0,153122,144090,0,17814,98020,0,0,0,0,0,163569,16384,0,0,0,0,0,0,153122,0,0,0,0,0,0,0,137278,0,0,0,0,0,0,0,0,(-24076),0,0,0,0,0,0,114397,0,43195,0,0,0,0,0,112967,0,0,(-22341),0,0,50370,80199,0],#[0,0,27038,0,0,99750,83366,0,(-35559),(-5730),0,0,0,0,0,85100,(-36988),0,0,0,0,0,0,101484,0,0,0,0,0,0,0,85100,0,0,0,0,0,0,0,0,(-75714),0,0,0,0,0,0,61024,0,0,0,0,0,0,0,59595,0,0,(-75714),0,0,(-3002),33210,0],0,0,77408⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,251245,156590,863263,183296,502649,391168,863263,164864,2688000,863263,683866,840920,863263,(-367646),863262,(-348155),1277622,963364,581466,122880,4887552,410169,595832,801023,845774,196608,6974464,217225,1288166,460800,863262,579449,6773760,32768,863262,863262,1810119,32768,5152768,32768,989134,1443596,329728,32768,7275520,183296,863263,426525,863263,32768,863265,528249,4963328,863262,409600,32768,8881152,32768,442231,1596617,1459128],#[0,0,1933406,1543334,1543334,1933566,2842429,0,2847452,1543601,897024,602112,602112,897024,1551580,2856685,1939288,897024,360448,131072,131072,360448,897024,1941240,1544677,602112,131072,0,0,131072,602112,1545436,1545269,602112,131072,0,0,131072,602112,0,1939993,897024,360448,131072,131072,360557,897024,1940211,0,1566130,897024,602112,602112,897024,1559766,2883438,0,0,1945932,1554178,1554570,1946091,2907551,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[5],#[6],#[],#[4,8],#[],#[5,10],#[],#[],#[13],#[14],#[5,15],#[4,8,16],#[17],#[6,18],#[19],#[4,5,10,20],#[21],#[22],#[23],#[],#[5,25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[5],#[],#[],#[19],#[13],#[4,5,8,10,20],#[],#[],#[],#[4,22],#[5,15],#[23],#[],#[],#[],#[5,10,25],#[17],#[4,13,26],#[],#[6,18,27],#[5],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9006917230008467324
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-540)⟩,⟨1,1,(-78)⟩),(5,⟨1,1,592⟩,⟨1,1,108⟩),(8,⟨1,1,3118⟩,⟨1,1,470⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137616+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=1) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=48) (h56:q 55=1) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=1) : original q≤550464:=by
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector1
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 10 #[581,415,249,83,(-83),(-249),(-415),(-581)]),(-76),(-498),2^60⟩ ⟨donors4,true,(Array.replicate 10 #[(-581),(-415),(-249),(-83),83,249,415,581]),(-70),0,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[679064,675480,677528,680088,680171,677528,675480,679064],#[(-679064),(-617071),(-677016),(-626785),17592186044416,(-680600),(-554122),(-679064)],#[(-512),1536,17592186044416,3584,1536,(-2048),27662,23926]],(-8),0,2^60⟩ ⟨donors6,true,#[#[0,(-1536),512,1024,1024,512,(-1536),0],#[539385,540409,538361,539897,590115,539385,540921,538873],#[(-872822),(-874870),17592186044416,17592186044416,17592186044416,17592186044416,(-874358),(-873334)]],(-26),(-335485),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 5 #[(-875),(-625),(-375),(-125),125,375,625,875]),(-42),875,2^60⟩ ⟨donors8,true,(Array.replicate 5 #[966,690,414,138,(-138),(-414),(-690),(-966)]),(-28),966,2^60⟩
def bank9:Tariff:=.parity
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[415,498,37362,(-83),0,37362,2518,415],#[498,581,(-3515),0,83,(-4013),(-2491),(-4594)],#[(-232822),(-236918),17592186044416,17592186044416,17592186044416,17592186044416,(-237997),(-237914)],#[0,3515,(-581),(-498),3017,(-1079),3017,886]],(-28),(-242093),2^60⟩ ⟨donors10,true,#[#[552171,551590,586434,551673,551673,586434,551590,552171],#[45693,17592186044416,25655,0,(-16771),(-17353),(-16688),(-17270)],#[(-514020),(-533476),17592186044416,17592186044416,17592186044416,17592186044416,(-609142),(-609723)],#[74821,78032,74904,79000,99480,73354,61066,40586]],(-28),(-1),2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,45554,33266,33266,33266,33266,33266,17592186044416],#[0,0,25932,0,0,0,0,(-581)],#[83,(-20397),(-20397),0,83,(-20397),(-20397),83],#[130698,130698,130698,142986,130698,130117,130117,130117]],(-28),142986,2^60⟩ ⟨donors13,true,#[#[17592186044416,(-540381),(-552669),(-552669),(-552669),(-552669),(-552586),17592186044416],#[552669,552669,552669,552669,552669,552669,552669,552669],#[731288,731205,731205,731205,731205,731205,731205,731288],#[0,16135,0,14198,0,0,0,0]],(-28),731205,2^60⟩
def bank14:Tariff:=.two ⟨13,27,#[41,55],#[0,0,501885,426136,475288,475288,0,0,0,475288,0,0,0,0,487576,0,303256,0,0,0,0,0,0,475288,475288,0,0,0,0,0,0,475288,475371,0,0,0,0,0,0,0,500722,536728,0,0,0,0,432280,501885,0,456856,450712,0,0,536728,477309,0,0,0,469144,475288,475288,501220,0,0],#[0,364641,402349,0,0,(-150611),0,0,216853,0,0,0,0,0,0,(-132179),107437,0,0,0,0,0,0,538015,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-150611),0,0,0,0,0,0,279469,0,0,0,0,0,0,0,247877,0,0,(-156755),0,0,(-15443),(-3155),0],(-2),(-2),330821⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,321688,321688,321688,324207,0,0,0,321688,0,0,0,0,333976,0,313842,0,0,0,0,0,0,315005,305650,0,0,0,0,0,0,306813,321771,0,0,0,0,0,0,0,322546,0,0,0,0,0,0,323709,0,322546,0,0,0,0,323709,0,0,0,329880,321688,321688,323044,0,0],#[0,(-331236),(-323044),0,0,(-329880),0,0,(-331901),0,0,0,0,0,0,(-330738),(-323709),0,0,0,0,0,0,(-322546),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-315005),0,0,0,0,0,0,(-313842),0,0,0,0,0,0,0,(-322034),0,0,(-324207),0,0,(-314506),(-329880),0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-31910),(-20314),(-31910),(-8192),0],#[(-23718),0,8192,99798,17592186044416,31910,68774,63820],#[(-55628),(-31910),(-23718),0,17592186044416,0,23718,31910]],(-28),8192,2^60⟩ ⟨donors16,true,#[#[264856,256664,248472,244542,244653,233832,17592186044416,17592186044416],#[(-264856),(-273048),(-281240),17592186044416,17592186044416,(-301554),(-309746),(-317938)],#[53082,44890,36698,17592186044416,17592186044416,16384,8192,0]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,(-781464),(-781464),(-781464),(-781464),(-781464),(-769176),17592186044416],#[17592186044416,797848,797848,797848,797848,797848,797848,17592186044416],#[(-20480),(-20480),(-20480),(-20480),0,(-20480),(-20480),(-20480)]],(-21),0,2^60⟩ ⟨donors17,true,#[#[17592186044416,(-4096),(-4096),(-4096),(-4096),(-4096),8192,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,0,0,20480,20480,0,0,20480]],(-21),0,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-10724),1038,1038,(-11250),0,0,0,(-11250),0,0,0,0,526,0,(-35826),0,0,0,0,0,0,(-12288),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-12288),0,0,0,0,0,0,(-72690),0,0,0,31121,0,0,(-97266),0,0],#[0,61440,0,0,0,0,0,0,36864,0,0,0,0,0,0,60402,0,0,0,0,0,0,0,0,320526,0,0,0,0,0,0,97266,0,0,0,0,0,0,0,0,(-36864),0,0,0,0,0,0,164878,0,0,0,0,0,0,0,60402,0,0,0,0,0,0,35826,0],7,(-7),101376⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-36864),(-36864),(-36864),(-36864),(-36864),(-36864),0],#[(-83),(-83),4013,(-83),0,(-83),(-83),(-83)]],(-21),(-32339),2^60⟩ ⟨donors19,true,#[#[17592186044416,970904,970904,970904,970904,970904,970904,17592186044416],#[36864,0,0,0,0,0,0,0],#[0,0,4096,0,0,4096,0,0]],(-21),975512,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-301485),0,0,(-223993),0,0,(-288298),0,0,0,0,0,0,(-252333),(-331679),0,0,0,0,0,0,(-219565),(-209906),0,0,0,0,0,0,(-148106),(-209740),0,0,0,0,0,0,0,(-282527),0,0,0,0,0,0,(-219565),0,0,0,0,0,0,0,(-252333),0,0,(-218901),(-159453),(-142848),(-218901),(-251669),0],#[0,(-98304),0,0,0,0,0,0,(-97640),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30858,0,0,0,0,0,0,664,0],(-7),(-7),(-149269)⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,169112,193688,193688,173872,0,0,0,193688,0,0,0,0,169112,0,119960,0,0,0,0,0,0,101501,193688,0,0,0,0,0,0,193688,193771,0,0,0,0,0,0,0,76426,0,0,0,0,0,0,175229,0,101002,0,0,0,0,165528,0,0,0,76426,193688,193688,174564,0,0],#[0,(-255101),(-205949),0,0,(-196248),0,0,(-255765),0,0,0,0,0,0,(-254602),(-197411),0,0,0,0,0,0,(-273560),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-197909),0,0,0,0,0,0,(-199832),0,0,0,0,0,0,0,(-224408),0,0,(-377981),0,0,(-197411),(-253744),0],5,(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,587928,577688,577688,587928,0,0,0,567448,606360,0,0,606360,567448,0,620004,606360,0,0,0,0,606360,621665,577688,0,0,0,0,0,0,577688,577771,0,0,0,0,0,0,0,619506,606360,0,0,0,0,606360,587928,0,581757,606360,0,0,606360,567448,0,0,0,662514,577688,577688,620004,0,0],#[0,0,(-23386),(-996),(-13146),(-23386),0,0,0,(-2906),0,0,0,0,10960,0,(-23386),0,0,0,0,0,0,(-22888),0,0,0,0,0,0,0,(-1162),249,0,0,0,0,0,0,0,(-23386),0,0,0,0,0,0,(-23386),0,4400,0,0,0,0,(-2906),0,0,0,(-23386),166,0,(-23386),0,0],0,0,564542⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,1031320,1037464,0,0,0,0,0,1016984,1008792,1008792,1000600,0,0,0,1037464,1008792,0,0,1008792,1037464,0,0,1037464,1008792,0,0,1008792,1037464,0,0,0,1000600,1008792,1008792,1000600,0,0,0,0,0,1031320,1037464,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,832664,824472,824472,832664,0,0,0,832664,869528,0,0,869528,832664,0,0,824472,0,0,0,0,824472,0,0,824472,0,0,0,0,824472,0,0,832664,869528,0,0,869528,832664,0,0,0,832664,824472,824472,832664,0,0,0,0,0,0,0,0,0,0],0,0,1855792⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,731122,710642,0,0,0,0,756888,728216,710642,690162,687256,707736,0,0,728216,0,0,0,0,728216,0,756888,744600,0,0,0,0,744600,756888,756971,744600,0,0,0,0,744600,0,0,728216,0,0,0,0,728216,0,0,0,728216,744600,744600,728216,0,0,0,0,0,756888,756888,0,0,0],#[0,0,(-77852),(-38912),(-59392),(-77852),0,0,0,(-77852),0,0,0,0,(-77852),0,(-77852),0,0,0,0,0,0,(-77852),(-94236),0,0,0,0,0,0,0,(-86044),0,0,0,0,0,0,0,(-77852),0,0,0,0,0,0,(-77852),0,(-36892),0,0,0,0,(-21974),0,0,0,(-36892),(-39798),(-60278),(-77852),0,0],0,0,670844⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,11707,(-581),(-1744),(-12869),0,0,0,(-581),36283,0,0,36283,11707,0,11707,10351,0,0,0,0,(-581),13367,(-581),0,0,0,0,0,0,(-581),(-498),0,0,0,0,0,0,0,37141,36283,0,0,0,0,36283,12288,0,3487,36283,0,0,36283,1439,0,0,0,80730,0,0,12288,0,0],#[0,0,(-15194),(-2906),11126,(-15194),0,0,0,(-4345),0,0,0,0,(-6393),0,(-15194),0,0,0,0,0,0,(-14696),0,0,0,0,0,0,0,(-1162),12537,0,0,0,0,0,0,0,(-14613),0,0,0,0,0,0,(-14613),0,(-14613),0,0,0,0,14391,0,0,0,9963,(-1162),12869,(-14613),0,0],0,0,(-2906)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,347288,0,0,0,0,0,0,347288,0,0,0,0,0,0,347288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,351357,0,0,0,0,0,0,353405,0,351357,0,0,0,0,349309,0,0,0,395250,347288,347288,349309,0,0],#[0,4096,0,0,0,0,0,0,23912,0,0,0,0,0,0,2048,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2048,322657,0,0,0,0,0,0,0,(-147456),0,0,0,0,0,0,24548,0,0,0,0,0,0,0,6116,0,0,0,0,0,0,6116,0],0,0,371836⟩
def bank28:Tariff:=.one ⟨#[55],(-7),5⟩ 27
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-728216),(-744600),(-744600),(-728216),0,0,0,(-695448),(-740504),(-724120),(-724120),(-756888),(-695448),0,0,(-744600),(-724120),0,0,(-724120),(-744600),0,0,(-744600),(-724120),0,0,(-724120),(-744600),0,0,(-695448),(-740504),(-724120),(-724120),(-756888),(-695448),0,0,0,(-695448),(-744600),(-744600),(-728216),0,0,0,0,0,0,0,0,0,0],#[0,0,0,756888,756888,0,0,0,0,0,728216,744600,744600,728216,0,0,0,728216,0,0,0,0,728216,0,756888,744600,0,0,0,0,744600,756888,756971,744600,0,0,0,0,744600,0,0,728216,0,0,0,0,728216,0,0,0,728216,744600,744600,728216,0,0,0,0,0,756888,756888,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,(-693400),(-717976),(-717976),(-693400),0,0,0,(-677016),(-724120),0,0,(-724120),(-693400),0,0,(-717976),0,0,0,0,(-717976),0,0,(-717976),0,0,0,0,(-717976),0,0,(-677016),(-705688),0,0,(-724120),(-693400),0,0,0,(-677016),(-717976),(-717976),(-693400),0,0,0,0,0,0,0,0,0,0],#[0,0,0,687256,705688,0,0,0,0,705688,693400,717976,717976,693400,717976,0,0,693400,0,0,0,0,693400,0,705688,717976,0,0,0,0,717976,705688,705771,717976,0,0,0,0,717976,0,0,693400,0,0,0,0,693400,0,0,0,693400,717976,717976,693400,0,0,0,0,0,705688,705688,0,0,0],0,0,0⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,55254,64567,0,0,85712,0,0,22486,108267,0,0,0,0,0,53857,15222,0,0,0,0,0,0,70241,0,0,0,0,0,0,0,53857,0,0,0,0,0,0,0,0,(-9244),0,0,0,0,0,0,45776,0,43146,0,0,0,0,0,38511,0,0,(-24714),0,0,(-3570),5743,0],#[0,(-12634),(-3321),0,0,17823,0,0,(-45402),40379,0,0,0,0,0,9617,(-52667),0,0,0,0,0,0,2851,0,0,0,0,0,0,0,53857,0,0,0,0,0,0,0,0,(-77132),0,0,0,0,0,0,(-22113),0,0,0,0,0,0,0,(-29378),0,0,(-92603),0,0,(-71459),(-62146),0],0,0,(-6892)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,250354,155648,1154200,183296,500060,391168,1154200,164864,2688000,(-363755),1154201,1154201,1154204,(-629912),1154201,1154200,1154201,1154200,1154201,1154200,4887552,1154200,1154200,1154201,1272085,(-547992),6974464,(-494744),1154204,460800,1154200,576512,6773760,32768,371712,1154200,1154203,32768,5152768,32768,985614,1140266,1154200,32768,7275520,183296,1154201,422912,1154200,32768,1154200,525312,4963328,499629,1154200,32768,8881152,32768,1154200,1405842,1372343],#[0,2847730,1931236,1548288,1548288,1931734,0,0,2847066,1548288,897024,602112,602112,897024,1560576,2848228,1930572,897024,360448,131072,131072,360448,897024,1932232,1548288,602112,131072,0,0,131072,602112,1548288,1548371,602112,131072,0,0,131072,602112,0,1930074,897024,360448,131072,131072,360448,897024,1931237,0,1552356,897024,602112,602112,897024,1550308,2878424,0,0,1973082,1548289,1548288,1930573,2849088,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[10],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4,10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8,10,20],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[10,25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9006917230008467262
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,(-166)⟩,⟨1,1,166⟩),(8,⟨1,1,250⟩,⟨1,1,(-276)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137599+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=6) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=48) (h56:q 55=6) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=6) : original q≤550396:=by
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
 exact actualBothBound chart freeChairs seats 137599 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector2
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def bank4:Tariff:=.parity
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[(-17408),(-21504),(-19456),(-17408),(-17408),(-19456),(-21504),(-17408)],#[(-4096),58368,(-2048),0,17592186044416,(-2048),61952,17408],#[(-4096),(-2048),17592186044416,0,(-2048),(-6144),(-12288),(-22528)]],(-8),(-25600),2^60⟩ ⟨donors6,true,#[#[0,(-6144),(-4096),0,0,(-4096),(-6144),0],#[4096,2048,0,53760,6144,4096,2048,0],#[6144,4096,17592186044416,17592186044416,17592186044416,17592186044416,4096,2048]],(-26),0,2^60⟩
def bank7:Tariff:=.parity
def bank8:Tariff:=.parity
def donors9:Donors:=⟨#[8,17,26,44,53,62],#[35],#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6]⟩
def bank9:Tariff:=.axes ⟨donors9,false,(Array.replicate 6 #[0,0,0,0,0,0,0,0]),(-35),1536,2^60⟩ ⟨donors9,true,(Array.replicate 6 #[1792,1280,768,256,(-256),(-768),(-1280),(-1792)]),(-49),(-512),2^60⟩
def donors10:Donors:=⟨#[9,19,39,49],#[29,59],#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank10:Tariff:=.axes ⟨donors10,false,#[#[0,0,32768,0,0,32768,0,0],#[0,0,0,58880,0,0,0,0],#[(-1393152),(-1397248),17592186044416,17592186044416,17592186044416,17592186044416,(-1397248),(-1397248)],#[(-4096),34304,(-4096),54784,0,(-4096),0,(-4096)]],(-28),(-1401344),2^60⟩ ⟨donors10,true,#[#[0,0,32768,0,0,0,0,0],#[32768,17592186044416,0,32768,32768,0,0,0],#[32768,36864,17592186044416,17592186044416,17592186044416,17592186044416,0,0],#[0,4096,0,54784,54784,0,0,(-4096)]],(-28),0,2^60⟩
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[0,5632,0,0,0,0,0,0],#[4096,0,0,20480,20480,0,0,4096],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[17592186044416,12288,0,0,0,0,12288,17592186044416],#[0,0,0,0,0,27136,6656,0],#[4096,0,0,20480,20480,0,0,4096],#[0,7680,0,0,12288,0,11776,0]],(-28),0,2^60⟩
def donors14:Donors:=⟨#[13,27,55],#[41],#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3]⟩
def bank14:Tariff:=.axes ⟨donors14,false,#[#[7936,6144,6144,0,0,27136,9728,7936],#[(-7936),(-7936),20736,17592186044416,0,(-6144),(-6144),(-7936)],#[17592186044416,0,17592186044416,17592186044416,17592186044416,17592186044416,1792,17592186044416]],(-16),0,2^60⟩ ⟨donors14,true,#[#[7936,(-141312),(-96512),0,0,27136,1792,7936],#[(-1057280),(-1051136),(-1006336),17592186044416,17592186044416,(-846848),(-908032),(-901888)],#[893952,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,17592186044416,1049344]],(-28),0,2^60⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-8192),(-8192),(-8192),(-6656),0,0,0,(-8192),0,0,0,0,(-22016),0,(-5632),0,0,0,0,0,0,(-5632),(-8192),0,0,0,0,0,0,(-8192),(-8192),0,0,0,0,0,0,0,(-5632),0,0,0,0,0,0,(-5632),0,(-2048),0,0,0,0,(-5632),0,0,0,(-5632),(-8192),(-8192),(-5632),0,0],#[0,(-2560),5632,0,0,5632,(-2560),0,(-2560),0,0,0,0,0,0,(-2560),5632,0,0,0,0,0,0,5632,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5632,0,0,0,0,0,0,9216,0,0,0,0,0,0,0,25600,0,0,6656,0,0,8192,0,0],0,0,0⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-330240),(-330240),(-339968),(-315392),(-307200)],#[(-57344),(-32768),(-24576),0,17592186044416,0,24576,32768],#[(-57344),(-32768),(-24576),0,17592186044416,0,49152,32768]],(-28),(-331776),2^60⟩ ⟨donors16,true,#[#[23040,14336,(-9728),0,0,(-34304),17592186044416,17592186044416],#[66048,57344,33280,17592186044416,17592186044416,8704,0,(-24064)],#[(-716800),(-725504),(-749568),17592186044416,17592186044416,(-774144),(-782848),(-806912)]],(-14),(-718336),2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[0,(-4096),(-4096),16384,16384,(-4096),(-4096),0]],(-21),0,2^60⟩ ⟨donors17,true,#[#[17592186044416,454656,442368,442368,442368,442368,442368,17592186044416],#[17592186044416,241664,241664,241664,241664,241664,241664,17592186044416],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-16384)]],(-21),667648,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-12288),0,0,(-12288),3072,0,0,(-12288),0,0,0,0,(-9216),0,(-36864),0,0,0,0,0,0,(-9216),0,0,0,0,0,0,0,51712,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-9216),0,0,0,0,0,0,(-9216),0,0,0,(-31232),0,0,(-33792),0,0],#[0,(-252928),0,0,0,0,(-252928),0,(-277504),0,0,0,0,0,0,(-249856),0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-351232),0,0,0,0,0,0,(-225280),0,0,0,0,0,0,0,(-249856),0,0,0,0,0,0,(-238080),0],7,(-7),(-209920)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[28672,(-12288),(-12288),(-12288),0,(-12288),(-12288),28672],#[102400,102400,102400,102400,102400,102400,102400,102400]],(-21),94720,2^60⟩ ⟨donors19,true,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[28672,0,0,0,0,0,0,40960],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩
def bank20:Tariff:=.two ⟨19,39,#[59],#[0,0,(-124416),0,0,(-75264),(-91648),0,(-173568),0,0,0,0,0,0,(-75264),(-124416),0,0,0,0,0,0,(-42496),(-58880),0,0,0,0,0,0,(-26112),0,0,0,0,0,0,0,0,(-75264),0,0,0,0,0,0,(-42496),0,0,0,0,0,0,0,(-75264),0,0,(-42496),0,0,(-42496),(-34816),0],#[0,(-34304),0,0,0,0,0,0,(-25600),0,0,0,0,0,0,6656,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6656,0,0,0,0,0,0,6656,0],(-7),(-7),33792⟩
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-382976),(-358400),(-358400),(-376320),0,0,0,(-382976),0,0,0,0,(-358400),0,(-376320),0,0,0,0,0,0,(-376320),(-358400),0,0,0,0,0,0,(-358400),(-358400),0,0,0,0,0,0,0,(-407552),0,0,0,0,0,0,(-376320),0,(-352256),0,0,0,0,(-354816),0,0,0,(-376320),(-358400),(-358400),(-379392),0,0],#[0,299520,349696,0,0,351232,299520,0,299520,0,0,0,0,0,0,229376,348672,0,0,0,0,0,0,278528,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,348672,0,0,0,0,0,0,352256,0,0,0,0,0,0,0,327680,0,0,148992,0,0,351232,296448,0],5,(-7),0⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,43520,0,0,10240,0,0,0,0,24576,0,0,24576,(-10240),0,10240,24576,0,0,0,0,24576,10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43520,24576,0,0,0,0,24576,43520,0,6144,24576,0,0,24576,(-10240),0,0,0,43520,0,0,10240,0,0],#[0,0,(-22016),0,0,(-22016),0,0,0,(-1536),0,0,0,0,(-17920),0,(-22016),0,0,0,0,0,0,(-22016),(-22016),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-22016),0,0,0,0,0,0,(-22016),0,6144,0,0,0,0,(-11776),0,0,0,(-22016),0,0,(-22016),0,0],0,0,(-11776)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-30720),(-22528),(-22528),(-30720),0,0,0,6144,(-22528),0,0,(-22528),6144,0,0,6144,(-22528),0,0,(-22528),6144,0,0,0,(-14336),(-22528),(-22528),(-30720),0,0,0,0,0,6144,6144,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,45056,0,0,45056,8192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8192,45056,0,0,45056,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,20480,20480,0,0,0,0,20480,(-12288),4096,4096,(-12288),(-32256),0,0,(-12288),0,0,0,0,(-12288),0,20480,0,0,0,0,0,4096,20480,20480,4096,0,0,0,0,4096,0,0,(-12288),0,0,0,0,(-12288),0,0,0,(-12288),0,0,(-12288),0,0,0,0,0,20480,20480,0,0,0],#[0,0,12288,0,0,12288,0,0,0,12288,0,0,0,0,12288,0,12288,0,0,0,0,0,0,12288,(-4096),0,0,0,0,0,0,0,50688,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,12288,0,52736,0,0,0,0,54272,0,0,0,12288,0,0,12288,0,0],0,0,20480⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,12288,0,0,0,(-5632),27136,0,0,0,(-12288),0,39424,32768,0,0,0,0,26112,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39424,32768,0,0,0,0,26112,21504,0,(-2048),32768,0,0,5632,(-3072),0,0,0,12288,0,0,12288,0,0],#[0,0,(-13824),(-1536),0,(-13824),0,0,0,4608,0,0,0,0,512,0,(-23040),0,0,0,0,0,0,(-13824),12288,0,0,0,0,0,0,12288,12288,0,0,0,0,0,0,0,(-13824),0,0,0,0,0,0,(-13824),0,10752,0,0,0,0,4096,0,0,0,(-13824),(-1536),0,(-13824),0,0],0,0,(-1536)⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,6144,0,0,0,0,0,0,(-1024),0,0,0,0,0,0,5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,8704,0,5120,0,0,0,0,5120,0,0,0,5120,0,512,5120,0,0],#[0,(-23552),0,0,0,0,(-23552),0,(-3072),0,0,0,0,0,0,(-23552),0,0,0,0,0,0,0,0,(-27136),0,0,0,0,0,0,(-23552),(-29184),0,0,0,0,0,0,0,(-174592),0,0,0,0,0,0,(-5120),0,0,0,0,0,0,0,11776,0,0,0,0,0,0,(-17408),0],0,0,0⟩
def bank28:Tariff:=.two ⟨27,55,#[],#[0,161024,133120,0,0,(-26368),15360,0,167680,0,0,0,0,0,0,11776,155392,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263680,0,0,0,0,0,0,0,182272,0,0,0,0,0,0,26880,0,0,0,0,0,0,0,35072,0,0,133120,0,0,(-26368),17920,0],#[0,0,0,0,0,0,0,0,(-35072),0,0,0,0,0,0,(-194560),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-167680),0,0,0,0,0,0,0,0],0,0,0⟩
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,32768,16384,16384,65536,0,0,0,65536,20480,36864,36864,4096,32768,0,0,16384,36864,0,0,36864,16384,0,0,16384,36864,0,0,36864,16384,0,0,65536,4096,36864,(-12288),20480,65536,0,0,0,65536,16384,16384,65536,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-32768),(-16384),(-16384),(-32768),0,0,0,(-32768),0,0,0,0,(-32768),0,0,(-16384),0,0,0,0,(-16384),0,0,(-16384),0,0,0,0,(-16384),0,0,(-32768),0,0,0,0,(-32768),0,0,0,(-32768),(-16384),(-16384),(-32768),0,0,0,0,0,0,(-45056),0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,399360,374784,374784,415744,0,0,0,399360,387072,0,0,368640,415744,0,0,374784,0,0,0,0,374784,0,0,374784,0,0,0,0,374784,0,0,415744,368640,0,0,368640,415744,0,0,0,415744,374784,374784,399360,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-16384),8192,8192,(-16384),0,0,0,(-16384),0,0,0,0,(-16384),0,0,8192,0,0,0,0,8192,0,0,8192,0,0,0,0,8192,0,0,(-16384),0,0,0,0,(-16384),0,0,0,(-16384),8192,8192,(-16384),0,0,0,0,0,0,0,0,0,0],0,0,382976⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-91648),(-75264),0,0,(-50688),(-67072),0,(-124416),(-48640),0,0,0,0,0,(-34816),(-140800),0,0,0,0,0,0,(-50688),(-90112),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-165376),0,0,0,0,0,0,(-75264),0,(-195584),0,0,0,0,0,(-67072),0,0,(-165376),0,0,(-140800),(-124416),0],#[0,(-1536),14848,0,0,39424,53248,0,(-34304),(-17920),0,0,0,0,0,55296,(-50688),0,0,0,0,0,0,39424,0,0,0,0,0,0,0,23040,0,0,0,0,0,0,0,0,(-75264),0,0,0,0,0,0,14848,0,0,0,0,0,0,0,(-1536),0,0,(-75264),0,0,(-50688),(-34304),0],0,0,(-125952)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,249856,155648,452608,183296,495616,392448,598016,164864,2688000,155648,682752,820224,598016,598016,1287936,183296,1347584,598016,572416,122880,4887552,413696,598016,803072,598016,212992,6974464,598016,1290752,460800,598016,572416,6773760,32768,396288,443392,598016,32768,5152768,32768,982016,1456896,329728,32768,7275520,183296,1160704,418816,1019904,32768,1675520,521216,2960640,598016,393216,32768,8881152,32768,444416,1948416,598016],#[0,2861056,1935872,1552384,1552384,1935872,2858496,0,2861568,1552384,897024,602112,602112,897024,1552384,2861056,1935872,897024,360448,131072,131072,360448,897024,1935872,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,0,1935872,897024,360448,131072,131072,360448,897024,1935872,0,1558528,897024,602112,602112,897024,1555968,2886144,0,0,1935872,1552384,1552384,1935872,2861056,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[],#[],#[6],#[],#[],#[9],#[10],#[],#[],#[13],#[14],#[15],#[16],#[17],#[6,9,18],#[19],#[10,20],#[21],#[22],#[23],#[],#[25],#[13,26],#[9,27],#[14,28],#[29],#[],#[31],#[16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[10,20],#[],#[],#[],#[22],#[9,15],#[23],#[],#[],#[],#[10,25],#[17],#[13,26],#[],#[6,9,18,27],#[],#[14,28],#[19],#[29],#[],#[],#[],#[31],#[9,21],#[16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,36028797018996992,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 9006917230008467326
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(9,⟨1,1,0⟩,⟨1,1,(-512)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel
theorem goalOK:chart.total<chart.scale*(4*(137604+1)):=by decide +kernel
theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=8 ∨ s=15 ∨ s=55) → chart.extra i s=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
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
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=48) (held:∀i, WesternSurcharge.good i (q i)=true)(m56:q 55=8 ∨ q 55=15 ∨ q 55=55) : original q≤550416:=by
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
 exact actualBothBound chart freeChairs seats 137604 q allPaid chairsOK menuOK (by decide) goalOK f h (actuallyPermitted chart freeChairs chairsOK q f h)
end OriginalBoard8.Tariffs.Western39WithPrinted42At48AndPhysical56Sector60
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
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
def frame:Frame:=⟨{11,23,29,35,41,47,55,59},#[0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,48,0,0,0,0,0,7,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0]⟩
def bank2:Tariff:=.parity
def bank3:Tariff:=.parity
def donors4:Donors:=⟨#[3,7,15,19,27,31,39,43,51,63],#[11,23,35,47,55,59],#[10,10,10,0,10,10,10,1,10,10,10,10,10,10,10,2,10,10,10,3,10,10,10,10,10,10,10,4,10,10,10,5,10,10,10,10,10,10,10,6,10,10,10,7,10,10,10,10,10,10,10,8,10,10,10,10,10,10,10,10,10,10,10,9]⟩
def bank4:Tariff:=.axes ⟨donors4,false,(Array.replicate 10 #[0,0,0,0,0,0,0,0]),(-62),0,2^60⟩ ⟨donors4,true,(Array.replicate 10 #[(-7168),(-5120),(-3072),(-1024),1024,3072,5120,7168]),(-70),0,2^60⟩
def bank5:Tariff:=.parity
def donors6:Donors:=⟨#[5,17,53],#[11,23,29,35,41,47,59],#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]⟩
def bank6:Tariff:=.axes ⟨donors6,false,#[#[(-4096),(-2048),(-2048),(-2048),(-2048),(-7168),(-2048),0],#[0,2048,(-3072),(-1024),17592186044416,(-3072),(-1024),4096],#[(-185344),(-181248),17592186044416,0,(-186368),(-188416),(-194560),17592186044416]],(-8),(-190464),2^60⟩ ⟨donors6,true,#[#[0,(-3072),(-8192),2048,(-2048),(-8192),(-8192),0],#[(-841728),(-788480),(-851968),(-841728),(-846848),(-849920),(-855040),(-860160)],#[0,1024,17592186044416,17592186044416,17592186044416,17592186044416,(-7168),(-10240)]],(-26),(-868352),2^60⟩
def bank7:Tariff:=.parity
def donors8:Donors:=⟨#[7,15,31,39,63],#[23,47,55],#[5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4]⟩
def bank8:Tariff:=.axes ⟨donors8,false,(Array.replicate 5 #[14336,10240,6144,2048,(-2048),(-6144),(-10240),(-14336)]),(-28),14336,2^60⟩ ⟨donors8,true,(Array.replicate 5 #[21504,15360,9216,3072,(-3072),(-9216),(-15360),(-21504)]),(-28),19456,2^60⟩
def bank9:Tariff:=.parity
def bank10:Tariff:=.parity
def bank11:Tariff:=.parity
def bank12:Tariff:=.frozen ⟨#[11,23,35,47,59],1,(-5)⟩
def donors13:Donors:=⟨#[12,25,38,51],#[],#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4]⟩
def bank13:Tariff:=.axes ⟨donors13,false,#[#[17592186044416,201728,189440,189440,189440,189440,201728,17592186044416],#[(-201728),(-185344),(-177152),(-201728),(-201728),(-168960),(-201728),(-201728)],#[0,(-4096),(-4096),16384,16384,(-4096),(-4096),0],#[(-612352),(-612352),(-612352),(-612352),(-595968),(-612352),(-611328),(-612352)]],(-28),(-628736),2^60⟩ ⟨donors13,true,#[#[17592186044416,63488,51200,51200,51200,51200,63488,17592186044416],#[0,0,16384,0,0,16384,0,0],#[(-38912),(-43008),(-43008),(-22528),(-22528),(-43008),(-43008),(-38912)],#[(-8192),19456,(-8192),0,0,(-8192),(-8192),(-8192)]],(-28),0,2^60⟩
def bank14:Tariff:=.two ⟨13,27,#[41,55],#[0,0,(-6144),0,0,6144,0,0,0,4096,0,0,0,0,18432,0,24576,0,0,0,0,0,0,38912,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-202752),(-196608),0,0,0,0,57344,38912,0,(-251904),(-233472),0,0,(-141312),9216,0,0,0,32768,4096,0,34816,0,0],#[0,(-292864),(-286720),0,0,(-194560),(-176128),0,(-317440),0,0,0,0,0,0,(-225280),(-335872),0,0,0,0,0,0,192512,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36864,0,0,0,0,0,0,450560,0,0,0,0,0,0,0,593920,0,0,319488,0,0,(-489472),0,0],12,(-2),(-268288)⟩
def bank15:Tariff:=.two ⟨14,44,#[29,59],#[0,0,(-430080),(-432128),(-432128),(-425984),0,0,0,(-428032),0,0,0,0,(-413696),0,(-432128),0,0,0,0,0,0,(-417792),(-432128),0,0,0,0,0,0,(-444416),(-442368),0,0,0,0,0,0,0,(-415744),0,0,0,0,0,0,(-419840),0,(-433152),0,0,0,0,(-422912),0,0,0,(-423936),(-428032),(-432128),(-421888),0,0],#[0,(-9216),0,0,0,0,1024,0,(-9216),0,0,0,0,0,0,23552,(-4096),0,0,0,0,0,0,10240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,10240,0,0,0,0,0,0,0,0,0,0,2048,0,0,6144,0,0],0,0,(-423936)⟩
def donors16:Donors:=⟨#[15,31,63],#[47],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2]⟩
def bank16:Tariff:=.axes ⟨donors16,false,#[#[17592186044416,17592186044416,17592186044416,(-4096),0,8192,32768,40960],#[(-57344),(-32768),(-24576),0,17592186044416,32768,57344,65536],#[(-57344),(-32768),(-24576),0,17592186044416,32768,57344,65536]],(-28),49152,2^60⟩ ⟨donors16,true,#[#[0,(-8192),(-24576),(-12288),(-12288),(-40960),17592186044416,17592186044416],#[24576,16384,0,17592186044416,17592186044416,(-16384),(-24576),(-49152)],#[49152,40960,16384,17592186044416,17592186044416,0,35840,(-24576)]],(-14),0,2^60⟩
def donors17:Donors:=⟨#[16,33,50],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3]⟩
def bank17:Tariff:=.axes ⟨donors17,false,#[#[17592186044416,0,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[(-16384),(-20480),(-20480),0,0,(-20480),(-20480),(-20480)]],(-21),(-16384),2^60⟩ ⟨donors17,true,#[#[17592186044416,12288,0,0,0,0,0,17592186044416],#[17592186044416,0,0,0,0,0,0,17592186044416],#[4096,0,0,20480,20480,0,0,4096]],(-21),4096,2^60⟩
def bank18:Tariff:=.two ⟨17,53,#[35],#[0,0,(-51200),0,5120,(-51200),(-41984),0,0,(-51200),0,0,0,0,(-29696),0,(-75776),0,0,0,0,0,0,(-29696),0,0,0,0,0,0,0,19456,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-29696),0,0,0,0,0,0,(-29696),0,0,0,(-51200),0,0,(-54272),0,0],#[0,(-1356800),0,0,0,0,(-1356800),0,(-1381376),0,0,0,0,0,0,(-1335296),0,0,0,0,0,0,0,0,(-1302528),0,0,0,0,0,0,(-1298432),(-1418240),0,0,0,0,0,0,0,(-1089536),0,0,0,0,0,0,(-1310720),0,0,0,0,0,0,0,(-1335296),0,0,0,0,0,0,0,0],7,(-7),(-1334272)⟩
def donors19:Donors:=⟨#[18,37,56],#[],#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3]⟩
def bank19:Tariff:=.axes ⟨donors19,false,#[#[17592186044416,12288,12288,12288,12288,12288,12288,17592186044416],#[28672,(-12288),(-12288),(-12288),(-12288),(-12288),(-12288),(-12288)],#[0,0,0,0,0,0,0,0]],(-21),4608,2^60⟩ ⟨donors19,true,#[#[17592186044416,(-40960),(-40960),(-40960),(-40960),(-40960),(-40960),17592186044416],#[40960,0,0,0,0,0,0,40960],#[0,0,0,0,0,0,0,0]],(-21),(-36352),2^60⟩
def bank20:Tariff:=.parity
def bank21:Tariff:=.two ⟨20,62,#[41],#[0,0,(-576512),(-560128),(-560128),(-584704),0,0,0,(-584704),0,0,0,0,(-584704),0,(-580608),0,0,0,0,0,0,(-566272),(-560128),0,0,0,0,0,0,(-560128),(-658432),0,0,0,0,0,0,0,(-704512),0,0,0,0,0,0,(-574464),0,(-547840),0,0,0,0,(-559104),0,0,0,(-572416),(-556032),(-560128),(-583680),0,0],#[0,(-14336),14336,0,0,16384,(-25600),0,(-35840),0,0,0,0,0,0,(-3072),10240,0,0,0,0,0,0,(-49152),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26624,0,0,0,0,0,0,24576,0,0,0,0,0,0,0,0,0,0,(-172032),0,0,(-24576),0,0],5,(-7),(-529408)⟩
def bank22:Tariff:=.two ⟨21,43,#[],#[0,0,10240,0,0,10240,0,0,0,4096,24576,0,0,24576,18432,0,10240,29696,0,0,0,0,24576,55296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10240,0,0,0,0,0,0,55296,0,12288,24576,0,0,24576,(-10240),0,0,0,14336,4096,0,51200,0,0],#[0,0,(-24576),(-6144),(-8192),(-28672),0,0,0,(-4096),0,0,0,0,6144,0,(-24576),0,0,0,0,0,0,(-24576),0,0,0,0,0,0,0,(-14336),0,0,0,0,0,0,0,0,(-8192),0,0,0,0,0,0,(-24576),0,(-32768),0,0,0,0,(-18432),0,0,0,(-24576),(-2048),(-8192),(-24576),0,0],0,0,(-14336)⟩
def bank23:Tariff:=.two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,(-36864),(-28672),(-28672),(-20480),0,0,0,0,(-28672),0,0,(-28672),(-6144),0,0,0,(-28672),0,0,(-28672),0,0,0,0,(-20480),(-28672),(-28672),(-36864),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,74752,66560,66560,74752,0,0,0,79872,111616,0,0,111616,74752,0,0,66560,0,0,0,0,66560,0,0,66560,0,0,0,0,66560,0,0,74752,111616,0,0,111616,74752,0,0,0,74752,66560,66560,74752,0,0,0,0,0,0,0,0,0,0],0,0,60416⟩
def bank24:Tariff:=.frozen ⟨#[23,47],0,2⟩
def bank25:Tariff:=.two ⟨24,49,#[],#[0,0,0,(-41984),3072,0,0,0,0,7168,(-41984),(-13312),(-13312),(-29696),(-9216),0,0,(-24576),0,0,0,0,(-29696),0,3072,(-13312),0,0,0,0,(-13312),3072,3072,(-13312),0,0,0,0,(-13312),0,0,(-29696),0,0,0,0,(-29696),0,0,0,(-37888),(-13312),(-13312),(-29696),0,0,0,0,0,7168,3072,0,0,0],#[0,0,(-43008),0,2048,(-34816),0,0,0,(-43008),0,0,0,0,16384,0,(-43008),0,0,0,0,0,0,(-43008),(-2048),0,0,0,0,0,0,0,(-2048),0,0,0,0,0,0,0,(-38912),0,0,0,0,0,0,(-48128),0,(-43008),0,0,0,0,(-30720),0,0,0,(-40960),2048,0,(-30720),0,0],0,0,(-52224)⟩
def bank26:Tariff:=.two ⟨25,51,#[],#[0,0,12288,0,0,12288,0,0,0,(-12288),0,0,0,0,2048,0,12288,13312,0,0,0,0,8192,12288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12288,0,0,0,0,0,0,18432,0,12288,16384,0,0,16384,9216,0,0,0,16384,4096,0,12288,0,0],#[0,0,(-12288),2048,0,(-16384),0,0,0,(-9216),0,0,0,0,(-12288),0,(-12288),0,0,0,0,0,0,(-12288),16384,0,0,0,0,0,0,2048,0,0,0,0,0,0,0,0,(-12288),0,0,0,0,0,0,(-12288),0,(-2048),0,0,0,0,12288,0,0,0,(-12288),6144,0,(-12288),0,0],0,0,0⟩
def bank27:Tariff:=.two ⟨26,53,#[],#[0,0,(-476160),0,0,0,0,0,0,(-402432),0,0,0,0,0,0,(-402432),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-394240),0,0,0,0,0,0,(-388096),0,(-394240),0,0,0,0,(-397312),0,0,0,(-394240),(-402432),(-452608),(-397312),0,0],#[0,9216,0,0,0,0,6144,0,9216,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,(-147456),0,0,0,0,0,0,32768,0,0,0,0,0,0,0,14336,0,0,0,0,0,0,0,0],0,0,(-369664)⟩
def bank28:Tariff:=.one ⟨#[55],7,5⟩ 27
def bank29:Tariff:=.two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,(-12288),(-28672),(-28672),(-12288),0,0,0,25600,(-40960),(-57344),(-8192),(-40960),(-12288),0,0,(-28672),(-8192),0,0,(-57344),(-28672),0,0,(-28672),(-57344),0,0,(-8192),(-28672),0,0,20480,(-40960),(-57344),(-8192),(-40960),(-17408),0,0,0,20480,(-28672),(-28672),(-12288),0,0,0,0,0,0,0,0,0,0],#[0,0,0,45056,45056,0,0,0,0,0,12288,28672,28672,12288,0,0,0,17408,0,0,0,0,12288,0,0,28672,0,0,0,0,28672,45056,0,28672,0,0,0,0,28672,0,0,12288,0,0,0,0,12288,0,0,0,12288,28672,28672,12288,0,0,0,0,0,49152,0,0,0,0],0,0,0⟩
def bank30:Tariff:=.frozen ⟨#[29,59],0,0⟩
def bank31:Tariff:=.two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,197632,173056,173056,214016,0,0,0,197632,166912,0,0,185344,214016,0,0,173056,0,0,0,0,173056,0,0,173056,0,0,0,0,173056,0,0,214016,185344,0,0,166912,192512,0,0,0,214016,173056,173056,197632,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-30720),(-30720),0,0,0,0,(-4096),(-24576),0,0,(-24576),10240,0,0,(-19456),0,0,0,0,(-24576),0,(-30720),0,0,0,0,0,0,(-8192),(-30720),0,0,0,0,0,0,0,0,(-24576),0,0,0,0,(-24576),0,0,0,(-24576),0,0,(-24576),0,0,0,0,0,(-30720),(-8192),0,0,0],0,0,173056⟩
def bank32:Tariff:=.two ⟨31,63,#[],#[0,(-12288),4096,0,0,34816,18432,0,(-69632),(-28672),0,0,0,0,0,43008,(-57344),0,0,0,0,0,0,59392,0,0,0,0,0,0,0,43008,0,0,0,0,0,0,0,0,(-86016),0,0,0,0,0,0,14336,0,(-86016),0,0,0,0,0,26624,0,0,(-86016),0,0,(-55296),0,0],#[0,(-106496),(-90112),0,0,(-59392),(-75776),0,(-172032),(-61440),0,0,0,0,0,(-75776),(-159744),0,0,0,0,0,0,(-43008),(-102400),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-204800),0,0,0,0,0,0,(-88064),0,0,0,0,0,0,0,(-75776),0,0,(-180224),0,0,(-149504),0,0],0,0,(-145408)⟩
def chart : Sheet:=⟨frame,256,#[32768,114688,140288,254976,155648,467968,183296,512000,391168,598016,164864,2688000,396288,674816,396288,917504,155648,396288,154624,1418240,396288,572416,116736,4887552,396288,396288,396288,1175552,167936,6974464,396288,1355776,460800,356352,572416,6773760,32768,396288,396288,1836032,32768,5152768,32768,974848,1447936,396288,32768,7275520,183296,1107968,422912,396288,32768,396288,521216,4963328,495616,438272,32768,8881152,32768,436224,1610752,1277952],#[0,2883584,1937408,1552384,1552384,1939456,2872320,0,2862080,1556480,897024,602112,602112,897024,1570816,2894848,1933312,902144,360448,131072,131072,360448,897024,1947648,1552384,602112,131072,0,0,131072,602112,1552384,1552384,602112,131072,0,0,131072,602112,0,1949696,897024,360448,131072,131072,360448,897024,1947648,0,1564672,897024,602112,602112,897024,1561600,2897920,0,0,1941504,1556480,1552384,1943552,0,0],#[.parity,.parity,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],#[#[],#[],#[],#[4],#[],#[6],#[],#[4,8],#[],#[],#[],#[],#[13],#[14],#[15],#[4,8,16],#[17],#[6,18],#[19],#[4],#[21],#[22],#[23],#[],#[25],#[13,26],#[27],#[4,14,28],#[29],#[],#[31],#[4,8,16,32],#[],#[17],#[],#[],#[],#[19],#[13],#[4,8],#[],#[],#[],#[4,22],#[15],#[23],#[],#[],#[],#[25],#[17],#[4,13,26],#[],#[6,18,27],#[],#[],#[19],#[29],#[],#[],#[],#[31],#[21],#[4,8,16,32]],#[26646985310208,66125924401152,6821809940600832,17000933370510336,6821809940600832,1764921512537783832,17027476873952256,1764921512537783832,1746344164074880536,4352240313398683196,6821809940600832,2305984298613735456,6821809940600832,4352381050891092540,4342175383962075708,4324019696052469760,6821809940600832,2612229073275011708,17027476873952256,8971594325922251108,4342175383962075708,4352381050895427132,6821809940600832,144396663052566528,1746344164074880536,4352381050895427132,4342174827738628612,7386327254923575654,17027476873952256,9223372036854775808,17000933370510336,7386889652990477158,1764921512537783832,17000933370510336,4352240313398683196,72057594037927936,26646985310208,1764921512537783832,1764921512537783832,4792111478498951490,26646985310208,4792111478498951490,26646985310208,4342175383962075708,7386326700872794470,17000933370510336,26646985310208,128,17027476873952256,4342175383962075708,1764921512537783832,4342175383962075708,26646985310208,4792253871713976642,1764921512537783832,4792111478498951490,1764921512537783832,1746344164074863640,26646985310208,1,26646985310208,1746344164074880536,7386326700872794470,7386326703037055846]⟩
def freeChairs : ℕ := 4395231211581079422
abbrev seats : Cell→List Cell := allOriginalSeats chart freeChairs
def codes:WheelPages.Codes:= [(4,⟨1,1,0⟩,⟨1,1,2048⟩),(8,⟨1,1,(-4096)⟩,⟨1,1,(-6144)⟩)]
theorem chairsOK:chart.frame.matches freeChairs:=by decide +kernel
theorem menuOK:decide chart.exactMenu=true:=by decide +kernel

theorem extraOK:∀i s:Cell, WesternSurcharge.good i s=true → (i=55 → s=62) → chart.extra i s=true:=by decide +kernel
def exceptional:Finset ℕ:={10,20}
theorem cashOK:Joint.cash chart exceptional 0<chart.scale*550472:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
def wages:Array (Array ℤ):=#[#[0,0,4096,0,(-2048),(-4096),0,0,0,4096,32768,0,0,32768,4096,0,4096,8192,0,0,0,0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10240,8192,0,0,0,0,32768,0,0,12288,10240,0,0,2048,2048,0,0,0,45056,4096,0,(-2048),0,0],#[0,0,(-79872),0,0,28672,(-122880),0,(-96256),0,0,0,0,0,0,(-98304),(-45056),0,0,0,0,0,0,(-45056),(-12288),0,0,0,0,0,0,(-12288),0,0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,65536,0,0,36864,51200,49152,32768,0,0],#[0,(-280576),0,0,0,0,(-145408),0,(-264192),0,0,0,0,0,0,(-114688),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-102400),0,0,0,0,0,0,0,0],#[0,0,0,(-2048),(-4096),(-6144),0,0,0,4096,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-4096),0,0,0,0,0,0,0,(-2048),0,0,0,0,0,0,0,0,8192,0,0,0,0,0,0,(-6144),0,10240,0,0,0,0,(-6144),0,0,0,2048,0,(-2048),(-6144),0,0]]
def fee(j:ℕ)(s:Cell):ℤ:=((wages[j]?.getD #[])[s.val]?).getD 0
def group0:List Cell:=[2,3]
def group1:List Cell:=[4,5]
def group2:List Cell:=[9,10]
def group3:List Cell:=[13,14]
def group4:List Cell:=[16,17]
def group5:List Cell:=[22,24]
def group6:List Cell:=[31,32]
def group7:List Cell:=[40,41]
def group8:List Cell:=[46,49]
def group9:List Cell:=[50,53]
def group10:List Cell:=[54,58]
def group11:List Cell:=[59,60]
def group12:List Cell:=[61]
def chairs0:List Cell:=group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10++group11++group12
def chairs1:List Cell:=[2,5,6,8,15,16,23,24,31,32,40,47,55,58,59,60,61]
def chairs2:List Cell:=[1,6,8,15,55]
def chairs3:List Cell:=[2,3,4,5,9,14,16,23,24,31,32,40,47,49,54,58,59,60,61]
def owed(a b c d:Cell):ℤ:=
  1024*((x a+x b+x c+x d)^2+(y a+y b+y c+y d)^2)+
  2048*((x b+x c-7)^2+(y b+y c-7)^2)+fee 0 a+fee 1 b+fee 2 c+fee 3 d
def audit(a:Cell):Bool:=chairs1.all fun b=>chairs2.all fun c=>chairs3.all fun d=>
 if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then true else decide (0≤owed a b c d)
def which10 (k:ℕ):Cell:= match k with
 | 0=>9
 | 1=>19
 | 2=>29
 | 3=>39
 | 4=>49
 | _=>59
theorem fiber10 (v:Cell→ℤ):(∑i∈labels 10,v i)=v 9+v 19+v 29+v 39+v 49+v 59:=by
 have u:=listedSum 10 6 0 which10 (fun _=>0) (by decide +kernel) (by decide +kernel) (by unfold separate;decide +kernel) (by unfold separate;decide +kernel) v
 simpa [sum_range_succ,which10] using u
def which20 (k:ℕ):Cell:= match k with
 | 0=>19
 | 1=>39
 | _=>59
theorem fiber20 (v:Cell→ℤ):(∑i∈labels 20,v i)=v 19+v 39+v 59:=by
 have u:=listedSum 20 3 0 which20 (fun _=>0) (by decide +kernel) (by decide +kernel) (by unfold separate;decide +kernel) (by unfold separate;decide +kernel) v
 simpa [sum_range_succ,which20] using u
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok0:group0.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok1:group1.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok2:group2.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok3:group3.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok4:group4.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok5:group5.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok6:group6.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok7:group7.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok8:group8.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok9:group9.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok10:group10.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok11:group11.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem ok12:group12.all audit=true:=by decide +kernel
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
open Finset SharedBank
theorem allOK:chairs0.all audit=true:=by
 simp only [chairs0,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,Bool.true_and]
theorem physical(q:Board)(h30:q 29=63)(h60:q 59=0) (h0:q 9∈chairs0) (h1:q 19∈chairs1) (h2:q 39∈chairs2) (h3:q 49∈chairs3):0≤256*(scatter 10 q+scatter 20 q)+fee 0 (q 9)+fee 1 (q 19)+fee 2 (q 39)+fee 3 (q 49):=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allOK (q 9) h0) (q 19) h1) (q 39) h2) (q 49) h3
 have apart9_19:q 9≠q 19:=fun e=>(by decide : (9:Cell)≠19) (q.injective e)
 have apart9_39:q 9≠q 39:=fun e=>(by decide : (9:Cell)≠39) (q.injective e)
 have apart9_49:q 9≠q 49:=fun e=>(by decide : (9:Cell)≠49) (q.injective e)
 have apart19_39:q 19≠q 39:=fun e=>(by decide : (19:Cell)≠39) (q.injective e)
 have apart19_49:q 19≠q 49:=fun e=>(by decide : (19:Cell)≠49) (q.injective e)
 have apart39_49:q 39≠q 49:=fun e=>(by decide : (39:Cell)≠49) (q.injective e)
 have t:0≤owed (q 9) (q 19) (q 39) (q 49):=of_decide_eq_true (by simpa only [apart9_19,apart9_39,apart9_49,apart19_39,apart19_49,apart39_49,or_self,if_false] using h)
 have p10:Nat.totient 10=4:=by decide +kernel
 have p20:Nat.totient 20=8:=by decide +kernel
 have x0:x 0=-7:=by decide +kernel
 have y0:y 0=-7:=by decide +kernel
 have x63:x 63=7:=by decide +kernel
 have y63:y 63=7:=by decide +kernel
 simp only [scatter,fiber10,fiber20,p10,p20,h30,h60,x0,y0,x63,y63]
 unfold owed at t
 push_cast
 linear_combination t
end OriginalDelacorteEightLiteral24At48.OriginalBoard8.CoupledWestern39At48And62
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
def addOn(i s:Cell):ℤ:=(if i=9 then CoupledWestern39At48And62.fee 0 s else 0)+(if i=19 then CoupledWestern39At48And62.fee 1 s else 0)+(if i=39 then CoupledWestern39At48And62.fee 2 s else 0)+(if i=49 then CoupledWestern39At48And62.fee 3 s else 0)
theorem exactlyThose(q:Board):(∑i,addOn i (q i))=CoupledWestern39At48And62.fee 0 (q 9)+CoupledWestern39At48And62.fee 1 (q 19)+CoupledWestern39At48And62.fee 2 (q 39)+CoupledWestern39At48And62.fee 3 (q 49):=by
 simp [addOn,Finset.sum_add_distrib]
theorem noFee10 (i s:Cell):chart.pay 10 i s=0:=rfl
theorem noFee20 (i s:Cell):chart.pay 20 i s=0:=rfl
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid0:Joint.bundlePage chart freeChairs seats addOn 0 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid1:Joint.bundlePage chart freeChairs seats addOn 1 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid2:Joint.bundlePage chart freeChairs seats addOn 2 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid3:Joint.bundlePage chart freeChairs seats addOn 3 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid4:Joint.bundlePage chart freeChairs seats addOn 4 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid5:Joint.bundlePage chart freeChairs seats addOn 5 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid6:Joint.bundlePage chart freeChairs seats addOn 6 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem paid7:Joint.bundlePage chart freeChairs seats addOn 7 codes=true:=by decide +kernel
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
namespace OriginalDelacorteEightLiteral24At48
namespace OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
open Finset Invoices ActualAxisWheels
theorem actual(q:Board) (h60:q 59=0) (h30:q 29=63) (h48:q 47=7) (h36:q 35=56) (h24:q 23=57) (h12:q 11=39) (h42:q 41=48) (h56:q 55=62) (held:∀i, WesternSurcharge.good i (q i)=true):original q≤550468:=by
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
 have includesPhysical9 : ∀s∈seats 9,s∈CoupledWestern39At48And62.chairs0 := by decide +kernel
 have includesPhysical19 : ∀s∈seats 19,s∈CoupledWestern39At48And62.chairs1 := by decide +kernel
 have includesPhysical39 : ∀s∈seats 39,s∈CoupledWestern39At48And62.chairs2 := by decide +kernel
 have includesPhysical49 : ∀s∈seats 49,s∈CoupledWestern39At48And62.chairs3 := by decide +kernel
 have S:=CoupledWestern39At48And62.physical q h30 h60 (includesPhysical9 _ (actualSeats 9)) (includesPhysical19 _ (actualSeats 19)) (includesPhysical39 _ (actualSeats 39)) (includesPhysical49 _ (actualSeats 49))
 rw [exactlyThose]
 have unroll (r:ℕ→ℤ):(∑d∈exceptional,r d)=r 10+r 20:=by
  unfold exceptional
  rw [Finset.sum_insert (by decide : (10:ℕ)∉({20}:Finset ℕ)),Finset.sum_singleton]
 rw [unroll]
 simp only [bank,noFee10,noFee20,Finset.sum_const_zero,add_zero]
 have scaleOK:chart.scale=256:=rfl
 rw [scaleOK]
 linear_combination S
end OriginalBoard8.Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard
end OriginalDelacorteEightLiteral24At48
end
section
open OriginalDelacorteEightLiteral24At48.OriginalBoard8
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2.H3 :=by
 intro q A B C D X Y _rank held
 exact AllSevenWesternPhysicalChairsFor42And56OnTheActual1171PairMiddleBoard39.covers
  Tariffs.Western39WithPrinted42InTheActualLowFourSeats.actual
  Tariffs.Western39WithPrinted42At62AndPhysical56Sector127.actual
  Tariffs.Western39WithPrinted42At8AndPhysical56Sector15.actual
  Tariffs.Western39WithPrinted42At8AndPhysical56Sector112.actual
  Tariffs.Western39WithPrinted42At48AndPhysical56Sector1.actual
  Tariffs.Western39WithPrinted42At48AndPhysical56Sector2.actual
  Tariffs.Western39WithPrinted42At48AndPhysical56Sector60.actual
  Tariffs.Western39ExceptionalPhysicalCoupledCentroidCard.actual
  q A B C D X Y held
end
