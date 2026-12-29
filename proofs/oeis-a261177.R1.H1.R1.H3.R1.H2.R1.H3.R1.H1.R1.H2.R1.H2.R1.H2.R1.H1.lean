import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
section
namespace OriginalBoard8.Tariffs.NorthWest.C0
open Finset
def frame : Frame := ⟨{11,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨s93,s85,s31⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[(-11),0,(-16),0,0,(-16),0,16],#[(-16),0,0,(-5),11,(-5),11,27],#[(-11),(-16),0,16,0,16,27,11],#[(-32),(-16),0,(-5),0,0,(-5),11]],(-26),(-37),2^60⟩ ⟨donors6,true,#[#[48,16,0,32,32,0,16,0],#[0,16,0,0,16,0,(-16),(-32)],#[0,16,0,0,16,0,(-16),(-32)],#[0,(-32),0,0,0,0,(-27),(-48)]],(-28),(-48),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s51,s80,s6⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,16,16,0,0,16],#[(-16),0,0,0,0,0,0,16],#[0,(-16),0,0,0,0,0,0],#[(-16),(-16),0,0,0,0,0,0],#[(-16),(-16),0,0,0,0,0,0],#[(-16),(-16),0,0,0,0,0,0]],(-35),(-36),2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[12,0,0,0,0,0,0,0]],(-49),12,2^60⟩
def donors10 : Donors := ⟨s61,s68,s8⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,112,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors10,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,8],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,80,0,0]],(-35),20,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,13,0],#[0,0,0,0,0,0,0,0],#[0,86,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-49),(-25),(-51),(-51),2,26,0],#[(-77),(-48),0,0,(-26),(-2),(-28),(-54)],#[(-51),(-77),(-24),0,0,(-26),(-1),(-28)],#[(-77),(-48),0,0,(-26),(-2),(-28),(-54)]],(-28),(-182),2^60⟩ ⟨donors14,true,#[#[0,2,4,(-47),(-48),0,2,4],#[0,2,50,52,54,53,5,7],#[0,2,50,52,54,53,5,7],#[0,2,50,52,54,53,5,7]],(-28),11,2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,(-75),(-75),(-139),(-139),(-75),(-75),0,(-75),(-139),0,0,0,0,(-139),(-139),(-35),0,0,0,0,0,0,0,(-139),0,0,0,0,0,0,(-139),(-139),0,0,0,0,0,0,(-139),(-35),0,0,0,0,0,0,(-64),0,(-35),0,0,0,0,(-64),0,0,29,(-35),(-139),(-139),(-64),0,0],#[0,(-75),0,64,64,0,(-104),0,(-75),(-11),(-64),0,0,(-64),(-40),(-104),0,(-64),(-75),(-75),(-75),(-75),(-64),0,64,0,(-75),(-75),(-75),(-75),0,64,64,0,(-75),(-75),(-75),(-75),0,64,0,0,(-64),(-75),(-75),(-64),0,0,0,64,0,0,0,0,64,0,0,0,0,64,64,0,0,0],0,0,(-75)⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-173),(-229),(-237),(-237),(-229),(-64),0],#[0,165,229,394,458,475,640,704],#[0,165,229,394,458,475,640,704]],(-28),704,2^60⟩ ⟨donors16,true,#[#[237,173,8,0,0,(-229),(-293),(-458)],#[0,(-64),(-229),(-237),(-301),(-466),(-530),(-695)],#[0,(-64),(-229),(-237),(-301),(-466),(-495),(-695)]],(-14),(-458),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[2080,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,(-176),(-176),0,0,(-176),(-176),0]],(-21),(-144),2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,32],#[0,0,0,0,0,0,0,496],#[0,0,0,0,0,0,0,0]],(-21),32,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-48),(-261),0,0,(-261),(-45),0,(-38),0,0,27,27,0,0,(-216),(-293),0,27,123,123,32,0,0,0,0,27,123,128,128,32,(-120),0,0,0,32,128,128,32,(-160),(-288),0,0,0,32,32,0,(-256),0,0,0,0,0,0,0,48,0,(-32),(-336),0,0,(-336),0,0],#[0,(-152),40,136,136,40,(-152),0,(-174),0,0,96,96,0,0,(-147),0,0,96,192,192,141,141,0,0,0,96,192,192,237,237,141,0,0,0,96,141,237,237,141,0,0,0,0,45,141,141,45,0,0,0,0,0,0,0,(-147),0,(-179),0,0,0,0,(-339),0],7,(-7),0⟩
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,36],#[0,0,0,0,0,0,0,36],#[0,0,0,0,0,16,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[36,0,0,0,0,0,0,0],#[36,0,0,0,0,0,0,0],#[0,0,16,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .two ⟨19,39,#[59],#[0,(-603),(-640),(-520),(-520),(-640),(-632),0,(-577),(-520),(-520),(-384),(-256),(-256),(-384),(-640),(-640),(-520),(-384),(-128),0,0,(-128),0,(-520),(-384),(-128),0,128,128,0,(-256),(-520),(-256),0,128,128,128,0,(-256),(-640),(-256),0,128,128,0,(-128),(-384),0,(-384),(-128),0,0,(-128),(-384),(-640),0,(-512),(-264),(-136),(-136),(-264),(-520),0],#[0,(-771),0,0,0,0,(-800),0,(-745),0,0,0,0,0,0,(-800),0,0,0,0,0,0,0,0,0,0,0,(-40),(-32),0,0,0,0,0,(-40),88,88,(-32),0,0,0,0,(-40),88,88,(-40),0,0,0,0,0,(-40),(-40),0,0,(-680),0,(-680),(-424),(-296),(-296),(-424),(-680),0],(-7),(-7),(-520)⟩
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,85,278,334,334,248,161,0],#[(-409),(-249),(-56),0,0,(-161),(-248),(-334)],#[(-409),(-352),(-160),0,0,(-161),(-248),(-334)]],(-21),(-385),2^60⟩ ⟨donors21,true,#[#[0,192,278,334,334,277,248,0],#[(-334),(-278),(-86),0,0,(-57),(-249),(-364)],#[0,43,235,1091,398,206,14,(-43)]],(-21),(-19),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,0,(-80),(-80),0,0,0,(-80),(-80),0,0,0,0,(-80),2208,0,0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,(-80),(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-80),0,0,80,0,(-80),(-80),0,0,0],#[0,0,0,80,80,0,(-80),0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,0,0,0,0,0,0,80,80,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,80,0,0,0,0,80,80,0,0,0,80,88,0,0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,(-112),0,(-176),(-112),0,0,0,(-112),64,0,0,64,(-112),0,(-112),64,(-112),(-176),(-176),(-112),64,0,(-176),0,(-176),0,0,(-176),0,0,(-176),0,(-176),0,0,(-176),0,0,0,(-16),(-112),(-176),(-176),(-112),(-16),0,0,(-112),64,0,0,64,0,0,0,0,(-112),0,(-176),0,0,0],#[0,0,0,176,0,112,0,0,0,0,(-64),0,0,(-64),112,0,0,16,112,176,176,112,16,0,0,0,176,0,0,176,0,176,0,0,176,0,0,176,0,176,0,(-64),112,176,176,112,(-64),112,0,112,(-64),0,0,(-64),112,0,0,0,112,176,0,112,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,0,80,80,0,(-160),0,(-160),0,(-160),0,0,(-160),0,0,0,(-160),0,0,0,0,(-160),0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,0,80,0,(-160),0,0,0,0,(-160),0,0,0,(-160),0,0,(-160),0,0,0,160,0,80,80,0,0,0],#[0,0,0,(-80),(-80),0,(-160),0,0,0,160,0,0,160,0,520,0,160,0,0,0,0,160,0,(-80),0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,0,0,160,0,0,0,0,160,0,0,0,160,0,0,160,0,160,0,160,0,(-80),(-80),0,0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,96,96,0,0,96,0,0,0,0,0,0,0,0,0,2192,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-24),0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,96,0,0,0,0,62,0,0,192,96,0,0,96,0,0],#[0,0,(-96),0,0,(-96),(-192),0,0,(-62),0,0,0,0,(-96),594,(-96),0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,(-96),0,0,(-96),(-96),0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,(-214),(-83),(-227),(-219),(-203),(-59),0,(-59),(-203),0,0,0,0,(-203),(-347),(-83),0,0,0,0,0,0,0,(-219),0,0,0,0,0,0,(-219),(-219),0,0,0,0,0,0,(-219),(-110),0,0,0,0,0,0,(-83),0,(-110),0,0,0,0,(-144),0,0,34,(-83),(-227),(-219),(-83),0,0],#[0,0,83,219,227,83,(-34),0,0,144,0,75,83,0,110,(-34),83,0,0,0,0,0,0,0,219,75,0,0,0,0,75,219,219,75,0,0,0,0,75,219,203,59,0,0,0,0,59,83,0,203,59,75,83,59,203,59,0,59,203,219,227,83,214,0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-64),0,0,0,0,(-96),0,(-65),0,0,0,0,0,0,(-288),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-27),0,4,0,0,0,0,0,0],#[0,0,0,0,0,0,(-4),0,27,0,0,0,0,0,0,(-35),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,96,0,0,0,0,0,0,0,192,0,0,0,0,0,65,0,96,0,0,0,0,64,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,(-224),(-288),(-288),(-224),0,0,0,224,0,(-224),(-224),0,224,0,(-224),0,(-192),(-64),(-64),(-192),112,0,(-288),(-224),(-64),0,0,(-64),(-224),0,(-288),(-224),(-64),0,0,(-64),(-224),0,0,0,(-192),(-64),(-64),(-192),0,224,0,224,0,(-224),(-224),0,(-224),0,0,0,(-224),(-288),(-288),(-224),0,0],#[0,0,224,288,288,224,0,0,0,224,0,224,224,0,(-224),3248,(-224),0,192,64,64,192,0,0,0,224,64,0,0,64,224,288,0,224,64,0,0,64,224,288,0,48,192,64,64,192,0,224,0,(-224),0,224,224,0,(-224),0,0,0,224,288,288,224,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,240,0,0,240,0,0,0,(-187),0,(-240),(-240),0,240,5472,0,0,(-144),0,0,(-144),0,0,0,(-240),0,0,0,0,(-240),0,(-112),(-240),0,0,0,0,(-240),0,0,0,(-144),0,0,(-144),0,0,0,240,0,(-240),(-240),0,(-112),0,0,0,0,(-112),(-112),0,0,0],#[0,0,0,112,112,0,0,0,0,112,0,240,240,0,(-240),0,0,0,144,0,0,144,0,0,0,240,0,0,0,0,240,112,0,240,0,0,0,0,240,0,0,0,144,0,0,144,0,0,0,(-240),0,240,240,0,187,0,0,0,(-240),0,0,(-240),0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,147,275,147,384,512,549,0,(-56),19,147,19,256,384,421,384,(-183),0,0,0,0,0,384,0,0,0,0,0,0,0,256,384,0,0,0,0,0,0,10,138,(-429),0,0,0,0,0,138,266,0,0,0,0,0,0,11,139,0,(-466),(-429),0,0,(-192),0,0],#[0,64,192,64,301,429,466,0,(-139),(-11),64,0,173,301,338,301,(-266),0,0,0,0,0,301,0,0,0,0,0,0,0,173,301,(-266),0,0,0,0,0,0,55,(-512),(-128),0,0,0,0,55,183,0,(-256),(-128),0,0,(-128),(-19),56,0,(-549),(-512),(-275),(-147),(-275),(-118),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12320,12960,13160,14016,13280,15848,13496,16000,15168,16800,13352,24360,13280,17353,18461,19200,13280,21915,13496,22264,19934,16520,13024,38184,15280,16800,18181,23616,13376,54488,13568,22950,15712,14896,16600,52920,12320,15304,15576,26832,12320,29269,12320,19888,23368,14640,12320,56840,13496,21048,15400,20024,12320,27075,16200,28444,16000,15488,12320,69384,12320,15712,24557,22867],#[0,10285,3080,0,0,3080,10256,0,10311,0,(-5104),(-7360),(-7360),(-5104),0,10256,3080,(-5104),(-9248),(-11040),(-11040),(-9248),(-5104),0,0,(-7360),(-11040),(-12064),(-12064),(-11040),(-7360),0,0,(-7360),(-11040),(-12064),(-12064),(-11040),(-7360),0,3080,(-5104),(-9248),(-11040),(-11040),(-9248),(-5104),3080,0,109,(-5104),(-7360),(-7360),(-5104),75,10376,0,10376,3080,0,0,3080,10376,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s17,#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,6556818844977987454,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 9151032967831748478
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137594+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C0
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C0.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨12,3,11⟩,⟨16,1,0⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨6,3,8⟩,⟨1,1,0⟩),(10,⟨1,1,0⟩,⟨1,1,0⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨16,1,0⟩,⟨6,6,5⟩),(16,⟨5,1,95⟩,⟨5,5,(-466)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C0.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C0
theorem bound0:trueFirstRegionScore 0:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 0) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137594 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C1
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,47,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨s93,s85,s31⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,784,0,(-784),(-784),0,784,1808],#[(-6384),(-5600),(-4815),(-276),(-1568),(-784),0,0],#[0,784,1983,3007,4031,4816,5600,6384],#[0,784,1983,3007,4031,4816,5600,6384]],(-26),784,2^60⟩ ⟨donors6,true,#[#[2832,0,(-785),239,0,(-785),(-1809),(-2593)],#[4335,2832,0,1024,784,0,(-784),(-1808)],#[0,(-784),(-1024),0,(-784),(-1808),(-3311),(-6143)],#[23313,0,(-240),784,0,(-1024),(-3856),(-5359)]],(-28),(-6144),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,821,2869,1401,(-66),(-2114),(-4239),0],#[0,821,1642,(-1808),(-4162),(-6287),(-7755),(-5707)],#[0,2048,2869,1401,(-66),(-2114),(-4239),(-5707)],#[0,1390,2211,1401,(-66),(-1534),(-3582),(-6365)],#[0,2048,4096,4336,2211,163,(-4239),(-143)],#[0,2048,2869,2628,2211,163,(-4239),(-5707)]],(-44),(-16958),2^60⟩ ⟨donors8,true,#[#[(-580),0,888,821,821,1708,0,888],#[0,887,1774,2661,3548,2288,2728,3615],#[0,887,1774,2661,3548,1841,2728,3615],#[0,(-2048),(-1161),66,613,1500,(-207),680],#[0,887,1774,2661,3548,4436,2728,3615],#[0,887,1774,2661,3548,1841,2728,3615]],(-42),5182,2^60⟩
def donors9 : Donors := ⟨s51,s80,s6⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[(-2332),0,0,3976,3976,0,0,3976],#[(-6384),(-2408),0,0,0,0,13617,0],#[(-6384),(-6384),784,0,0,0,0,4337],#[(-6384),(-2408),0,0,0,0,0,0],#[(-6384),(-3976),0,0,0,0,0,2332],#[(-6384),(-6384),(-240),0,0,0,0,0]],(-35),(-18384),2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-49),768,2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,(-2048),0,(-2048),(-2048),14336,0,(-17852)],#[0,(-2048),0,0,0,2048,(-15804),(-17852)],#[0,2048,0,10684,20924,(-1468),(-7612),(-13756)]],(-18),(-17852),2^60⟩ ⟨donors10,true,#[#[0,2048,4096,(-4096),(-2048),4106,(-2048),0],#[0,(-4096),(-2048),(-4096),(-2048),0,(-8192),(-2038)],#[0,2048,0,2048,10684,(-4096),(-2048),(-4096)]],(-14),(-6144),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,1280,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,4096,0,0,0,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[1280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,2048,6144,0,0,0,0,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,6144,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,0,0,(-1604),(-3072),0,0,0],#[0,0,3072,3072,2096,629,0,0],#[0,0,3072,3072,3072,2443,976,0],#[0,0,3072,3072,3072,2443,976,0]],(-28),0,2^60⟩ ⟨donors14,true,#[#[1604,2048,3422,0,0,1374,0,3072],#[(-4447),(-3072),0,(-1375),0,0,(-3072),(-1697)],#[(-4447),(-1375),1697,(-1375),0,0,(-3072),0],#[(-4447),(-1375),1697,3072,0,0,(-3072),0]],(-28),(-7520),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,2048,0,(-4096),(-4096),0,0,0,2048,(-2048),0,0,0,0,(-4096),(-2628),3072,0,0,0,0,0,(-2628),0,(-4096),0,0,0,0,0,0,(-2628),(-4096),0,0,0,0,0,0,(-4096),784,0,0,0,0,0,0,0,0,784,0,0,0,0,(-4096),0,0,4096,0,(-4096),(-4096),(-4096),0,0],#[0,0,4096,4096,4096,0,(-4096),0,0,4096,0,0,0,0,(-784),(-4880),0,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,4096,2628,0,0,0,0,0,0,4096,(-1468),2628,0,0,0,0,0,0,0,4096,0,0,0,0,2048,(-2048),0,0,0,4096,4096,0,(-2048),0],0,0,0⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-9796),(-16521),(-12425),(-10070),(-8389),1611,5707],#[0,10000,14096,24095,26450,28132,32228,36324],#[0,10000,14096,18192,22288,23969,32228,36324]],(-28),42030,2^60⟩ ⟨donors16,true,#[#[0,(-4096),(-14983),(-16894),(-17781),(-28668),(-32764),(-43651)],#[0,(-4096),(-14983),(-16894),(-20990),(-31877),(-35973),(-46860)],#[0,(-4096),(-14983),(-6550),(-7438),(-31877),(-34953),(-46860)]],(-14),(-46860),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,0,0,0,0,0]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,0,0,0,0,0]],(-21),2048,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-30720),(-18432),(-12288),(-12288),(-18432),(-8192),0,(-36864),(-18432),(-6144),0,0,(-6144),(-6144),(-8192),(-30720),(-12288),0,6144,6144,0,0,0,(-30720),(-12288),0,6144,6144,5663,0,(-2048),(-36864),(-18432),(-6144),0,5663,5663,(-481),(-6145),(-49152),(-30720),(-18432),(-6625),(-481),(-481),(-6625),0,0,(-49152),(-31201),(-18913),(-12769),(-12769),(-18913),(-24577),0,(-37345),(-37345),(-37345),(-31201),(-31201),(-37345),0],#[0,(-24575),(-12287),(-6143),(-6143),(-11807),(-17951),0,(-47104),(-28672),(-16384),(-10240),(-10240),(-12288),26593,(-18432),(-40960),(-22528),(-10240),(-4096),(-4096),0,0,0,(-40960),(-22528),(-10240),(-4096),0,6144,6144,0,(-47104),(-28672),(-16384),(-10240),0,6144,6144,0,(-59392),(-40960),(-28672),(-16384),(-6144),0,0,0,0,(-59392),(-40960),(-28672),(-18432),(-12288),(-12288),(-18432),0,(-77824),(-59392),(-47104),5520,(-30720),(-30720),0],7,(-7),(-10752)⟩
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[2304,0,0,0,0,0,0,18432],#[2304,0,0,0,2304,0,0,18432],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,2048,2048,0,0,2048,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],(-4),0⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,8192,17972,26524,26524,21985,9697,0],#[(-31101),(-22549),(-8552),0,0,(-9116),(-21404),(-26524)],#[(-25297),(-15036),0,12288,12288,0,(-16181),(-20720)]],(-21),(-23761),2^60⟩ ⟨donors21,true,#[#[0,20380,23452,26524,26524,23452,5184,0],#[(-23452),(-20380),0,3072,3072,0,(-18268),(-28332)],#[(-22188),(-15904),0,12288,12288,0,(-18015),(-27068)]],(-21),(-22460),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,5700,3652,(-1468),(-1468),3652,3652,0,5700,580,0,0,0,0,(-1468),0,580,0,0,0,0,0,0,0,(-1468),0,0,0,0,0,0,0,(-2935),0,0,0,0,0,0,(-1468),0,0,0,0,0,0,0,0,0,(-1468),0,0,0,0,(-1468),3652,0,0,3652,(-1468),(-1468),3652,0,0],#[0,0,(-3652),1468,1468,(-3652),0,0,(-3652),1468,0,0,0,0,1468,0,(-3652),0,0,0,0,0,0,0,1468,0,0,0,0,0,0,2935,1468,0,0,0,0,0,0,1468,(-5120),0,0,0,0,0,0,0,0,1468,0,0,0,0,1468,(-5700),0,(-3652),(-3652),1468,1468,(-3652),(-5700),0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,(-18432),(-7168),0,(-11264),(-11264),0,0,0,(-7168),4096,0,0,0,(-11264),0,0,(-1024),(-7168),(-11264),(-11264),(-7168),(-1024),0,(-11264),0,(-11264),0,0,(-11264),0,0,(-11264),3072,(-11264),0,0,(-11264),0,(-11264),0,(-1024),(-7168),(-11264),(-11264),(-7168),0,0,0,(-7168),4096,0,0,0,(-11264),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,11264,0,0,0,(-4096),7168,0,94208,0,7168,11264,11264,7168,1024,0,11264,0,11264,0,0,11264,0,11264,0,0,11264,0,0,11264,0,11264,0,1024,7168,11264,11264,7168,1024,0,0,11264,0,0,0,(-4096),7168,0,0,0,94208,11264,0,7168,276897,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,(-10240),0,8772,8772,4676,14916,0,(-5564),(-15804),(-10240),0,0,(-5564),8772,0,(-1468),(-5564),0,0,0,0,(-5564),0,8772,0,0,0,0,0,0,10240,8772,0,0,0,0,0,0,0,0,(-5564),0,0,0,0,(-5564),0,0,13652,(-5564),0,0,(-5564),4676,14916,0,0,4676,0,8772,4676,0,0],#[0,0,(-4676),(-8772),0,(-4676),0,0,(-14916),(-4676),5564,0,0,5564,(-4676),31044,(-4676),5564,0,0,0,0,5564,0,0,0,0,0,0,0,0,(-8772),(-10240),0,0,0,0,0,0,(-8772),(-4676),5564,0,0,0,0,5564,0,0,(-4676),5564,0,0,10240,15804,5564,0,(-14916),0,(-8772),(-8772),0,10240,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,8192,6144,0,0,6144,6144,0,8192,2048,0,0,0,0,0,1468,2048,0,0,0,0,0,1468,0,(-1024),0,0,0,0,0,0,1468,(-2492),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,6144,0,0,6144,0,0],#[0,0,(-6144),0,0,(-6144),0,0,(-6144),0,0,0,0,0,0,0,(-6144),0,0,0,0,0,0,0,0,0,0,0,0,0,0,2492,(-1468),0,0,0,0,0,0,1024,(-7612),0,0,0,0,0,0,0,0,0,0,0,0,0,1024,(-8192),0,(-6144),(-6144),1024,1024,(-6144),(-8192),0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,63935,54719,27071,(-18432),9216,18432,0,76116,66900,45503,17855,(-27648),0,9216,0,66900,57684,30036,(-9793),(-55296),(-27648),0,0,39252,30036,2388,(-43692),(-82944),(-36864),(-9216),0,35700,26484,(-1164),(-47244),(-52124),(-6044),21604,30820,63348,54132,26484,(-1164),(-6044),21604,49252,0,0,63348,54132,26484,21604,49252,58468,67684,0,72564,63348,35700,30820,58468,67684,0],#[0,(-76900),(-49252),(-40036),(-44916),(-54132),(-81780),0,(-76900),48149,228612,337156,337941,225301,(-35700),(-81780),(-46080),229341,472269,610509,611293,462813,210669,0,28876,344029,616653,804045,800733,601053,319213,18056,33996,349149,621773,809165,799709,600029,318189,15564,(-18432),244941,487869,619965,610509,459981,207837,0,0,0,244396,346796,337341,216509,(-39252),(-85332),0,(-27648),0,51840,0,(-27648),(-73151),0],0,0,(-9216)⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-8849),(-1441),0,0,(-4817),(-10961),0,(-3498),(-2705),0,0,0,0,(-4983),(-11127),(-6144),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,910,0,0,0,0,0,0,0,0,910,0,0,0,0,0,(-5888),0,2255,(-1441),0,0,(-1441),0,0],#[0,0,1441,0,0,1441,(-2255),0,5888,0,0,0,0,0,0,(-7054),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4983,0,0,0,0,0,0,0,0,4983,0,0,0,0,2705,3498,0,10961,4817,0,0,2705,8849,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,(-28672),(-14336),(-14336),0,(-14336),0,0,0,(-14336),0,(-11264),(-11264),0,14336,0,0,0,(-9216),(-1024),(-1024),(-9216),0,0,(-14336),(-11264),(-1024),0,0,(-1024),(-11264),(-14336),(-15804),(-11264),(-1024),0,0,(-1024),(-11264),(-14336),0,0,(-9216),(-1024),(-1024),(-9216),3072,0,0,(-14336),0,(-11264),(-11264),0,(-11264),0,0,0,0,(-14336),(-14336),0,0,0],#[0,0,0,14336,14336,0,0,0,0,11264,0,11264,11264,0,14336,0,56320,(-3072),9216,1024,1024,9216,0,0,14336,11264,1024,0,0,1024,11264,15804,14336,11264,1024,0,0,1024,11264,14336,0,0,9216,1024,1024,9216,0,0,0,(-14336),0,11264,11264,0,14336,0,0,0,14336,0,14336,14336,214433,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,(-21504),(-15360),0,0,(-15360),0,0,0,(-6144),0,(-15360),(-15360),0,(-11024),0,0,0,(-9216),0,0,(-9216),0,0,0,(-15360),0,0,0,0,(-15360),(-6144),0,(-15360),0,0,0,0,(-15360),(-6144),0,0,(-9216),0,0,(-9216),0,0,0,(-6144),0,(-15360),(-15360),0,(-8192),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,8192,0,15360,15360,0,6144,0,44032,0,9216,0,0,9216,0,0,6144,15360,0,0,0,0,15360,0,6144,15360,0,0,0,0,15360,0,42564,0,9216,0,0,9216,0,0,0,11024,0,15360,15360,0,6144,0,0,0,15360,0,0,15360,193953,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,(-2595),5597,0,14233,22425,25329,0,(-16384),(-8192),0,0,6041,14233,17137,24490,(-24576),(-8192),0,0,0,0,24490,0,(-1364),0,0,0,0,0,16298,24490,(-2251),0,0,0,0,0,5597,13789,(-35096),0,0,0,0,0,13789,0,0,0,0,0,0,0,5597,13789,0,(-26904),(-25020),0,0,(-8192),0,0],#[0,0,8192,0,16828,25020,26904,0,(-13789),0,0,0,8636,16828,18712,26904,(-21981),0,0,0,0,2328,26904,0,0,0,0,0,0,0,18712,26904,0,0,0,0,0,0,8192,16384,(-32682),0,0,0,0,0,16384,0,0,0,0,0,0,0,8192,16384,0,(-25329),(-22425),0,0,(-5597),7249,0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[787456,828416,841216,896000,848896,1013248,862720,1024822,969728,1073152,853504,1559040,848896,1113600,1186304,1214568,848896,1389600,862720,1662976,1280924,1060932,832512,2443776,981572,1075200,1236069,1508448,858112,3487232,867328,1457733,1004544,952320,1062400,3386880,787456,978432,995840,1690360,787456,1864552,787456,1268668,1495040,935936,787456,3637760,862720,1341884,995840,1281024,787456,1639837,1036800,1822985,1024000,987136,787456,4440576,787456,1004544,1548560,1460328],#[0,658192,197632,0,0,197632,656080,0,662168,2048,(-325632),(-470016),(-470016),(-325632),0,657288,197632,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),0,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),1468,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),0,196165,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),0,0,4880,(-325632),(-470016),(-470016),(-325632),0,662529,0,669295,197632,0,0,197632,667041,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s18,s0⟩
def freeChairs : Nat := 9150892230343393150
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137611+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C1
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C1.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨6,3,2800⟩,⟨12,3,(-2048)⟩),(8,⟨20,4,(-1885)⟩,⟨20,2,821⟩),(9,⟨7,1,912⟩,⟨1,1,0⟩),(10,⟨6,1,(-2634)⟩,⟨5,5,(-4096)⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨12,1,0⟩,⟨6,6,1375⟩),(16,⟨7,7,36324⟩,⟨5,5,(-31877)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C1.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C1
theorem bound1:trueFirstRegionScore 1:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 1) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137611 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C2
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨s93,s85,s31⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,16,0,(-16),(-16),0,16,32],#[(-16),0,16,16,0,(-16),0,16],#[(-32),(-16),0,16,32,32,16,0],#[(-32),(-16),0,16,32,32,16,0]],(-26),(-32),2^60⟩ ⟨donors6,true,#[#[64,16,0,0,16,0,(-16),(-32)],#[64,280,0,16,16,0,(-16),(-32)],#[0,(-16),0,0,(-16),(-32),(-48),(-96)],#[0,(-16),0,0,(-16),(-32),(-80),(-96)]],(-28),(-96),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,56,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s51,s80,s6⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[8,0,0,0,0,0,0,0],#[0,0,0,0,0,(-8),(-8),(-8)],#[0,0,0,0,0,0,(-8),(-8)],#[0,0,0,0,0,0,0,(-8)],#[0,0,0,0,0,0,0,(-8)],#[0,0,0,0,0,0,0,(-8)]],(-35),(-4),2^60⟩ ⟨donors9,true,#[#[0,0,0,112,0,0,0,40],#[0,0,0,0,0,0,296,0],#[(-40),(-40),0,0,80,0,72,0],#[(-40),(-40),0,0,0,0,0,0],#[12,(-40),0,0,0,0,(-40),(-40)],#[(-40),(-40),0,0,0,0,0,0]],(-49),(-108),2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,24,(-8),0,0,(-24),24,0],#[0,(-32),0,(-24),(-24),(-16),(-48),0],#[(-8),24,0,0,8,0,0,(-32)]],(-14),(-32),2^60⟩ ⟨donors10,true,#[#[0,(-32),8,0,0,8,(-24),(-32)],#[0,0,0,0,32,0,0,(-40)],#[(-8),208,0,0,32,0,(-8),(-40)]],(-24),(-40),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,(-20),(-20),(-20),(-20),0,0],#[0,0,0,0,0,144,0,0],#[20,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),0,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[2064,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,192,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[24,0,(-16),(-32),(-32),16,0,(-16)],#[0,(-16),32,32,16,0,(-16),(-40)],#[0,(-16),32,32,16,0,(-16),(-40)],#[0,(-16),32,32,16,0,(-16),(-40)]],(-28),(-56),2^60⟩ ⟨donors14,true,#[#[(-32),0,32,(-24),(-24),8,0,32],#[(-88),(-56),(-24),(-32),0,0,(-48),(-16)],#[(-88),(-56),(-24),(-32),0,0,(-48),(-16)],#[(-88),(-56),(-24),(-32),0,0,(-48),(-16)]],(-28),(-160),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,48,(-64),(-64),(-64),0,0,0,(-64),0,0,0,0,(-64),1408,0,0,0,0,0,0,0,0,(-64),0,0,0,0,0,0,(-64),(-64),0,0,0,0,0,0,(-64),(-64),0,0,0,0,0,0,(-40),0,(-32),0,0,0,0,(-64),0,0,32,0,(-64),(-64),0,0,0],#[0,0,0,64,64,0,(-32),0,0,64,0,0,0,0,32,0,40,0,0,0,0,0,0,0,64,0,0,0,0,0,0,64,64,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,64,0,0,0,0,64,0,0,0,0,64,64,0,0,0],0,0,0⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[(-160),48,0,(-16),(-16),0,192,256],#[0,208,256,448,512,528,720,784],#[0,192,256,448,512,528,720,784]],(-28),1040,2^60⟩ ⟨donors16,true,#[#[208,144,0,(-64),(-64),(-208),0,(-144)],#[0,(-64),(-208),(-272),(-336),(-480),(-544),(-688)],#[0,(-64),(-208),(-272),(-336),(-480),(-544),(-688)]],(-14),(-480),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,0,128,0,0,32]],(-21),32,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,128,0,0,0,0]],(-21),32,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-296),(-104),0,0,(-104),(-120),0,0,0,88,184,184,88,0,128,(-200),0,184,280,280,224,128,0,0,0,184,280,320,320,224,224,0,0,88,224,320,320,224,128,(-160),0,0,128,224,224,128,(-64),0,0,0,0,32,32,0,240,0,(-104),0,0,0,(-128),(-96),0],#[0,0,(-152),(-56),(-56),0,(-344),0,(-824),0,0,0,0,0,0,(-304),(-112),0,0,0,0,0,(-16),0,0,0,0,0,96,96,80,(-16),0,0,0,0,96,96,80,(-16),(-84),0,0,0,0,0,(-16),(-80),0,0,0,0,0,0,0,0,0,(-968),0,0,0,0,(-496),0],7,(-7),0⟩
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,32,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-10)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,176,288,368,368,320,128,0],#[(-400),(-288),(-96),0,0,(-80),(-272),(-368)],#[(-1120),(-1024),(-664),0,0,(-848),(-1040),(-1088)]],(-21),(-1096),2^60⟩ ⟨donors21,true,#[#[0,80,320,368,368,320,192,0],#[(-384),(-288),(-96),0,0,(-64),(-256),(-368)],#[(-448),(-352),(-160),0,0,(-192),(-384),(-432)]],(-21),(-424),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,(-80),0,(-80),(-80),(-80),0,0,0,(-80),0,0,0,0,(-80),2352,0,0,0,0,0,0,0,0,(-80),0,0,0,0,0,0,(-80),(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,0,0,0,0,(-80),0,0,0,0,(-80),0,0,0,0,(-80),(-80),0,0,0],#[0,0,0,80,80,0,0,0,0,80,0,0,0,0,80,0,0,0,0,0,0,0,0,0,80,0,0,0,0,0,0,80,80,0,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,80,0,0,0,0,80,0,0,0,0,80,80,0,80,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,(-176),0,0,0,0,0,0,(-112),0,0,0,0,(-176),0,0,64,(-112),(-176),(-176),(-112),0,0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,0,0,(-16),(-112),(-176),(-176),(-112),0,0,0,0,(-16),0,0,0,(-176),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1472,0,0,0,176,0,0,0,16,0,0,0,0,112,176,176,112,16,0,0,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,0,112,176,176,112,(-64),0,0,176,0,0,0,0,112,0,0,0,0,0,0,176,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,32,(-128),32,752,(-128),0,(-160),0,(-128),0,0,(-128),32,0,0,(-128),0,0,0,0,(-128),0,96,0,0,0,0,0,0,96,0,0,0,0,0,0,0,96,0,(-128),0,0,0,0,(-128),32,0,32,(-128),0,0,(-128),32,0,0,192,0,96,96,32,0,0],#[0,0,(-32),(-96),(-96),(-32),(-192),0,0,(-32),128,0,0,128,(-32),0,(-32),128,0,0,0,0,128,0,(-96),0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),(-32),128,0,0,0,0,128,0,0,(-32),128,0,0,128,0,160,0,128,0,(-32),128,(-32),0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,(-96),0,(-96),(-96),(-96),0,0,0,(-96),0,0,0,0,(-96),2240,0,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,(-96),(-96),0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,48,0,0,0,0,(-96),0,0,144,0,(-96),(-96),0,0,0],#[0,0,0,96,96,0,(-144),0,0,96,0,0,0,0,(-48),0,0,0,0,0,0,0,0,0,96,0,0,0,0,0,0,96,96,0,0,0,0,0,0,96,0,0,0,0,0,0,0,0,0,96,0,0,0,0,96,0,0,0,0,96,96,0,96,0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,256,112,72,(-8),(-288),0,0,0,112,0,0,0,0,0,0,(-144),0,0,0,0,0,0,0,112,0,0,0,0,0,0,72,112,0,0,0,0,0,0,72,256,112,0,0,0,0,0,(-60),0,264,120,0,0,0,8,84,0,408,0,80,0,(-144),0,0],#[0,0,144,0,(-80),0,(-408),0,(-84),(-8),0,0,0,0,(-256),(-400),60,0,0,0,0,0,0,0,(-72),0,0,0,0,0,0,(-112),(-72),0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,0,0,144,0,0,0,(-112),0,0,144,0,144,(-72),0,(-256),0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-64),8,0,0,(-16),(-64),0,(-16),0,0,0,0,0,0,(-96),40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,0,72,0,0,0,0,0,(-48),0,0,0,0,0,24,0,0],#[0,0,(-24),0,0,(-96),0,0,48,0,0,0,0,0,(-72),(-168),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-40),0,0,0,0,0,0,0,16,0,64,0,0,0,(-8),64,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,2800,0,0,0,0,224,48,48,224,224,0,0,224,80,0,0,80,224,0,224,48,0,0,0,0,48,0,0,48,0,0,0,0,48,0,0,224,80,0,0,80,224,0,0,0,224,48,48,224,0,0,0,0,0,224,0,0,0,0],#[0,0,0,0,(-224),656,0,0,0,0,(-224),(-48),(-48),(-224),0,0,0,(-224),(-80),0,0,(-80),(-224),0,0,(-48),0,0,0,0,(-48),0,0,(-48),0,0,0,0,(-48),(-224),0,(-224),(-80),0,0,(-80),(-224),0,0,(-224),(-224),(-48),(-48),(-224),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,(-96),144,144,2400,0,0,0,48,144,(-96),(-96),144,(-96),0,(-96),144,0,0,0,0,144,0,144,(-96),0,0,0,0,(-96),144,48,(-96),0,0,0,0,(-96),144,0,144,0,0,0,0,144,0,0,240,144,(-96),(-96),144,48,0,0,0,0,48,144,0,0,0],#[0,0,0,(-144),(-48),544,0,0,0,(-48),(-144),96,96,(-144),(-240),0,0,(-144),0,0,0,0,(-144),0,(-144),96,0,0,0,0,96,(-48),(-144),96,0,0,0,0,96,(-144),0,(-144),0,0,0,0,(-144),96,0,96,(-144),96,96,(-144),(-48),0,0,0,0,(-144),(-144),96,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,200,328,200,120,504,632,0,0,72,200,72,0,376,504,424,(-136),0,0,0,0,40,424,0,0,0,0,0,0,0,296,424,0,0,0,0,0,0,24,152,(-408),0,0,0,0,0,152,280,0,0,0,0,0,0,24,152,0,(-488),0,0,0,(-184),0,0],#[0,56,184,56,0,360,488,0,(-152),(-24),56,0,0,232,360,280,(-280),(-128),0,0,0,0,280,0,0,0,0,0,0,0,152,280,(-40),0,0,0,0,0,0,8,(-552),0,0,0,0,0,8,136,0,(-296),(-128),0,0,(-128),(-72),8,0,(-632),0,(-120),(-200),(-328),(-200),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12304,12944,13144,14000,13264,15848,13480,16000,15152,16800,13316,24360,13264,17400,18536,19392,13264,22080,13480,25984,19968,16520,13008,38184,15296,16704,18472,23576,13632,54488,13696,23016,15696,14880,16600,52920,12304,15288,15560,26872,12304,29120,12304,19880,23360,14624,12304,56840,13480,21000,15560,20112,12304,26336,16200,28376,16000,15200,12304,69384,12304,15552,23368,22872],#[0,10344,3088,0,0,3088,10352,0,10344,0,(-5088),(-7344),(-7344),(-5088),0,10400,3088,(-5088),(-9232),(-11024),(-11024),(-9232),(-5088),0,0,(-7344),(-11024),(-12048),(-12048),(-11024),(-7344),0,0,(-7344),(-11024),(-12048),(-12048),(-11024),(-7344),0,3088,(-5088),(-9232),(-11024),(-11024),(-9232),(-5088),3088,0,144,(-5088),(-7344),(-7344),(-5088),0,10384,0,10368,0,0,0,3088,10376,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s18,#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,8826773794661072764,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 8862802591680036734
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137612+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C2
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C2.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨7,7,32⟩,⟨12,3,(-32)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨7,7,(-8)⟩,⟨6,3,20⟩),(10,⟨9,3,(-16)⟩,⟨12,1,0⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨16,1,0⟩,⟨6,3,20⟩),(16,⟨5,5,528⟩,⟨5,1,(-96)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C2.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C2
theorem bound2:trueFirstRegionScore 2:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 2) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137612 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C3
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,53,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41],s88,s46⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,32,(-16),0,0,(-16),32,48],#[0,32,16,0,16,0,48,64],#[(-48),(-64),(-16),0,16,0,0,(-16)]],(-26),(-16),2^60⟩ ⟨donors6,true,#[#[48,0,(-48),0,0,(-48),(-32),(-48)],#[0,16,0,0,16,0,(-48),(-96)],#[0,16,0,0,16,0,(-48),(-96)]],(-26),(-128),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,8]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s83,#[35,53],s20⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[136,0,0,64,16,0,0,24],#[0,0,16,16,0,(-136),44,68],#[0,0,24,0,0,0,(-136),(-112)],#[0,0,0,136,96,0,(-16),(-136)],#[0,(-40),112,96,96,0,(-40),(-136)]],(-35),(-300),2^60⟩ ⟨donors9,true,#[#[96,0,0,56,56,0,0,(-56)],#[0,0,56,56,0,0,(-56),(-152)],#[0,(-48),0,0,0,(-96),(-152),0],#[0,(-56),0,0,0,(-56),(-152),(-104)],#[0,0,0,0,0,(-56),(-152),(-96)]],(-47),(-444),2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,32,(-32),0,32,32,0],#[32,(-32),0,32,32,0,0,0],#[(-32),(-32),0,32,0,0,0,(-32)]],(-14),(-32),2^60⟩ ⟨donors10,true,#[#[0,0,(-32),0,0,32,0,0],#[0,32,0,0,0,(-32),(-32),(-64)],#[(-32),0,0,32,0,0,(-32),120]],(-24),(-64),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,0],#[0,48,0,0,0,0,0,0],#[20,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,64,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[20,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,64,0,0]],(-35),20,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[48,0,48,0,0,48,0,(-48)],#[0,(-48),0,0,(-48),0,(-48),(-96)],#[0,(-48),0,0,(-48),0,(-48),(-96)],#[0,(-48),0,0,(-48),0,(-48),(-96)]],(-28),(-144),2^60⟩ ⟨donors14,true,#[#[0,0,0,(-48),(-48),0,0,0],#[0,0,48,48,48,48,0,0],#[0,0,48,48,48,48,0,0],#[0,0,1008,48,48,48,0,0]],(-28),0,2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,112,0,0,112,1464,0,1392,0,832,1504,1504,832,0,1304,112,832,2592,3776,3776,2592,832,0,0,1504,3776,5728,5728,3776,1504,0,0,1504,3776,5728,5728,3776,1504,0,112,832,2592,3776,3776,2592,832,264,0,48,832,1504,1504,832,64,1336,0,1264,0,0,0,112,0,0],#[0,0,(-64),0,496,(-8),96,0,(-128),0,2672,4016,4016,2728,648,(-112),(-64),2728,0,0,0,0,2824,0,0,3936,0,0,0,0,0,464,400,0,0,0,0,0,4072,504,(-64),2728,0,0,0,0,0,192,0,0,2688,4032,0,2744,728,(-64),0,(-64),0,632,632,128,(-64),0],0,0,0⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[(-144),(-48),0,(-16),(-16),0,96,176],#[(-224),(-128),(-48),(-16),0,0,16,96],#[(-272),(-176),(-96),(-32),440,0,0,48]],(-28),(-16),2^60⟩ ⟨donors16,true,#[#[192,128,64,0,0,(-64),(-128),(-192)],#[0,(-64),(-128),(-192),(-256),(-320),(-384),(-448)],#[0,(-64),(-128),(-192),(-256),(-320),(-384),(-448)]],(-14),(-256),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,160,0,0,0,32]],(-21),32,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,160,0,0,0,32]],(-21),32,2^60⟩
def bank18 : Tariff := .one ⟨#[35,53],0,(-12)⟩ 17
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-10)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,232,424,472,472,424,80,0],#[0,48,1424,2672,2704,1408,16,(-184)],#[(-280),(-232),0,192,192,0,(-200),(-464)]],(-21),32,2^60⟩ ⟨donors21,true,#[#[0,240,384,472,472,424,240,0],#[(-480),(-392),(-152),0,0,(-184),(-424),(-472)],#[(-480),(-280),(-88),0,0,(-56),(-248),(-472)]],(-21),(-456),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,80,0,0,(-80),0,0,0,(-48),0,496,496,0,(-48),0,0,(-80),0,0,0,0,0,0,0,0,0,0,0,0,80,0,0,80,0,0,0,0,80,0,(-80),0,0,0,0,0,0,80,0,48,80,0,80,0,0,0,0,0,0,0,0,80,0,0],#[0,0,(-80),0,0,(-80),0,0,0,0,0,(-80),0,(-80),(-48),0,(-80),0,0,0,0,0,0,0,0,(-80),0,0,0,0,(-80),0,0,(-80),0,0,0,0,0,0,(-80),0,0,0,0,0,80,0,0,48,0,(-80),(-80),0,64,0,0,0,0,0,0,(-80),0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-112),(-176),(-176),(-176),0,0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),(-176),(-176),(-112),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,176,176,176,0,0,0,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,0,176,176,176,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,112,208,160,0,0,0,0,112,(-48),80,0,(-48),0,(-48),112,(-48),0,0,0,112,(-48),0,208,80,0,0,0,0,0,160,160,80,0,0,0,0,80,208,0,(-48),0,0,0,112,(-48),112,0,(-160),(-48),80,48,(-48),0,0,0,0,0,208,208,112,0,0],#[0,0,(-112),(-208),(-208),(-112),0,0,0,0,48,(-48),(-80),48,160,0,(-112),48,(-112),0,0,0,48,0,(-208),(-80),0,0,0,0,(-80),(-160),(-160),0,0,0,0,0,(-80),(-208),(-112),48,(-112),0,0,0,48,(-112),0,0,48,0,(-80),48,(-112),0,0,0,0,(-160),(-208),(-112),0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,(-240),(-336),(-336),0,0,0,0,(-336),(-192),(-96),(-96),(-192),(-336),0,0,(-80),(-96),0,0,(-96),(-192),0,(-336),(-96),0,0,0,0,0,(-336),(-336),0,0,0,0,0,0,(-336),0,(-192),(-96),0,0,(-96),(-192),0,0,(-288),(-80),0,0,(-192),(-288),0,0,0,0,(-336),(-336),0,0,0],#[0,0,0,96,96,0,(-48),0,(-48),48,(-48),0,0,(-48),48,(-48),0,(-48),(-144),(-240),(-240),(-144),(-48),0,96,0,(-240),(-240),(-240),(-240),0,96,96,0,(-240),(-240),(-240),(-240),0,96,0,0,(-96),(-240),(-240),(-96),0,0,0,96,0,0,0,0,96,0,0,0,0,96,96,0,0,0],0,0,(-240)⟩
def bank27 : Tariff := .one ⟨#[53],(-7),(-5)⟩ 26
def bank28 : Tariff := .two ⟨27,55,#[],#[0,0,272,368,352,256,272,0,248,344,368,272,256,160,256,160,152,248,272,176,0,64,160,0,0,96,0,0,0,0,0,0,0,0,0,0,0,0,96,0,328,96,0,0,0,0,0,96,0,192,96,0,0,0,96,192,0,168,0,(-96),0,96,0,0],#[0,0,(-96),0,96,0,(-168),0,(-192),(-96),0,0,0,(-96),(-192),(-288),(-96),0,0,0,0,0,0,0,0,(-96),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-192),(-96),0,(-256),4320,0,0,(-368),(-344),(-248),0,(-272),0,(-352),(-368),(-272),(-368),0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,128,0,0,128,0,0,0,128,32,0,0,32,128,0,0,0,0,0,0,160,0,0,0,0,0,0,0,0,0,0,0,128,32,0,160,32,128,0,0,0,128,0,0,128,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-128),0,0,(-128),0,0,0,(-128),(-32),(-160),0,(-32),(-128),0,0,0,0,0,0,0,0,0,0,0,(-160),0,0,0,0,0,0,(-128),(-32),0,0,(-32),(-128),0,0,0,(-128),0,0,(-128),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,112,112,0,0,0,0,48,240,48,48,240,64,0,0,240,0,0,0,144,240,0,112,48,0,0,0,240,48,112,112,48,0,0,0,0,48,112,0,240,144,0,0,0,240,0,0,112,240,48,48,240,112,0,0,0,0,112,112,0,0,0],#[0,0,0,(-112),(-112),0,0,0,0,(-112),(-240),(-48),(-48),(-240),(-112),0,0,(-240),0,0,0,(-144),(-240),0,(-112),(-48),0,0,0,0,(-48),(-112),(-112),(-48),(-240),0,0,0,(-48),(-112),0,(-240),(-144),0,0,0,(-240),0,0,(-64),(-240),(-48),(-48),(-240),(-48),0,0,0,0,(-112),(-112),0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,0,224,352,224,416,544,0,64,192,96,224,96,288,416,424,(-80),48,0,0,0,40,424,0,0,(-128),0,0,0,0,312,440,368,(-128),0,0,0,0,184,312,(-128),(-256),0,0,0,0,312,472,0,(-128),0,(-128),0,0,184,312,0,(-224),0,(-224),(-32),96,0,0],#[0,0,(-96),464,528,96,224,0,(-256),(-128),0,0,128,0,128,0,(-440),(-128),0,0,0,128,256,0,(-312),0,0,0,0,0,128,0,(-440),(-128),0,0,0,0,128,0,(-552),0,0,0,0,0,0,96,0,0,(-168),0,0,0,(-176),(-48),0,(-544),0,(-224),(-352),(-224),(-320),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12384,13024,13224,14080,13344,15848,13560,16000,15184,16800,13416,24360,13344,17400,18600,19376,13344,21256,13560,25984,20072,16600,13088,38184,15408,16464,17904,23920,13664,54488,13920,22768,15728,14912,16600,52920,12384,15320,15592,27016,12384,29392,12384,19800,23296,14704,12384,56840,13560,20896,15592,20112,12384,37592,16200,28216,16000,15328,12384,69384,12384,15488,24152,22400],#[0,0,3088,0,0,3088,10392,0,10320,0,(-5120),(-7424),(-7424),(-5120),0,10232,3088,(-5120),(-9312),(-11104),(-11104),(-9312),(-5120),0,0,(-7424),(-11104),(-12128),(-12128),(-11104),(-7424),0,0,(-7424),(-11104),(-12128),(-12128),(-11104),(-7424),0,3088,(-5120),(-9312),(-11104),(-11104),(-9312),(-5120),3240,0,48,(-5120),(-7424),(-7424),(-5120),64,10264,0,10192,0,0,0,3088,10096,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s15,s0⟩
def freeChairs : Nat := 8862802591680036732
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137605+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C3
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C3.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨6,1,8⟩,⟨10,5,(-32)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨7,7,(-136)⟩,⟨12,1,(-8)⟩),(10,⟨7,1,0⟩,⟨6,1,0⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨6,1,(-8)⟩,⟨6,1,0⟩),(16,⟨7,7,320⟩,⟨1,1,(-64)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C3.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C3
theorem bound3:trueFirstRegionScore 3:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 3) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137605 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C4
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,53,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,58,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41],s88,s46⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,(-1024),(-2048),(-3072),(-3072),(-2048),(-1024),0],#[(-3072),(-2048),(-1024),0,0,0,0,0],#[0,1024,2048,3072,3072,2048,1024,0]],(-14),(-3072),2^60⟩ ⟨donors6,true,#[#[6144,1024,0,3072,1024,0,0,0],#[8192,5120,0,0,1024,0,0,8192],#[0,(-1024),0,0,(-1024),(-2048),(-5120),(-10240)]],(-14),0,2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,19456,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,27989,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s83,#[35,53],s20⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[0,0,0,4096,4096,0,0,2048],#[(-6144),35499,(-2048),(-2048),0,0,0,2048],#[768,(-4096),0,0,0,2048,2048,2048],#[(-4096),0,0,33792,2048,2048,2048,0],#[(-2048),0,2048,2048,4096,4096,60757,0]],(-23),(-9472),2^60⟩ ⟨donors9,true,#[#[3072,0,0,0,0,0,0,11605],#[3072,3072,0,0,0,0,11605,11605],#[(-8533),(-11605),(-6144),0,0,0,0,0],#[0,0,0,6144,11605,13653,11605,11605],#[(-11605),(-11605),(-5461),43008,0,0,0,2048]],(-35),(-10837),2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,2048,0,0,2048,2048,0],#[0,(-2048),0,0,0,(-2048),0,0],#[(-2048),0,0,15360,21504,0,13653,(-2048)]],(-14),(-2048),2^60⟩ ⟨donors10,true,#[#[0,(-1707),341,0,0,2048,0,0],#[3413,1706,0,(-342),1706,0,0,(-2048)],#[(-2048),0,0,21504,13312,0,1707,(-2048)]],(-24),(-2049),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,1280,0,0,0,0,1280,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,341,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,4096,0,0,0,0,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1365,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1365,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-3072),0,(-5120),(-5120),0,(-1024),2048],#[(-4096),(-1024),0,47787,48128,0,1024,(-2048)],#[(-7168),(-4096),(-3072),0,0,(-2048),(-2048),(-5120)],#[(-7168),(-4096),(-3072),0,0,(-2048),(-2048),(-5120)]],(-28),(-14336),2^60⟩ ⟨donors14,true,#[#[(-1707),341,0,(-3072),(-3072),0,2048,4096],#[(-6827),(-7168),(-4096),(-2048),0,0,(-3072),(-1024)],#[(-9216),(-7168),(-4096),(-2048),0,0,(-3072),(-1024)],#[(-3413),(-7168),(-4096),(-2048),0,0,(-3072),(-1024)]],(-28),(-15360),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,80896,7168,0,0,7168,86699,0,77483,2048,53248,96256,96256,53248,0,123563,7168,53248,165888,241664,241664,165888,53248,0,0,96256,241664,366592,366592,241664,96256,0,0,96256,241664,366592,366592,241664,96256,0,7168,53248,165888,241664,241664,165888,53248,7168,0,342,53248,96256,96256,53248,2048,0,0,83286,0,0,0,7168,(-1365),0],#[0,0,(-4096),41984,36523,(-5461),(-5803),0,(-7509),(-3413),(-7509),0,257707,169643,32427,26965,(-5461),0,0,0,0,0,171691,0,(-1365),0,0,0,0,0,223915,(-1365),41984,267264,0,0,0,0,0,30379,(-5461),181248,379904,0,0,0,169643,(-5461),0,42325,181248,0,255659,167595,32427,0,0,(-5461),0,37888,32427,(-5461),(-7509),0],0,0,(-1365)⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[(-15701),(-11605),(-7509),0,0,1024,4438,8534],#[0,4096,8192,12288,15701,16725,20821,24576],#[0,4096,7851,11947,15360,16384,20480,24576]],(-28),33109,2^60⟩ ⟨donors16,true,#[#[8533,4437,4096,0,0,1024,(-3072),(-7168)],#[0,(-4096),(-8192),15019,23211,(-16725),(-20821),(-24917)],#[0,(-4096),(-8192),(-12288),(-12629),(-16725),(-20821),(-24917)]],(-14),(-16384),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,0,10240,0,0,2048]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,10240,0,0,0,2048]],(-21),2048,2^60⟩
def bank18 : Tariff := .one ⟨#[35,53],12,0⟩ 17
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,6144,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-10)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,15360,27648,30720,30720,18773,13653,0],#[0,3072,106837,31061,170325,18773,13653,341],#[(-31061),(-15360),18774,0,0,(-12288),(-18773),(-30720)]],(-21),1536,2^60⟩ ⟨donors21,true,#[#[(-27648),(-10240),0,0,0,0,(-12288),(-27648)],#[(-43008),(-33451),0,141312,0,60416,(-27648),(-27648)],#[(-43008),(-21845),(-9557),0,0,(-12288),(-27648),(-27648)]],(-21),(-69120),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,5120,0,0,(-5120),0,0,0,2048,0,0,5120,0,0,0,5120,0,(-5120),0,0,0,0,0,0,5120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,5120,0,0,0,5120,0,0,0,0,0,0,0,0,0,5120,0,0],#[0,0,(-5120),0,0,(-5120),0,0,0,0,0,0,(-5120),0,0,0,(-5120),0,0,0,0,0,(-5120),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5120),0,(-5120),0,0,0,0,5120,0,(-5120),0,0,0,(-5120),0,0,(-2048),0,0,0,0,0,0,(-5120),0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-11264),(-11264),(-11264),(-7168),0,0,0,0,(-11264),0,0,(-11264),0,0,0,0,(-11264),0,0,(-11264),0,0,0,0,(-7168),(-11264),(-11264),(-11264),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11264,11264,11264,7168,0,0,0,0,11264,0,0,11264,0,0,0,0,11264,0,0,11264,0,0,0,0,7168,11264,11264,11264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,10240,8192,16384,6144,0,0,0,10240,0,(-2048),8192,0,10240,0,10240,0,10240,0,0,0,0,0,16384,6144,0,0,0,0,6144,16384,10240,0,0,0,0,0,6144,16384,0,0,0,0,0,10240,0,10240,0,10240,0,(-2048),6144,0,0,0,0,0,0,8192,16384,10240,0,0],#[0,0,(-10240),(-16384),(-8192),(-10240),0,0,0,0,101376,(-6144),2048,0,(-10240),0,(-10240),0,(-10240),0,0,0,0,0,(-16384),(-6144),0,0,0,0,149845,(-10240),(-16384),(-6144),0,0,0,0,(-6144),(-16384),(-10240),0,0,0,0,(-10240),0,(-10240),0,(-10240),0,(-8192),2048,0,(-10240),0,0,0,0,(-16384),(-8192),(-10240),0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,6144,0,0,(-6144),0,0,0,2048,0,0,6144,0,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,(-6144),(-5803),0,0,0,0,3072,6144,0,341,0,40960,40960,0,(-3072),0,0,0,0,0,0,6144,0,0],#[0,0,(-6144),0,0,(-6144),0,0,0,3072,0,(-6144),(-6144),0,(-341),0,(-6144),(-3072),0,0,0,0,5803,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,0,(-6144),82944,0,0,0,0,81579,(-6144),0,0,0,(-6144),0,0,(-2048),0,0,0,0,0,0,(-6144),0,0],0,0,0⟩
def bank27 : Tariff := .one ⟨#[53],5,7⟩ 26
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-2048),11264,6144,45056,(-6144),(-341),0,(-8875),0,6144,0,(-6144),0,45056,(-341),(-2731),3413,0,0,0,0,0,0,0,0,0,0,0,0,0,(-5803),(-6144),0,0,0,0,0,0,(-6144),(-7851),(-1707),0,0,0,0,(-2048),4096,0,47445,6144,0,0,(-6144),4096,0,0,(-1707),0,(-6144),(-6144),(-6144),0,0],#[0,0,6144,6144,6144,0,1707,0,(-10240),0,6144,0,0,(-6144),(-4437),33451,0,2048,0,0,0,0,1707,0,6144,0,0,0,0,0,0,6144,5803,0,0,0,0,0,0,0,0,0,0,0,0,0,(-3413),2731,0,(-5803),0,6144,0,(-6144),2731,0,0,341,0,0,(-6144),(-4096),2048,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,2048,0,0,(-6144),8192,0,0,0,0,0,0,0,0,0,0,0,10240,0,0,0,0,0,0,8192,2048,10240,0,2048,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-8192),0,0,(-8192),0,0,0,(-8192),(-2048),0,(-10240),(-2048),(-8192),0,0,0,0,0,0,(-10240),0,0,0,0,0,0,0,0,0,0,0,(-8192),6144,0,0,(-2048),(-8192),0,0,0,(-8192),0,0,(-8192),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,0,0,0,0,0,0,0,8192,(-4096),(-4096),8192,0,0,0,8192,(-7168),0,11264,2048,8192,0,0,(-4096),0,0,0,0,(-4096),0,0,(-4096),0,0,0,0,(-4096),0,0,8192,2048,0,0,2048,8192,0,0,0,8192,(-4096),(-4096),8192,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-8192),4096,4096,(-8192),0,0,0,(-8192),(-2048),0,0,(-2048),(-8192),0,0,4096,0,0,0,0,4096,0,0,4096,0,0,0,0,4096,0,0,(-8192),(-2048),(-11264),0,7168,(-8192),0,0,0,(-8192),4096,4096,(-8192),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,(-341),7851,8192,8192,13995,22187,0,(-11947),(-8533),(-341),0,0,5803,13995,8192,(-8533),(-341),0,0,0,0,8192,0,(-341),(-8192),0,0,0,0,0,8192,(-8533),(-683),0,0,0,0,0,40619,(-17067),0,0,0,0,0,0,7851,0,(-14336),(-6144),0,200363,0,8192,0,0,(-22528),0,(-8192),(-16384),(-8192),0,0],#[0,0,8192,16384,44373,14336,22528,0,(-16043),(-8192),0,8192,0,6144,14336,8875,(-7851),0,0,0,0,0,8875,0,(-8192),0,0,0,0,0,683,8875,(-8192),0,0,0,0,0,250197,341,(-16384),(-8192),0,0,0,0,341,8533,0,(-13995),(-5803),0,0,341,8533,0,0,(-22187),0,(-8192),(-8192),(-7851),341,0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[792576,833536,846336,901120,854016,1014272,867840,1024000,971776,1075200,858624,1559040,854016,1112576,1190401,1237334,854016,1385472,867840,1662976,1257472,1062400,837632,2443776,989184,1075200,1150635,1512960,874496,3487232,883712,1465003,1006592,954368,1062400,3386880,792576,980480,997888,1690965,792576,1875285,792576,1267200,1503232,941056,792576,3637760,867840,1334272,997888,1281024,792576,2405888,1036800,1815040,1024000,980992,792576,4440576,792576,998400,1535489,1465344],#[0,652288,197632,0,0,197632,658091,0,648875,2048,(-327680),(-475136),(-475136),(-327680),0,694955,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),0,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),197632,0,341,(-327680),(-475136),(-475136),(-327680),2048,0,0,654677,0,0,0,197632,660480,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s15,s0⟩
def freeChairs : Nat := 8826773794661072766
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137608+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C4
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C4.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨7,1,0⟩,⟨7,7,(-10240)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨12,7,1280⟩,⟨6,6,11605⟩),(10,⟨7,1,0⟩,⟨7,1,0⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨7,7,2048⟩,⟨6,1,1024⟩),(16,⟨7,7,24576⟩,⟨5,1,(-3345)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C4.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C4
theorem bound4:trueFirstRegionScore 4:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 4) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137608 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C5
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨s93,s85,s31⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,(-1024),(-2048),(-3072),(-3072),(-2048),(-1024),0],#[(-1024),0,1024,1024,0,(-1024),0,1024],#[(-2048),(-1024),0,1024,2048,2048,1024,0],#[(-2048),(-1024),0,1024,2048,2048,1024,0]],(-26),(-4096),2^60⟩ ⟨donors6,true,#[#[3072,0,(-1024),0,0,(-1024),0,(-3072)],#[4096,3072,0,0,1024,0,(-1024),(-2048)],#[0,(-1024),0,0,(-1024),(-2048),(-3072),(-6144)],#[0,(-1024),0,0,(-1024),(-2048),(-5120),(-6144)]],(-28),(-7168),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,1609,0,0,0,0,293,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s51,s80,s6⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[7168,0,0,0,7168,0,0,293],#[0,0,0,0,0,(-293),0,0],#[293,0,0,0,0,0,(-292),(-292)],#[293,0,0,0,0,0,0,(-292)],#[0,0,293,293,0,0,0,(-293)],#[0,0,0,0,0,0,(-293),(-293)]],(-35),182,2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,11557,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[768,768,768,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-49),768,2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[(-2048),0,(-1536),(-3584),(-3438),(-4974),0,(-4974)],#[0,(-2048),0,(-1536),(-1390),0,(-4974),0],#[2926,4974,3438,3584,1536,0,2048,0]],(-14),(-2048),2^60⟩ ⟨donors10,true,#[#[1536,0,2194,0,146,293,(-1902),(-1755)],#[0,2048,512,(-1536),(-3730),(-3584),(-3438),(-5632)],#[0,2048,512,0,146,(-1390),0,(-5632)]],(-18),(-3584),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[1280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[1280,0,0,1280,1280,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[1280,1280,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[1280,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-1170),(-2341),(-2779),(-3072),0,(-1170),(-2341)],#[1170,0,3072,2779,2340,2048,0,(-1171)],#[0,(-1170),1902,2341,1170,0,(-1170),(-2341)],#[0,(-1170),1902,4242,1170,0,(-1170),(-2341)]],(-28),(-3512),2^60⟩ ⟨donors14,true,#[#[2779,2925,3072,0,0,1024,1170,1316],#[(-1463),(-1317),(-293),(-146),0,0,(-3072),(-2926)],#[(-1463),(-1317),(-293),(-146),0,0,(-3072),(-2926)],#[(-1463),(-1317),(-293),(-146),0,0,(-3072),(-2926)]],(-28),(-4536),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,1902,(-2194),(-4096),(-4096),0,0,0,1902,(-2194),0,0,0,0,(-4096),0,(-2194),0,0,0,0,0,0,0,(-4096),0,0,0,0,0,0,(-4096),(-4096),0,0,0,0,0,0,(-4096),(-2194),0,0,0,0,0,0,(-2194),0,(-2194),0,0,0,0,(-4096),84992,0,1902,(-1902),(-4096),(-4096),0,0,0],#[0,0,0,4096,4096,1902,(-1902),0,0,4096,0,0,0,0,2194,(-1902),2194,0,0,0,0,0,0,0,4096,0,0,0,0,0,0,4096,4096,0,0,0,0,0,0,4096,0,0,0,0,0,0,0,2194,0,4096,0,0,0,0,2194,(-1902),0,0,0,4096,4096,0,(-1902),0],0,0,0⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-33792),(-29696),(-17408),(-17408),(-16384),(-4096),0],#[0,12288,16384,28672,32768,33792,46080,50176],#[0,12288,16384,28672,32768,33792,46080,50176]],(-28),50176,2^60⟩ ⟨donors16,true,#[#[0,(-4096),(-16384),(-17408),(-22089),(-33792),(-38473),(-50176)],#[0,(-4096),(-16384),(-17993),(-22089),(-34377),(-38473),(-50761)],#[0,(-4096),(-16384),(-17993),(-17408),(-34377),(-38473),(-50761)]],(-14),(-50761),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,0,0,0,0,0]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[10240,0,0,8192,8192,0,0,10240]],(-21),2048,2^60⟩
def bank18 : Tariff := .two ⟨17,53,#[35],#[0,(-10606),(-26112),(-512),(-1536),(-26112),(-19968),0,(-12946),(-2706),0,0,0,0,(-12069),(-18176),(-32256),0,0,(-1536),(-1536),0,0,0,(-6656),0,0,(-1536),805,805,0,(-512),(-5632),0,0,0,805,805,0,0,(-29915),0,0,0,0,0,0,(-23771),0,0,0,0,0,0,(-12069),(-8704),0,(-13239),(-28160),(-2560),(-3584),0,(-22601),0],#[0,0,9947,16091,16091,9947,(-2341),0,(-26368),0,4352,10496,10496,6144,6144,0,0,(-1792),10496,16640,16640,18432,18432,0,0,(-1792),10496,16640,18432,24576,24576,18432,0,0,4352,12288,18432,24576,24576,18432,0,0,0,6144,12288,18432,18432,12288,0,0,0,0,0,6144,6144,0,0,(-26661),0,0,0,0,(-12288),0],7,(-7),0⟩
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,18432],#[0,0,0,0,0,2048,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-4)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,11557,23845,29550,29550,26185,13897,0],#[(-29550),(-18286),(-5998),0,0,(-3365),(-15653),(-29843)],#[(-73435),(-67730),(-45056),0,0,(-56173),(-70363),(-73728)]],(-21),(-72192),2^60⟩ ⟨donors21,true,#[#[0,12288,24576,29550,29550,26478,14190,0],#[(-30574),(-18286),(-5998),0,0,(-4096),(-16384),(-29550)],#[(-28379),(-22381),0,12288,12288,0,(-24283),(-27355)]],(-21),(-26843),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,(-5120),(-5120),(-5120),0,0,0,0,(-3218),0,0,0,0,(-5120),0,0,0,0,0,0,0,0,0,(-5120),0,0,0,0,0,0,(-5120),(-5120),0,0,0,0,0,0,(-5120),22528,0,0,0,0,0,0,0,0,(-5120),0,0,0,0,(-5120),0,0,0,0,(-5120),(-5120),0,0,0],#[0,0,0,5120,5120,0,0,0,0,5120,0,0,0,0,5120,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,5120,5120,0,0,0,0,0,0,5120,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,3218,0,0,0,0,5120,5120,0,0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,(-11264),(-11264),0,0,0,0,(-7168),(-1024),0,0,(-1024),(-7168),0,(-7168),4096,(-7168),(-11264),(-11264),(-7168),4096,0,0,0,(-11264),0,0,(-11264),3072,0,0,0,(-11264),0,0,(-11264),0,0,0,4096,(-7168),(-11264),(-11264),(-7168),4096,0,0,0,(-1024),0,0,(-1024),0,0,0,0,0,0,0,0,0,0],#[0,0,94208,0,0,0,0,0,0,0,1024,0,0,1024,0,0,0,(-4096),7168,11264,11264,7168,(-4096),0,0,0,11264,0,0,11264,0,0,0,0,11264,0,0,11264,0,0,0,(-4096),7168,11264,11264,7168,(-4096),7168,0,7168,1024,0,0,1024,7168,0,0,0,0,11264,11264,0,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,46080,4096,0,(-2926),0,0,(-10240),0,(-10240),0,0,(-10240),0,0,0,(-10240),0,0,0,0,(-10240),0,4096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,0,(-10240),0,0,0,0,(-10240),46080,0,0,(-10240),0,0,(-10240),0,0,0,0,46080,4096,4096,0,0,0],#[0,0,0,(-4096),(-4096),0,0,0,0,0,10240,0,0,10240,0,0,0,10240,0,0,0,0,10240,0,(-4096),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4096),0,10240,0,0,0,0,10240,0,0,0,10240,0,0,10240,0,10240,0,0,2926,0,0,0,0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,(-10386),(-6144),(-6144),(-6144),0,138533,0,0,(-4242),0,0,0,0,(-6144),141166,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,0,(-6144),(-6144),0,0,0,0,0,0,(-6144),19456,0,0,0,0,0,0,0,0,3072,0,0,0,0,(-6144),138240,0,0,0,(-6144),(-6144),0,0,0],#[0,0,0,6144,6144,0,0,0,0,6144,0,0,0,0,(-3072),0,0,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,6144,6144,0,0,0,0,0,0,6144,0,0,0,0,0,0,0,0,0,6144,0,0,0,0,4242,0,0,0,0,6144,6144,0,10386,0],0,0,0⟩
def bank27 : Tariff := .two ⟨26,53,#[],#[0,11410,2194,0,0,(-9216),0,0,0,2194,0,0,0,0,293,98450,9216,0,0,0,0,0,0,0,293,0,0,0,0,0,0,293,293,0,0,0,0,0,0,293,9509,293,0,0,0,0,0,(-8923),0,9801,585,0,0,0,585,293,0,19017,9801,585,585,0,95525,0],#[0,0,0,(-585),(-585),(-9801),(-19017),0,(-293),(-585),0,0,0,0,(-9509),(-18725),8923,0,0,0,0,0,(-293),0,(-293),0,0,0,0,0,0,(-293),(-293),0,0,0,0,0,0,(-293),0,0,0,0,0,0,0,(-9216),0,(-293),0,0,0,0,(-2194),0,0,0,9216,0,0,0,(-11410),0],0,0,0⟩
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-1609),0,0,0,0,(-1755),0,(-585),0,0,0,0,0,0,(-6144),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5120,0,0,0,0,0,0,0,(-1024),0,146,0,0,0,0,0,0],#[0,0,0,0,0,0,(-146),0,1024,0,0,0,0,0,0,3511,(-5120),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,585,0,1755,0,0,0,0,1609,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,(-14336),(-14336),0,0,0,0,0,(-14336),(-14336),0,14336,0,0,0,(-12288),(-4096),(-4096),(-12288),0,0,(-14336),(-14336),(-4096),0,0,(-4096),(-14336),0,0,(-14336),(-4096),0,0,(-4096),(-14336),0,0,0,(-12288),(-4096),(-4096),(-12288),0,0,0,(-14336),0,(-14336),(-14336),0,(-14336),0,0,0,0,0,0,0,0,0],#[0,0,59392,0,0,0,0,0,0,14336,0,14336,14336,0,14336,0,0,0,12288,4096,4096,12288,0,0,0,14336,4096,0,0,4096,14336,0,0,14336,4096,0,0,4096,14336,14336,0,0,12288,4096,4096,12288,0,0,0,(-14336),0,14336,14336,0,0,0,0,0,14336,14336,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,(-6144),0,(-15360),0,0,0,(-6144),0,(-15360),(-15360),0,(-15360),0,(-15360),0,(-9216),0,0,(-9216),0,0,0,(-15360),0,0,0,0,(-15360),0,0,(-15360),0,0,0,0,(-15360),(-6144),0,2048,(-9216),0,0,(-9216),2048,0,0,(-6144),0,(-15360),(-15360),2048,(-8046),0,0,0,0,(-6144),(-6144),0,0,0],#[0,0,44032,6144,6144,0,0,0,0,8046,0,15360,15360,0,6144,0,0,0,9216,0,0,9216,0,0,6144,15360,0,0,0,0,15360,0,0,15360,0,0,0,0,15360,0,0,0,9216,0,0,9216,0,15360,0,15360,0,15360,15360,0,6144,0,0,0,15360,0,6144,0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,16969,8777,9801,34377,42569,50761,0,585,8777,585,1609,26185,34377,42569,34377,(-8192),0,0,0,1609,9801,34377,0,0,0,0,0,0,1609,26185,34377,0,0,0,0,0,0,8777,16969,(-25600),0,0,0,0,0,16969,25161,0,0,0,0,0,0,8777,16969,0,(-33792),(-25600),0,0,0,0,0],#[0,0,0,0,17408,25600,33792,0,(-15067),(-8192),0,0,9216,17408,25600,17408,(-25161),0,0,0,0,0,17408,0,(-5705),0,0,0,0,0,9216,17408,(-9801),0,0,0,0,0,0,0,(-42569),0,0,0,0,0,0,8192,0,(-26185),0,0,0,0,0,0,0,(-50761),(-42569),(-9216),(-9801),0,(-16969),0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[787456,828416,841216,896000,848896,1011200,862720,1024000,969728,1073298,853504,1559040,848896,1113600,1186304,1211392,848896,1393664,862720,1662976,1283950,1057280,832512,2443776,976896,1069056,1177893,1514130,855040,3487232,867328,1473536,1004544,952320,1062400,3386880,787456,978432,995840,1718930,787456,1861485,787456,1272320,1497235,935936,787456,3637760,862720,1349998,995840,1287168,787456,1716589,1036800,1817673,1024000,990208,787456,4440576,787456,1004544,1495846,1456567],#[0,662674,197632,0,0,197632,660773,0,662382,1902,(-325632),(-470016),(-470016),(-325632),0,663406,197632,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),0,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),0,0,(-470016),(-705536),(-771072),(-771072),(-705536),(-470016),0,197632,(-325632),(-590848),(-705536),(-705536),(-590848),(-325632),197632,0,9216,(-325632),(-470016),(-470016),(-325632),0,660480,0,662089,197632,0,0,0,660188,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s18,#[18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,6809161161599090556,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]⟩
def freeChairs : Nat := 6845189958618054526
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137612+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C5
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C5.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨7,7,2048⟩,⟨12,3,(-2048)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨6,6,(-293)⟩,⟨1,1,0⟩),(10,⟨9,1,(-896)⟩,⟨7,7,(-5632)⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨16,1,0⟩,⟨6,6,(-1609)⟩),(16,⟨5,5,33792⟩,⟨5,5,(-34377)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C5.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C5
theorem bound5:trueFirstRegionScore 5:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 5) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137612 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C6
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,53,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41],s88,s46⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[0,0,(-16),0,0,(-16),32,48],#[0,0,0,(-16),0,(-16),32,48],#[(-48),(-48),0,16,0,16,16,0]],(-26),(-16),2^60⟩ ⟨donors6,true,#[#[48,0,(-48),0,0,(-48),0,(-48)],#[0,48,0,0,48,0,(-48),(-96)],#[0,16,0,0,16,0,(-48),(-96)]],(-26),(-128),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,64,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s83,#[35,53],s20⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[112,0,0,80,80,64,0,96],#[(-80),0,0,0,(-16),(-128),(-32),(-96)],#[0,16,32,32,32,0,(-96),0],#[0,(-32),0,16,16,0,(-32),(-128)],#[0,(-32),64,96,96,0,(-32),(-48)]],(-35),(-244),2^60⟩ ⟨donors9,true,#[#[160,0,64,128,128,64,0,(-64)],#[0,(-64),(-128),(-64),0,0,(-96),(-256)],#[0,0,0,64,64,(-32),(-192),(-128)],#[0,(-64),0,64,64,(-32),(-192),(-128)],#[0,(-64),0,64,64,(-32),(-192),(-128)]],(-47),(-564),2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,0,0,(-8),(-8),16,16,0],#[8,(-24),0,0,0,(-8),(-8),8],#[0,0,24,56,48,16,16,(-16)]],(-14),(-8),2^60⟩ ⟨donors10,true,#[#[8,0,32,0,0,(-32),(-128),(-96)],#[0,0,(-32),0,(-8),(-32),(-128),(-160)],#[(-264),0,(-240),(-160),(-296),(-392),0,(-80)]],(-18),(-392),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[20,0,0,0,0,0,0,20],#[0,16,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,20,20],#[0,0,0,0,0,0,0,0],#[20,0,0,0,0,0,0,20],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),20,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,256,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,16,0,32,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,256,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,16,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[0,(-48),0,(-48),(-48),0,(-48),0],#[0,(-48),0,0,(-48),0,(-48),(-96)],#[0,(-48),0,0,(-48),0,(-48),(-96)],#[0,(-48),0,0,(-48),0,(-48),(-96)]],(-28),(-192),2^60⟩ ⟨donors14,true,#[#[0,0,0,(-48),(-48),0,0,0],#[0,0,48,48,48,48,0,0],#[0,0,48,48,48,48,0,0],#[0,0,48,48,48,48,0,0]],(-28),0,2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,0,112,0,0,112,1424,0,1392,0,832,1504,1504,832,0,1280,112,832,2592,3776,3776,2592,832,0,0,1504,3776,5728,5728,3776,1504,0,0,1504,3776,5728,5728,3776,1504,0,112,832,2592,3776,3776,2592,832,288,0,16,832,1504,1504,832,80,1296,0,1264,112,0,0,0,0,0],#[0,0,(-64),432,432,(-64),96,0,(-128),(-64),2704,3984,3984,2736,720,(-80),(-64),0,0,0,0,0,2864,0,480,0,0,0,0,0,0,608,480,4064,0,0,0,0,0,608,(-64),2736,5776,0,0,5808,2864,(-64),0,608,2704,3984,3984,2736,800,(-64),0,(-64),(-64),560,560,0,(-64),0],0,0,0⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-80),(-128),(-144),(-144),(-128),(-64),0],#[(-160),(-96),(-32),0,16,48,0,32],#[(-160),(-96),(-32),0,16,16,0,32]],(-28),(-128),2^60⟩ ⟨donors16,true,#[#[128,64,0,(-16),(-80),0,(-64),(-128)],#[0,(-64),(-128),(-192),(-256),(-320),(-384),(-448)],#[0,(-64),(-128),(-192),(-256),(-320),(-384),(-448)]],(-14),(-320),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,0,0,0,0,32]],(-21),32,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[32,0,0,160,0,0,0,32]],(-21),32,2^60⟩
def bank18 : Tariff := .one ⟨#[35,53],0,(-12)⟩ 17
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),36,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-4)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[0,288,480,528,528,336,240,0],#[0,48,1424,2672,2736,1408,0,(-240)],#[(-336),(-288),0,192,192,0,(-240),(-576)]],(-21),(-24),2^60⟩ ⟨donors21,true,#[#[(-528),(-320),(-48),0,0,(-96),(-288),(-544)],#[(-528),(-400),(-192),0,0,(-96),(-448),(-544)],#[(-528),(-320),(-128),0,0,(-96),(-288),(-544)]],(-21),(-1048),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,0,0,0,80,0,0,0,0,0,(-80),(-80),0,(-16),0,0,0,80,0,0,(-80),0,0,0,0,0,0,0,0,0,0,0,80,0,0,0,0,544,0,0,0,(-80),0,0,(-80),0,80,0,16,0,0,(-80),0,80,0,0,0,80,0,0,0,0,0],#[0,0,(-80),0,0,(-80),0,0,0,(-80),0,80,0,1200,(-16),(-80),(-80),0,80,0,0,80,0,0,0,(-80),0,0,0,0,(-80),0,0,0,0,0,0,0,0,0,(-80),0,80,0,0,(-80),0,0,0,16,0,80,80,0,0,0,0,0,(-80),0,0,0,0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-112),(-176),(-176),(-112),0,0,0,0,(-176),0,0,(-176),0,0,0,0,(-176),0,0,(-176),0,0,0,0,(-112),(-176),(-176),(-112),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,176,176,112,0,0,0,0,176,0,0,176,0,0,0,0,176,0,0,176,0,0,0,0,112,176,176,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,0,160,160,160,0,0,0,160,0,0,0,0,160,0,160,0,0,160,0,0,0,0,160,0,160,0,0,160,0,160,160,0,0,0,0,160,0,160,0,0,(-160),0,1312,0,0,160,0,160,0,(-160),(-160),0,160,0,0,0,8,(-136),0,0,0,0],#[0,0,(-160),0,136,(-8),0,0,0,(-160),0,2560,2696,0,(-160),0,(-160),0,0,5512,0,160,0,0,(-160),0,(-160),0,0,0,0,(-160),(-160),0,(-160),0,0,(-160),0,(-160),(-160),1360,0,0,(-160),0,0,(-160),0,(-160),0,0,0,0,(-160),0,0,0,(-160),(-160),(-160),0,(-64),0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,0,0,0,96,0,0,0,0,(-96),0,(-96),0,0,0,0,96,0,0,0,96,0,0,0,0,0,0,0,96,0,0,(-16),16,0,0,0,0,640,0,0,(-80),16,0,0,(-96),0,96,0,16,0,0,(-96),0,0,0,0,0,96,0,0,0,0,0],#[0,0,(-96),0,0,(-96),0,0,0,0,0,96,0,0,(-16),0,(-96),0,96,0,0,(-16),80,0,0,(-96),0,0,0,0,(-16),16,0,0,(-96),0,0,0,0,0,(-96),0,(-96),0,0,0,(-96),0,0,0,0,96,0,96,0,0,0,0,(-96),16,0,0,0,0],0,0,0⟩
def bank27 : Tariff := .one ⟨#[53],(-7),(-5)⟩ 26
def bank28 : Tariff := .two ⟨27,55,#[],#[0,0,224,0,(-96),96,192,0,208,928,128,0,0,0,96,0,112,96,0,0,0,96,0,0,96,0,0,0,0,0,0,0,928,96,0,0,0,0,0,0,128,96,0,0,0,0,96,16,0,944,0,0,0,0,16,112,0,128,32,(-96),0,0,0,0],#[0,0,0,0,96,0,(-128),0,(-112),(-16),0,0,0,0,(-96),(-224),(-16),(-96),0,0,0,0,(-96),0,0,0,0,0,0,0,0,(-192),0,0,0,0,0,0,0,(-96),(-96),0,(-96),0,0,0,(-96),(-112),0,(-96),0,0,0,0,(-192),(-208),0,(-192),0,96,0,0,(-320),0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,128,0,0,128,0,0,0,128,32,160,0,32,128,0,0,0,0,0,0,160,0,0,0,0,(-224),0,0,160,0,0,0,128,0,160,160,(-64),128,0,0,0,128,0,0,128,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-128),0,0,(-128),0,0,0,(-128),64,(-160),(-160),0,(-128),0,0,0,(-160),0,0,224,0,0,0,0,(-160),0,0,0,0,0,0,(-128),(-32),0,(-160),(-32),(-128),0,0,0,(-128),0,0,(-128),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,112,112,0,0,0,0,32,240,48,48,240,96,0,0,240,144,0,0,0,240,0,112,48,48,0,0,(-192),48,112,112,48,(-192),0,0,0,48,112,0,240,48,0,240,0,240,0,0,112,240,48,48,240,112,0,0,0,0,112,112,0,0,0],#[0,0,0,(-112),(-112),0,0,0,0,(-112),(-240),(-48),(-48),(-240),(-112),0,0,(-240),0,(-240),0,(-48),(-240),0,(-112),(-48),0,0,0,192,(-48),(-112),(-112),(-48),192,0,0,(-48),(-48),(-112),0,(-240),0,0,0,(-144),(-240),0,0,(-96),(-240),(-48),(-48),(-240),(-32),0,0,0,0,(-112),(-112),0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,0,128,(-128),752,320,448,0,0,128,128,0,64,192,320,304,(-128),0,0,0,0,0,304,0,(-128),0,0,0,0,0,176,304,320,0,0,0,0,0,128,256,(-208),0,128,0,0,0,256,384,0,(-128),0,0,128,0,128,256,0,(-192),(-64),496,0,0,0,0],#[0,0,(-128),0,(-64),64,192,0,(-256),(-128),0,(-128),3760,0,128,80,(-384),(-128),0,0,0,(-128),80,0,(-256),0,0,0,0,0,0,80,(-304),(-128),0,0,0,0,0,128,(-432),0,0,0,0,0,0,128,0,(-256),(-128),0,0,(-128),(-128),0,0,(-448),(-320),240,128,0,(-256),0],0,0,0⟩
def chart : Sheet := ⟨frame,2,#[12384,13024,13224,14080,13344,15848,13560,16000,15248,16800,13416,24360,13344,17352,18600,19184,13344,21120,13560,25984,19600,16600,13088,38184,15456,16800,17888,23880,13664,54488,13920,22736,15728,14912,16600,52920,12384,15320,15592,26952,12384,29360,12384,19800,23296,14704,12384,56840,13560,20640,15592,20016,12384,37592,16200,28296,16000,15328,12384,69384,12384,15488,24056,22480],#[0,0,3088,0,0,3088,10352,0,10320,0,(-5120),(-7424),(-7424),(-5120),0,10208,3088,(-5120),(-9312),(-11104),(-11104),(-9312),(-5120),0,0,(-7424),(-11104),(-12128),(-12128),(-11104),(-7424),0,0,(-7424),(-11104),(-12128),(-12128),(-11104),(-7424),0,3088,(-5120),(-9312),(-11104),(-11104),(-9312),(-5120),3264,0,16,(-5120),(-7424),(-7424),(-5120),80,10224,0,10192,3088,0,0,0,10064,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s15,s0⟩
def freeChairs : Nat := 6845189958618054524
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137605+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C6
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C6.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨8,1,8⟩,⟨10,1,(-8)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨12,3,(-32)⟩,⟨12,3,(-32)⟩),(10,⟨7,7,(-16)⟩,⟨12,3,(-40)⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨6,1,(-8)⟩,⟨6,1,0⟩),(16,⟨7,7,192⟩,⟨1,1,(-64)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨7,7,(-16)⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C6.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C6
theorem bound6:trueFirstRegionScore 6:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 6) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137605 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C7
open Finset
def frame : Frame := ⟨{11,19,23,29,35,47,53,59},#[0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,61,0,0,0,48,0,0,0,0,0,63,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0]⟩
def bank1 : Tariff := .parity
def bank2 : Tariff := .parity
def bank3 : Tariff := .parity
def bank4 : Tariff := .parity
def bank5 : Tariff := .parity
def donors6 : Donors := ⟨#[5,17,41],s88,s46⟩
def bank6 : Tariff := .axes ⟨donors6,false,#[#[1024,0,(-1024),0,0,(-1024),0,1024],#[(-1024),0,1024,0,0,1024,0,0],#[(-1024),0,1024,0,0,1024,0,(-1024)]],(-14),(-1024),2^60⟩ ⟨donors6,true,#[#[3072,0,(-1024),0,0,(-1024),0,(-1024)],#[0,(-1024),(-4096),(-4096),(-3072),(-4096),0,0],#[0,(-1024),77385,0,(-1024),(-2048),(-5120),(-6144)]],(-14),(-5120),2^60⟩
def bank7 : Tariff := .parity
def donors8 : Donors := ⟨s56,s74,s9⟩
def bank8 : Tariff := .axes ⟨donors8,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-44),0,2^60⟩ ⟨donors8,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-42),0,2^60⟩
def donors9 : Donors := ⟨s83,#[35,53],s20⟩
def bank9 : Tariff := .axes ⟨donors9,false,#[#[(-3657),0,0,4096,4096,0,0,8631],#[(-8631),0,0,(-4096),(-4096),0,0,3657],#[0,(-4535),0,0,0,0,0,768],#[(-4535),(-3657),(-878),0,0,0,768,768],#[(-4535),(-4535),1609,33792,0,0,0,(-878)]],(-23),(-16933),2^60⟩ ⟨donors9,true,#[#[0,0,0,0,0,0,0,8155],#[0,0,0,0,0,0,8155,9435],#[(-11995),(-11995),(-3840),(-2560),(-1280),0,0,0],#[(-11995),(-10715),(-768),(-1280),0,4535,0,0],#[(-11995),(-11995),(-10715),(-7424),(-1280),0,0,0]],(-35),(-23222),2^60⟩
def donors10 : Donors := ⟨s95,s94,s24⟩
def bank10 : Tariff := .axes ⟨donors10,false,#[#[0,2267,1975,73,73,3950,2048,0],#[(-1902),(-3950),(-1683),73,(-1975),(-3877),0,0],#[(-1975),7753,0,0,(-1902),0,73,(-1975)]],(-14),(-3877),2^60⟩ ⟨donors10,true,#[#[0,(-73),1975,73,(-1975),(-146),(-2194),(-4096)],#[0,2048,1975,73,(-1975),(-146),(-2194),(-4096)],#[(-1975),73,0,(-1902),(-2048),0,(-2048),(-6071)]],(-18),(-4096),2^60⟩
def donors11 : Donors := ⟨s34,#[],s5⟩
def bank11 : Tariff := .axes ⟨donors11,false,#[#[0,0,0,0,0,0,0,0],#[0,0,12288,0,0,12288,0,0],#[1280,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩ ⟨donors11,true,#[#[0,0,0,0,0,0,1280,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1280],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-35),1280,2^60⟩
def bank12 : Tariff := .frozen ⟨#[11,23,35,47,59],(-5),(-7)⟩
def donors13 : Donors := ⟨s49,#[],s4⟩
def bank13 : Tariff := .axes ⟨donors13,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,16384,0,0],#[0,0,0,10240,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-28),0,2^60⟩ ⟨donors13,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,1024,0,0,0,0]],(-28),0,2^60⟩
def donors14 : Donors := ⟨s72,#[],s13⟩
def bank14 : Tariff := .axes ⟨donors14,false,#[#[3072,0,0,(-3072),(-3072),9801,3657,6729],#[(-9801),(-6144),16530,0,0,(-3072),0,(-6144)],#[(-9801),(-6729),(-3072),0,0,0,(-3072),(-6144)],#[(-9801),(-6144),(-3072),0,0,0,(-3072),(-6144)]],(-28),(-19017),2^60⟩ ⟨donors14,true,#[#[1902,4974,3072,0,0,6729,6729,9801],#[(-3657),(-6729),4974,0,3072,3072,0,3657],#[(-9801),(-6729),(-3072),0,3072,3072,0,3657],#[(-9801),(-6729),70510,0,3072,3072,0,3657]],(-28),(-6729),2^60⟩
def bank15 : Tariff := .two ⟨14,44,#[29,59],#[0,79433,7168,0,0,7168,86747,0,73874,4681,53248,96256,96256,53248,0,99182,7168,53248,165888,241664,241664,165888,53248,0,0,96256,241664,366592,366592,241664,96256,0,0,96256,241664,366592,366592,241664,96256,0,7168,53248,165888,241664,241664,165888,53248,7168,0,1902,53248,96256,96256,53248,3657,0,0,83237,7168,0,0,0,4096,0],#[0,0,0,4096,40375,0,(-1902),0,(-3657),439,179529,0,0,0,39497,9655,0,(-3657),0,0,0,0,175982,0,47835,0,0,0,0,0,261120,35840,47835,271835,0,0,0,0,261120,35840,0,185819,374528,0,0,0,175104,0,0,47689,175104,0,260352,169801,38729,0,0,0,0,36352,35072,0,(-4681),0],0,0,4096⟩
def donors16 : Donors := ⟨s52,s70,s1⟩
def bank16 : Tariff := .axes ⟨donors16,false,#[#[0,(-25015),(-20919),(-10971),(-10971),(-9947),(-4096),0],#[0,5851,9947,33499,19895,20919,26770,30866],#[0,5851,9947,15799,19895,20919,26770,30866]],(-28),30866,2^60⟩ ⟨donors16,true,#[#[0,(-4974),(-9947),(-14043),(-10971),(-23113),(-28087),0],#[0,(-4974),(-9947),(-14043),(-18139),(-23113),(-28087),(-33061)],#[0,(-4974),(-9947),(-14043),(-18139),(-23113),(-28087),(-33061)]],(-14),(-33939),2^60⟩
def donors17 : Donors := ⟨s53,#[],s2⟩
def bank17 : Tariff := .axes ⟨donors17,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,0,10240,0,0,2048]],(-21),2048,2^60⟩ ⟨donors17,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[2048,0,0,10240,0,0,0,2048]],(-21),2048,2^60⟩
def bank18 : Tariff := .one ⟨#[35,53],12,0⟩ 17
def donors19 : Donors := ⟨s54,#[],s3⟩
def bank19 : Tariff := .axes ⟨donors19,false,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩ ⟨donors19,true,#[#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0]],(-21),2304,2^60⟩
def bank20 : Tariff := .one ⟨#[19,59],0,(-4)⟩ 39
def donors21 : Donors := ⟨s77,#[],s12⟩
def bank21 : Tariff := .axes ⟨donors21,false,#[#[(-27648),(-12288),0,3072,3072,0,(-15067),(-24576)],#[(-18432),(-15360),0,12288,12288,0,(-5851),(-18286)],#[(-12434),0,12288,22236,22236,9948,0,(-12288)]],(-21),(-26112),2^60⟩ ⟨donors21,true,#[#[(-27648),(-7607),(-3072),0,0,0,(-12288),(-27648)],#[(-28672),(-17993),0,155209,153161,0,(-13312),(-15360)],#[(-40960),(-22967),6181,0,0,(-12288),(-27648),(-27648)]],(-21),(-54784),2^60⟩
def bank22 : Tariff := .two ⟨21,43,#[],#[0,0,(-5120),0,0,5120,0,0,0,4681,(-439),(-5120),0,0,(-1902),0,5120,0,(-5120),0,0,(-5120),0,0,0,(-5120),0,0,0,0,(-5120),0,0,(-5120),0,0,0,0,0,0,0,0,(-5120),0,0,(-5120),0,5120,0,0,12288,0,5120,0,3657,0,0,0,5120,0,0,0,0,0],#[0,0,(-5120),0,0,(-5120),0,0,0,(-3657),0,(-5120),0,0,0,0,(-5120),0,5120,0,0,5120,0,0,0,0,0,0,0,0,5120,0,0,5120,0,0,0,0,5120,0,(-5120),0,5120,0,0,5120,0,(-5120),0,1902,0,0,5120,439,(-4681),0,0,0,(-5120),0,0,0,0,0],0,0,0⟩
def bank23 : Tariff := .two ⟨22,45,#[],#[0,0,0,0,0,0,0,0,0,0,0,4096,4096,0,0,0,0,0,(-11264),(-7168),(-7168),(-3072),0,0,0,4096,(-7168),0,0,(-7168),4096,0,0,4096,(-7168),0,0,(-7168),4096,0,0,0,(-11264),(-7168),(-7168),(-11264),0,0,0,0,0,4096,4096,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,(-4096),(-4096),0,0,0,0,0,11264,7168,7168,11264,0,0,0,(-4096),7168,0,0,7168,(-4096),0,0,(-4096),7168,0,0,7168,(-4096),0,0,0,3072,7168,7168,11264,0,0,0,0,0,(-4096),(-4096),0,0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank24 : Tariff := .frozen ⟨#[23,47],(-2),0⟩
def bank25 : Tariff := .two ⟨24,49,#[],#[0,0,0,10240,16384,10240,0,0,0,(-8777),0,0,8192,0,10240,0,10240,0,(-10240),0,0,(-10240),0,0,10240,0,0,0,0,0,8192,16384,0,(-10240),0,0,0,0,8192,16384,0,0,0,10240,0,(-10240),0,10240,0,10240,0,0,8192,0,0,0,0,0,10240,10240,0,0,0,0],#[0,0,(-10240),0,(-10240),(-10240),0,0,0,0,0,(-8192),0,0,(-10240),0,(-10240),0,10240,0,(-10240),0,0,0,(-16384),(-8192),0,0,0,0,10240,0,(-16384),(-8192),0,0,0,0,0,(-10240),(-10240),0,10240,0,0,10240,0,(-10240),0,(-10240),0,(-8192),0,0,8777,0,0,0,(-10240),(-16384),(-10240),0,0,0],0,0,0⟩
def bank26 : Tariff := .two ⟨25,51,#[],#[0,0,0,0,0,6144,0,0,0,4681,(-1463),(-6144),0,0,0,0,6144,0,(-6144),0,0,(-6144),0,0,0,6144,0,0,0,0,40960,0,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,(-6144),0,6144,0,(-1024),0,0,40960,0,3657,0,0,0,6144,0,0,0,0,0],#[0,0,(-6144),0,0,(-6144),0,0,0,(-3657),0,(-6144),0,0,1024,0,(-6144),0,6144,0,0,6144,0,0,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,(-6144),1024,(-6144),0,6144,0,0,6144,0,(-6144),0,0,0,0,6144,1463,(-4681),0,0,0,(-6144),0,0,0,0,0],0,0,0⟩
def bank27 : Tariff := .one ⟨#[53],5,7⟩ 26
def bank28 : Tariff := .two ⟨27,55,#[],#[0,(-731),5413,6144,0,0,(-146),0,(-13019),5413,11557,5413,0,6144,0,(-6144),(-12288),172032,5413,0,0,6144,0,0,0,0,0,0,0,0,0,(-6144),0,0,0,0,0,0,0,(-6144),0,6144,0,0,0,0,(-6144),0,0,5559,0,0,0,0,0,0,0,(-585),0,(-6144),(-12288),0,0,0],#[0,0,6144,12288,6144,0,585,0,(-6144),0,0,6144,0,0,(-5559),(-6144),0,6144,0,0,0,0,(-6144),0,6144,0,0,0,0,0,0,0,6144,0,0,0,0,0,0,6144,0,0,(-6144),0,0,0,6144,12288,0,0,(-6144),0,0,(-11557),6875,0,0,146,0,0,(-6144),0,731,0],0,0,0⟩
def bank29 : Tariff := .two ⟨28,57,#[],#[0,0,0,0,0,0,0,0,0,0,8192,0,0,8192,0,0,0,8192,(-6144),8192,8192,(-6144),8192,0,0,0,0,0,0,0,0,0,0,0,10240,0,0,10240,0,0,0,8192,2048,10240,10240,2048,8192,0,0,0,8192,0,0,8192,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,(-8192),0,0,(-8192),0,0,0,(-8192),(-2048),(-10240),(-10240),(-2048),(-8192),0,0,0,(-10240),0,0,(-10240),0,0,0,0,0,0,0,0,0,0,0,(-8192),6144,(-8192),(-8192),6144,(-8192),0,0,0,(-8192),0,0,(-8192),0,0,0,0,0,0,0,0,0,0],0,0,0⟩
def bank30 : Tariff := .frozen ⟨#[29,59],0,0⟩
def bank31 : Tariff := .two ⟨30,61,#[],#[0,0,0,4096,4096,0,0,0,0,439,12288,0,0,12288,2194,0,0,12288,(-3072),12288,15360,6144,12288,0,4096,0,0,0,0,15360,0,4096,4096,0,12288,0,0,15360,0,4096,0,12288,(-3072),(-15360),0,6144,12288,0,0,4096,12288,0,0,12288,(-585),0,0,0,0,4096,4096,0,0,0],#[0,0,0,(-4096),(-4096),0,0,0,0,585,(-12288),0,0,(-12288),(-4096),0,0,(-12288),(-6144),0,15360,3072,(-12288),0,(-4096),0,(-15360),0,0,(-12288),0,(-4096),(-4096),0,(-15360),0,0,0,0,(-4096),0,(-12288),(-6144),(-15360),(-12288),3072,(-12288),0,0,(-2194),(-12288),0,0,(-12288),(-439),0,0,0,0,(-4096),(-4096),0,0,0],0,0,0⟩
def bank32 : Tariff := .two ⟨31,63,#[],#[0,(-3365),(-11557),43008,47104,20334,27063,0,(-19749),32768,(-8192),(-8192),3950,12142,18871,12142,(-12727),(-8192),0,0,0,0,12142,0,(-4535),(-8192),0,0,0,0,3950,12142,(-12727),0,0,0,0,0,8192,1170,(-23698),(-15506),(-8192),0,0,(-8192),1170,9362,0,(-23698),(-15506),0,0,0,8192,0,0,(-30427),(-23698),(-15506),(-8192),0,0,0],#[0,0,0,8192,15506,23698,30427,0,(-16384),(-8192),0,0,7314,15506,23698,15506,(-9362),0,8192,0,0,8192,15506,0,16530,(-8192),0,0,0,0,7314,15506,(-9362),(-3950),0,0,0,0,8192,4535,(-20334),(-8192),0,0,0,0,8192,12727,0,(-16384),(-8192),0,8192,8192,11557,0,0,(-27063),(-20334),(-8192),3365,0,3365,0],0,0,0⟩
def chart : Sheet := ⟨frame,128,#[792576,833536,846336,901120,854016,1014272,867840,1024000,971776,1075273,858624,1559040,854016,1120329,1190401,1217829,854016,1380937,867840,1662976,1229824,1062400,841728,2443776,989184,1075200,1147173,1510474,874496,3487232,887808,1462565,1006592,954368,1062400,3386880,792576,980480,997888,1711397,792576,1870556,792576,1267200,1495041,936960,792576,3637760,867840,1334345,997888,1281024,792576,2405888,1036800,1814309,1024000,980992,792576,4440576,792576,994304,1551580,1465930],#[0,650825,197632,0,0,197632,658139,0,645266,4681,(-327680),(-475136),(-475136),(-327680),0,670573,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),0,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,0,(-475136),(-710656),(-776192),(-776192),(-710656),(-475136),0,197632,(-327680),(-595968),(-710656),(-710656),(-595968),(-327680),197632,0,1902,(-327680),(-475136),(-475136),(-327680),3657,0,0,654628,197632,0,0,0,661942,0],#[.parity,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32],s15,s0⟩
def freeChairs : Nat := 6809161161599090558
theorem trueChairs : chart.frame.matches freeChairs:=by decide +kernel
theorem appropriateLimit : chart.total<chart.scale*(4*(137607+1)):=by decide +kernel
theorem exactPayingDivisors : decide chart.exactMenu=true:=by decide +kernel
end OriginalBoard8.Tariffs.NorthWest.C7
end
section
namespace OriginalBoard8.Tariffs.NorthWest.C7.AllOriginalChairs
open Invoices Invoices.WheelPages
def codes:Codes:=[(6,⟨7,1,0⟩,⟨6,3,(-2560)⟩),(8,⟨1,1,0⟩,⟨1,1,0⟩),(9,⟨12,5,1646⟩,⟨7,7,11995⟩),(10,⟨7,1,0⟩,⟨7,7,(-4096)⟩),(11,⟨1,1,0⟩,⟨1,1,0⟩),(13,⟨1,1,0⟩,⟨1,1,0⟩),(14,⟨7,7,3657⟩,⟨12,1,1219⟩),(16,⟨5,5,20919⟩,⟨5,5,(-23113)⟩),(17,⟨1,1,0⟩,⟨1,1,0⟩),(19,⟨1,1,0⟩,⟨1,1,0⟩),(21,⟨16,1,0⟩,⟨16,1,0⟩)]
abbrev availableOriginal : Cell→List Cell := allOriginalSeats chart freeChairs
abbrev claim (j:Fin 8):Prop:=doublyScopedPage chart freeChairs availableOriginal j=true
theorem bill0:claim 0 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill1:claim 1 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill2:claim 2 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill3:claim 3 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill4:claim 4 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill5:claim 5 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill6:claim 6 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem bill7:claim 7 := genuinePage _ _ _ _ codes (by decide +kernel)
theorem allBills(j:Fin 8):claim j:=by
 fin_cases j
 · exact bill0
 · exact bill1
 · exact bill2
 · exact bill3
 · exact bill4
 · exact bill5
 · exact bill6
 · exact bill7
end OriginalBoard8.Tariffs.NorthWest.C7.AllOriginalChairs
end
section
namespace OriginalBoard8.Coverage.EntireChairs
open Tariffs OriginalBoard8.Tariffs.NorthWest.C7
theorem bound7:trueFirstRegionScore 7:=by
 intro q A B C D hit
 obtain ⟨f,h⟩:=earnsPhysical q (FastPair48And23.atlas.book 7) chart hit (by decide +kernel)
 have real:=Invoices.actualBothBound chart freeChairs AllOriginalChairs.availableOriginal 137607 q AllOriginalChairs.allBills trueChairs exactPayingDivisors (by decide) appropriateLimit f h (Invoices.actuallyPermitted chart freeChairs trueChairs q f h)
 omega
end OriginalBoard8.Coverage.EntireChairs
end
section
namespace OriginalBoard8.Coverage
open Tariffs
theorem wholeFirstFromActualWheelAndDirectPrices:Rooms.room 48 23:=by
 intro q A B C D X Y
 by_cases good:original q≤550468
 · exact good
 obtain ⟨k,small,visit⟩:=FastPair48And23.covers q A B C D X Y
 have eight:k<8:=small
 change holdsMasks q (FastPair48And23.atlas.book k) at visit
 interval_cases k
 · exact EntireChairs.bound0 q A B C D visit
 · exact EntireChairs.bound1 q A B C D visit
 · exact EntireChairs.bound2 q A B C D visit
 · exact EntireChairs.bound3 q A B C D visit
 · exact EntireChairs.bound4 q A B C D visit
 · exact EntireChairs.bound5 q A B C D visit
 · exact EntireChairs.bound6 q A B C D visit
 · exact EntireChairs.bound7 q A B C D visit
end OriginalBoard8.Coverage
end
end OriginalDelacorteEightLiteral24At48
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := OriginalDelacorteEightLiteral24At48.OriginalBoard8.Coverage.wholeFirstFromActualWheelAndDirectPrices
