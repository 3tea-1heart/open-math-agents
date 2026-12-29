import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384108
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384948
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383764
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383470
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384152
/-!
A minimal obstruction with a small support at order 73.

The first part reuses the finite link checks, weighted pivot counts and
simultaneous exchanges from earlier bounds by the same contributor.
At order 73 the additional estimates below control all vertices of the
obstruction and both sides of the cut around its nonisolated vertices.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390675

/- Order 74. A path of partnered neighbours forces a costly omission. Without partners simultaneous exchanges contradict the same budget. -/
-- Credit: @ThatServerGuy

/-
# A uniform bound on higher jumps of the inverse Ramsey function

We use the first exchange to rule out independent transversals of the
links of vertices on triangles. An averaged obstruction to a triangle-free
hitting subgraph supplies an active centre. Count weighted contacts with
its neighbourhood, charging absent private replacements to the pivot.
When the proposed bound fails, the centre has full degree and exactly
eight active neighbours. Its remaining neighbours are pure. The small
budget forces enough overlap among their partner sets to contradict
the available number of good anchors.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383281
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos151.erdos_151.R3.H1.lean#L3-L1040 (via LTS Wiki)

/-
# The seven-vertex link extension in Erdős problem 151

The finite criterion and the earlier exhaustive C++ verification are due to
ellisjr in the parent reduction (PR 17956). Here the Lean kernel checks a
finite certificate, including all graph relabellings and exceptional cases.
-/

/- ## Finite classification of seven-vertex graph masks -/

namespace SevenMasks

/-- The edge (i,j), i<j, occupies bit j*(j-1)/2 + i. -/
def inside (s : Nat) : Nat :=
  (#[0, 0, 0, 1, 0, 2, 4, 7, 0, 8, 16, 25, 32, 42, 52, 63, 0, 64, 128, 193, 256, 322, 388, 455, 512, 584, 656, 729, 800, 874, 948, 1023, 0, 1024, 2048, 3073, 4096, 5122, 6148, 7175, 8192, 9224, 10256, 11289, 12320, 13354, 14388, 15423, 16384, 17472, 18560, 19649, 20736, 21826, 22916, 24007, 25088, 26184, 27280, 28377, 29472, 30570, 31668, 32767, 0, 32768, 65536, 98305, 131072, 163842, 196612, 229383, 262144, 294920, 327696, 360473, 393248, 426026, 458804, 491583, 524288, 557120, 589952, 622785, 655616, 688450, 721284, 754119, 786944, 819784, 852624, 885465, 918304, 951146, 983988, 1016831, 1048576, 1082368, 1116160, 1149953, 1183744, 1217538, 1251332, 1285127, 1318912, 1352712, 1386512, 1420313, 1454112, 1487914, 1521716, 1555519, 1589248, 1623104, 1656960, 1690817, 1724672, 1758530, 1792388, 1826247, 1860096, 1893960, 1927824, 1961689, 1995552, 2029418, 2063284, 2097151] : Array Nat)[s]?.getD 0

def MaxClique (g q : Nat) : Prop :=
  q ≠ 0 ∧ inside q &&& g = inside q ∧
    ∀ v : Fin 7, q.testBit v.val = false →
      inside (q ||| 2^v.val) &&& g ≠ inside (q ||| 2^v.val)

def Indep (r s : Nat) : Prop := inside s &&& r = 0

def Stable (g s : Nat) : Prop :=
  Indep g s ∧ ∀ q < 128, MaxClique g q → s &&& q ≠ 0



/-- Pull back the candidate graph along each of these vertex permutations. -/
def permutations : List (List Nat) := [[1, 0, 2, 3, 4, 5, 6],
  [2, 1, 0, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 5, 6],
  [3, 1, 2, 0, 4, 5, 6],
  [0, 3, 2, 1, 4, 5, 6],
  [0, 1, 3, 2, 4, 5, 6],
  [4, 1, 2, 3, 0, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 1, 4, 3, 2, 5, 6],
  [0, 1, 2, 4, 3, 5, 6],
  [5, 1, 2, 3, 4, 0, 6],
  [0, 5, 2, 3, 4, 1, 6],
  [0, 1, 5, 3, 4, 2, 6],
  [0, 1, 2, 5, 4, 3, 6],
  [0, 1, 2, 3, 5, 4, 6],
  [6, 1, 2, 3, 4, 5, 0],
  [0, 6, 2, 3, 4, 5, 1],
  [0, 1, 6, 3, 4, 5, 2],
  [0, 1, 2, 6, 4, 5, 3],
  [0, 1, 2, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 6, 5],
  [0, 3, 4, 1, 2, 6, 5],
  [0, 1, 3, 2, 5, 4, 6],
  [0, 2, 1, 3, 4, 6, 5],
  [0, 2, 1, 3, 5, 4, 6],
  [0, 2, 1, 4, 3, 5, 6],
  [2, 0, 4, 1, 6, 3, 5],
  [3, 1, 6, 0, 4, 5, 2],
  [1, 0, 2, 4, 3, 5, 6],
  [2, 3, 0, 1, 4, 6, 5],
  [6, 3, 5, 4, 2, 0, 1],
  [0, 2, 1, 4, 3, 6, 5],
  [0, 1, 3, 2, 4, 6, 5],
  [0, 1, 4, 5, 2, 3, 6],
  [0, 2, 1, 3, 6, 4, 5],
  [1, 0, 2, 3, 5, 4, 6]]
def permutationsE : List (List Nat) := [[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 20],
  [2, 1, 0, 5, 4, 3, 8, 7, 6, 9, 12, 11, 10, 13, 14, 17, 16, 15, 18, 19, 20],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 20],
  [4, 5, 2, 3, 0, 1, 9, 7, 8, 6, 13, 11, 12, 10, 14, 18, 16, 17, 15, 19, 20],
  [3, 1, 5, 0, 4, 2, 6, 9, 8, 7, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 20],
  [7, 8, 2, 9, 4, 5, 6, 0, 1, 3, 14, 11, 12, 13, 10, 19, 16, 17, 18, 15, 20],
  [6, 1, 8, 3, 9, 5, 0, 7, 2, 4, 10, 14, 12, 13, 11, 15, 19, 17, 18, 16, 20],
  [0, 6, 7, 3, 4, 9, 1, 2, 8, 5, 10, 11, 14, 13, 12, 15, 16, 19, 18, 17, 20],
  [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20],
  [11, 12, 2, 13, 4, 5, 14, 7, 8, 9, 10, 0, 1, 3, 6, 20, 16, 17, 18, 19, 15],
  [10, 1, 12, 3, 13, 5, 6, 14, 8, 9, 0, 11, 2, 4, 7, 15, 20, 17, 18, 19, 16],
  [0, 10, 11, 3, 4, 13, 6, 7, 14, 9, 1, 2, 12, 5, 8, 15, 16, 20, 18, 19, 17],
  [0, 1, 2, 10, 11, 12, 6, 7, 8, 14, 3, 4, 5, 13, 9, 15, 16, 17, 20, 19, 18],
  [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 16, 17, 18, 20, 19],
  [16, 17, 2, 18, 4, 5, 19, 7, 8, 9, 20, 11, 12, 13, 14, 15, 0, 1, 3, 6, 10],
  [15, 1, 17, 3, 18, 5, 6, 19, 8, 9, 10, 20, 12, 13, 14, 0, 16, 2, 4, 7, 11],
  [0, 15, 16, 3, 4, 18, 6, 7, 19, 9, 10, 11, 20, 13, 14, 1, 2, 17, 5, 8, 12],
  [0, 1, 2, 15, 16, 17, 6, 7, 8, 19, 10, 11, 12, 20, 14, 3, 4, 5, 18, 9, 13],
  [0, 1, 2, 3, 4, 5, 15, 16, 17, 18, 10, 11, 12, 13, 20, 6, 7, 8, 9, 19, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14, 20],
  [3, 6, 9, 0, 4, 7, 1, 5, 8, 2, 15, 18, 19, 16, 17, 10, 13, 14, 11, 12, 20],
  [0, 3, 4, 1, 2, 5, 10, 11, 13, 12, 6, 7, 9, 8, 14, 15, 16, 18, 17, 20, 19],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 6, 8, 7, 9, 14, 15, 17, 16, 18, 20, 19],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 10, 12, 11, 14, 13, 15, 17, 16, 19, 18, 20],
  [4, 0, 3, 11, 13, 10, 2, 5, 1, 12, 16, 18, 15, 20, 17, 7, 9, 6, 14, 8, 19],
  [4, 18, 16, 3, 0, 15, 9, 7, 19, 6, 13, 11, 20, 10, 14, 5, 2, 17, 1, 8, 12],
  [0, 2, 1, 7, 6, 8, 4, 3, 5, 9, 11, 10, 12, 14, 13, 16, 15, 17, 19, 18, 20],
  [5, 1, 3, 2, 4, 0, 8, 9, 6, 7, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 20],
  [20, 14, 19, 11, 16, 7, 13, 18, 9, 4, 12, 17, 8, 2, 5, 10, 15, 6, 0, 3, 1],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 15, 17, 16, 19, 18, 10, 12, 11, 14, 13, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 15, 16, 18, 17, 19, 10, 11, 13, 12, 14, 20],
  [0, 6, 7, 10, 11, 14, 1, 2, 8, 12, 3, 4, 9, 13, 5, 15, 16, 19, 20, 17, 18],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 15, 17, 16, 18, 20, 6, 8, 7, 9, 14, 19],
  [0, 2, 1, 4, 3, 5, 11, 10, 12, 13, 7, 6, 8, 9, 14, 16, 15, 17, 18, 20, 19]]
def exceptions : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

-- Each integer represents a column of a truth table; each row represents a graph.
def top (width : Nat) := 2^(2^width)-1
def col (width hi j : Nat) :=
  if j < width then (top width / (2^(2^j)+1)) <<< 2^j
  else if hi.testBit (j-width) then top width else 0
def allOf (U : Nat) (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc &&& f x) U
def anyOf (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc ||| f x) 0
def present (m : Nat) := (List.range 21).filter m.testBit

def cliqueWord (w p s : Nat) := allOf (top w) (present (inside s)) (col w p)
def indepWord (w p s : Nat) := top w ^^^ anyOf (present (inside s)) (col w p)
def maxWord (w p s : Nat) :=
  cliqueWord w p s &&&
    (top w ^^^ anyOf ((List.range 7).filter fun v => !s.testBit v)
      (fun v => cliqueWord w p (s ||| 2^v)))
def stableWord (w p s : Nat) :=
  indepWord w p s &&&
    (top w ^^^ anyOf ((List.range 127).map Nat.succ |>.filter fun q => s &&& q == 0)
      (maxWord w p))
def dropWord (w p : Nat) (perm : List Nat) :=
  (List.range 21).foldl (fun acc j =>
    let x := col w p j
    let y := col w p (perm[j]?.getD 21)
    (x &&& (top w ^^^ y)) ||| ((top w ^^^ (x ^^^ y)) &&& acc)) 0

def knownWord (w p : Nat) :=
  anyOf (exceptions.filter fun g => g >>> w == p) (fun g => 2^(g % (2^w)))
def coveredWord (w p : Nat) :=
  (permutationsE.foldl (fun acc e => acc ||| dropWord w p e) 0) |||
    anyOf (List.range 128) (stableWord w p) ||| knownWord w p


private def rawCol : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, j => if w=j then top w <<< 2^w else
      rawCol w j * (1 + 2^(2^w))

private theorem rawCol_bound (w j : Nat) : rawCol w j < 2^(2^w) := by
  induction w with
  | zero => simp [rawCol]
  | succ w ih =>
    have hp : 0 < 2^(2^w) := by positivity
    rw [rawCol, pow_succ 2 w, show 2^w * 2 = 2^w + 2^w by omega, pow_add]
    split
    · rw [Nat.shiftLeft_eq, top]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    · have h : rawCol w j ≤ 2^(2^w)-1 := by omega
      calc rawCol w j * (1+2^(2^w)) ≤ (2^(2^w)-1) * (1+2^(2^w)) := Nat.mul_le_mul_right _ h
           _ < _ := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^(2^w))]

private theorem raw_fold (w j i : Nat) :
    (rawCol w j * (1+2^(2^w))).testBit i =
      if i < 2^w then (rawCol w j).testBit i else (rawCol w j).testBit (i-2^w) := by
  rw [show rawCol w j * (1+2^(2^w)) = 2^(2^w)*rawCol w j + rawCol w j by ring,
    Nat.testBit_two_pow_mul_add _ (rawCol_bound w j)]

private theorem rawCol_at (w j i : Nat) (hj : j < w) (hi : i < 2^w) :
    (rawCol w j).testBit i = i.testBit j := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [rawCol]
    by_cases h : i < 2^w
    · by_cases k : w=j
      · subst j
        simp [Nat.testBit_shiftLeft, Nat.not_le.mpr h, Nat.testBit_lt_two_pow h]
      · have hjw : j < w := by omega
        simp [k, raw_fold, h, ih i hjw h]
    · have le : 2^w ≤ i := by omega
      have small : i-2^w < 2^w := by rw [pow_succ] at hi; omega
      have hform : i = 2^w + (i-2^w) := by omega
      by_cases k : w=j
      · subst j
        simp only [if_true, Nat.testBit_shiftLeft, decide_eq_true le, Bool.true_and,
          top, Nat.testBit_two_pow_sub_one, decide_eq_true small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
        rfl
      · have hjw : j < w := by omega
        simp only [if_neg k, raw_fold, if_neg h]
        rw [ih _ hjw small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_gt hjw]

private theorem columns_match : ∀ j : Fin 21, col 21 0 j = rawCol 21 j := by decide +kernel

private theorem col_at {i j : Nat} (hi : i < 2^21) (hj : j < 21) :
    (col 21 0 j).testBit i = i.testBit j := by
  rw [columns_match ⟨j,hj⟩, rawCol_at _ _ _ hj hi]

private theorem all_at_aux (xs : List Nat) (f : Nat → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc &&& f x) u).testBit i = true ↔
      u.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem any_at_aux {α : Type} (xs : List α) (f : α → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc ||| f x) u).testBit i = true ↔
      u.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

private theorem top_at {w i : Nat} (hi : i < 2^w) : (top w).testBit i = true :=
  (Nat.testBit_two_pow_sub_one (2^w) i).trans (decide_eq_true hi)

private theorem all_at (xs : List Nat) (f : Nat → Nat) {i : Nat} (hi : i<2^21) :
    (allOf (top 21) xs f).testBit i = true ↔ ∀ x ∈ xs, (f x).testBit i = true := by
  simp only [allOf, all_at_aux, top_at hi, true_and]

private theorem any_at (xs : List Nat) (f : Nat → Nat) (i : Nat) :
    (anyOf xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  simp only [anyOf, any_at_aux, Nat.zero_testBit, Bool.false_eq_true, false_or]
private theorem inside_small_fin : ∀ q : Fin 128, inside q < 2^21 := by decide +kernel

private theorem inside_small (q : Nat) : inside q < 2^21 := by
  by_cases h : q < 128
  · exact inside_small_fin ⟨q,h⟩
  · unfold inside
    rw [getElem?_neg]
    · decide
    · exact h

private theorem incl_bits {m g : Nat} (hm : m < 2^21) :
    (∀ j ∈ present m, g.testBit j = true) ↔ m &&& g = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have := h j (by simp [present,hj,hmj])
      simp [hmj,this]
    · simp [hmj]
  · intro eqn j hj
    have hjm : m.testBit j = true := by simpa [present] using (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simpa [hjm] using this

private theorem disj_bits {m g : Nat} (hm : m < 2^21) :
    (¬ ∃ j ∈ present m, g.testBit j = true) ↔ m &&& g = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have ng : ¬g.testBit j = true := fun hg => h ⟨j,by simp [present,hj,hmj],hg⟩
      simp [hmj,ng]
    · simp [hmj]
  · intro eqn ⟨j,hj,hg⟩
    have hjm : m.testBit j = true := (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simp [hjm,hg] at this

private theorem clique_at {g : Nat} (hg : g<2^21) (q : Nat) :
    (cliqueWord 21 0 q).testBit g = true ↔ inside q &&& g = inside q := by
  rw [cliqueWord, all_at _ _ hg, ← incl_bits (inside_small q)]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem indep_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (indepWord 21 0 s).testBit g = true ↔ Indep g s := by
  rw [indepWord, Nat.testBit_xor]
  simp only [top_at hg, Bool.true_xor,
    Bool.not_eq_true']
  rw [← Bool.not_eq_true, any_at, Indep, ← disj_bits (inside_small s)]
  apply not_congr; apply exists_congr; intro j
  constructor <;> rintro ⟨hj,H⟩ <;> refine ⟨hj,?_⟩
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)] at H
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem max_at {g : Nat} (hg : g<2^21) (q : Nat) (hpos : q≠0) :
    (maxWord 21 0 q).testBit g = true ↔ MaxClique g q := by
  simp only [maxWord, Nat.testBit_and, Bool.and_eq_true, clique_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, MaxClique]
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨hpos,hc,?_⟩
    intro v hv hcl
    exact hn ⟨v.val, by simp [hv], hcl⟩
  · rintro ⟨_,hc,hn⟩
    refine ⟨hc,?_⟩
    rintro ⟨v,hv,hcl⟩
    simp only [List.mem_filter,List.mem_range,Bool.not_eq_true'] at hv
    exact hn ⟨v,hv.1⟩ (by simpa using hv.2) hcl

private theorem stable_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (stableWord 21 0 s).testBit g = true ↔ Stable g s := by
  simp only [stableWord, Nat.testBit_and, Bool.and_eq_true, indep_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, Stable]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q hq hmax hdisj
    have h0 := hmax.1
    have hmem : q ∈ (List.range 127).map Nat.succ := by
      exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega), by omega⟩
    exact h ⟨q, List.mem_filter.mpr ⟨hmem,by simp [hdisj]⟩, (max_at hg q h0).2 hmax⟩
  · rintro h ⟨q,hq,hmax⟩
    rcases List.mem_filter.mp hq with ⟨hmem,hd⟩
    rcases List.mem_map.mp hmem with ⟨k,hk,rfl⟩
    exact h _ (by have := List.mem_range.mp hk; omega) ((max_at hg _ (by omega)).1 hmax)
      (beq_iff_eq.mp hd)
private theorem mod_next_bit (x j : Nat) :
    x % 2^(j+1) = x % 2^j + (if x.testBit j then 2^j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^j) (by decide : 0 < 2)
  by_cases b : x / 2^j % 2 = 1
  · simp [b]
  · simp [show x / 2^j % 2 = 0 by omega]

private theorem next_lt_bit (g h j : Nat) :
    ((g.testBit j && !h.testBit j) ||
     (!(g.testBit j ^^ h.testBit j) && decide (h % 2^j < g % 2^j))) =
        decide (h % 2^(j+1) < g % 2^(j+1)) := by
  rw [mod_next_bit, mod_next_bit]
  have hg := Nat.mod_lt g (by positivity : 0 < 2^j)
  have hh := Nat.mod_lt h (by positivity : 0 < 2^j)
  cases g.testBit j <;> cases h.testBit j <;> simp <;> omega

private theorem perm_index_bound :
    ∀ e ∈ permutationsE, ∀ k : Fin 21, e[k.val]?.getD 21 < 21 := by
  intro e he
  have h : permutationsE.all (fun el =>
      (List.range 21).all (fun k => decide (el[k]?.getD 21 < 21))) = true := by decide +kernel
  intro k
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) k.val
    (List.mem_range.mpr k.isLt))

theorem no_drop (g h : Nat) (hg : g<2^21) (hh : h<2^21) (hle : g≤h)
    (e : List Nat) (he : e ∈ permutationsE)
    (bits : ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (dropWord 21 0 e).testBit g = false := by
  let step := fun (acc j : Nat) =>
    let x := col 21 0 j
    let y := col 21 0 (e[j]?.getD 21)
    (x &&& (top 21 ^^^ y)) ||| ((top 21 ^^^ (x ^^^ y)) &&& acc)
  have comp (j : Nat) (hj : j ≤ 21) :
      ((List.range j).foldl step 0).testBit g = decide (h % 2^j < g % 2^j) := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have hj' : j < 21 := by omega
      rw [List.range_succ, List.foldl_append]
      have bc : g.testBit (e[j]?.getD 21) = h.testBit j := (bits ⟨j,hj'⟩).symm
      have hb : e[j]?.getD 21 < 21 := perm_index_bound e he ⟨j,hj'⟩
      simp only [List.foldl_cons, List.foldl_nil, step, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_xor, col_at hg hj', col_at hg hb, bc, ih (by omega)]
      have ht : (top 21).testBit g = true := by
        simpa only [top, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hg
      simpa only [ht, Bool.true_xor, Fin.val_mk] using next_lt_bit g h j
  change ((List.range 21).foldl step 0).testBit g = false
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh, Nat.not_lt.mpr hle, decide_false]
    using comp 21 (by decide)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem sieve_all : coveredWord 21 0 = top 21 := by decide +kernel

theorem classified (g : Nat) (hg : g < 2^21)
    (hc : ∀ e ∈ permutationsE, ∃ h, g ≤ h ∧ h < 2^21 ∧
      ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (∃ s < 128, Stable g s) ∨ g ∈ exceptions := by
  have H : (coveredWord 21 0).testBit g = true := by
    rw [sieve_all]
    exact top_at hg
  simp only [coveredWord, Nat.testBit_or, Bool.or_eq_true] at H
  rcases H with (hD | hA) | hK
  · have dropped := (any_at_aux permutationsE (dropWord 21 0) 0 g).mp hD
    obtain ⟨e, he, hd⟩ := dropped.resolve_left (by simp)
    obtain ⟨h, hle, hh, bits⟩ := hc e he
    rw [no_drop g h hg hh hle e he bits] at hd
    contradiction
  · obtain ⟨s, hs, ha⟩ := (any_at (List.range 128) (stableWord 21 0) g).mp hA
    exact Or.inl ⟨s, List.mem_range.mp hs, (stable_at hg s).1 ha⟩
  · right
    change (anyOf (exceptions.filter fun x => x >>> 21 == 0)
      (fun x => 2 ^ (x % 2^21))).testBit g = true at hK
    obtain ⟨x, hx, xe⟩ := (any_at _ _ g).mp hK
    have hxmem := (List.mem_filter.mp hx).1
    have hquot := beq_iff_eq.mp (List.mem_filter.mp hx).2
    rw [Nat.shiftRight_eq_div_pow] at hquot
    have hlt : x < 2^21 := (Nat.div_eq_zero_iff.mp hquot).resolve_left (by decide)
    have xeq : x % 2^21 = g := of_decide_eq_true ((Nat.testBit_two_pow).symm.trans xe)
    have xg : x = g := (Nat.mod_eq_of_lt hlt).symm.trans xeq
    exact xg ▸ hxmem

end SevenMasks

/- ## Decision trees for the exceptional graphs -/

namespace SevenMasks

/-- Vertex masks of triples of distinct vertices. -/
def triples : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]

def Extends (g r : Nat) : Prop :=
  ∃ s < 128, Indep r s ∧
    ∀ q < 128, MaxClique g q → s &&& q ≠ 0 ∨ inside q &&& r ≠ 0

private inductive RedTree where
  | pick (s : Nat)
  | triangle (q : Nat)
  | split (i : Nat) (blue red : RedTree)

private def testMax (g q : Nat) : Bool :=
  q != 0 && (inside q &&& g == inside q) &&
    (List.range 7).all (fun i => q.testBit i || (inside (q ||| 2^i) &&& g != inside (q ||| 2^i)))

private theorem testMax_of {g q : Nat} (h : MaxClique g q) : testMax g q = true := by
  simp only [testMax, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  refine ⟨⟨h.1, h.2.1⟩, fun i hi => ?_⟩
  cases hb : q.testBit i with
  | false => exact Or.inr (h.2.2 ⟨i,hi⟩ hb)
  | true => exact Or.inl rfl

/-- The two masks store the edges that have already been found red and blue.
At a leaf the same vertex set works for every completion of those colors. -/
private def testTree (g : Nat) (qs : List Nat) : RedTree → Nat → Nat → Bool
  | .pick s, lo, blue =>
    decide (s < 128) && (inside s &&& g &&& blue == inside s &&& g) &&
      qs.all (fun q => (s &&& q != 0) || (inside q &&& lo != 0))
  | .triangle q, lo, _ => triples.contains q && (inside q &&& lo == inside q)
  | .split i off on, lo, blue =>
    testTree g qs off lo (blue ||| 2^i) && testTree g qs on (lo ||| 2^i) blue

private def verifies (g : Nat) (t : RedTree) : Bool :=
  testTree g ((List.range 128).filter (testMax g)) t 0 0

private theorem trim_blue {x g r blue : Nat} (h : x &&& g &&& blue = x &&& g)
    (hg : r &&& g = r) (hb : blue &&& r = 0) : x &&& r = 0 := by
  calc
    x &&& r = (x &&& g) &&& r := by rw [Nat.and_assoc, Nat.and_comm g r, hg]
    _ = (x &&& g &&& blue) &&& r := by rw [h]
    _ = 0 := by rw [Nat.and_assoc (x &&& g), hb, Nat.and_zero]

private theorem trim_red {x lo r : Nat} (hr : lo &&& r = lo) :
    x &&& lo &&& r = x &&& lo := by rw [Nat.and_assoc, hr]

private theorem tree_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q)
    {qs : List Nat} (hq : ∀ q < 128, MaxClique g q → q ∈ qs)
    (t : RedTree) (lo blue : Nat) (hl : lo &&& r = lo) (hb : blue &&& r = 0)
    (h : testTree g qs t lo blue = true) : Extends g r := by
  induction t generalizing lo blue with
  | pick s =>
    simp only [testTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at h
    refine ⟨s,h.1.1,trim_blue h.1.2 hg hb,?_⟩
    intro q hq' hm
    rcases h.2 q (hq q hq' hm) with hit | red
    · exact Or.inl hit
    · right
      intro hz
      apply red
      rw [← trim_red (x := inside q) hl, Nat.and_right_comm (inside q), hz, Nat.zero_and]
  | triangle q =>
    simp only [testTree, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    apply (ht q h.1 ?_).elim
    simpa only [h.2] using (trim_red (x := inside q) hl)
  | split i off on ih₀ ih₁ =>
    simp only [testTree, Bool.and_eq_true] at h
    obtain ⟨h₀,h₁⟩ := h
    cases hi : r.testBit i with
    | false =>
      apply ih₀ lo (blue ||| 2^i) hl _ h₀
      simp [Nat.and_or_distrib_right, hb, Nat.two_pow_and, hi]
    | true =>
      apply ih₁ (lo ||| 2^i) blue _ hb h₁
      simp [Nat.and_or_distrib_right, hl, Nat.two_pow_and, hi]

private theorem verifies_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) {t : RedTree}
    (hv : verifies g t = true) : Extends g r := by
  apply tree_sound hg ht (qs := (List.range 128).filter (testMax g)) _ t 0 0 (by simp) (by simp) hv
  exact fun q hq hm => List.mem_filter.mpr ⟨List.mem_range.mpr hq,testMax_of hm⟩

end SevenMasks

namespace SevenMasks

/-- The 49 seven-vertex graph representatives without a stable transversal. -/
def exceptionalMasks : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

private def redCertificates : List (Nat × RedTree) := [
  (236, (.split 2 (.pick 103) (.pick 120))),
  (1260, (.split 2 (.pick 71) (.pick 120))),
  (3308, (.split 2 (.pick 71) (.pick 120))),
  (3948, (.split 2 (.pick 71) (.pick 104))),
  (7916, (.split 2 (.pick 71) (.split 3 (.pick 75) (.split 6 (.pick 85) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (34028, (.split 2 (.pick 7) (.pick 120))),
  (35052, (.split 2 (.pick 7) (.pick 120))),
  (35185, (.split 0 (.pick 7) (.pick 120))),
  (36076, (.split 2 (.pick 7) (.pick 120))),
  (36274, (.split 1 (.pick 7) (.pick 120))),
  (36716, (.split 2 (.pick 7) (.pick 104))),
  (36724, (.split 2 (.pick 7) (.pick 112))),
  (39584, (.split 5 (.pick 15) (.pick 49))),
  (39585, (.split 12 (.pick 53) (.pick 74))),
  (39587, (.split 9 (.pick 57) (.pick 70))),
  (39657, (.split 0 (.pick 7) (.pick 104))),
  (40684, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (101612, (.split 2 (.pick 7) (.pick 120))),
  (101740, (.split 2 (.pick 7) (.pick 120))),
  (102252, (.split 2 (.pick 7) (.pick 104))),
  (104012, (.split 2 (.pick 7) (.pick 104))),
  (104020, (.split 15 (.pick 77) (.pick 50))),
  (104022, (.split 4 (.pick 11) (.pick 84))),
  (104052, (.split 16 (.pick 114) (.split 5 (.pick 13) (.pick 112)))),
  (104096, (.split 5 (.pick 15) (.pick 112))),
  (104100, (.split 10 (.pick 43) (.pick 84))),
  (104108, (.split 15 (.pick 85) (.pick 42))),
  (104156, (.split 2 (.pick 7) (.pick 104))),
  (104172, (.split 2 (.pick 7) (.split 16 (.pick 106) (.split 6 (.pick 21) (.split 12 (.pick 116) (.split 3 (.pick 11) (.split 9 (.pick 120) (.triangle 25)))))))),
  (104177, (.split 0 (.pick 7) (.pick 40))),
  (104180, (.split 2 (.pick 7) (.pick 112))),
  (106208, (.split 5 (.pick 15) (.pick 112))),
  (106209, (.split 5 (.pick 13) (.pick 112))),
  (106220, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 12 (.pick 116) (.split 9 (.pick 120) (.split 5 (.split 10 (.split 7 (.split 15 (.split 6 (.pick 85) (.triangle 25)) (.split 11 (.pick 42) (.triangle 38))) (.pick 104)) (.pick 84)) (.pick 3))))))),
  (106353, (.split 0 (.pick 7) (.split 5 (.pick 13) (.split 8 (.pick 22) (.split 10 (.pick 41) (.split 11 (.pick 50) (.triangle 35))))))),
  (106354, (.split 1 (.pick 7) (.pick 104))),
  (112468, (.split 15 (.pick 77) (.pick 50))),
  (112492, (.split 2 (.pick 7) (.pick 72))),
  (112500, (.split 2 (.pick 7) (.pick 112))),
  (128876, (.split 2 (.pick 7) (.pick 72))),
  (128884, (.split 2 (.pick 7) (.pick 80))),
  (237292, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 9 (.pick 120) (.triangle 25)))))),
  (241524, (.split 2 (.pick 7) (.pick 9))),
  (255574, (.split 4 (.pick 11) (.pick 20))),
  (255655, (.split 0 (.pick 11) (.split 1 (.pick 21) (.split 9 (.pick 25) (.split 2 (.pick 38) (.triangle 7)))))),
  (255662, (.split 3 (.pick 11) (.pick 20))),
  (257772, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 10 (.pick 37) (.split 16 (.pick 74) (.split 17 (.pick 84) (.triangle 70)))))))),
  (257905, (.split 5 (.pick 13) (.pick 96))),
  (515820, (.split 2 (.pick 7) (.pick 40)))]

private theorem all_verified :
    redCertificates.all (fun pair => verifies pair.1 pair.2) = true := by decide +kernel

/-- Local extension for the exceptional graph representatives. -/
theorem exceptional_extends {g r : Nat} (he : g ∈ exceptionalMasks) (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) : Extends g r := by
  have hk : redCertificates.map Prod.fst = exceptionalMasks := by decide
  rw [← hk] at he
  obtain ⟨pair,hpair,hg'⟩ := List.mem_map.mp he
  cases pair with
  | mk g' t =>
    change g' = g at hg'
    subst g'
    exact verifies_sound hg ht (List.all_eq_true.mp all_verified (g,t) hpair)

end SevenMasks

/- ## Vertex masks and finite sets -/

namespace SevenMasks

open Finset

def vset (s : ℕ) : Finset (Fin 7) :=
  univ.filter (fun i => s.testBit i.val)

@[simp] theorem mem_vset (s : ℕ) (i : Fin 7) :
    i ∈ vset s ↔ s.testBit i.val = true := by
  simp [vset]

theorem vset_or_single (s : ℕ) (v : Fin 7) :
    vset (s ||| 2 ^ v.val) = insert v (vset s) := by
  ext i
  by_cases h : i = v
  · subst i
    simp [Nat.testBit_or]
  · have hv : v.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [Nat.testBit_or, h, hv]

theorem exists_vset (q : Finset (Fin 7)) : ∃ s < 128, q = vset s := by
  induction q using Finset.induction_on with
  | empty => exact ⟨0, by decide, by simp [vset]⟩
  | insert v q _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      exact ⟨s ||| 2 ^ v.val, show s ||| 2 ^ v.val < 2 ^ 7 from
        Nat.or_lt_two_pow hs (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt),
        (vset_or_single s v).symm⟩

theorem vset_inter_nonempty_iff (s t : ℕ) (hs : s < 128) (_ht : t < 128) :
    (vset s ∩ vset t).Nonempty ↔ s &&& t ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h
    obtain ⟨hsi, hti⟩ := Finset.mem_inter.mp hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
    simp [Nat.testBit_and, (mem_vset _ _).mp hsi, (mem_vset _ _).mp hti] at hbit
  · intro h
    by_contra he
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · by_cases hb : s.testBit i = true
      · have ht : t.testBit i ≠ true := fun hti =>
          he ⟨⟨i, hi⟩, Finset.mem_inter.mpr ⟨(mem_vset _ _).mpr hb, (mem_vset _ _).mpr hti⟩⟩
        simp [Nat.testBit_and, hb, Bool.eq_false_iff.mpr ht]
      · simp [Nat.testBit_and, Bool.eq_false_iff.mpr hb]
    · have hsi : s < 2 ^ i :=
        hs.trans_le (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, Nat.testBit_lt_two_pow hsi]

theorem maximal_clique_iff_insert (G : SimpleGraph (Fin 7)) (q : Finset (Fin 7)) :
    Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q ↔
      G.IsClique (q : Set (Fin 7)) ∧
        ∀ v ∉ q, ¬ G.IsClique ((insert v q : Finset (Fin 7)) : Set (Fin 7)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v hv hcl
    exact hv (h.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  · rintro ⟨hq, hno⟩
    refine ⟨hq, ?_⟩
    intro t hcl hqt v hvt
    by_contra hv
    exact hno v hv (hcl.subset (Finset.insert_subset hvt hqt))

end SevenMasks

/- ## Encoding the edges of a simple graph -/

namespace SevenGraphs
open SimpleGraph

private def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun k => f (k+1)))

private theorem pack_test (n i : ℕ) (f : ℕ → Bool) :
    (pack n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ j => simpa [pack, Nat.testBit_bit_succ] using ih j (fun k => f (k+1))

private theorem pack_bound (n : ℕ) (f : ℕ → Bool) : pack n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [pack, pow_succ]
    cases f 0 <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

def edgeNo (i j : Fin 7) : ℕ := j.val * (j.val - 1) / 2 + i.val

def lo : Fin 21 → Fin 7 := ![0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
def hi : Fin 21 → Fin 7 := ![1,2,2,3,3,3,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6]

private theorem pair_ok : ∀ k : Fin 21,
    lo k < hi k ∧ edgeNo (lo k) (hi k) = k.val := by decide
private theorem edge_ok : ∀ i j : Fin 7, i < j →
    ∃ k : Fin 21, edgeNo i j = k.val ∧ lo k = i ∧ hi k = j := by decide

noncomputable def graphMask (G : SimpleGraph (Fin 7)) : ℕ := by
  classical
  exact pack 21 fun k => if h : k < 21 then decide (G.Adj (lo ⟨k,h⟩) (hi ⟨k,h⟩)) else false

theorem maskBound (G : SimpleGraph (Fin 7)) : graphMask G < 2^21 := pack_bound _ _

theorem adjBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hij : i < j) :
    (graphMask G).testBit (edgeNo i j) = true ↔ G.Adj i j := by
  obtain ⟨k,h,hi',hj'⟩ := edge_ok i j hij
  simp [graphMask, pack_test, h, k.isLt, hi', hj']

theorem subMask {R G : SimpleGraph (Fin 7)} (hRG : R ≤ G) :
    graphMask R &&& graphMask G = graphMask R := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 21
  · let e : Fin 21 := ⟨k,hk⟩
    have he := pair_ok e
    by_cases h : (graphMask R).testBit k = true
    · have hr := (adjBit R (lo e) (hi e) he.1).mp (he.2.symm ▸ h)
      have hg := (adjBit G (lo e) (hi e) he.1).mpr (hRG hr)
      rw [he.2] at hg
      change (graphMask G).testBit k = true at hg
      simp [h,hg]
    · simp_all
  · simp [graphMask, pack_test, hk]

end SevenGraphs

/- ## Cliques and independent sets in the graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem inside_table : ∀ q : Fin 128, inside q.val < 2^21 ∧
    ∀ k : Fin 21, (inside q.val).testBit k.val =
      (q.val.testBit (lo k).val && q.val.testBit (hi k).val) := by decide

private theorem and_all (m n : ℕ) :
    m &&& n = m ↔ ∀ k, m.testBit k = true → n.testBit k = true := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem and_none (m n : ℕ) :
    m &&& n = 0 ↔ ∀ k, m.testBit k = true → n.testBit k = false := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem bitPair {q k : ℕ} (hq : q < 128) (h : (inside q).testBit k = true) :
    ∃ i j : Fin 7, i < j ∧ i ∈ vset q ∧ j ∈ vset q ∧ edgeNo i j = k := by
  have ht := inside_table ⟨q,hq⟩
  have hk : k < 21 := by
    by_contra! hn
    have hb : inside q < 2^k := ht.1.trans_le (Nat.pow_le_pow_right (by decide) hn)
    exact Bool.noConfusion (h.symm.trans (Nat.testBit_lt_two_pow hb))
  let e : Fin 21 := ⟨k,hk⟩
  have hh := ht.2 e
  have hm := Bool.and_eq_true_iff.mp (hh.symm.trans h)
  exact ⟨lo e, hi e, (pair_ok e).1, (mem_vset ..).mpr hm.1,
      (mem_vset ..).mpr hm.2, (pair_ok e).2⟩

private theorem pairBit {q : ℕ} (hq : q < 128) {i j : Fin 7}
    (hij : i < j) (hi' : i ∈ vset q) (hj' : j ∈ vset q) :
    (inside q).testBit (edgeNo i j) = true := by
  obtain ⟨e,he,hl,hh⟩ := edge_ok i j hij
  simpa [he, hl, hh, (mem_vset ..).mp hi', (mem_vset ..).mp hj'] using (inside_table ⟨q,hq⟩).2 e

theorem clique_mask (G : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    inside q &&& graphMask G = inside q ↔ G.IsClique (vset q : Set (Fin 7)) := by
  rw [and_all]
  constructor
  · intro h i hi' j hj' hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact (adjBit G i j hlt).mp (h _ (pairBit hq hlt hi' hj'))
    · exact ((adjBit G j i hgt).mp (h _ (pairBit hq hgt hj' hi'))).symm
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact (adjBit G i j hij).mpr (h hi' hj' hij.ne)

theorem indep_mask (R : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    Indep (graphMask R) q ↔ R.IsIndepSet (vset q : Set (Fin 7)) := by
  unfold Indep
  rw [and_none]
  constructor
  · intro h i hi' j hj' hn hadj
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Bool.noConfusion (((adjBit R i j hlt).mpr hadj).symm.trans
          (h _ (pairBit hq hlt hi' hj')))
    · exact Bool.noConfusion (((adjBit R j i hgt).mpr hadj.symm).symm.trans
          (h _ (pairBit hq hgt hj' hi')))
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact Bool.eq_false_iff.mpr (fun hb => h hi' hj' hij.ne ((adjBit R i j hij).mp hb))

end SevenGraphs

/- ## Interpreting a transversal certificate -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

private theorem triple_valid : ∀ q ∈ triples, q < 128 ∧ (vset q).card = 3 := by decide

theorem noTriangle (R : SimpleGraph (Fin 7)) (ht : R.CliqueFree 3) :
    ∀ q ∈ triples, inside q &&& graphMask R ≠ inside q := by
  intro q hq h
  obtain ⟨hb,hc⟩ := triple_valid q hq
  exact ht _ ⟨(clique_mask R hb).mp h, hc⟩

theorem realize (G R : SimpleGraph (Fin 7)) (h : Extends (graphMask G) (graphMask R)) :
    ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
      ∀ q : Finset (Fin 7), q.Nonempty →
        Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  obtain ⟨s,hs,hI,hcover⟩ := h
  refine ⟨vset s, (indep_mask R hs).mp hI, ?_⟩
  intro t ht hmax
  obtain ⟨q,hq,rfl⟩ := exists_vset t
  have hM := (maximal_clique_iff_insert G _).mp hmax
  have hq0 : q ≠ 0 := by rintro rfl; simp [vset] at ht
  have hmc : MaxClique (graphMask G) q := by
    refine ⟨hq0,(clique_mask G hq).mpr hM.1,?_⟩
    intro v hv hbad
    have bound : q ||| 2^v.val < 2^7 :=
      Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt)
    have hx := (clique_mask G bound).mp hbad
    rw [vset_or_single] at hx
    exact hM.2 v (by simp [hv]) hx
  rcases hcover q hq hmc with hit | red
  · obtain ⟨v,hv⟩ := (vset_inter_nonempty_iff s q hs hq).mpr hit
    exact Or.inl ⟨v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  · right
    by_contra! hn
    apply red
    apply (indep_mask R hq).mpr
    intro i hi j hj _
    exact hn i hi j hj
end SevenGraphs

/- ## Vertex permutations and the canonical graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph

private def edgeRow (m : Fin 36) := permutationsE[m.val]?.getD []
private def inverseVertex (m : Fin 36) (i : Fin 7) : Fin 7 :=
  let p := permutations[m.val]?.getD []
  ⟨p.idxOf i.val % 7, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem perm_data :
    permutationsE = (List.finRange 36).map edgeRow ∧
    (∀ (m : Fin 36) (i j : Fin 7), inverseVertex m i = inverseVertex m j → i = j) ∧
    (∀ (m : Fin 36) (k : Fin 21),
       ((edgeRow m)[k.val]?.getD 21) =
         edgeNo (min (inverseVertex m (lo k)) (inverseVertex m (hi k)))
                (max (inverseVertex m (lo k)) (inverseVertex m (hi k)))) := by decide

private theorem unsortedBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hne : i ≠ j) :
    (graphMask G).testBit (edgeNo (min i j) (max i j)) = true ↔ G.Adj i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using adjBit G i j h
  · simpa [min_eq_right h.le, max_eq_left h.le, G.adj_comm] using adjBit G j i h

theorem perm_not_smaller (G : SimpleGraph (Fin 7))
    (hmin : ∀ σ : Equiv.Perm (Fin 7), graphMask G ≤ graphMask (G.comap σ))
    (e : List ℕ) (he : e ∈ permutationsE) :
    ∃ h : ℕ, graphMask G ≤ h ∧ h < 2^21 ∧ ∀ k : Fin 21,
        h.testBit k.val = (graphMask G).testBit (e[k.val]?.getD 21) := by
  rw [perm_data.1] at he
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  have inj : Function.Injective (inverseVertex m) := fun _ _ h => perm_data.2.1 m _ _ h
  let σ := Equiv.ofBijective (inverseVertex m) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨graphMask (G.comap σ),hmin σ,maskBound _,?_⟩
  intro k
  have hlt := (pair_ok k).1
  have a := adjBit (G.comap σ) (lo k) (hi k) hlt
  rw [(pair_ok k).2] at a
  have b := unsortedBit G (inverseVertex m (lo k)) (inverseVertex m (hi k)) (inj.ne hlt.ne)
  rw [perm_data.2.2 m k]
  apply Bool.eq_iff_iff.mpr
  exact a.trans b.symm
end SevenGraphs

/- ## Reduction to a minimum representative under relabelling -/

namespace SevenCanonical

open SimpleGraph Finset

def colorable (G R : SimpleGraph (Fin 7)) : Prop :=
  ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
    ∀ q : Finset (Fin 7), q.Nonempty →
      Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private theorem of_comap (G R : SimpleGraph (Fin 7)) (σ : Equiv.Perm (Fin 7))
    (h : colorable (G.comap σ) (R.comap σ)) : colorable G R := by
  obtain ⟨B, hind, hit⟩ := h
  refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
    intro x hx y hy hn hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hind hi hj (ne_of_apply_ne σ hn) hadj
  · intro q hq hmax
    let p := q.map σ.symm.toEmbedding
    have memP {i : Fin 7} : i ∈ p ↔ σ i ∈ q := Finset.mem_map_equiv
    have maxP : Maximal (fun t : Finset (Fin 7) =>
        (G.comap σ).IsClique (t : Set (Fin 7))) p := by
      constructor
      · intro i hi j hj hne
        exact hmax.1 (memP.mp hi) (memP.mp hj) (σ.injective.ne hne)
      · intro t hcl hpt i hit'
        have projected : G.IsClique ((t.map σ.toEmbedding : Finset (Fin 7)) : Set (Fin 7)) := by
          intro x hx y hy hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hcl ha hb (ne_of_apply_ne σ hne)
        have covers : q ⊆ t.map σ.toEmbedding := by
          intro x hx
          apply Finset.mem_map_equiv.mpr
          apply hpt
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact memP.mpr (hmax.2 projected covers (Finset.mem_map.mpr ⟨i, hit', rfl⟩))
    rcases hit p hq.map maxP with ⟨i, hi, hb⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl ⟨σ i, memP.mp hi, Finset.mem_map.mpr ⟨i, hb, rfl⟩⟩
    · exact Or.inr ⟨σ i, memP.mp hi, σ j, memP.mp hj, hij⟩

theorem of_minimal (encode : SimpleGraph (Fin 7) → ℕ)
    (finiteCase : ∀ G R : SimpleGraph (Fin 7),
      (∀ σ : Equiv.Perm (Fin 7), encode G ≤ encode (G.comap σ)) →
      R ≤ G → R.CliqueFree 3 → colorable G R) :
    ∀ G R : SimpleGraph (Fin 7), R ≤ G → R.CliqueFree 3 → colorable G R := by
  classical
  intro G R hRG htri
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin 7) => encode (G.comap π)) Finset.univ_nonempty
  apply of_comap G R σ
  apply finiteCase
  · intro τ
    exact hmin (τ.trans σ) (Finset.mem_univ _)
  · exact fun _ _ h => hRG h
  · exact htri.comap (SimpleGraph.Iso.comap σ R).isContained

end SevenCanonical

/- ## Restoring the original link and its isolated vertices -/

open SimpleGraph Finset

private theorem imageClique {U V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : U → V)
    {s : Finset U} (hs : (G.comap f).IsClique (s : Set U)) :
    G.IsClique (s.image f : Set V) := by
  rintro _ hx _ hy hne
  obtain ⟨x, hsx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hsy, rfl⟩ := Finset.mem_image.mp hy
  exact hs hsx hsy (ne_of_apply_ne f hne)

private theorem transferSeven (finiteCase :
    ∀ (G R : SimpleGraph (Fin 7)), R ≤ G → R.CliqueFree 3 →
      ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
        ∀ q : Finset (Fin 7), q.Nonempty →
          Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) : OMA.R_Erdos151_erdos_151_R3.H1 := by
  classical
  intro n G R N hRG htri hbound
  let S := N.filter fun x => ∃ y ∈ N, G.Adj x y
  have subN : S ⊆ N := Finset.filter_subset _ _
  have active {x y} (hx : x ∈ N) (hy : y ∈ N) (h : R.Adj x y) : x ∈ S :=
    Finset.mem_filter.mpr ⟨hx, y, hy, hRG h⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    let : Nonempty (↥S) := ⟨⟨s, hs⟩⟩
    let e : S ↪ Fin 7 := (Fintype.equivFin S).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hbound))
    let f (i : Fin 7) : Fin n := (Function.invFun e i).val
    let g (z : Fin n) : Fin 7 := if hz : z ∈ S then e ⟨z, hz⟩ else 0
    have inverse {z} (hz : z ∈ S) : f (g z) = z := by
      simp only [g, dif_pos hz, f]
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨z, hz⟩)
    have lands (i) : f i ∈ N := subN (Function.invFun e i).property
    have noTri : (R.comap f).CliqueFree 3 := by
      intro c hc
      have inj : Set.InjOn f (c : Set (Fin 7)) := by
        intro x hx y hy he
        by_contra hn
        have bad : R.Adj (f x) (f y) := hc.isClique hx hy hn
        exact bad.ne he
      exact htri (c.image f) ⟨imageClique R f hc.isClique,
        (Finset.card_image_of_injOn inj).trans hc.card_eq⟩
    obtain ⟨B, hind, hit⟩ := finiteCase (G.comap f) (R.comap f) (fun _ _ h => hRG h) noTri
    let A := B.image f ∪ (N \ S)
    have inN : A ⊆ N := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact lands i
      · exact (Finset.mem_sdiff.mp h).1
    refine ⟨A, inN, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
      intro x hx y hy hne hadj
      have lift_mem {v} (hv : v ∈ A) (ht : v ∈ S) : v ∈ B.image f :=
        (Finset.mem_union.mp hv).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (lift_mem hx (active (inN hx) (inN hy) hadj))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (lift_mem hy (active (inN hy) (inN hx) hadj.symm))
      exact hind hi hj (ne_of_apply_ne f hne) hadj
    · intro q hq hmax
      by_cases hqs : q ⊆ S
      · have start : (G.comap f).IsClique ((q.image g : Finset (Fin 7)) : Set (Fin 7)) := by
          intro i hi j hj hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          change G.Adj (f (g u)) (f (g v))
          rw [inverse (hqs hu), inverse (hqs hv)]
          exact hmax.1.2 hu hv (ne_of_apply_ne g hne)
        obtain ⟨Q, extended, maximal⟩ := Finite.exists_le_maximal
          (p := fun t : Finset (Fin 7) => (G.comap f).IsClique (t : Set (Fin 7))) start
        have qsub : q ⊆ Q.image f := by
          intro z hz
          exact Finset.mem_image.mpr ⟨g z, extended (Finset.mem_image_of_mem g hz), inverse (hqs hz)⟩
        have Qin : Q.image f ⊆ N := by
          intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact lands i
        have back : Q.image f ⊆ q := hmax.2 ⟨Qin, imageClique G f maximal.1⟩ qsub
        have proj {i} (hi : i ∈ Q) : f i ∈ q := back (Finset.mem_image_of_mem f hi)
        rcases hit Q ((hq.image g).mono extended) maximal with ⟨i, hi, hiB⟩ | ⟨i, hi, j, hj, hij⟩
        · exact Or.inl ⟨f i, proj hi, Finset.mem_union_left _ (Finset.mem_image_of_mem f hiB)⟩
        · exact Or.inr ⟨f i, proj hi, f j, proj hj, hij⟩
      · obtain ⟨z, hz, hnot⟩ := Finset.not_subset.mp hqs
        exact Or.inl ⟨z, hz, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmax.1.1 hz, hnot⟩)⟩
  · refine ⟨N, Subset.rfl, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy _ hxy
      exact hS ⟨x, active hx hy hxy⟩
    · intro q hq hmax
      obtain ⟨x, hx⟩ := hq
      exact Or.inl ⟨x, hx, hmax.1.1 hx⟩

private theorem knownSeven151 : OMA.R_Erdos151_erdos_151_R3.H1 := by
  apply transferSeven (SevenCanonical.of_minimal SevenGraphs.graphMask ?_)
  intro G R hmin hRG htri
  apply SevenGraphs.realize
  have hsub := SevenGraphs.subMask hRG
  rcases SevenMasks.classified _ (SevenGraphs.maskBound G)
      (SevenGraphs.perm_not_smaller G hmin) with ⟨s,hs,hstable⟩ | he
  · refine ⟨s,hs,?_,fun q hq hm => Or.inl (hstable.2 q hq hm)⟩
    apply (SevenGraphs.indep_mask R hs).mpr
    have hG := (SevenGraphs.indep_mask G hs).mp hstable.1
    intro x hx y hy hne hr
    exact hG hx hy hne (hRG hr)
  · exact SevenMasks.exceptional_extends he hsub (SevenGraphs.noTriangle R htri)


/-
# A minimal obstruction to a triangle-free hitting graph

Retain the original family of maximal cliques, testing just those that
are still cliques in the graph under consideration. A successful graph
after deleting the negative edges of a balanced signing can be enlarged
by all its positive edges. Every remaining triangle avoids the positive
edges, and every lost maximal clique contains a positive edge.

The elementary triangle helpers are adapted from the parent reduction
Erdos151.erdos_151.R3.H2.R1.H2.R1 by @ThatServerGuy.
-/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

lemma two {t : Finset (Fin n)} (ht : 2 ≤ t.card) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y := one_lt_card.mp ht

lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag))) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag) := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, (e ∈ q.sym2 ∧ ¬(e).IsDiag)) := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

lemma sign_lift (sub : J ≤ G) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (hn : ∀ e ∈ N, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (bal : ∀ t ∈ J.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔
      (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag))
    (F : SimpleGraph (Fin n)) (le : F ≤ J.deleteEdges N) (free : F.CliqueFree 3)
    (hit : ∀ t, G.IsBigMaximalClique t →
      (J.deleteEdges N).IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧ ∀ t, G.IsBigMaximalClique t →
      J.IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
  let R : SimpleGraph (Fin n) := {
    Adj x y := F.Adj x y ∨ s(x,y) ∈ P
    symm := by
      constructor
      intro x y h
      rw [Sym2.eq_swap]
      exact h.imp Adj.symm id
    loopless := by
      constructor
      intro x h
      exact h.elim (fun e => e.ne rfl) (fun e => (active_adj (hp _ e)).ne rfl)
  }
  have rl : R ≤ J.deleteEdges N := by
    intro x y h
    exact h.elim (fun a => le a) fun e =>
      deleteEdges_adj.mpr ⟨active_adj (hp _ e),disjoint_left.mp hd e⟩
  have rj : R ≤ J := rl.trans (deleteEdges_le _)
  refine ⟨R,rj,?_,?_⟩
  · intro t ht
    have jt : t ∈ J.cliqueFinset 3 := mem_cliqueFinset_iff.mpr (IsNClique.mono rj ht)
    have nt := untouched (N := N) (IsClique.mono rl (R.isNClique_iff.mp ht).1)
    refine free t (F.isNClique_iff.mpr ⟨?_,(R.isNClique_iff.mp ht).2⟩)
    intro x hx y hy ne
    exact ((R.isNClique_iff.mp ht).1 hx hy ne).resolve_right fun e =>
      nt ((bal t jt).mp ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩)
  intro t tg tj
  by_cases bad : ∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag
  · have big : J.IsBigMaximalClique t :=
      ⟨⟨tj,fun _ hc => tg.1.2 (IsClique.mono sub hc)⟩,tg.2⟩
    obtain ⟨q,hq,hqt,qn⟩ := negative_triangle big hn bad
    obtain ⟨x,hx,y,hy,_,e⟩ := hit_pair ((bal _ hq).mpr qn)
    exact ⟨x,hqt hx,y,hqt hy,Or.inr e⟩
  have keep : (J.deleteEdges N).IsClique (t : Set (Fin n)) :=
    fun _ hx _ hy ne => deleteEdges_adj.mpr ⟨tj hx hy ne,
      fun e => bad ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := hit t tg keep
  exact ⟨x,hx,y,hy,Or.inl e⟩

lemma minimal (G : SimpleGraph (Fin n))
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    let Good := fun J : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → J.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ ¬ Good J ∧
      (∀ L : SimpleGraph (Fin n), L < J → Good L) ∧ ¬ J.CliqueFree 3 ∧
      (let active := fun e : Sym2 (Fin n) => ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag
       let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>
         ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag
       ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
         (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →
         (∀ t ∈ J.cliqueFinset 3, hits P t ↔ hits N t) → False) := by
  intro Good
  let small := fun k : ℕ => ∃ J : SimpleGraph (Fin n),
    J.edgeFinset.card = k ∧ J ≤ G ∧ ¬ Good J
  have ex : ∃ k, small k := by
    refine ⟨_,G,rfl,le_rfl,?_⟩
    rintro ⟨F,sub,free,hit⟩
    exact bad ⟨F,sub,free,fun t tg => hit t tg tg.1.1⟩
  obtain ⟨J,cnt,sub,fail⟩ := Nat.find_spec ex
  have least (L : SimpleGraph (Fin n)) (lt : L < J) : Good L := by
    by_contra no
    have h := Nat.find_min' ex (m := L.edgeFinset.card) ⟨L,rfl,lt.le.trans sub,no⟩
    exact (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)).not_ge (cnt.trans_le h)
  refine ⟨J,sub,fail,least,?_,?_⟩
  · intro free
    refine fail ⟨J,le_rfl,free,?_⟩
    intro t tg tj
    obtain ⟨x,hx,y,hy,ne⟩ := two tg.2
    exact ⟨x,hx,y,hy,tj hx hy ne⟩
  intro active hits P N hd hp hn non bal
  have lt : J.deleteEdges N < J := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    obtain ⟨e,he⟩ := non
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (h (active_adj (hn _ he)))).2 he
  obtain ⟨F,le,free,hit⟩ := least _ lt
  exact fail (sign_lift sub hd hp hn bal F le free hit)


lemma active_of_minimal (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z := by
  intro Good fail least x y edge
  by_contra none
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (none ⟨c,le ac,le bc⟩).elim
      exact (none ⟨c,le bc,le ac⟩).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

end SignedCore151


/- A link bound inside an edge-minimal obstruction. -/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

-- The star construction below is adapted from @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
/-- In an edge-minimal obstruction, every incident vertex has at least
eight neighbours that are nonisolated in its link. We only require the
old triangle-free graph to hit surviving maximal cliques of the ambient
graph. Deleting the star preserves precisely the obligations avoiding v. -/
theorem many (small : OMA.R_Erdos151_erdos_151_R3.H1) {n : ℕ}
    (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      8 ≤ (N.filter fun x => ∃ y ∈ N, J.Adj x y).card := by
  intro Good sub bad minimal v u hvu N
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  obtain ⟨A, hA, indep, link⟩ := small n J R N (rsub.trans lt.le) tf (by omega)
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨hne, hmax⟩ :=
        OMA.R_Erdos151_erdos_151_R3.erase_in_link J univ t v hv hbig (subset_univ _)
      rcases link (t.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hv,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end SignedCore151


/- The triangle incidence map has trivial kernel over the rationals. -/

namespace Signed151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def On (e : Sym2 (Fin n)) (t : Finset (Fin n)) : Prop :=
  e ∈ t.sym2 ∧ ¬e.IsDiag

def Active (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, On e t

def Hits (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∈ X, On e t

def Rigid (G : SimpleGraph (Fin n)) : Prop :=
  ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
    (∀ e ∈ P, Active G e) → (∀ e ∈ N, Active G e) → N.Nonempty →
    (∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t) → False

private noncomputable def incidence (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n))) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun f t := ∑ e : X with On e.val t.val, f e
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext t
    simp [Finset.mul_sum]

/-- The signs of any vector annihilated by incidence balance on every triangle. -/
private lemma signs {G : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
    (f : X → ℚ) (hf : incidence X ((G.cliqueFinset 3).filter (Hits X)) f = 0)
    (t : Finset (Fin n)) (ht : t ∈ G.cliqueFinset 3) :
    Hits ((univ.filter fun e : X => 0 < f e).image Subtype.val) t ↔
    Hits ((univ.filter fun e : X => f e < 0).image Subtype.val) t := by
  have hsum : ∀ e : X, On e.val t → (∑ i : X with On i.val t, f i) = 0 := by
    intro e he
    exact congrFun hf ⟨t, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩
  constructor
  · rintro ⟨x, hx, hx'⟩
    by_contra hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_gt
    apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  · rintro ⟨x, hx, hx'⟩
    by_contra hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_lt
    apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩

/-- Every family of triangle edges meets at least as many distinct triangles. -/
theorem hall (G : SimpleGraph (Fin n)) (h : Rigid G) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, Active G e) :
    X.card ≤ ((G.cliqueFinset 3).filter (Hits X)).card := by
  let Y := (G.cliqueFinset 3).filter (Hits X)
  suffices hinj : Function.Injective (incidence X Y) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, Active G e := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t := signs f hf
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => h N P hd.symm (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩
      (fun t ht => (hb t ht).symm)
  · exact not_lt.mp fun he => h P N hd (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩ hb

end Signed151

/- Count each triangle in the obstruction six times using ordered adjacent pairs. -/
namespace SignedCore151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}


lemma count_six (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
    let N := fun v => univ.filter (J.Adj v)
    6 * (J.cliqueFinset 3).card ≤
      ∑ v, ∑ u ∈ N v, ((N v).filter (J.Adj u)).card := by
  intro N
  let T := J.cliqueFinset 3
  let incid := fun (v u : Fin n) (t : Finset (Fin n)) => v ∈ t ∧ u ∈ t
  have first (t) (ht : t ∈ T) :
      6 ≤ ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
    obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have inside (v) (hv : v ∈ t) : 2 ≤ ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have eq := card_erase_of_mem hv
      have sub : t.erase v ⊆ (N v).filter fun u => incid v u t := by
        intro u hu
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cl hv h ne.symm⟩,hv,h⟩
      have := card_le_card sub
      omega
    have z := sum_le_sum inside
    rw [sum_const, smul_eq_mul, sz] at z
    exact z.trans (sum_le_sum_of_subset (subset_univ _))
  have last (v u : Fin n) (hu : u ∈ N v) :
      (∑ t ∈ T, if incid v u t then (1:ℕ) else 0) ≤ ((N v).filter (J.Adj u)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have vu : J.Adj v u := (mem_filter.mp hu).2
    let B := (N v).filter (J.Adj u)
    have sub : T.filter (incid v u) ⊆ B.image (fun w => ({v,u,w} : Finset (Fin n))) := by
      intro t ht
      obtain ⟨ht,hv,hu⟩ := mem_filter.mp ht
      obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have more : ¬ t ⊆ ({v,u} : Finset (Fin n)) := by
        intro sub
        have := card_le_card sub
        rw [card_pair vu.ne, sz] at this
        omega
      obtain ⟨w,hw,no⟩ := not_subset.mp more
      simp only [mem_insert,mem_singleton,not_or] at no
      have h : w ∈ B := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,cl hv hw (Ne.symm no.1)⟩,cl hu hw (Ne.symm no.2)⟩
      refine mem_image.mpr ⟨w,h,eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩⟩
      rw [card_insert_of_notMem (by simp [vu.ne, Ne.symm no.1]),card_pair (Ne.symm no.2),sz]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑ _t ∈ T, (6:ℕ) := by simp [T,mul_comm]
    _ ≤ ∑ t ∈ T, ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := sum_le_sum first
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      exact sum_le_sum (last v)

end SignedCore151

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Free (S : Finset (Fin n)) : Prop :=
  ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

def Stable (S : Finset (Fin n)) : Prop :=
  (∀ x ∉ S, ¬ Free G (insert x S)) ∧
  (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ Free G (insert x (insert y (S.erase a))))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def weight (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card

end Weighted151

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

lemma triple {T : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ T.card ∧ (T.card ≤ 3 → ∀ d ∈ T, d = a ∨ d = b ∨ d = c) := by
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro small d hd
  rw [← eq_of_subset_of_card_le sub (small.trans size.ge)] at hd
  simpa only [mem_insert, mem_singleton] using hd

/-- A maximal clique cannot consist entirely of neighbours of any vertex. -/
lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

lemma blocked {T : Finset (Fin n)} (free : Free G S)
    (sub : T ⊆ S) (bad : ¬ Free G (insert x T)) :
    ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x T ∧ x ∈ t := by
  unfold Free at bad
  push Not at bad
  obtain ⟨t, ht, hin⟩ := bad
  refine ⟨t, ht, hin, ?_⟩
  by_contra hx
  apply free _ ht
  intro y hy
  exact sub ((mem_insert.mp (hin hy)).resolve_left (fun e => hx (e ▸ hy)))

lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
    (S.filter (G.Adj x)).Nonempty := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (Subset.refl _) bad
  have h := ht.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact ⟨a, mem_filter.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ht.1.1 hx mem ne.symm⟩⟩

/-- When removing a neighbour fails, a blocker contains a different neighbour
missing the removed one. If its spoke is active there is a second such
remaining neighbour, joined to the first. -/
lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
    (bad : ¬ Free G (insert x (S.erase a))) :
    ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ ¬G.Adj a c ∧
      (Active G x c → ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj c b) := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (erase_subset _ _) bad
  have kept {u} (hu : u ∈ t) (ne : x ≠ u) :
      u ∈ S.filter (G.Adj x) ∧ u ≠ a := by
    obtain ⟨h, m⟩ := mem_erase.mp ((mem_insert.mp (sub hu)).resolve_left ne.symm)
    exact ⟨mem_filter.mpr ⟨m, ht.1.1 hx hu ne⟩, h⟩
  obtain ⟨c,hc,miss⟩ := misses ht a
  have xc : x ≠ c := fun e => miss (e ▸ (mem_filter.mp ha).2.symm)
  refine ⟨c,(kept hc xc).1,(kept hc xc).2,miss,?_⟩
  rintro ⟨_,z,xz,cz⟩
  obtain ⟨b,hb,mb⟩ := misses ht z
  have xb : x ≠ b := fun e => mb (e ▸ xz.symm)
  have cb : c ≠ b := fun e => mb (e ▸ cz.symm)
  exact ⟨b,(kept hb xb).1,(kept hb xb).2,ht.1.1 hc hb cb⟩

lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
    (light : weight G S x < 4) :
    ∃ a ∈ S, Free G (insert x (S.erase a)) := by
  by_contra! none
  let N := S.filter (G.Adj x)
  have step (a : Fin n) (ha : a ∈ N) := failed free ha (none a (mem_filter.mp ha).1)
  obtain ⟨a,ha⟩ := neighbor free bad
  obtain ⟨c,hc,ca,miss,extend⟩ := step a ha
  have bound : N.card ≤ 3 := (weight_lower G S x).trans (by omega)
  by_cases big : 3 ≤ N.card
  · have all (u : Fin n) (hu : u ∈ N) : Active G x u := by
      by_contra h
      have : N.card + 1 ≤ weight G S x := lone_lower hu h
      omega
    obtain ⟨b,hb,ba,cb⟩ := extend (all c hc)
    have cover := (triple ha hb hc ba.symm ca.symm cb.ne.symm).2 bound
    obtain ⟨d,hd,db,_,extend'⟩ := step b hb
    obtain ⟨e,he,eb,de⟩ := extend' (all d hd)
    rcases cover d hd with rfl|rfl|rfl <;> rcases cover e he with rfl|rfl|rfl
      <;> first | exact db rfl | exact eb rfl | exact G.irrefl de | exact miss de | exact miss de.symm
  · have only_lone {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (vu : v ≠ u)
        (ext : Active G x v → ∃ b ∈ N, b ≠ u ∧ G.Adj v b) : ¬ Active G x v := by
      intro h
      obtain ⟨b,hb,bu,vb⟩ := ext h
      exact big (triple hu hv hb vu.symm bu.symm vb.ne).1
    have lone := only_lone ha hc ca extend
    obtain ⟨d,hd,dc,_,extend'⟩ := step c hc
    have lone' := only_lone hc hd dc extend'
    have eq : ({c,d} : Finset (Fin n)) = N := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hc (singleton_subset_iff.mpr hd)
      · rw [card_pair dc.symm]; omega
    have empty : S.filter (Active G x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨us,hu⟩ := mem_filter.mp hu
      have h : u ∈ N := mem_filter.mpr ⟨us,hu.1⟩
      rw [← eq, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact lone (h ▸ hu)
      · exact lone' (h ▸ hu)
    change 2 * N.card - (S.filter (Active G x)).card < 4 at light
    rw [← eq, card_pair dc.symm, empty] at light
    simp at light

noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable.1 x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)

/-- A pair at a common pivot forces a clique not using the pivot.
Every common neighbour of the pair misses a remaining vertex of this clique. -/
lemma joined (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z →
      ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ G.Adj y c ∧ ¬G.Adj z c := by
  obtain ⟨xo, fx⟩ := mem_filter.mp hx
  obtain ⟨yo, fy⟩ := mem_filter.mp hy
  have none := stable.2 a ha x (mem_compl.mp xo) y (mem_compl.mp yo) xy
  obtain ⟨t,ht,sub,xt⟩ := blocked fy (Subset.refl _) none
  have yt : y ∈ t := by
    by_contra absent
    apply fx t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ hu)))
  refine ⟨ht.1.1 xt yt xy,?_⟩
  intro z xz yz
  obtain ⟨c,ct,miss⟩ := misses ht z
  have xc : x ≠ c := fun h => miss (h ▸ xz.symm)
  have yc : y ≠ c := fun h => miss (h ▸ yz.symm)
  obtain ⟨ca,cs⟩ := mem_erase.mp
    ((mem_insert.mp ((mem_insert.mp (sub ct)).resolve_left xc.symm)).resolve_left yc.symm)
  exact ⟨c,mem_filter.mpr ⟨cs,ht.1.1 xt ct xc⟩,ca,ht.1.1 yt ct yc,miss⟩

/-- When a second replacement exists, the first has at least three neighbours.
If its weight is below four, no third replacement can occur. -/
lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    3 ≤ weight G S x ∧
       (weight G S x < 4 → Q G S a ⊆ ({x,y} : Finset (Fin n))) := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,yb⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,yc,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, unique⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨lo.trans lower,?_⟩
  intro light z hz
  have cover := unique (by omega)
  by_contra out
  rw [mem_insert, mem_singleton] at out
  push Not at out
  obtain ⟨xz, new'⟩ := joined stable ha hx hz out.1.symm
  have yz := (joined stable ha hy hz out.2.symm).1
  have za := (mem_filter.mp (old_block free stable ha hz).1).2
  obtain ⟨d,md,da,yd,zd⟩ := new z xz yz
  obtain ⟨e,me,ea,ze,ae⟩ := new' a xa za
  have dc : d = c := ((cover d md).resolve_left da).resolve_left (fun h => yb (h ▸ yd))
  have ec : e = c := ((cover e me).resolve_left ea).resolve_left (fun h => ae (h.symm ▸ ab))
  exact zd ((ec.trans dc.symm) ▸ ze)

lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 2 := by
  by_cases light : ∃ x ∈ Q G S a, weight G S x < 4
  · obtain ⟨x,hx,low⟩ := light
    by_cases second : ∃ y ∈ Q G S a, x ≠ y
    · obtain ⟨y,hy,xy⟩ := second
      obtain ⟨high, sub⟩ := shared free stable ha hx hy xy
      have high' := (shared free stable ha hy hx xy.symm).1
      have eq : Q G S a = {x,y} :=
        Subset.antisymm (sub low) (insert_subset hx (singleton_subset_iff.mpr hy))
      rw [eq, sum_pair xy]
      omega
    · push Not at second
      have eq : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun hy => (second y hy).symm, fun h => h.symm ▸ hx⟩
      have lo := two_weight free stable ha hx
      rw [eq, sum_singleton]
      omega
  · push Not at light
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (light x hx))]
    exact Nat.zero_le _

lemma old_block_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block_add free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)


end Weighted151.P65

namespace Weighted151
open Finset SimpleGraph P65
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
/-- Deficiency in the number of incident edges to a stable free set, giving
weight two to edges in no triangle, has total at most twice the set size. -/
theorem pivot (free : Free G S) (stable : Stable G S) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 2 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 2 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using pivot_cost free stable ha
    _ = 2 * S.card := by simp [mul_comm]

end Weighted151
/- Sum weighted pivot deficits over a locally optimal free set. -/
namespace Weighted151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma internal_active (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : G.Adj x y) : Active G x y := by
  refine ⟨xy,?_⟩
  by_contra none
  apply free {x,y} _ (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨⟨?_,?_⟩,(card_pair xy.ne).ge⟩
  · change G.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => xy
  intro t cl sub z hz
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact none ⟨z,cl (sub (mem_insert_self _ _)) hz (Ne.symm h.1),
    cl (sub (mem_insert_of_mem (mem_singleton_self _))) hz (Ne.symm h.2)⟩

end Weighted151

/- Free sets inside a designated subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (L S : Finset (Fin n)) : Prop :=
  S ⊆ L ∧ ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → 2 ≤ T.card →
    ∃ x ∈ L, ∀ y ∈ T, G.Adj x y

def Small (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : Finset (Fin n), ∃ S, Free G L S ∧ (1 ≤ L.card → 1 ≤ S.card) ∧
    (3 ≤ L.card → 2 ≤ S.card) ∧ (6 ≤ L.card → 3 ≤ S.card) ∧ (9 ≤ L.card → 4 ≤ S.card)

end Block151

/- Protecting a prescribed neighbourhood subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma join_free (sub : J ≤ G) (hv : ∀ x ∈ P, J.Adj v x)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : ∀ x ∈ P, ∀ y ∈ A x, J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, Free G (A x) (B x))
    (hl : ∀ y ∈ L, ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (S : Finset (Fin n)) (hs : Free G L S) :
    Free G univ (P ∪ S) := by
  refine ⟨subset_univ _,?_⟩
  intro T ht clique sz
  by_cases inP : T ⊆ P
  · exact ⟨v,mem_univ _,fun y hy => sub (hv _ (inP hy))⟩
  obtain ⟨y,hy,np⟩ := not_subset.mp inP
  have ys : y ∈ S := (mem_union.mp (ht hy)).resolve_left np
  by_cases inS : T ⊆ S
  · obtain ⟨z,_,hz⟩ := hs.2 T inS clique sz
    exact ⟨z,mem_univ _,hz⟩
  obtain ⟨x,hx,ns⟩ := not_subset.mp inS
  have xp : x ∈ P := (mem_union.mp (ht hx)).resolve_right ns
  have yx : y ≠ x := fun e => np (e.symm ▸ xp)
  have xy : G.Adj x y := clique hx hy yx.symm
  have yb := hl y (hs.1 ys) x xp xy
  have ya := ha x xp y ((hb x xp).1 yb)
  have keep : T.erase x ⊆ B x := by
    intro z hz
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    have zp : z ∉ P := by
      intro zp
      have zy : z ≠ y := fun e => np (e ▸ zp)
      exact zx (ya.2 z zp (clique zt hy zy))
    have zs := (mem_union.mp (ht zt)).resolve_left zp
    exact hl z (hs.1 zs) x xp (clique hx zt zx.symm)
  by_cases sz' : 2 ≤ (T.erase x).card
  · have ic : G.IsClique ((T.erase x : Finset (Fin n)) : Set (Fin n)) :=
      fun _ ha _ hb ne => clique (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne
    obtain ⟨z,za,za'⟩ := (hb x xp).2 _ keep ic sz'
    refine ⟨z,mem_univ _,?_⟩
    intro t h
    by_cases tx : t = x
    · subst t
      exact (sub (ha _ xp z za).1).symm
    exact za' t (mem_erase.mpr ⟨tx,h⟩)
  have eq : ({x,y} : Finset (Fin n)) = T :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
      (by rw [card_pair yx.symm]; rw [card_erase_of_mem hx] at sz'; omega)
  obtain ⟨z,xz,yz⟩ := act x y ya.1
  refine ⟨z,mem_univ _,?_⟩
  rw [← eq]
  intro t ht
  rcases mem_insert.mp ht with rfl|hh
  · exact xz.symm
  rw [mem_singleton.mp hh]
  exact yz.symm

end Block151

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma column_cost (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (y : Fin n) (hy : y ∈ E) :
    2 * (if y ∈ L then 0 else 1) + (P.filter fun x => J.Adj x y).card +
      2 * (P.filter fun x => y ∈ B x).card ≤
    2 * (P.filter fun x => G.Adj x y).card + (P.filter fun x => y ∈ A x).card := by
  have jg : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => G.Adj x y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
  have aj : P.filter (fun x => y ∈ A x) ⊆ P.filter (fun x => J.Adj x y) := by
    intro x hx
    obtain ⟨xp,ya⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xp,((ha x xp y).mp ya).2.1⟩
  have ba : P.filter (fun x => y ∈ B x) ⊆ P.filter (fun x => y ∈ A x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hb _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have := card_le_card jg
  have := card_le_card aj
  have := card_le_card ba
  by_cases yl : y ∈ L
  · rw [if_pos yl]
    omega
  rw [if_neg yl]
  have eq : (P.filter fun x => y ∈ B x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x h
    obtain ⟨xp,yb⟩ := mem_filter.mp h
    have uniq := ((ha x xp y).mp (hb x xp yb)).2.2
    exact yl ((hl y hy).mpr fun z zp zy => (uniq z zp zy).symm ▸ yb)
  rw [eq,card_empty]
  by_cases two : 1 < (P.filter fun x => G.Adj x y).card
  · omega
  have ja : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => y ∈ A x) := by
    intro x hx
    obtain ⟨xp,xy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xp,(ha x xp y).mpr ⟨hy,xy,?_⟩⟩
    intro z zp zy
    by_contra ne
    exact two (one_lt_card.mpr ⟨z,mem_filter.mpr ⟨zp,zy⟩,x,jg hx,ne⟩)
  have := card_le_card ja
  have full : 0 < (P.filter fun x => G.Adj x y).card := by
    by_contra! no
    exact yl ((hl y hy).mpr fun x xp xy =>
      (no.not_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨xp,xy⟩⟩)).elim)
  omega

lemma flip_count (E P : Finset (Fin n)) (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ E, (P.filter fun x => r x y).card = ∑ x ∈ P, (E.filter (r x)).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma flip_mem (W : Fin n → Finset (Fin n)) (ss : ∀ x ∈ P, W x ⊆ E) :
    ∑ y ∈ E, (P.filter fun x => y ∈ W x).card = ∑ x ∈ P, (W x).card := by
  rw [flip_count E P (fun x y => y ∈ W x)]
  refine sum_congr rfl ?_
  intro x hx
  have e : E.filter (fun y => y ∈ W x) = W x := by
    ext y
    exact mem_filter.trans ⟨And.right,fun h => ⟨ss x hx h,h⟩⟩
  rw [e]

lemma guard_sum (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x) :
    2 * (E \ L).card + (∑ x ∈ P, (E.filter (J.Adj x)).card) +
    2 * (∑ x ∈ P, (B x).card) ≤
    2 * (∑ x ∈ P, (E.filter (G.Adj x)).card) + ∑ x ∈ P, (A x).card := by
  have ae : ∀ x ∈ P, A x ⊆ E := fun x xp _ ya => ((ha x xp _).mp ya).1
  have be : ∀ x ∈ P, B x ⊆ E := fun x xp => (hb x xp).trans (ae x xp)
  have cnt := sum_le_sum (column_cost sub ha hb hl)
  have ef : (∑ y ∈ E, if y ∈ L then 0 else 1) = (E \ L).card := by
    rw [show E \ L = E.filter fun y => y ∉ L by ext; simp,card_filter]
    simp only [ite_not]
  simp only [sum_add_distrib,← mul_sum,ef,flip_mem B be,flip_mem A ae,
    flip_count E P J.Adj,flip_count E P G.Adj] at cnt
  exact cnt

end Block151

/- A capped weight for free-set bounds up to eleven. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma outside_card (vn : v ∉ P) (ex : E = univ \ insert v P)
    {x : Fin n} (adj : G.Adj x v) :
    (univ.filter (G.Adj x)).card =
      (E.filter (G.Adj x)).card + (P.filter (G.Adj x)).card + 1 := by
  have dis : Disjoint E (insert v P) := ex.symm ▸ sdiff_disjoint
  have all : insert v P ∪ E = univ := by rw [ex,union_sdiff_of_subset (subset_univ _)]
  have vn' : v ∉ P.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
  rw [← all,filter_union,card_union_of_disjoint (disjoint_filter_filter dis.symm),
    filter_insert,if_pos adj,card_insert_of_notMem vn']
  omega

end Block151
/- A neighbour bound and three vertex deletions at small orders. -/
namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩


variable {L : Finset (Fin n)}

private lemma addOutside (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside v hv hS,by rw [card_insert_of_notMem nv];omega⟩

theorem small (G : SimpleGraph (Fin n)) : Small G := by
  classical
  have a0 : ∀ T : Finset (Fin n), 0 ≤ T.card → ∃ S, Free G T S ∧ 0 ≤ S.card := by
    intro T _
    refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro S sub _ sz
    have := card_le_card sub
    simp at this
    simp [this] at sz
  have a1 : ∀ T : Finset (Fin n), 1 ≤ T.card → ∃ S, Free G T S ∧ 1 ≤ S.card :=
    fun _ h => attain G 0 0 a0 (.inl h)
  have a2 : ∀ T : Finset (Fin n), 3 ≤ T.card → ∃ S, Free G T S ∧ 2 ≤ S.card :=
    fun _ h => attain G 1 1 a1 (.inl h)
  have a3 : ∀ T : Finset (Fin n), 6 ≤ T.card → ∃ S, Free G T S ∧ 3 ≤ S.card :=
    fun _ h => attain G 3 2 a2 (.inl h)
  intro L
  by_cases h : 9 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := attain (L := L) G 6 3 a3 (by
      by_cases e : L.card = 9
      · rw [e]; decide
      exact .inl (by omega))
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases j : 6 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a3 _ j
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases k : 3 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a2 _ k
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases o : 1 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a1 _ o
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  obtain ⟨S,hS,_⟩ := a0 L (by omega)
  exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
end Block151

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
lemma stableCap65 {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

lemma starCap65 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)
end Weighted151.P65

/- Private charges across two incident stars. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
noncomputable def charge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  if ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a then 1 else 0
end Weighted151.P65

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

/-- At equality every pivot carries two units, and every positive contribution
occurs at only one pivot. -/
lemma exact_count (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x)) :
    (∀ a ∈ S, (∑ x ∈ Q G S a, (4 - weight G S x)) = 2) ∧
    (∀ x, weight G S x < 4 → ∀ a ∈ S, x ∈ Q G S a →
      ∀ b ∈ S, x ∈ Q G S b → a = b) := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      4 - weight G S x ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
      simpa [f, rep] using le
    · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Sᶜ, f x a) ≤ 2 := by
    simpa only [Q, sum_filter, f] using pivot_cost free stable ha
  have total : (∑ _a ∈ S, 2) ≤ ∑ x ∈ Sᶜ, (4 - weight G S x) := by
    simpa [mul_comm] using tight
  constructor
  · intro a ha
    have bound := total.trans (sum_le_sum row)
    rw [sum_comm (s := Sᶜ)] at bound
    have eq : (∑ x ∈ Sᶜ, f x a) = 2 := by
      by_contra ne
      exact bound.not_gt (sum_lt_sum col ⟨a, ha, (col a ha).lt_of_ne ne⟩)
    simpa only [Q, sum_filter, f] using eq
  intro x low a ha xa b hb xb
  by_contra ab
  have bound := (sum_le_sum col).trans total
  rw [sum_comm (s := S)] at bound
  apply bound.not_gt
  apply sum_lt_sum row
  refine ⟨x,(mem_filter.mp xa).1,?_⟩
  have sub : ({a,b} : Finset (Fin n)) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset sub (f := f x))
  rw [sum_pair ab]
  simp only [f, if_pos (mem_filter.mp xa).2, if_pos (mem_filter.mp xb).2]
  omega

/-- If a light replacement shares its pivot, it has three active neighbours
and can also replace the other endpoint of its original blocking triangle. -/
lemma exact_shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x < 4)
    (hy : y ∈ Q G S a) (xy : x ≠ y) :
    ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,_⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,_,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- A saturated pivot gets its two units from a single vertex, whose only
neighbour in the free set is the pivot itself, by a lone edge. -/
lemma exact_mate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x))
    (a : Fin n) (ha : a ∈ S) :
    ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a := by
  obtain ⟨cost, unique⟩ := exact_count free stable tight
  have pay := cost a ha
  have light : ∃ x ∈ Q G S a, weight G S x < 4 := by
    by_contra! none
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (none x hx))] at pay
    contradiction
  obtain ⟨x,hx,low⟩ := light
  have singleton : Q G S a = {x} := by
    ext y
    rw [mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ hx⟩
    intro hy
    by_contra yx
    obtain ⟨b,hb,ab,xb⟩ := exact_shared free stable ha hx low hy (Ne.symm yx)
    exact ab (unique x low a ha hx b hb xb)
  rw [singleton, sum_singleton] at pay
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  have lower := weight_lower G S x
  have lone : ¬ Active G x a := by
    rintro ⟨_, z, xz, az⟩
    obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
    apply ba.symm
    apply unique x low a ha hx b (mem_filter.mp mb).1
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
    by_contra bad
    obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
    have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
    have := (triple ma mb mc ba.symm ca.symm cb.symm).1
    omega
  refine ⟨x, mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp ma).2, lone, ?_⟩
  have := lone_lower ma lone
  have small : (S.filter (G.Adj x)).card ≤ 1 := by omega
  exact fun b hb xb => card_le_one.mp small b (mem_filter.mpr ⟨hb, xb⟩) a ma

end Weighted151.P65

/- A pivot lacking a private lone mate saves one unit in the total deficit. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Count the deficit twice. A replacement with two or more possible pivots
charges its deficit once at each of them. A light replacement with only one
pivot charges twice there, and no other replacement can use that pivot. -/
lemma save (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card ≤ 2*S.card + ∑ a ∈ P, charge G S a := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * S.card + 2 * ∑ a ∈ S, charge G S a := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * charge G S a) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card]
  have split : (∑ a ∈ S \ P, charge G S a) + (∑ a ∈ P, charge G S a) =
      ∑ a ∈ S, charge G S a := sum_sdiff sub
  have rest : (∑ a ∈ S \ P, charge G S a) ≤ S.card - P.card := by
    calc
      _ ≤ ∑ _a ∈ S \ P, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        unfold charge
        split <;> omega
      _ = _ := by simp [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

end Weighted151.P65

/- Partners for pure anchors in an equality star. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}
def Private (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s u : Fin n) : Prop :=
  u ∉ S ∧ G.Adj u s ∧ ¬ Active G u s ∧ ∀ b ∈ S, G.Adj u b → b = s
def Pure (G : SimpleGraph (Fin n)) (s : Fin n) : Prop := ∀ b, ¬ Active G s b
def Row (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ∉ S ∧ G.Adj x s ∧ G.Adj x t ∧
    ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b
def Partner (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row G S s t x
noncomputable def partners (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner G S s)
end Weighted151.P65

/- Find a vertex by averaging capped active degrees and transposed private charges. -/

namespace SignedCore151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

lemma focus61 (G J : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (triangle : ¬ J.CliqueFree 3)
    (hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card) :
    ∃ v : Fin n, let P := univ.filter (J.Adj v)
                 let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
                 let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
                 let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
                 let L := 3*P.card + 2*D + P.card*min 9 (univ.filter (Weighted151.Active G v)).card
                 let U := M + 2*P.card*(univ.filter (G.Adj v)).card + R
                 let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
                 let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
                 P.Nonempty ∧ L + t ≤ U + r := by
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  have enough : ∑ v, 3 * q v ≤ ∑ v, M v := by
    have z := count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let t := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
  let r := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
  have tr : ∑ v, t v = ∑ v, r v := by
    unfold t r N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
  let a := fun v => 3*q v + 2*D v + q v*g v + t v
  let b := fun v => M v + 2*q v*d v + R v + r v
  have all : ∑ v, a v ≤ ∑ v, b v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a b
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr,tr]
    rw [← mul_sum] at enough
    omega
  by_contra! none
  have strict (v : Fin n) (hv : (N v).Nonempty) : b v < a v :=
    lt_of_not_ge (fun h => none v ⟨hv,h⟩)
  have le (v : Fin n) (_ : v ∈ univ) : b v ≤ a v := by
    by_cases e : (N v).Nonempty
    · exact (strict v e).le
    simp [a,b,M,q,R,t,r,not_nonempty_iff_eq_empty.mp e]
  apply all.not_gt
  apply sum_lt_sum le
  unfold CliqueFree at triangle
  push Not at triangle
  obtain ⟨T,hT⟩ := triangle
  obtain ⟨i,j,k,ij,_⟩ := is3Clique_iff.mp hT
  exact ⟨i,mem_univ _,strict i ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩⟩⟩
end SignedCore151
open Finset SimpleGraph
open scoped Classical

theorem focus_obstruction61 : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧
      (let good := fun K : SimpleGraph (Fin n) =>
          ∃ F : SimpleGraph (Fin n), F ≤ K ∧ F.CliqueFree 3 ∧
            ∀ t, G.IsBigMaximalClique t → K.IsClique (t : Set (Fin n)) →
              ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
       ¬ good J ∧ ∀ K : SimpleGraph (Fin n), K < J → good K) ∧
      (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧
      (∀ x y, J.Adj x y → 8 ≤ (univ.filter (J.Adj x)).card) ∧
      ∃ v : Fin n,
        let P := univ.filter (J.Adj v)
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Weighted151.Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
        P.Nonempty ∧ L + t ≤ U + r := by
  intro n G bad
  obtain ⟨J,sub,fail,least,tri,rigid⟩ := SignedCore151.minimal G bad
  have act := SignedCore151.active_of_minimal G J fail least
  have many := SignedCore151.many knownSeven151 G J sub fail least
  have hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card := by
    refine (Signed151.hall J rigid J.edgeFinset ?_).trans (card_le_card (filter_subset _ _))
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have xy : J.Adj x y := by simpa using he
      obtain ⟨z,xz,yz⟩ := act x y xy
      refine ⟨{x,y,z}, mem_cliqueFinset_iff.mpr
        (is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩),?_⟩
      exact SignedCore151.on_pair.mpr ⟨by simp,by simp,xy.ne⟩
  refine ⟨J,sub,⟨fail,least⟩,act,?_,SignedCore151.focus61 G J tri hall⟩
  intro x y xy
  exact (many x y xy).trans (card_le_card (filter_subset _ _))

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

theorem weighted_exact65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  have add (y : Fin n) :
      weight G S y + (S.filter (Active G y)).card = 2 * (S.filter (G.Adj y)).card := by
    have e : S.filter (Active G y) ⊆ S.filter (G.Adj y) := by
      intro z hz
      obtain ⟨h,a⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,a.1⟩
    have := card_le_card e
    unfold weight
    omega
  have mid : (∑ y ∈ S, weight G S y) = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    refine sum_congr rfl ?_
    intro x hx
    have eq : S.filter (Active G x) = S.filter (G.Adj x) := by
      ext z
      simp only [mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b.1⟩,fun ⟨a,b⟩ => ⟨a,internal_active G S free hx a b⟩⟩
    have e := add x
    rw [eq] at e
    omega
  have sy (x y : Fin n) : Active G x y ↔ Active G y x :=
    ⟨fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩,fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩⟩
  have swap (R : Fin n → Fin n → Prop) [DecidableRel R] (sym : ∀ a b, R a b ↔ R b a) :
      (∑ y, (S.filter (R y)).card) = ∑ x ∈ S, (univ.filter (R x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sym]
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => add y)
  rw [sum_add_distrib,← mul_sum,swap (Active G) sy,swap G.Adj G.adj_comm,
      ← sum_add_sum_compl S (weight G S),mid] at tot
  have diff (y : Fin n) : weight G S y + (4 - weight G S y) =
      4 + (weight G S y - 4) := by omega
  have bal := sum_congr (s₁ := Sᶜ) rfl (fun y _ => diff y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bal
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega

/-- Keep an arbitrary total allowance for the weighted deficit outside a free set. -/
theorem weighted_slack65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (cost : ℕ)
    (bound : (∑ y ∈ Sᶜ, (4 - weight G S y)) ≤ cost) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ cost +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  rw [weighted_exact65 G S free]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound _) _

end Weighted151

/- A free set which cannot grow by one vertex, under a global bound one larger. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a c : Fin n}

/-- Adjacent replacements with a common remaining contact missing the pivot. -/
def together (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ c ∈ S.erase a, ¬ G.Adj a c ∧ G.Adj x c ∧ G.Adj y c
  symm := ⟨fun _ _ ⟨h,c,hc,ac,xc,yc⟩ => ⟨h.symm,c,hc,ac,yc,xc⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A contact missing the pivot forces a third neighbour whenever two
replacements meet. It is then the only possible common remaining contact. -/
lemma contact (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : G.Adj x y)
    (low : weight G S x ≤ 3) (hc : c ∈ S.erase a) (ac : ¬ G.Adj a c) (xc : G.Adj x c) :
    3 ≤ weight G S x ∧
      ∀ d ∈ S.erase a, G.Adj x d → (¬ G.Adj a d ∨ G.Adj y d) → d = c := by
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,yb⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  obtain ⟨size,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨size.trans lower, ?_⟩
  intro d hd xd alt
  obtain ⟨da,ds⟩ := mem_erase.mp hd
  have db : d ≠ b := by
    rintro rfl
    exact alt.elim (fun h => h ab) yb
  exact ((cover (lower.trans low) d (mem_filter.mpr ⟨ds,xd⟩)).resolve_left da).resolve_left db

/-- A free choice in the auxiliary graph may be combined with every
lighter replacement. -/
lemma combine (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    {W T R : Finset (Fin n)} (good : Block151.Free (together G S a) W T)
    (useR : ∀ x ∈ R, x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T)) :
    Free G (S.erase a ∪ R) := by
  intro t ht sub
  have out (u : Fin n) (h : u ∈ R) : u ∉ S :=
    mem_compl.mp (mem_filter.mp (useR u h).1).1
  obtain ⟨x,xt,xr⟩ : ∃ x ∈ t, x ∈ R := by
    by_contra! none
    exact free t ht (fun u hu => mem_of_mem_erase ((mem_union.mp (sub hu)).resolve_right (none u hu)))
  obtain ⟨y,yt,yr,xy⟩ : ∃ y ∈ t, y ∈ R ∧ x ≠ y := by
    by_contra! none
    apply (mem_filter.mp (useR x xr).1).2 t ht
    intro y hy
    rcases mem_union.mp (sub hy) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (none y hy h).symm)
  obtain ⟨c,ct,ac⟩ := misses ht a
  have hc : c ∈ S.erase a := by
    apply (mem_union.mp (sub ct)).resolve_right
    intro cr
    exact ac (mem_filter.mp (old_block_add free maxi ha (useR c cr).1).1).2.symm
  let U := t ∩ R
  have xu : x ∈ U := mem_inter.mpr ⟨xt,xr⟩
  have yu : y ∈ U := mem_inter.mpr ⟨yt,yr⟩
  have sz : 1 < U.card := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  have near (u : Fin n) (hu : u ∈ U) : G.Adj u c :=
    ht.1.1 (mem_inter.mp hu).1 ct (fun e => out _ (mem_inter.mp hu).2 (e.symm ▸ mem_of_mem_erase hc))
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) : G.Adj u v :=
    ht.1.1 (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne
  have inside : U ⊆ T := by
    intro u hu
    obtain ⟨v,hv,vu⟩ := exists_mem_ne sz u
    obtain ⟨hq,low,take⟩ := useR u (mem_inter.mp hu).2
    exact take (contact free maxi ha hq (useR v (mem_inter.mp hv).2).1
      (adj u hu v hv vu.symm) low hc ac (near u hu)).1
  have clique : (together G S a).IsClique (U : Set (Fin n)) :=
    fun u hu v hv ne => ⟨adj u hu v hv ne,c,hc,ac,near u hu,near v hv⟩
  obtain ⟨z,_,hits⟩ := good.2 U inside clique sz
  have uniq := (contact free maxi ha (useR x xr).1 (useR y yr).1
    (adj x xu y yu xy) (useR x xr).2.1 hc ac (near x xu)).2
  obtain ⟨_,d,hd,ad,zd,xd⟩ := hits x xu
  have zc : G.Adj z c := (uniq d hd xd (.inl ad)) ▸ zd
  obtain ⟨w,wt,zw⟩ := misses ht z
  apply zw
  rcases mem_union.mp (sub wt) with hw|hw
  · have ne (u : Fin n) (hu : u ∈ R) : u ≠ w :=
      fun e => out u hu (e.symm ▸ mem_of_mem_erase hw)
    rw [uniq w hw (ht.1.1 xt wt (ne x xr)) (.inr (ht.1.1 yt wt (ne y yr)))]
    exact zc
  exact (hits w (mem_inter.mpr ⟨wt,hw⟩)).1

/-- A pivot can cover at most five units of deficiency. -/
lemma slack_cost (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 5 := by
  let C := (Q G S a).filter fun x => weight G S x = 2
  let W := (Q G S a).filter fun x => weight G S x = 3
  obtain ⟨T,good,pos,two,three,_⟩ := Block151.small (together G S a) W
  have useR (x : Fin n) (hx : x ∈ C ∪ T) :
      x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hq,e⟩ := mem_filter.mp h
      exact ⟨hq,by omega,fun t => by omega⟩
    obtain ⟨hq,e⟩ := mem_filter.mp (good.1 h)
    exact ⟨hq,by omega,fun _ => h⟩
  have sep : Disjoint (S.erase a) (C ∪ T) := by
    refine disjoint_left.mpr ?_
    intro x xs hx
    exact mem_compl.mp (mem_filter.mp (useR x hx).1).1 (mem_of_mem_erase xs)
  have apart : Disjoint C T := by
    refine disjoint_left.mpr ?_
    intro x xc xt
    have := (mem_filter.mp xc).2
    have := (mem_filter.mp (good.1 xt)).2
    omega
  have size := cap _ (combine free maxi ha good useR)
  rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
  have enough : C.card * 2 + W.card ≤ 5 := by omega
  calc
    ∑ x ∈ Q G S a, (4 - weight G S x)
        = ∑ x ∈ Q G S a, ((if weight G S x = 2 then 2 else 0) +
            if weight G S x = 3 then 1 else 0) := by
          refine sum_congr rfl ?_
          intro x hx
          have := two_weight_add free maxi ha hx
          split_ifs <;> omega
    _ = C.card * 2 + W.card := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one,C,W]
    _ ≤ 5 := enough

/-- Total deficiency for an inclusion-maximal free set at most one short of
the largest free set. -/
lemma slack (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 5 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 5 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using slack_cost free maxi cap ha
    _ = 5 * S.card := by simp [mul_comm]

end Weighted151.P65

/- Divide the deficit of a replacement between its possible pivots. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a x y : Fin n}

/-- A light replacement incident to an auxiliary edge has weight three
and an alternative pivot. -/
lemma second_pivot (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (ha : a ∈ S) (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (hy : y ∈ Q G S a)
    (adj : (together G S a).Adj x y) :
    weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨xy,c,hc,ac,xc,_⟩ := adj
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,_⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨Nat.le_antisymm low (lo.trans (weight_lower G S x)), b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm


/-- The extra vertices in C are isolated among the selected vertices. -/
lemma add_isolated {H : SimpleGraph (Fin n)} {C W T : Finset (Fin n)}
    (good : Block151.Free H W T)
    (no : ∀ x ∈ C, ∀ y ∈ C ∪ T, ¬ H.Adj x y) :
    Block151.Free H (C ∪ W) (C ∪ T) := by
  refine ⟨union_subset_union (Subset.refl _) good.1, ?_⟩
  intro U sub cl sz
  have inside : U ⊆ T := by
    intro x xu
    apply (mem_union.mp (sub xu)).resolve_left
    intro xc
    obtain ⟨y,yu,yx⟩ := exists_mem_ne sz x
    exact no x xc y (sub yu) (cl xu yu yx.symm)
  obtain ⟨z,zw,hits⟩ := good.2 U inside cl sz
  exact ⟨z,mem_union_right _ zw,hits⟩

/-- With slack at most two, the deficit per pivot is bounded by twice
the size of a largest allowed collection of simultaneous replacements. -/
lemma split_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ) (small : h ≤ 2)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤ 4 * (h+1) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have enough : C.card * 4 + W.card ≤ 4 * (h+1) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2 * ((2*(h+1)) * S.card) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ _a ∈ S, 4 * (h+1) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  omega

end Weighted151.P65

/- Forced lone edges between the mates of a pure anchor and a partner. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma priv_Q {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (s u : Fin n) (priv : Private G S s u) : u ∈ Q G S s := by
  refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
  by_contra bad
  obtain ⟨T,ht,sub,ut⟩ := blocked free (erase_subset _ _) bad
  obtain ⟨b,bt,bu⟩ := exists_mem_ne ht.2 u
  obtain ⟨bs,hb⟩ := mem_erase.mp ((mem_insert.mp (sub bt)).resolve_left bu)
  exact bs (priv.2.2.2 b hb (ht.1.1 ut bt bu.symm))

end Weighted151.P65

/- Partner rows away from the star centre, including rows of weight five
with two lone contacts and at most one residual active contact. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Row62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ≠ v ∧ x ∉ S ∧ x ∉ Q G S s ∧ G.Adj x s ∧ G.Adj x t ∧
    ((¬ Active G x t ∧ (∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b)) ∨
      (∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b))

def Partner62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row62 G v S s t x

noncomputable def partners62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner62 G v S s)

noncomputable def skipped62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  univ.filter fun x => G.Adj s x ∧ x ∉ S ∧ x ≠ v ∧ 5 ≤ weight G S x ∧
    ¬ (weight G S x = 5 ∧ ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b)

end Weighted151.P65

/- Sharpen the pivot budget by retaining empty and low-cost columns.
The estimate works even when S minus P contains non-pure vertices. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- A good anchor has at least one replacement of weight at most three. -/
def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : Prop :=
  ∃ x ∈ Q G S a, weight G S x ≤ 3

/-- An active light replacement that has a contact missing its anchor has
weight three and can replace a second anchor. -/
private lemma second62 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a c : Fin n} (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (act : Active G x a)
    (hc : c ∈ S) (ca : c ≠ a) (xc : G.Adj x c) (ac : ¬ G.Adj a c) :
    3 ≤ weight G S x ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  obtain ⟨_,z,xz,az⟩ := act
  obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hc,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans low)
  refine ⟨lo.trans (weight_lower G S x),b,(mem_filter.mp mb).1,ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- Count missed contributions at all anchors, separating the extra
allowance on S minus P. At equality every singleton replacement in P
is light and harmless. -/
lemma save62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let L := S \ P
    let D := (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card +
      2 * (L.filter fun a => ¬ Good G S a).card +
      (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    let B := 2 * S.card + ∑ a ∈ P, charge G S a
    D ≤ B ∧ (B ≤ D → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L D B
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  let pay := fun a => ∑ x ∈ Q G S a, cost x a
  have lower : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ ∑ a ∈ S, pay a := by
    rw [mul_sum]
    simpa only [pay, Q, sum_filter, f] using (sum_le_sum row).trans_eq sum_comm
  have onP (a : Fin n) (ha : a ∈ P) :
      pay a + (if Q G S a = ∅ then 2 else 0) ≤ 2 + 2 * charge G S a := by
    split
    next empty => simp [pay, empty]
    next => simpa only [add_zero] using col a (sub ha)
  have onL (a : Fin n) (ha : a ∈ L) :
      pay a + (if ¬ Good G S a then 4 else 0) +
        (if Good G S a ∧ ¬ ∃ u, Private G S a u then 2 else 0) ≤ 4 := by
    by_cases good : Good G S a
    · have upper : pay a ≤ 2 + 2 * charge G S a := col a (mem_sdiff.mp ha).1
      by_cases mate : ∃ u, Private G S a u
      · have one : charge G S a = 1 := if_pos (show ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧
            ∀ b ∈ S, G.Adj y b → b = a from mate)
        simp only [good, mate, not_true_eq_false, and_false, if_false]
        omega
      · have zero : charge G S a = 0 := by
          apply if_neg
          exact fun ⟨u,h⟩ => mate ⟨u,h⟩
        simp only [good, mate, not_true_eq_false, not_false_eq_true, and_self, if_true, if_false]
        omega
    · have zero : pay a = 0 := by
        apply sum_eq_zero
        intro x hx
        have high : 4 ≤ weight G S x := by
          by_contra h
          exact good ⟨x,hx,by omega⟩
        simp [cost,Nat.sub_eq_zero_of_le high]
      simp [good,zero]
  have lsum := sum_le_sum onL
  have psum := sum_le_sum onP
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at lsum psum
  have split : (∑ a ∈ L, pay a) + (∑ a ∈ P, pay a) = ∑ a ∈ S, pay a := sum_sdiff sub
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  constructor
  · unfold D B
    omega
  intro eq a ha x single
  have enough : 2 ≤ pay a := by
    by_contra low
    have strict : pay a + (if Q G S a = ∅ then 2 else 0) < 2 + 2 * charge G S a := by
      rw [if_neg (by simp [single])]
      omega
    have total := sum_lt_sum onP ⟨a,ha,strict⟩
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at total
    unfold D B at eq
    omega
  unfold pay at enough
  rw [single, sum_singleton] at enough
  have low : weight G S x ≤ 3 := by
    unfold cost at enough
    split at enough <;> omega
  refine ⟨low,?_⟩
  by_cases act : Active G x a
  swap
  · exact Or.inl act
  right
  intro b hb ba xb
  by_contra ab
  have hx : x ∈ Q G S a := by simp [single]
  obtain ⟨high,more⟩ := second62 free stable (sub ha) hx low act hb ba xb ab
  simp only [cost, if_pos more] at enough
  omega

end Weighted151.P65

/- Counting partners for a pure anchor with any replacement. Rows with
two lone contacts are retained up to weight five. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {s t u v x y : Fin n}

private lemma separates62 (pure : Pure G s) (xs : G.Adj x s) (ys : G.Adj y s) :
    ¬ G.Adj x y := fun xy => pure x ⟨xs.symm, y, ys.symm, xy⟩

/-- Two lone contacts consume four units of weight. At most one more
contact survives, and that one must be active. -/
private lemma residual62 (ms : s ∈ S.filter (G.Adj x)) (mt : t ∈ S.filter (G.Adj x))
    (st : s ≠ t) (ls : ¬ Active G x s) (lt : ¬ Active G x t) (low : weight G S x ≤ 5) :
    ∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b := by
  let C := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have sub : ({s,t} : Finset (Fin n)) ⊆ C :=
    insert_subset ms (singleton_subset_iff.mpr mt)
  have incl : A ⊆ C \ {s,t} := by
    intro z hz
    obtain ⟨h,az⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,az.1⟩,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun e => ls (e ▸ az)) (fun e => lt (e ▸ az))
  have hi := card_le_card incl
  have count := card_sdiff_add_card_eq_card sub
  rw [card_pair st] at count
  change 2*C.card - A.card ≤ 5 at low
  refine ⟨A,by omega,?_⟩
  intro b hb bs bt xb
  have left : b ∈ C \ {s,t} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,xb⟩, by simp [bs,bt]⟩
  have pos := card_pos.mpr ⟨_,left⟩
  have eq : A = C \ {s,t} := eq_of_subset_of_card_le incl (by omega)
  have mem : b ∈ A := eq.symm ▸ left
  exact ⟨mem,(mem_filter.mp mem).2⟩

private lemma find_partner62 (free : Free G S) (stable : Stable G S)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s)
    (xv : x ≠ v) (hx : x ∉ S) (xs : G.Adj x s) (xu : x ≠ u)
    (kept : x ∉ skipped62 G v S s) :
    ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have no : x ∉ Q G S s := fun rep =>
    separates62 pure xs us (joined stable hs rep mate xu).1
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,xs⟩
  have lone : ¬ Active G x s := by
    rintro ⟨_,z,xz,sz⟩
    exact pure x ⟨xs.symm,z,sz,xz⟩
  have heavy (h : 5 ≤ weight G S x) : weight G S x = 5 ∧
      ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b := by
    by_contra absent
    exact kept (mem_filter.mpr ⟨mem_univ _,xs.symm,hx,xv,h,absent⟩)
  by_cases two : ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b
  · obtain ⟨t,ht,ts,xt,nt⟩ := two
    have low : weight G S x ≤ 5 := by
      by_cases h : 5 ≤ weight G S x
      · exact (heavy h).1.le
      omega
    have mt : t ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ht,xt⟩
    have row : Row62 G v S s t x :=
      ⟨xv,hx,no,xs,xt,.inl ⟨nt,residual62 ms mt ts.symm lone nt low⟩⟩
    exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩
  have low : weight G S x < 5 := lt_of_not_ge (fun h => two (heavy h).2)
  have bad : ¬ Free G (insert x (S.erase s)) :=
    fun f => no (mem_filter.mpr ⟨mem_compl.mpr hx,f⟩)
  obtain ⟨t,mt,ts,_,more⟩ := failed free ms bad
  obtain ⟨ht,xt⟩ := mem_filter.mp mt
  have act : Active G x t := by
    by_contra absent
    exact two ⟨t,ht,ts,xt,absent⟩
  obtain ⟨c,mc,cs,tc⟩ := more act
  have lower := lone_lower ms lone
  have cover := (triple ms mt mc ts.symm cs.symm tc.ne).2 (by omega)
  have row : Row62 G v S s t x := by
    refine ⟨xv,hx,no,xs,xt,.inr ?_⟩
    intro b hb bs bt xb
    have eq := ((cover b (mem_filter.mpr ⟨hb,xb⟩)).resolve_left bs).resolve_left bt
    exact eq.symm ▸ tc
  exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩

/-- A blocker either extends by the other contact or would require two
distinct residual contacts. -/
private lemma insert_partner62 (pure : Pure G s) (row : Row62 G v S s t x)
    (free : Free G T) (sub : ∀ z ∈ T, G.Adj z s ∨ z ∈ (S.erase s).erase t) :
    Free G (insert x T) := by
  obtain ⟨_,_,_,xs,xt,prop⟩ := row
  by_contra bad
  obtain ⟨C,cl,incl,xc⟩ := blocked free (Subset.refl _) bad
  have keep (z : Fin n) (hz : z ∈ C) (zx : z ≠ x) :
      z ∈ S ∧ z ≠ s ∧ z ≠ t ∧ G.Adj x z := by
    have xz := cl.1.1 xc hz zx.symm
    rcases sub z ((mem_insert.mp (incl hz)).resolve_left zx) with zs | h
    · exact (separates62 pure xs zs xz).elim
    obtain ⟨zt,h⟩ := mem_erase.mp h
    obtain ⟨zs,mem⟩ := mem_erase.mp h
    exact ⟨mem,zs,zt,xz⟩
  obtain ⟨z,hz,miss⟩ := misses cl t
  have zx : z ≠ x := fun e => miss (e.symm ▸ xt.symm)
  obtain ⟨mem,zs,zt,xz⟩ := keep z hz zx
  rcases prop with ⟨_,A,small,active⟩ | all
  · obtain ⟨za,_,b,xb,zb⟩ := active z mem zs zt xz
    obtain ⟨w,hw,bw⟩ := misses cl b
    have wx : w ≠ x := fun e => bw (e.symm ▸ xb.symm)
    obtain ⟨m,ws,wt,xw⟩ := keep w hw wx
    have wa := (active w m ws wt xw).1
    have wz := card_le_one.mp small w wa z za
    exact bw (wz.symm ▸ zb.symm)
  exact miss (all z mem zs zt xz)

/-- Two rows with the same partner would give an improving exchange. -/
private lemma partner_unique62 (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) (us : G.Adj u s)
    (ht : t ∈ S) (st : s ≠ t) (rx : Row62 G v S s t x) (ry : Row62 G v S s t y) : x = y := by
  by_contra xy
  let R := (S.erase s).erase t
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have fr : Free G R := fun C hc h => free C hc (h.trans sub)
  have fx : Free G (insert x R) := insert_partner62 pure rx fr (fun _ h => Or.inr h)
  have fy : Free G (insert y (insert x R)) := by
    apply insert_partner62 pure ry fx
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Or.inl rx.2.2.2.1
    · exact Or.inr h
  have fu : Free G (insert u (insert y (insert x R))) := by
    by_contra bad
    obtain ⟨C,cl,incl,uc⟩ := blocked fy (Subset.refl _) bad
    apply (mem_filter.mp mate).2 C cl
    intro z hz
    rcases mem_insert.mp (incl hz) with e | h
    · exact mem_insert.mpr (.inl e)
    by_cases zu : z = u
    · exact mem_insert.mpr (.inl zu)
    have uz := cl.1.1 uc hz (Ne.symm zu)
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us ry.2.2.2.1 uz).elim
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us rx.2.2.2.1 uz).elim
    exact mem_insert_of_mem (mem_of_mem_erase h)
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ mate)
  have uy : u ≠ y := fun e => ry.2.2.1 (e ▸ mate)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h =>
    ry.2.1 (sub ((mem_insert.mp h).resolve_left (Ne.symm xy)))
  have uo : u ∉ insert y (insert x R) := fun h =>
    mem_compl.mp (mem_filter.mp mate).1
      (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have size : R.card + 1 = (S.erase s).card :=
    card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have := card_erase_add_one hs
  have bound := cap _ fu
  rw [card_insert_of_notMem uo,card_insert_of_notMem yo,card_insert_of_notMem xo] at bound
  omega

/-- Apart from v, u and the skipped rows, every neighbour of s contributes
a distinct partner witnessed away from the centre. -/
lemma partner_count62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    (univ.filter (G.Adj s)).card ≤ (partners62 G v S s).card + (skipped62 G v S s).card + 2 := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v) from star ▸ hs)).2
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      rw [star]
      exact fun h => separates62 pure vs xs (mem_filter.mp h).2
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  have inject : X.card ≤ (partners62 G v S s).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small))

end Weighted151.P65

/- A maximal clique forced by a partner, allowing an additional contact at the first mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- The two mates are adjacent, and an obstructing clique uses them both. -/
lemma force62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ht : Partner62 G v S s t) (mate : w ∈ Q G S t) :
    G.Adj u w ∧ ∃ T, G.IsBigMaximalClique T ∧ u ∈ T ∧ w ∈ T ∧
      T ⊆ insert u (insert w ((S.erase t).erase s)) := by
  obtain ⟨ts,st,x,_,xout,notmate,xs,xt,row⟩ := ht
  have wt := (mem_filter.mp (old_block free stable ts mate).1).2
  obtain ⟨wc,rep⟩ := mem_filter.mp mate
  have wout := mem_compl.mp wc
  have sw : ¬ G.Adj s w := fun h => pure w (internal_active G _ rep
    (mem_insert_of_mem (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) h)
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have uout := mem_compl.mp (mem_filter.mp um).1
  have xu : x ≠ u := fun e => notmate (e.symm ▸ um)
  have uw : u ≠ w := fun e => sw (e ▸ us.symm)
  have xw : x ≠ w := fun e => sw (e ▸ xs.symm)
  have miss : ¬ G.Adj x u := fun e => pure x ⟨xs.symm,u,us.symm,e⟩
  let B := (S.erase t).erase s
  have bs : B ⊆ S.erase t := erase_subset _ _
  have sub : B ⊆ S := bs.trans (erase_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wB : w ∉ B := fun h => wout (sub h)
    have uB : u ∉ insert w B :=
      fun h => uout (sub ((mem_insert.mp h).resolve_left uw))
    have xB : x ∉ insert u (insert w B) :=
      fun h => xout (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have bc : B.card = S.card - 1 - 1 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨st,hs⟩),card_erase_of_mem ts]
    rw [card_insert_of_notMem xB,card_insert_of_notMem uB,card_insert_of_notMem wB,bc] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  have nx : x ∉ T := by
    intro hx
    have rem (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) :
        b = w ∨ b ∈ B := by
      have h := (mem_insert.mp (inside bt)).resolve_left bx
      have bu : b ≠ u := fun e => miss (cl.1.1 hx (e ▸ bt) xu)
      exact mem_insert.mp ((mem_insert.mp h).resolve_left bu)
    rcases row with ⟨alone,A,small,star⟩ | ext
    · have info (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) : b ∈ A ∧ Active G x b := by
        have xb := cl.1.1 hx bt bx.symm
        have h := (rem b bt bx).resolve_left
          (fun e => alone ⟨xt,w,e ▸ xb,wt.symm⟩)
        exact star b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1 xb
      obtain ⟨b,bt,bx⟩ := exists_mem_ne cl.2 x
      obtain ⟨ba,_,z,xz,bz⟩ := info b bt bx
      obtain ⟨d,dt,zd⟩ := misses cl z
      have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
      exact zd ((card_le_one.mp small d (info d dt dx).1 b ba).symm ▸ bz.symm)
    obtain ⟨b,bt,tb⟩ := misses cl t
    have bx : b ≠ x := fun e => tb (e.symm ▸ xt.symm)
    have h := (rem b bt bx).resolve_left (fun e => tb (e.symm ▸ wt.symm))
    exact tb (ext b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1
      (cl.1.1 hx bt bx.symm))
  have ut : u ∈ T := by
    by_contra absent
    apply rep T cl
    intro b bt
    have h := (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
    have h' := (mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt))
    exact (mem_insert.mp h').elim (fun e => mem_insert.mpr (.inl e))
      (fun hb => mem_insert_of_mem (bs hb))
  have within : T ⊆ insert u (insert w B) := fun b bt =>
    (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
  have win : w ∈ T := by
    by_contra absent
    apply (mem_filter.mp um).2 T cl
    intro b bt
    rcases mem_insert.mp (within bt) with h|h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ne,bm⟩ := mem_erase.mp ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt)))
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_of_mem_erase bm⟩)
  exact ⟨cl.1.1 ut win uw,T,cl,ut,win,within⟩

end Weighted151.P65

/- A triangle of mates is incompatible with two maximal cliques at a light mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {s u t w r z : Fin n}

/-- If a third mate sees both endpoints of a forced edge, it must miss
a remaining neighbour of the first endpoint. -/
lemma trace62 {T : Finset (Fin n)} (cl : G.IsBigMaximalClique T)
    (ut : u ∈ T) (wt : w ∈ T) (sub : T ⊆ insert u (insert w ((S.erase t).erase s)))
    (uz : G.Adj u z) (wz : G.Adj w z) :
    ∃ b ∈ S.filter (G.Adj u), b ≠ s ∧ G.Adj w b ∧ ¬ G.Adj z b := by
  obtain ⟨b,bt,zb⟩ := misses cl z
  have bu : b ≠ u := fun e => zb (e.symm ▸ uz.symm)
  have bw : b ≠ w := fun e => zb (e.symm ▸ wz.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bw
  obtain ⟨bs,bm⟩ := mem_erase.mp rem
  exact ⟨b,mem_filter.mpr ⟨mem_of_mem_erase bm,cl.1.1 ut bt bu.symm⟩,
    bs,cl.1.1 wt bt bw.symm,zb⟩

/-- Two pure anchors with a common supported partner cannot themselves be
partners if the first mate is light. The second mate need not be light. -/
lemma exclude62_pair {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3) (ht : t ∈ S) (also : Pure G t) (wm : w ∈ Q G S t)
    (sr : Partner62 G v S s r) (tr : Partner62 G v S t r) (zm : z ∈ Q G S r) :
    ¬ Partner62 G v S s t := by
  intro st
  obtain ⟨uw,A,acl,ua,wa,asub⟩ := force62 G v S free stable cap s u t w hs pure um st wm
  obtain ⟨uz,B,bcl,ub,zb,bsub⟩ := force62 G v S free stable cap s u r z hs pure um sr zm
  have wz := (force62 G v S free stable cap t w r z ht also wm tr zm).1
  obtain ⟨a,ma,as',wa',_⟩ := trace62 acl ua wa asub uz wz
  obtain ⟨b,mb,bs,_,wb⟩ := trace62 bcl ub zb bsub uw wz.symm
  have ms := (old_block free stable hs um).1
  have lone : ¬ Active G u s := by
    rintro ⟨us,d,ud,sd⟩
    exact pure u ⟨us.symm,d,sd,ud⟩
  have bound := lone_lower ms lone
  have ab : a ≠ b := fun e => wb (e ▸ wa')
  have three := (triple ms ma mb as'.symm bs.symm ab).1
  omega

end Weighted151.P65

/- Charge omitted partner rows to the excess above weight four. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- At weight five a second pure contact would retain the row. Above
weight five, every pure contact costs two units of weight. -/
lemma skip_row62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s)
    (x : Fin n) :
    let k := (T.filter fun s => x ∈ skipped62 G v S s).card
    let w := weight G S x
    (T.card ≤ 2 → k ≤ w - 4) ∧
    2*k ≤ 3*(w - 4) ∧
    (w - 4 < k → w = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  let D := T.filter fun s => x ∈ skipped62 G v S s
  let B := T.filter (G.Adj x)
  let A := S.filter (Active G x)
  have lone (s : Fin n) (hs : s ∈ T) : ¬ Active G x s := by
    rintro ⟨xs,y,xy,sy⟩
    exact pure s hs x ⟨xs.symm,y,sy,xy⟩
  have sep : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro s sb sa
    exact lone s (mem_filter.mp sb).1 (mem_filter.mp sa).2
  have inc : B ∪ A ⊆ S.filter (G.Adj x) := by
    intro s h
    rcases mem_union.mp h with hb|ha
    · obtain ⟨st,xs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨sub st,xs⟩
    obtain ⟨ss,active⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ss,active.1⟩
  have twice : 2 * B.card ≤ weight G S x := by
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2 * B.card ≤ 2 * (S.filter (G.Adj x)).card - A.card
    omega
  have seen : D ⊆ B := by
    intro s h
    obtain ⟨st,skipped⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨st,(mem_filter.mp skipped).2.1.symm⟩
  have high : 1 ≤ D.card → 5 ≤ weight G S x := by
    intro pos
    obtain ⟨s,h⟩ := card_pos.mp pos
    exact (mem_filter.mp (mem_filter.mp h).2).2.2.2.2.1
  have five : weight G S x = 5 → D.card ≤ 1 := by
    intro eq
    by_contra! many
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp many
    obtain ⟨tt,xt⟩ := mem_filter.mp (seen ht)
    have no := (mem_filter.mp (mem_filter.mp hs).2).2.2.2.2.2
    exact no ⟨eq,t,sub tt,st.symm,xt,lone t tt⟩
  have := card_le_card seen
  have := card_le_card (show D ⊆ T from filter_subset _ _)
  change (T.card ≤ 2 → D.card ≤ weight G S x - 4) ∧
    2 * D.card ≤ 3 * (weight G S x - 4) ∧
    (weight G S x - 4 < D.card → weight G S x = 6 ∧ 3 ≤ B.card)
  omega

/-- The two-anchor bound, the general bound, and the only possible
exception to charging one unit of excess per omission. -/
lemma skip62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s) :
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let m := ∑ s ∈ T, (skipped62 G v S s).card
    (T.card ≤ 2 → m ≤ E) ∧
    2*m ≤ 3*E ∧
    (E < m → ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  have incl (s) (_ : s ∈ T) : skipped62 G v S s ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,out,ne,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨ne,mem_compl.mpr out⟩
  dsimp only
  rw [← Block151.flip_mem (skipped62 G v S) incl]
  have row := skip_row62 G v S T sub pure
  refine ⟨fun two => sum_le_sum (fun x _ => (row x).1 two),?_,?_⟩
  · rw [mul_sum,mul_sum]
    exact sum_le_sum fun x _ => (row x).2.1
  intro more
  by_contra absent
  apply more.not_ge
  refine sum_le_sum ?_
  intro x hx
  by_contra! bad
  exact absent ⟨x,hx,(row x).2.2 bad⟩

end Weighted151.P65

/- Transpose the private charges and reserve the unused allowance at
each anchor. Centres blocking an anchor cannot be its partners. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def blocked62 (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : Finset (Fin n) :=
  P.filter fun x => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v

end Weighted151.P65

/- Weighted pivot counting with unrestricted slack. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- Simultaneous replacements for arbitrary slack.
A replacement with two distinct pivots uses an active edge at each. -/
lemma universal_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card +
      ∑ a ∈ S, ((univ.filter (Active G a)).card - 9) := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have bound : W.card ≤ (univ.filter (Active G a)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hq,_,b,_,ab,xb⟩ := mem_filter.mp hx
      have xa := (mem_filter.mp (old_block_add free maxi ha hq).1).2
      exact mem_filter.mpr ⟨mem_univ _, internal_active G _ (mem_filter.mp xb).2
        (mem_insert_of_mem (mem_erase.mpr ⟨ab,ha⟩)) (mem_insert_self _ _) xa.symm⟩
    have enough : C.card * 4 + W.card ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * ((2*(h+1)) * S.card + ∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9)) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]; ring
  omega

end Weighted151.P65

/- Private mates and the bound on the number of centres per mate for an arbitrary free-set cap. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A unique active contact with a neighbourhood implies room for another vertex. -/
lemma private_deficit_general {n b : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v a y : Fin n) (vy : ¬ G.Adj v y)
    (act : Active G v a)
    (one : ∀ b, G.Adj v b → G.Adj y b → b = a) :
    (univ.filter (G.Adj y)).card < b := by
  let N := univ.filter (G.Adj y)
  have nv : v ∉ N := fun h => vy (mem_filter.mp h).2.symm
  have fr : Free G (insert v N) := by
    intro t ht sub
    have vt : v ∈ t := by
      by_contra h
      exact starCap65 G y t ht fun x hx => (mem_insert.mp (sub hx)).resolve_left
        (fun e => h (e ▸ hx))
    have incl : ∀ x ∈ t, x = v ∨ x = a := by
      intro x hx
      rcases mem_insert.mp (sub hx) with e|h
      · exact .inl e
      refine .inr (one x (ht.1.1 vt hx ?_) (mem_filter.mp h).2)
      exact fun e => nv (e.symm ▸ h)
    obtain ⟨_,z,vz,az⟩ := act
    have cl : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      refine ht.1.1.insert fun x hx _ => ?_
      rcases incl x hx with e|e
      · exact e.symm ▸ vz.symm
      · exact e.symm ▸ az.symm
    have zt : z ∈ t := ht.1.2 cl (subset_insert z t) (mem_insert_self z t)
    exact (incl z zt).elim vz.ne.symm az.ne.symm
  have ub := cap _ fr
  rw [card_insert_of_notMem nv] at ub
  exact ub

/-- All centres using the same mate at one anchor can replace that anchor
simultaneously in the neighbourhood of the mate. -/
lemma same_centres_general {n b : ℕ} {G : SimpleGraph (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ b)
    {v y : Fin n} (yv : G.Adj y v) (C : Finset (Fin n))
    (centres : ∀ x ∈ C, Active G x v ∧ ¬ G.Adj x y ∧
      ∀ b, G.Adj x b → G.Adj y b → b = v) :
    C.card ≤ 2 * (b - (univ.filter (G.Adj y)).card) := by
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨act,miss,only⟩ := centres x hx
  have low := private_deficit_general G cap x v y miss act only
  let N := univ.filter (G.Adj y)
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,yv⟩
  have apart (u : Fin n) (hu : u ∈ C) : u ∉ N :=
    fun h => (centres u hu).2.1 (mem_filter.mp h).2.symm
  have sep : Disjoint C (N.erase v) :=
    disjoint_left.mpr (fun u hu h => apart u hu (mem_of_mem_erase h))
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G y t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change N.card < b at low
  change C.card ≤ 2 * (b - N.card)
  omega

/-- Transpose the charge count at an anchor from its centres to its mates. -/
lemma traffic_general {n b : ℕ} (G J : SimpleGraph (Fin n)) (sub : J ≤ G)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (v : Fin n) :
    (∑ x ∈ univ.filter (J.Adj v), charge G (univ.filter (G.Adj x)) v) ≤
      2 * ∑ y ∈ (univ.filter (G.Adj v)) \ (univ.filter (J.Adj v)),
        (b - (univ.filter (G.Adj y)).card) := by
  let P := univ.filter (J.Adj v)
  let E := univ.filter (G.Adj v) \ P
  let R := fun x y => y ∉ univ.filter (G.Adj x) ∧
    ∀ b ∈ univ.filter (G.Adj x), G.Adj y b → b = v
  calc
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v)
        ≤ ∑ x ∈ P, (E.filter (R x)).card := by
      apply sum_le_sum
      intro x _
      unfold charge
      split
      · rename_i has
        obtain ⟨y,out,yv,lone,only⟩ := has
        have no : y ∉ P := by
          intro h
          exact lone ⟨yv,act y v (mem_filter.mp h).2.symm⟩
        have ye : y ∈ E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv.symm⟩,no⟩
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨ye,out,only⟩⟩
      exact Nat.zero_le _
    _ = ∑ y ∈ E, (P.filter fun x => R x y).card := (Block151.flip_count E P R).symm
    _ ≤ 2 * ∑ y ∈ E, (b - (univ.filter (G.Adj y)).card) := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      have yv := (mem_filter.mp (mem_sdiff.mp hy).1).2.symm
      apply same_centres_general cap yv
      intro x hx
      obtain ⟨xp,out,only⟩ := mem_filter.mp hx
      have xv := (mem_filter.mp xp).2.symm
      exact ⟨⟨sub xv,act x v xv⟩,fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun b h => only b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end Weighted151.P65

/- Use the averaged obstruction with just its support and score bounds. -/
open Finset SimpleGraph
open scoped Classical

theorem focus_obstruction_high : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧
      (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧
      (∀ x y, J.Adj x y → 8 ≤ (univ.filter (J.Adj x)).card) ∧
      ∃ v : Fin n,
        let P := univ.filter (J.Adj v)
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Weighted151.Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
        P.Nonempty ∧ L + t ≤ U + r := by
  intro n G nh
  obtain ⟨J,sub,_,active,many,v,ne,score⟩ := focus_obstruction61 G nh
  exact ⟨J,sub,active,many,v,ne,score⟩

/- Arithmetic of the high-threshold bound and its near-equality case. -/
namespace Weighted151.P65

lemma high_arith {n b k h q d a : ℕ}
    (kh : k + h = b) (dk : d ≤ k) (qa : q ≤ a) (qh : 8 ≤ q)
    (ineq : 4*n + 2*q + q*min 9 a + 2*d + 2*b*q + (if d=b then q else 0) ≤
      2*(h+1)*k + 4*k + 2*b*k + 4 + 2*q*d) :
    4*n + 84 ≤ 2*b*b + 4*b ∧ (2*b*b + 4*b < 4*n + 90 → d=b ∧ q=8 ∧ a=8) := by
  have rhs : 2*(h+1)*k + 4*k + 2*b*k + (2*h*h + 6*h) = 2*b*b + 6*b := by
    rw [← kh]
    ring
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ b by omega)
  have penalty : 2*b + 2*q*d + 14*δ ≤ 2*d + 2*b*q := by
    rw [hd]
    nlinarith only [Nat.mul_le_mul_left δ qh]
  have base := Nat.mul_le_mul_left q (show 8 ≤ min 9 a by omega)
  by_cases full : d = b
  · rw [if_pos full] at ineq
    refine ⟨by omega,?_⟩
    intro close
    have small : a ≤ 8 := by
      by_contra! large
      rw [min_eq_left large] at ineq
      omega
    exact ⟨full,by omega,by omega⟩
  rw [if_neg full] at ineq
  omega

end Weighted151.P65

/- A variable bound for a charged obstruction, without a limit on the order or degrees. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The centre is either an exterior surplus row or contributes its full
degree to the internal sum. -/
lemma centre_allowance {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (free : Free G S) (incl : univ.filter (G.Adj v) ⊆ S) :
    let N := univ.filter (G.Adj v)
    let A := univ.filter (Active G v)
    2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, (S.filter (G.Adj x)).card := by
  intro N A
  have aa : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have one : S.filter (G.Adj v) = N := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨incl h,(mem_filter.mp h).2⟩⟩
  by_cases inside : v ∈ S
  · have sub : N ⊆ A := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,internal_active G S free inside (incl hx) (mem_filter.mp hx).2⟩
    have h := card_le_card sub
    have vn : v ∉ N := fun hv => G.irrefl (mem_filter.mp hv).2
    have add := single_le_sum (s := S \ N) (f := fun x => (S.filter (G.Adj x)).card)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨inside,vn⟩)
    rw [one] at add
    omega
  · have two : S.filter (Active G v) = A := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨incl (aa h),(mem_filter.mp h).2⟩⟩
    have cost := single_le_sum (s := Sᶜ) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr inside)
    have wv : weight G S v = 2*N.card - A.card := by unfold weight; rw [one,two]
    omega

lemma cap_allowance {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (P : Finset (Fin n)) (pn : P ⊆ univ.filter (G.Adj v))
    (S : Finset (Fin n)) (incl : univ.filter (G.Adj v) ⊆ S)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) :
    let h := b - S.card
    let t := ∑ a ∈ P, charge G (univ.filter (G.Adj v)) a
    let bonus := if (univ.filter (G.Adj v)).card = b then P.card else 0
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + bonus ≤
      2*(h+1)*S.card + (∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) + t := by
  intro h t bonus
  have hi := cap _ free
  have lo := card_le_card incl
  dsimp only [bonus]
  split
  · rename_i eq
    have full : S.card = b := by omega
    have same := eq_of_subset_of_card_le incl (by omega)
    have savep := save G S P free (stableCap65 cap full) (pn.trans incl)
    have hc : h = 0 := by unfold h; omega
    have tc : t = ∑ a ∈ P, charge G S a := by unfold t; rw [same]
    rw [hc,tc]
    omega
  · have d := universal_slack G S h free maxi (fun T f => by
      have := cap T f
      unfold h
      omega)
    omega


end Weighted151.P65

/- Charging the capped active degree to a maximal free extension. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 1400000 in
lemma boundHigh {n b : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card)
    (score :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      L + t ≤ U + r) :
    4*n+84 ≤ 2*b*b+4*b ∧ (2*b*b+4*b < 4*n+90 →
      (univ.filter (G.Adj v)).card = b ∧ P.card=8 ∧ P = univ.filter (Active G v)) := by
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  let t := ∑ x ∈ P, charge G N x
  let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  have Rbound : R + A.card ≤ (∑ x ∈ S, g x) + P.card := by
    have core : R ≤ ∑ x ∈ P, g x := sum_le_sum fun _ _ => le_rfl
    have extra : (A \ P).card ≤ ∑ x ∈ S \ P, g x := by
      calc
        (A \ P).card = ∑ _x ∈ A \ P, 1 := by simp
        _ ≤ ∑ x ∈ A \ P, g x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          exact le_min (by decide) (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩)
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff (ofA.trans NS) (Subset.refl _))
    have split : (∑ x ∈ S \ P, g x) + (∑ x ∈ P, g x) = ∑ x ∈ S, g x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have paid : r ≤ 2 * ∑ y ∈ N \ P, (b - d y) := by
    have bound := traffic_general G J sub cap act v
    rw [← hp] at bound
    exact bound
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + r ≤ 2*D + 2*b*S.card := by
    have paidS : r ≤ 2 * ∑ y ∈ S \ P, (b - d y) :=
      paid.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (sdiff_subset_sdiff NS (Subset.refl P))))
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M ≤ ∑ x ∈ N, i x := by
    calc
      _ ≤ ∑ x ∈ P, i x := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PN
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost := cap_allowance G v cap P PN S NS fr maximal
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 3*P.card + 2*D + P.card*min 9 A.card + t ≤
    M + 2*P.card*N.card + R + r at score
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  change (∑ x ∈ Sᶜ, (4 - weight G S x)) + (if N.card=b then P.card else 0) ≤
    2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) + t at cost
  obtain ⟨small,more⟩ := high_arith (n:=n) total (card_le_card NS) (card_le_card PA) hq
    (by omega)
  refine ⟨small,fun near => ?_⟩
  obtain ⟨size,q,pa⟩ := more near
  exact ⟨size,q,eq_of_subset_of_card_le PA (pa.trans q.symm).le⟩

end Weighted151.P65

/- The payment and exclusion inequalities for any free-set cap. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def feeHigh (b : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : ℕ :=
  2 * (b - (univ.filter (G.Adj s)).card) - (blocked62 G v P s).card

lemma blocked_boundHigh {b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ b) (s : Fin n) (hs : s ∈ S \ P) :
    (blocked62 G v P s).card ≤ 2 * (b - (univ.filter (G.Adj s)).card) ∧
    (blocked62 G v P s).card ≤ 1 + (b - (univ.filter (G.Adj s)).card) ∧
    Disjoint (blocked62 G v P s) (partners62 G v S s) := by
  let C := blocked62 G v P s
  let N := univ.filter (G.Adj s)
  have sv : G.Adj s v := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
    from star ▸ (mem_sdiff.mp hs).1)).2.symm
  have centres (x) (hx : x ∈ C) : Active G x v ∧ ¬ G.Adj x s ∧
      ∀ b, G.Adj x b → G.Adj s b → b = v := by
    obtain ⟨xp,rest⟩ := mem_filter.mp hx
    rw [hp] at xp
    obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp xp).2
    exact ⟨⟨vx.symm,z,xz,vz⟩,rest⟩
  have apart : Disjoint C (partners62 G v S s) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨_,_,y,yv,_,_,ys,yx,_⟩ := (mem_filter.mp h).2
    exact yv ((centres x hx).2.2 y yx.symm ys.symm)
  refine ⟨same_centres_general cap sv C centres,?_,apart⟩
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,sv⟩
  have sep : Disjoint C (N.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (centres x hx).2.1 (mem_filter.mp (mem_of_mem_erase h)).2.symm
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G s t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change C.card ≤ 1 + (b - N.card)
  omega

lemma paymentHigh {b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ b) :
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + (∑ s ∈ S \ P, feeHigh b G v P s) ≤
      2 * ∑ s ∈ S \ P, (b - (univ.filter (G.Adj s)).card) := by
  let R := fun x s => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v
  have transpose : (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) ≤
      ∑ s ∈ S \ P, (blocked62 G v P s).card := by
    calc
      _ ≤ ∑ x ∈ P, ((S \ P).filter (R x)).card := by
        apply sum_le_sum
        intro x _
        unfold charge
        split
        · rename_i has
          obtain ⟨s,out,sv,lone,only⟩ := has
          have h : s ∈ S := by
            rw [star]
            exact mem_filter.mpr ⟨mem_univ _,sv.symm⟩
          have no : s ∉ P := by
            rw [hp]
            intro m
            obtain ⟨_,z,vz,sz⟩ := (mem_filter.mp m).2
            exact lone ⟨sv,z,sz,vz⟩
          have rel : R x s :=
            ⟨fun xs => out (mem_filter.mpr ⟨mem_univ _,xs⟩),
              fun b xb => only b (mem_filter.mpr ⟨mem_univ _,xb⟩)⟩
          exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,no⟩,rel⟩⟩
        exact Nat.zero_le _
      _ = _ := (Block151.flip_count (S \ P) P R).symm
  refine (Nat.add_le_add_right transpose _).trans ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun s hs =>
    (Nat.add_sub_of_le (blocked_boundHigh G v S P star hp cap s hs).1).le

end Weighted151.P65

/- Good pure anchors have a common partner with a mate. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The partner lists of two good anchors overlap in more entries than
the number of unsupported anchors. Thus the two anchors cannot themselves
be partners. -/
lemma commonHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (hb : 13 ≤ b) (size : S.card = b) (sub : P ⊆ S) (q : P.card = 8)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ b)
    (eq : T = (S \ P).filter (Good G S)) (pure : ∀ s ∈ S \ P, Pure G s)
    (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(b - 8 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 4)
    (count : ∀ s ∈ T, b - 3 ≤ (partners62 G v S s).card + f s + (skipped62 G v S s).card) :
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty) ∧
    (∀ s ∈ T, Disjoint (partners62 G v S s) T) := by
  let L := S \ P
  let K := P.filter fun a => Q G S a = ∅
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  have ls : L.card = b - 8 := by
    unfold L
    rw [card_sdiff_of_subset sub,size,q]
  have tl : T ⊆ L := by rw [eq]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have good (s) (st : s ∈ T) : Good G S s :=
    (mem_filter.mp (show s ∈ (S \ P).filter (Good G S) by rw [← eq]; exact st)).2
  have ps (s) : partners62 G v S s ⊆ S := filter_subset _ _
  have common (s) (st : s ∈ T) (t) (tt : t ∈ T) (ne : s ≠ t) :
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
    have pair : ({s,t} : Finset (Fin n)) ⊆ L :=
      insert_subset (tl st) (singleton_subset_iff.mpr (tl tt))
    have fees := sum_le_sum_of_subset pair (f := f)
    rw [sum_pair ne] at fees
    have omitBound : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ E := by
      have inc : ({s,t} : Finset (Fin n)) ⊆ S := pair.trans sdiff_subset
      have h := (skip62 G v S {s,t} inc (fun a ha => pure a (pair ha))).1 (card_pair ne).le
      rw [sum_pair ne] at h
      exact h
    by_contra none
    have inc : partners62 G v S s ∩ partners62 G v S t ⊆ K ∪ (L \ T) := by
      intro a ha
      obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have empty : Q G S a = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
      by_cases ap : a ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ps s sa,ap⟩,?_⟩)
      intro at'
      obtain ⟨x,xa,_⟩ := good a at'
      exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩
    have both := (card_le_card inc).trans (card_union_le _ _)
    rw [card_sdiff_of_subset tl] at both
    have either := card_le_card (union_subset (ps s) (ps t))
    have total := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
    have left := count s st
    have right := count t tt
    change 2*(b - 8 - T.card) + K.card + E + (∑ a ∈ L, f a) ≤ 4 at budget
    have := card_le_card tl
    omega
  refine ⟨common,?_⟩
  intro s st
  refine disjoint_left.mpr ?_
  intro t tp tt
  have part := (mem_filter.mp tp).2
  obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt part.2.1
  obtain ⟨u,um,light⟩ := good s st
  obtain ⟨w,wm,_⟩ := good t tt
  exact exclude62_pair G v S free stable (fun U h => (cap U h).trans_eq size.symm) s u t w r z
    (ts st) (pure s (tl st)) um light (ts tt) (pure t (tl tt)) wm sr tr zm part

end Weighted151.P65

/- Good anchors have many partners. Disjointness from the good set
improves the bound by retaining the blocked centres, at any cap. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = b) (star : S = univ.filter (G.Adj v))
    (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (good : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)

include size star hp cap deg good pure

/-- Retaining the degree deficit on the left lets us recover full
degree when the allowance for this anchor is exhausted. -/
private lemma spanHigh (s : Fin n) (st : s ∈ T) :
    (b - 3 ≤ (partners62 G v S s).card + feeHigh b G v P s + (skipped62 G v S s).card) ∧
    ((univ.filter (G.Adj s)).card ≤
      (partners62 G v S s).card + (skipped62 G v S s).card + 2) ∧
    (Disjoint (partners62 G v S s) T →
      T.card + (b - (univ.filter (G.Adj s)).card) ≤
        2 + feeHigh b G v P s + (skipped62 G v S s).card) := by
  have tl : T ⊆ S \ P := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  obtain ⟨u,mate,_⟩ : Good G S s := (mem_filter.mp (good ▸ st)).2
  have free : Free G S := by rw [star]; exact starCap65 G v
  have row := partner_count62 G v S star free (stableCap65 cap size)
    (fun U h => (cap U h).trans_eq size.symm) s u (ts st) (pure s (tl st)) mate
  obtain ⟨doubled,plus,sep⟩ := blocked_boundHigh G v S P star hp cap s (tl st)
  have ds := deg s
  unfold feeHigh
  refine ⟨by omega,row,?_⟩
  intro apart
  have inc : blocked62 G v P s ∪ partners62 G v S s ⊆ S \ T := by
    intro x hx
    rcases mem_union.mp hx with b|p
    · have xp := (mem_filter.mp b).1
      have xs : x ∈ S := by
        rw [star]
        rw [hp] at xp
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp xp).2.1⟩
      exact mem_sdiff.mpr ⟨xs,fun xt => (mem_sdiff.mp (tl xt)).2 xp⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,Finset.disjoint_left.mp apart p⟩
  have bound := card_le_card inc
  rw [card_union_of_disjoint sep,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega

lemma countHigh :
    ∀ s ∈ T, b - 3 ≤ (partners62 G v S s).card + feeHigh b G v P s + (skipped62 G v S s).card :=
  fun s st => (spanHigh G v S P T size star hp cap deg good pure s st).1

lemma limitHigh (apart : ∀ s ∈ T, Disjoint (partners62 G v S s) T) :
    ∀ s ∈ T, T.card ≤ 2 + feeHigh b G v P s + (skipped62 G v S s).card := by
  intro s st
  have := (spanHigh G v S P T size star hp cap deg good pure s st).2.2 (apart s st)
  omega

end Weighted151.P65

/- At cap thirteen and above the partner bound contradicts the four-unit budget. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma totalsHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (hb : 13 ≤ b)
    (good : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s) (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(b - 8 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 4)
    (lower : ∀ s ∈ T, T.card ≤ 2 + f s + (skipped62 G v S s).card) : False := by
  let L := S \ P
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  let K := (P.filter fun a => Q G S a = ∅).card
  change 2*(b - 8 - T.card) + K + E + (∑ s ∈ L, f s) ≤ 4 at budget
  have tl : T ⊆ L := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have total := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have spent := sum_le_sum_of_subset tl (f := f)
  have skip := (skip62 G v S T ts (fun s hs => pure s (tl hs))).2.1
  let m := ∑ s ∈ T, (skipped62 G v S s).card
  change 2*m ≤ 3*E at skip
  change T.card * T.card ≤ T.card * 2 + (∑ s ∈ T, f s) + m at total
  by_cases three : T.card = 3
  · rw [three] at total
    omega
  have four : 4 ≤ T.card := by omega
  have sq := Nat.mul_le_mul_left T.card four
  omega

end Weighted151.P65

/- Retaining the centre's excess at a full star of active degree eight. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma tightHigh {n b : ℕ} (G J : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = b)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (pj : P = univ.filter (J.Adj v)) (sub : J ≤ G) (free : Free G S)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (near : 2*b*b + 4*b < 4*n + 90)
    (score :
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
        L + t ≤ U + r) :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        12 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y) := by
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, min 9 (p x)
  have PS : P ⊆ S := by
    rw [pj,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have core : R ≤ ∑ x ∈ P, p x := sum_le_sum fun _ _ => min_le_right _ _
  have psplit : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
  let loss := ∑ y ∈ S \ P, (b - d y)
  have Dbound : (∑ x ∈ S, d x) + 8 * b + loss = D + b*b := by
    have others : (∑ x ∈ S \ P, d x) + loss = (S \ P).card * b := by
      unfold loss
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
        _ = _ := by simp
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have cards := card_sdiff_add_card_eq_card PS
    rw [size,q] at cards
    have scaled := congrArg (fun m => m * b) cards
    change ((S \ P).card + 8) * b = b*b at scaled
    rw [Nat.add_mul] at scaled
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have wv : weight G S v = 2*b - 8 := by
    unfold weight
    have one : S.filter (G.Adj v) = S := by
      rw [star]
      exact filter_true_of_mem fun _ h => (mem_filter.mp h).2
    have two : S.filter (Active G v) = P := by
      ext y
      refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨PS h,?_⟩⟩
      · rw [hp]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      rw [hp] at h
      exact (mem_filter.mp h).2
    rw [one,two,size,q]
  have weighted := weighted_exact65 G S free
  rw [← sum_erase_add _ _ out,wv,size] at weighted
  change 3*P.card + 2*D + P.card*min 9 (univ.filter (Active G v)).card +
      (∑ x ∈ P, charge G (univ.filter (G.Adj v)) x) ≤
    M + 2*P.card*(univ.filter (G.Adj v)).card + R +
      ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v at score
  rw [← hp,← star,q,size,show min 9 (8 : ℕ) = 8 from rfl] at score
  rw [Nat.mul_assoc] at near
  unfold p at psplit core
  unfold loss d at Dbound
  omega

end Weighted151.P65

/- The four units remaining after charging the active anchors and their private mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma budgetHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        12 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    (∀ s ∈ L, Pure G s) ∧
    2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) ≤ 4 := by
  intro L T E B
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := by rw [star]; exact starCap65 G v
  obtain ⟨saved,_⟩ := save62 G S P free (stableCap65 cap size) sub
  have paid := paymentHigh G v S P star hp cap
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  have split : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [show S \ P = L from rfl] at paid money saved
  have bound : 2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) +
      (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ 4 := by
    unfold B E
    have gap : 8 ≤ b := Nat.le_trans (by decide : 8 ≤ 13) hb
    rw [← Nat.sub_add_cancel gap] at size
    omega
  refine ⟨?_,by omega⟩
  · intro s sl b sb
    have enough := single_le_sum (s := L) (f := fun a => (univ.filter (Active G a)).card)
      (fun _ _ => Nat.zero_le _) sl
    have high : 0 < (univ.filter (Active G s)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,sb⟩⟩
    have := pos s
    omega

end Weighted151.P65

/- Excluding the last six units at every higher threshold. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

theorem higher {n b : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (nh : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    4*n + 90 ≤ 2*b*b + 4*b := by
  by_contra! near
  have deg (x) := cap _ (starCap65 G x)
  obtain ⟨J,sub,active,many,v,ne,score⟩ := focus_obstruction_high G nh
  let S := univ.filter (G.Adj v)
  let P := univ.filter (J.Adj v)
  let T := (S \ P).filter (Good G S)
  obtain ⟨u,hu⟩ := ne
  have qh := many v u (mem_filter.mp hu).2
  obtain ⟨size,q,hp⟩ := (boundHigh G J sub cap deg active v P rfl qh score).2 near
  have ps : P ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have free := starCap65 G v
  have stable := stableCap65 cap size
  have money := tightHigh G J v S P rfl size hp q rfl sub free deg near score
  obtain ⟨pure,budget⟩ := budgetHigh G hb cap pos v S P rfl hp size q money
  let f := feeHigh b G v P
  have bound : 2*(b-8-T.card) + (P.filter fun a => Q G S a = ∅).card +
      (∑ x ∈ Sᶜ.erase v, (weight G S x-4)) + (∑ s ∈ S \ P, f s) ≤ 4 := by
    dsimp only [T,f]
    omega
  have count := countHigh G v S P T size rfl hp cap deg rfl pure
  have apart := (commonHigh G v S P T hb size ps q free stable cap rfl pure f bound count).2
  have lower := limitHigh G v S P T size rfl hp cap deg rfl pure apart
  exact totalsHigh G v S P T hb rfl pure f bound lower

end Weighted151.P65

/- A link on at most four nonisolated vertices has an independent set
meeting every maximal clique. The proof uses no enumeration. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {a b : Fin n}

private lemma link_pair (ab : ¬ G.Adj a b) :
    G.IsIndepSet (({a,b} : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy _ xy
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact G.irrefl xy | exact ab xy | exact ab xy.symm

/-- In a nonempty link with no isolated vertices, either a vertex sees
everything else, or the link can be split into two independent sets. -/
private lemma link_four (few : A.card ≤ 4)
    (active : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ B ⊆ A, G.IsIndepSet (B : Set (Fin n)) ∧
      (G.IsIndepSet ((A \ B : Finset (Fin n)) : Set (Fin n)) ∨
       ∃ z ∈ B, ∀ y ∈ A \ B, G.Adj z y) := by
  by_cases universal : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y
  · obtain ⟨x,hx,all⟩ := universal
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,Or.inr ⟨x,mem_singleton_self _,?_⟩⟩
    · intro y hy z hz yz
      exact (yz ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
    · intro y hy
      obtain ⟨m,h⟩ := mem_sdiff.mp hy
      exact all y m fun e => h (mem_singleton.mpr e.symm)
  obtain empty | ⟨a,ha⟩ := A.eq_empty_or_nonempty
  · subst A
    exact ⟨∅,Subset.refl _,by simp,Or.inl (by simp)⟩
  obtain ⟨b,hb,ab,miss⟩ : ∃ b ∈ A, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! none
    exact universal ⟨a,ha,none⟩
  let R := A \ {a,b}
  have pair : ({a,b} : Finset (Fin n)) ⊆ A :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have short : R.card ≤ 2 := by
    unfold R
    rw [card_sdiff_of_subset pair, card_pair ab]
    omega
  by_cases edge : ∃ e ∈ R, ∃ f ∈ R, G.Adj e f
  swap
  · refine ⟨{a,b},pair,link_pair miss,Or.inl ?_⟩
    exact fun {e} he {f} hf _ ef => edge ⟨e,he,f,hf,ef⟩
  obtain ⟨e,he,f,hf,ef⟩ := edge
  have two {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (xy : G.Adj x y) :
      R = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rwa [card_pair xy.ne]
  obtain ⟨c,hc,ac⟩ := active a ha
  have cr : c ∈ R := mem_sdiff.mpr ⟨hc,by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim ac.ne.symm (fun h => miss (h ▸ ac))⟩
  obtain ⟨d,dr,cd⟩ : ∃ d ∈ R, G.Adj c d := by
    have cc := cr
    rw [two he hf ef,mem_insert,mem_singleton] at cc
    rcases cc with h | h
    · exact ⟨f,hf,h.symm ▸ ef⟩
    · exact ⟨e,he,h.symm ▸ ef.symm⟩
  have hd := (mem_sdiff.mp dr).1
  have all (z : Fin n) (hz : z ∈ A) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    by_cases h : z ∈ ({a,b} : Finset (Fin n))
    · rcases mem_insert.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (mem_singleton.mp h))
    have zr : z ∈ R := mem_sdiff.mpr ⟨hz,h⟩
    rw [two cr dr cd,mem_insert,mem_singleton] at zr
    exact .inr (.inr zr)
  have bc : ¬ G.Adj b c := by
    intro bc
    apply universal
    refine ⟨c,hc,?_⟩
    intro z hz cz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ac.symm
    · exact bc.symm
    · exact (cz rfl).elim
    · exact cd
  have bd : G.Adj b d := by
    obtain ⟨z,hz,bz⟩ := active b hb
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact (miss bz.symm).elim
    · exact (G.irrefl bz).elim
    · exact (bc bz).elim
    · exact bz
  have ad : ¬ G.Adj a d := by
    intro ad
    apply universal
    refine ⟨d,hd,?_⟩
    intro z hz dz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (dz rfl).elim
  refine ⟨{a,d},insert_subset ha (singleton_subset_iff.mpr hd),link_pair ad,Or.inl ?_⟩
  have rest : A \ {a,d} ⊆ ({b,c} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases all z m with h' | h' | h' | h'
    · exact (h (.inl h')).elim
    · exact .inl h'
    · exact .inr h'
    · exact (h (.inr h')).elim
  exact fun {_} hx {_} hy h => link_pair bc (rest hx) (rest hy) h

/-- At most four active neighbours suffice for a local independent transversal.
Include all lone neighbours together with the side selected in the active link. -/
lemma small_active (G : SimpleGraph (Fin n)) (v : Fin n)
    (few : (univ.filter (Active G v)).card ≤ 4) :
    ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
      G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  let A := univ.filter (Active G v)
  have active (x : Fin n) (hx : x ∈ A) : ∃ y ∈ A, G.Adj x y := by
    obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,vy,x,vx,xy.symm⟩,xy⟩
  obtain ⟨B,sub,ind,split⟩ := link_four few active
  let I := (univ.filter (G.Adj v)) \ (A \ B)
  have both {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : x ∈ B := by
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    have vx := (mem_filter.mp mx).2
    have vy := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_contra out
    exact nx (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vx,y,vy,xy⟩,out⟩)
  refine ⟨I,sdiff_subset,?_,?_⟩
  · intro x hx y hy ne xy
    exact ind (both hx hy xy) (both hy hx xy.symm) ne xy
  intro t ht vt
  by_contra miss
  have rest {z : Fin n} (hz : z ∈ t) (zv : z ≠ v) : z ∈ A \ B := by
    by_contra no
    have vz := ht.1.1 vt hz zv.symm
    exact miss ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vz⟩,no⟩⟩⟩
  rcases split with other | ⟨z,hz,all⟩
  · obtain ⟨x,hx,xv⟩ := exists_mem_ne (show 1 < t.card from ht.2) v
    have xr := rest hx xv
    obtain ⟨_,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp xr).1).2
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    have xy : x ≠ y := fun e => zy (e ▸ xz.symm)
    exact other xr (rest hy yv) xy (ht.1.1 hx hy xy)
  · have vz := (mem_filter.mp (sub hz)).2.1
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    exact zy (all y (rest hy yv))

end Weighted151.P65

/- A singleton exchange rules out an independent transversal at a triangle vertex. -/
namespace Guard151
open Finset SimpleGraph
open scoped Classical

lemma noGuard {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (exchange : ∀ C : Finset (Fin n), 2 * C.card ≤ n →
      (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧
        ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
          ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
      ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
        (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
        ∃ S A : Finset (Fin n), out S ∧
          A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
          (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
          n < S.card + A.card + G.cliqueTransversalNumber) :
    ∀ v, (∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      ¬ ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
        G.IsIndepSet (I : Set (Fin n)) ∧
        ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  rintro v triangle ⟨I,sub,ind,hit⟩
  have vi : v ∉ I := fun h => G.irrefl (mem_filter.mp (sub h)).2
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => (x = v ∧ y ∈ I) ∨ (y = v ∧ x ∈ I)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      rintro x (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact vi h⟩
  }
  have leaf {y} (e : R.Adj v y) : y ∈ I :=
    (e.resolve_right fun h => vi h.2).2
  have no {x y} (vx : R.Adj v x) (vy : R.Adj v y) (xy : R.Adj x y) : False :=
    xy.elim (fun h => vx.ne.symm h.1) (fun h => vy.ne.symm h.1)
  have tf : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases xy with ⟨hx,yi⟩ | ⟨hy,xi⟩
    · subst x
      exact no (x := y) (Or.inl ⟨rfl,yi⟩) xz yz
    · subst y
      exact no (x := x) (Or.inl ⟨rfl,xi⟩) yz xz
  have good : ∀ w ∈ ({v} : Finset (Fin n)), ∀ x ∉ ({v} : Finset (Fin n)),
      ∀ y ∉ ({v} : Finset (Fin n)), R.Adj w x → R.Adj w y → ¬ G.Adj x y := by
    intro w hw x _ y _ wx wy xy
    obtain rfl := mem_singleton.mp hw
    exact ind (leaf wx) (leaf wy) xy.ne xy
  obtain ⟨S,A,out,asub,ane,_,sep,large⟩ := exchange {v} (by simpa using hn)
    ⟨v,mem_singleton_self _,triangle⟩ R tf good
  have eq : A = {v} := eq_of_subset_of_card_le asub (by
    rw [card_singleton]
    exact card_pos.mpr ane)
  subst A
  have vo : v ∉ S := fun h => mem_compl.mp (out.1 h) (mem_singleton_self _)
  have cover : G.IsCliqueTransversal (insert v S)ᶜ := by
    intro t ht
    by_contra! miss
    have inside (x : Fin n) (hx : x ∈ t) : x ∈ insert v S :=
      not_not.mp (fun h => miss x hx (mem_compl.mpr h))
    by_cases vt : v ∈ t
    · obtain ⟨x,hx⟩ := hit t ht vt
      obtain ⟨xt,xi⟩ := mem_inter.mp hx
      have xs := (mem_insert.mp (inside x xt)).resolve_left (fun e => vi (e ▸ xi))
      exact sep v (mem_singleton_self _) x xs (Or.inl ⟨rfl,xi⟩)
    have ts : t ⊆ S := fun x hx =>
      (mem_insert.mp (inside x hx)).resolve_left (fun e => vt (e ▸ hx))
    obtain ⟨z,_,all⟩ := out.2 t ts ht.1.1 ht.2
    have bigger : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => all y hy
    exact G.irrefl (all z (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))
  have bound : G.cliqueTransversalNumber ≤ ((insert v S)ᶜ : Finset (Fin n)).card :=
    csInf_le' ⟨_,cover,rfl⟩
  have small := card_le_univ (insert v S)
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem vo] at bound
  rw [Fintype.card_fin,card_insert_of_notMem vo] at small
  rw [card_singleton] at large
  omega

end Guard151


open scoped Classical
open Finset SimpleGraph Weighted151



/- Cover all weight-at-most-four rows confined to a set of anchors
with harmless, mutually nonadjacent mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {x y a b : Fin n}

/-- Two pivots of one row must lie in every original blocker of that row. -/
private lemma common62 (stable : Stable G S) (xa : x ∈ Q G S a) (xb : x ∈ Q G S b)
    (ab : a ≠ b) : G.Adj a b := by
  have bad := stable.1 x (mem_compl.mp (mem_filter.mp xa).1)
  unfold Free at bad
  push Not at bad
  obtain ⟨C,cl,sub⟩ := bad
  have both {u} (h : x ∈ Q G S u) : u ∈ C := by
    by_contra out
    apply (mem_filter.mp h).2 C cl
    intro z hz
    rcases mem_insert.mp (sub hz) with eq | m
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => out (e ▸ hz),m⟩)
  exact cl.1.1 (both xa) (both xb) ab

/-- Insert a harmless mate in the presence of a new vertex y seeing the anchor.
Any other vertex added outside the old star must miss the mate. -/
private lemma add62 (free : Free G T) (xa : x ∈ Q G S a) (edge : G.Adj x a)
    (safe : ¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)
    (ya : G.Adj y a) (near : ∀ z ∈ T, G.Adj x z → z = y ∨ z ∈ S.erase a) :
    Free G (insert x T) := by
  by_contra bad
  obtain ⟨C,cl,sub,xc⟩ := blocked free (Subset.refl _) bad
  have step {z} (hz : z ∈ C) (zx : z ≠ x) : z = y ∨ z ∈ S.erase a :=
    near z ((mem_insert.mp (sub hz)).resolve_left zx) (cl.1.1 xc hz zx.symm)
  obtain ⟨z,hz,az⟩ := misses cl a
  have zx : z ≠ x := fun e => az (e.symm ▸ edge.symm)
  have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
  obtain ⟨za,mem⟩ := mem_erase.mp ((step hz zx).resolve_left zy)
  rcases safe with lone | rest
  · apply (mem_filter.mp xa).2 C cl
    intro w hw
    by_cases wx : w = x
    · exact mem_insert.mpr (.inl wx)
    apply mem_insert_of_mem
    apply (step hw wx).resolve_left
    rintro rfl
    exact lone ⟨edge,w,cl.1.1 xc hw (Ne.symm wx),ya.symm⟩
  · exact az (rest z mem za (cl.1.1 xc hz zx.symm))

/-- If every single deletion fails and no independent pair works, the
four contacts would have to induce both an independent triple and an
edge inside that same triple. -/
private lemma pair62 (free : Free G S) (stable : Stable G S) (out : x ∉ S)
    (low : weight G S x ≤ 4)
    (no : ∀ a ∈ S.filter (G.Adj x), ¬ Free G (insert x (S.erase a))) :
    ∃ a ∈ S.filter (G.Adj x), ∃ b ∈ S.filter (G.Adj x),
      a ≠ b ∧ ¬ G.Adj a b ∧ Free G (insert x ((S.erase a).erase b)) := by
  let N := S.filter (G.Adj x)
  have existsA : ∃ a ∈ N, ∀ c ∈ N, ¬ Active G x c → ¬ Active G x a := by
    by_cases h : ∃ a ∈ N, ¬ Active G x a
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    obtain ⟨a,ha⟩ := neighbor free (stable.1 x out)
    exact ⟨a,ha,fun c hc nc => (h ⟨c,hc,nc⟩).elim⟩
  obtain ⟨a,ma,first⟩ := existsA
  obtain ⟨b,mb,ba,ab,_⟩ := failed free ma (no a ma)
  by_contra! none
  have erased : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨C,cl,sub,xc⟩ := blocked free erased (none a ma b mb ba.symm ab)
  have kept {z} (hz : z ∈ C) (zx : z ≠ x) : z ∈ N ∧ z ≠ a ∧ z ≠ b := by
    obtain ⟨zb,h⟩ := mem_erase.mp ((mem_insert.mp (sub hz)).resolve_left zx)
    obtain ⟨za,m⟩ := mem_erase.mp h
    exact ⟨mem_filter.mpr ⟨m,cl.1.1 xc hz zx.symm⟩,za,zb⟩
  obtain ⟨c,cc,ac⟩ := misses cl a
  have cx : c ≠ x := fun e => ac (e.symm ▸ (mem_filter.mp ma).2.symm)
  obtain ⟨mc,ca,cb⟩ := kept cc cx
  have act : Active G x c := by
    by_contra nc
    have na := first c mc nc
    have bound : N.card + 1 ≤ weight G S x := lone_lower ma na
    obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm cb.symm
    have all := cover (show N.card ≤ 3 by omega)
    have sup : S.filter (Active G x) ⊆ {b} := by
      intro z hz
      obtain ⟨m,hz⟩ := mem_filter.mp hz
      rw [mem_singleton]
      rcases all z (mem_filter.mpr ⟨m,hz.1⟩) with e | e | e
      · exact (na (e ▸ hz)).elim
      · exact e
      · exact (nc (e ▸ hz)).elim
    have small := card_le_card sup
    rw [card_singleton] at small
    change 2 * N.card - (S.filter (Active G x)).card ≤ 4 at low
    omega
  obtain ⟨_,z,xz,cz⟩ := act
  obtain ⟨d,dc,zd⟩ := misses cl z
  have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
  have dnc : d ≠ c := fun e => zd (e.symm ▸ cz.symm)
  obtain ⟨md,da,db⟩ := kept dc dx
  have size : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem (by simp [Ne.symm ba,Ne.symm ca,Ne.symm da]),
      card_insert_of_notMem (by simp [Ne.symm cb,Ne.symm db]),card_pair dnc.symm]
  have eq : ({a,b,c,d} : Finset (Fin n)) = N := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ma (insert_subset mb (insert_subset mc (singleton_subset_iff.mpr md)))
    rw [size]
    exact (weight_lower G S x).trans low
  have all (u) (h : u ∈ N) : u = a ∨ u = b ∨ u = c ∨ u = d := by
    rw [← eq] at h
    simpa only [mem_insert,mem_singleton] using h
  have active (u) (h : u ∈ N) : Active G x u := by
    by_contra nu
    have ub : N.card + 1 ≤ weight G S x := lone_lower h nu
    rw [← eq,size] at ub
    omega
  have bd : G.Adj b d := by
    have fr : Free G (S.erase a) := fun t ht h => free t ht (h.trans (erase_subset _ _))
    have cc' : c ∈ (S.erase a).filter (G.Adj x) := mem_filter.mpr
      ⟨mem_erase.mpr ⟨ca,(mem_filter.mp mc).1⟩,(mem_filter.mp mc).2⟩
    have rem {u} (h : u ∈ (S.erase a).filter (G.Adj x)) : u ∈ N ∧ u ≠ a := by
      obtain ⟨m,xu⟩ := mem_filter.mp h
      obtain ⟨ua,m⟩ := mem_erase.mp m
      exact ⟨mem_filter.mpr ⟨m,xu⟩,ua⟩
    have classify {u} (h : u ∈ (S.erase a).filter (G.Adj x)) (uc : u ≠ c) :
        u = b ∨ u = d :=
      ((all u (rem h).1).resolve_left (rem h).2).imp_right fun k => k.resolve_left uc
    obtain ⟨e,me,ec,_,ext⟩ := failed fr cc' (none a ma c mc ca.symm ac)
    obtain ⟨f,mf,fc,ef⟩ := ext (active e (rem me).1)
    rcases classify me ec with rfl | rfl <;> rcases classify mf fc with rfl | rfl <;>
      first | exact (G.irrefl ef).elim | exact ef | exact ef.symm
  have bc : ¬ G.Adj b c := by
    obtain ⟨e,ec,be⟩ := misses cl b
    have ex : e ≠ x := fun h => be (h.symm ▸ (mem_filter.mp mb).2.symm)
    obtain ⟨me,ea,eb⟩ := kept ec ex
    have eqc : e = c := (((all e me).resolve_left ea).resolve_left eb).resolve_right
      (fun h => be (h.symm ▸ bd))
    exact eqc ▸ be
  obtain ⟨e,me,ed,_,ext⟩ := failed free md (no d md)
  obtain ⟨f,mf,fd,ef⟩ := ext (active e me)
  have tri {u} (h : u ∈ N) (ud : u ≠ d) : u = a ∨ u = b ∨ u = c :=
    (all u h).imp_right (fun k => k.imp_right (fun h => h.resolve_right ud))
  rcases tri me ed with rfl | rfl | rfl <;> rcases tri mf fd with rfl | rfl | rfl <;>
    first | exact G.irrefl ef | exact ab ef | exact ab ef.symm | exact ac ef |
      exact ac ef.symm | exact bc ef | exact bc ef.symm

/-- A row of weight at most four confined to the indicated anchors is itself
one of their mates. Otherwise two anchors can be exchanged for three vertices. -/
lemma cover62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (m : Fin n → Fin n) (unique : ∀ a ∈ P, Q G S a = {m a})
    (safe : ∀ a ∈ P, ¬ Active G (m a) a ∨ ∀ b ∈ S, b ≠ a → G.Adj (m a) b → G.Adj a b)
    (ind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj (m a) (m b))
    (x : Fin n) (out : x ∉ S) (low : weight G S x ≤ 4)
    (inside : ∀ a ∈ S, G.Adj x a → a ∈ P) : ∃ a ∈ P, x = m a := by
  by_contra! none
  have no (a : Fin n) (ma : a ∈ S.filter (G.Adj x)) : ¬ Free G (insert x (S.erase a)) := by
    intro yes
    have ha := inside a (mem_filter.mp ma).1 (mem_filter.mp ma).2
    have hx : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr out,yes⟩
    rw [unique a ha] at hx
    exact none a ha (mem_singleton.mp hx)
  obtain ⟨a,ma,b,mb,ab,miss,fr⟩ := pair62 free stable out low no
  have xa := (mem_filter.mp ma).2
  have xb := (mem_filter.mp mb).2
  have ha := inside a (mem_filter.mp ma).1 xa
  have hb := inside b (mem_filter.mp mb).1 xb
  have ua : m a ∈ Q G S a := by rw [unique a ha]; exact mem_singleton_self _
  have ub : m b ∈ Q G S b := by rw [unique b hb]; exact mem_singleton_self _
  have lone : m a ≠ m b := fun e => miss (common62 stable ua (e.symm ▸ ub) ab)
  let R := (S.erase a).erase b
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have aedge := (mem_filter.mp (old_block free stable (sub ha) ua).1).2
  have bedge := (mem_filter.mp (old_block free stable (sub hb) ub).1).2
  have fa : Free G (insert (m a) (insert x R)) := by
    apply add62 fr ua aedge (safe a ha) xa
    intro z hz _
    exact (mem_insert.mp hz).imp_right mem_of_mem_erase
  have fb : Free G (insert (m b) (insert (m a) (insert x R))) := by
    apply add62 fa ub bedge (safe b hb) xb
    intro z hz bz
    have h := (mem_insert.mp hz).resolve_left (fun e => ind b hb a ha (e ▸ bz))
    rcases mem_insert.mp h with eq | zr
    · exact .inl eq
    · exact .inr (mem_erase.mpr ⟨(mem_erase.mp zr).1,rs zr⟩)
  have ox : x ∉ R := fun h => out (rs h)
  have outside (z : Fin n) (hz : z ∈ P) (mem : m z ∈ Q G S z) :
      m z ∉ insert x R := fun h => mem_compl.mp (mem_filter.mp mem).1
        (rs ((mem_insert.mp h).resolve_left (none z hz).symm))
  have ob : m b ∉ insert (m a) (insert x R) := fun h =>
    outside b hb ub ((mem_insert.mp h).resolve_left lone.symm)
  have first := card_erase_add_one (sub ha)
  have last : R.card + 1 = (S.erase a).card :=
    card_erase_add_one (mem_erase.mpr ⟨ab.symm,sub hb⟩)
  have bound := cap _ fb
  rw [card_insert_of_notMem ob,card_insert_of_notMem (outside a ha ua),
    card_insert_of_notMem ox] at bound
  omega

end Weighted151.P65

/- A common supported partner separates private mates of pure anchors.
Three such anchors cannot share a row of weight six. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A private mate and any mate at a partner form a maximal pair. -/
lemma force_lone62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (hr : Partner62 G v S s r) (mate : z ∈ Q G S r) : G.Adj u z ∧ ¬ Active G u z := by
  have um := priv_Q G S free s u priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr mate
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  obtain ⟨b,bm,bs,_⟩ := trace62 cl ut zt sub uw zw
  exact bs (priv.2.2.2 b (mem_filter.mp bm).1 (mem_filter.mp bm).2)

/-- A weight-six row on three pure anchors would replace them simultaneously
with that row and their three private mates. -/
lemma three62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S T : Finset (Fin n))
    (_star : S = univ.filter (G.Adj v)) (sub : T ⊆ S) (size : T.card = 3)
    (pure : ∀ s ∈ T, Pure G s) (priv : ∀ s ∈ T, ∃ u, Private G S s u)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ S.card)
    (common : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty)
    (row : ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) :
    False := by
  obtain ⟨x,xout,wt,high⟩ := row
  have xS := mem_compl.mp (mem_of_mem_erase xout)
  have eq : T.filter (G.Adj x) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have sees (s : Fin n) (st : s ∈ T) : G.Adj x s :=
    (mem_filter.mp (show s ∈ T.filter (G.Adj x) by rw [eq]; exact st)).2
  have unique : S.filter (G.Adj x) = T := by
    let A := S.filter (Active G x)
    have sep : Disjoint T A := by
      refine disjoint_left.mpr ?_
      intro s st sa
      obtain ⟨xs,y,xy,sy⟩ := (mem_filter.mp sa).2
      exact pure s st x ⟨xs.symm,y,sy,xy⟩
    have inc : T ∪ A ⊆ S.filter (G.Adj x) := by
      intro s h
      rcases mem_union.mp h with st|sa
      · exact mem_filter.mpr ⟨sub st,sees s st⟩
      exact mem_filter.mpr ⟨(mem_filter.mp sa).1,(mem_filter.mp sa).2.1⟩
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2*(S.filter (G.Adj x)).card - A.card = 6 at wt
    exact (eq_of_subset_of_card_le (fun s st => mem_filter.mpr ⟨sub st,sees s st⟩)
      (by omega : (S.filter (G.Adj x)).card ≤ T.card)).symm
  let : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  have separate (s : Fin n) (st : s ∈ T) (t : Fin n) (tt : t ∈ T) :
      ¬ G.Adj (f s) (f t) := by
    intro edge
    have ne : s ≠ t := fun h => edge.ne (congrArg f h)
    obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt ne
    obtain ⟨uz,lone⟩ := force_lone62 G v S free stable cap s (f s) r z
      (sub st) (pure s st) (hf s st) sr zm
    have wz := (force_lone62 G v S free stable cap t (f t) r z
      (sub tt) (pure t tt) (hf t tt) tr zm).1
    exact lone ⟨uz,f t,edge,wz.symm⟩
  let R := insert x (T.image f)
  have outside (u : Fin n) (ur : u ∈ R) : u ∉ S := by
    rcases mem_insert.mp ur with rfl|m
    · exact xS
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    exact (hf s st).1
  have iso (u : Fin n) (ur : u ∈ R) (w : Fin n) (wr : w ∈ R) : ¬ G.Adj u w := by
    have xm (s : Fin n) (st : s ∈ T) : ¬ G.Adj x (f s) := by
      intro e
      exact pure s st x ⟨(sees s st).symm, f s,(hf s st).2.1.symm,e⟩
    rcases mem_insert.mp ur with e|m
    · rw [e]
      rcases mem_insert.mp wr with h|m
      · rw [h]; exact G.irrefl
      obtain ⟨s,st,rfl⟩ := mem_image.mp m
      exact xm s st
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    rcases mem_insert.mp wr with h|m
    · rw [h]; exact fun e => xm s st e.symm
    obtain ⟨t,tt,rfl⟩ := mem_image.mp m
    exact separate s st t tt
  have good : Free G ((S \ T) ∪ R) := by
    intro K cl inside
    apply free K cl
    intro u uk
    rcases mem_union.mp (inside uk) with hu|ur
    · exact (mem_sdiff.mp hu).1
    obtain ⟨w,wk,wu⟩ := exists_mem_ne cl.2 u
    have e := cl.1.1 uk wk wu.symm
    exfalso
    rcases mem_union.mp (inside wk) with hw|wr
    · obtain ⟨ws,nt⟩ := mem_sdiff.mp hw
      apply nt
      rcases mem_insert.mp ur with h|m
      · rw [← unique]
        exact mem_filter.mpr ⟨ws,h ▸ e⟩
      obtain ⟨s,st,rfl⟩ := mem_image.mp m
      exact ((hf s st).2.2.2 w ws e).symm ▸ st
    exact iso u ur w wr e
  have inject : Set.InjOn f (T : Set (Fin n)) := by
    intro s st t tt e
    exact (hf t tt).2.2.2 s (sub st) (e ▸ (hf s st).2.1)
  have fresh : x ∉ T.image f := by
    intro m
    obtain ⟨s,st,e⟩ := mem_image.mp m
    obtain ⟨t,tt,ts⟩ := exists_mem_ne (show 1 < T.card by omega) s
    exact ts ((hf s st).2.2.2 t (sub tt) (e.symm ▸ sees t tt))
  have dis : Disjoint (S \ T) R :=
    disjoint_left.mpr (fun u h ur => outside u ur (mem_sdiff.mp h).1)
  have bound := cap _ good
  have rc : R.card = T.card + 1 := by
    unfold R
    rw [card_insert_of_notMem fresh,card_image_of_injOn inject]
  rw [card_union_of_disjoint dis,rc,card_sdiff_of_subset sub] at bound
  omega

end Weighted151.P65

/- The final incidence count. Cross-pairs of the two classes of pure
anchors need distinct witnesses, each using two incidences. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Every further contact in either type of partner row is active. -/
private lemma only_two62 {G : SimpleGraph (Fin n)} {v s t x b : Fin n}
    {S : Finset (Fin n)} (row : Row62 G v S s t x) (hb : b ∈ S)
    (pure : Pure G b) (xb : G.Adj x b) : b = s ∨ b = t := by
  by_contra! other
  obtain ⟨_,_,_,_,xt,prop⟩ := row
  apply pure x
  rcases prop with ⟨_,_,_,extra⟩ | extra
  · obtain ⟨_,z,xz,bz⟩ := (extra b hb other.1 other.2 xb).2
    exact ⟨xb.symm,z,bz,xz⟩
  exact ⟨xb.symm,t,(extra b hb other.1 other.2 xb).symm,xt⟩

private lemma doubles62 (G : SimpleGraph (Fin n)) (v : Fin n) (S L T : Finset (Fin n))
    (sub : L ⊆ S) (pure : ∀ s ∈ L, Pure G s) (inc : T ⊆ L)
    (pairs : ∀ s ∈ T, ∀ t ∈ L \ T, Partner62 G v S s t) :
    T.card * (L \ T).card ≤
      ((Sᶜ.erase v).filter fun x => 2 ≤ (L.filter (G.Adj x)).card).card := by
  let B := T ×ˢ (L \ T)
  have witnesses (p : Fin n × Fin n) (hp : p ∈ B) : ∃ x, Row62 G v S p.1 p.2 x :=
    (pairs p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).2.2
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using witnesses
  rw [← card_product]
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨bl,bt⟩ := mem_sdiff.mp b
    obtain ⟨xv,out,_,xs,xt,_⟩ := hf p hp
    have ne : p.1 ≠ p.2 := fun e => bt (e ▸ a)
    have two : ({p.1,p.2} : Finset (Fin n)) ⊆ L.filter (G.Adj (f p)) :=
      insert_subset (mem_filter.mpr ⟨inc a,xs⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨bl,xt⟩))
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨xv,mem_compl.mpr out⟩,
      (card_pair ne).ge.trans (card_le_card two)⟩
  intro p hp q hq eq
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨bl,bt⟩ := mem_sdiff.mp b
  obtain ⟨c,d⟩ := mem_product.mp hq
  have row : Row62 G v S q.1 q.2 (f p) := eq.symm ▸ hf q hq
  obtain ⟨_,_,_,xs,xt,_⟩ := hf p hp
  apply Prod.ext
  · exact (only_two62 row (sub (inc a)) (pure _ (inc a)) xs).resolve_right
      (fun e => (mem_sdiff.mp d).2 (e ▸ a))
  exact (only_two62 row (sub bl) (pure _ bl) xt).resolve_left (fun e => bt (e.symm ▸ c))
end Weighted151.P65

/- Four-for-three exchange across pure anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

/-- Choose one partner per relevant row, with no reuse of rows or partners. -/
lemma select61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    ∃ D : Finset (Fin n), D ⊆ partners62 G v S s ∧
      (univ.filter (G.Adj s)).card ≤ D.card + (skipped62 G v S s).card + 2 ∧
      ∃ g : Fin n → Fin n, Set.InjOn g D ∧ ∀ a ∈ D, Row62 G v S s a (g a) := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      exact fun h => pure x (internal_active G S free hs h xs.symm)
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  let D := X.image f
  have inject : X.card ≤ D.card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_image_of_mem f hx
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  have lift (a) (ha : a ∈ D) : ∃ x ∈ X, f x = a := mem_image.mp ha
  choose! g hg using lift
  refine ⟨D,?_,(card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small)),g,?_,?_⟩
  · intro a ha
    rw [← (hg a ha).2]
    exact (hf _ (hg a ha).1).1
  · intro a ha b hb h
    exact (hg a ha).2.symm.trans ((congrArg f h).trans (hg b hb).2)
  intro a ha
  have r := (hf _ (hg a ha).1).2
  rw [(hg a ha).2] at r
  exact r

section
variable {G : SimpleGraph (Fin n)} {S B : Finset (Fin n)}
    {s t v x y a u w : Fin n}

private lemma noMateEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (wm : w ∈ Q G S t) : ¬ G.Adj w s := by
  intro ws
  exact ps w (internal_active G _ (mem_filter.mp wm).2 (mem_insert_of_mem
    (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) ws.symm)

private lemma noRowEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (sa : s ≠ a) (row : Row62 G v S t a y) : ¬ G.Adj y s := by
  intro ys
  obtain ⟨_,_,_,_,ya,prop⟩ := row
  apply ps y
  rcases prop with ⟨_,_,_,more⟩ | more
  · obtain ⟨_,z,yz,sz⟩ := (more s hs st sa ys).2
    exact ⟨ys.symm,z,sz,yz⟩
  exact ⟨ys.symm,a,(more s hs st sa ys).symm,ya⟩

private lemma safeAdd61 (um : u ∈ Q G S s) (ok : Free G B)
    (contact : ∀ z ∈ B, G.Adj u z → z ∈ S.erase s) :
    Free G (insert u B) := by
  by_contra bad
  obtain ⟨C,cl,incl,uc⟩ := blocked ok (Subset.refl _) bad
  apply (mem_filter.mp um).2 C cl
  intro z zc
  by_cases zu : z = u
  · exact mem_insert.mpr (.inl zu)
  exact mem_insert_of_mem (contact z ((mem_insert.mp (incl zc)).resolve_left zu)
    (cl.1.1 uc zc (Ne.symm zu)))


private lemma bothRowsFree61 (free : Free G S) (ps : Pure G s) (pt : Pure G t)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y)
    (xy : x ≠ y) (rs : B ⊆ (S.erase s).erase a) (rt : B ⊆ (S.erase t).erase a) :
    Free G (insert y (insert x B)) := by
  have ok : Free G B := fun T cl sub => free T cl (sub.trans (rs.trans
    ((erase_subset _ _).trans (erase_subset _ _))))
  have fx := insert_partner62 ps rx ok (fun _ h => Or.inr (rs h))
  have fy := insert_partner62 pt ry ok (fun _ h => Or.inr (rt h))
  by_contra bad
  obtain ⟨C,cl,inside,yc⟩ := blocked fx (Subset.refl _) bad
  have xc : x ∈ C := by
    by_contra nx
    apply fy C cl
    intro d dc
    rcases mem_insert.mp (inside dc) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => nx (e ▸ dc)))
  have xa := rx.2.2.2.2.1
  have ya := ry.2.2.2.2.1
  rcases rx.2.2.2.2.2 with left|more
  · exact left.1 ⟨xa,y,cl.1.1 xc yc xy,ya.symm⟩
  obtain ⟨d,dc,ad⟩ := misses cl a
  have dx : d ≠ x := fun e => ad (e.symm ▸ xa.symm)
  have dy : d ≠ y := fun e => ad (e.symm ▸ ya.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (inside dc)).resolve_left dy)).resolve_left dx
  obtain ⟨da,rest⟩ := mem_erase.mp (rs rem)
  obtain ⟨ds,mem⟩ := mem_erase.mp rest
  exact ad (more d mem ds da (cl.1.1 xc dc dx.symm))

end

/-- Four-for-three exchange. Removing both pure anchors and their common
partner makes room for both rows and both mates unless a cross edge exists. -/
lemma crossEdge61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w a x y : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ha : a ∈ S) (sa : s ≠ a) (ta : t ≠ a)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y) :
    G.Adj u y ∨ G.Adj w x := by
  by_contra! no
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have wt := (mem_filter.mp (old_block free stable ht wm).1).2
  have xs := rx.2.2.2.1
  have yt := ry.2.2.2.1
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ um)
  have wy : w ≠ y := fun e => ry.2.2.1 (e ▸ wm)
  have uw : u ≠ w := fun e => noMateEdge61 hs ps st wm (e ▸ us)
  have uy : u ≠ y := fun e => noMateEdge61 ht pt st.symm um (e.symm ▸ yt)
  have wx : w ≠ x := fun e => noMateEdge61 hs ps st wm (e.symm ▸ xs)
  have xy : x ≠ y := fun e => noRowEdge61 hs ps st sa ry (e ▸ xs)
  let R := ((S.erase s).erase t).erase a
  have sub : R ⊆ S := (erase_subset _ _).trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have rs : R ⊆ (S.erase s).erase a := by
    intro z hz
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_of_mem_erase hz⟩
  have rt : R ⊆ (S.erase t).erase a := by
    intro z hz
    obtain ⟨za,zh⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_erase.mpr ⟨(mem_erase.mp zh).1,sub hz⟩⟩
  have fy := bothRowsFree61 free ps pt rx ry xy rs rt
  have fu : Free G (insert u (insert y (insert x R))) := by
    apply safeAdd61 um fy
    intro z hz uz
    rcases mem_insert.mp hz with rfl|h
    · exact (no.1 uz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 ps us xs uz).elim
    exact mem_of_mem_erase (rs h)
  have fw : Free G (insert w (insert u (insert y (insert x R)))) := by
    apply safeAdd61 wm fu
    intro z hz wz
    rcases mem_insert.mp hz with rfl|h
    · exact (nonadj wz.symm).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 pt wt yt wz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (no.2 wz).elim
    exact mem_of_mem_erase (rt h)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h => ry.2.1 (sub ((mem_insert.mp h).resolve_left xy.symm))
  have uo : u ∉ insert y (insert x R) := fun h => mem_compl.mp (mem_filter.mp um).1
    (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have wo : w ∉ insert u (insert y (insert x R)) := fun h => mem_compl.mp (mem_filter.mp wm).1
    (sub ((mem_insert.mp ((mem_insert.mp ((mem_insert.mp h).resolve_left
      uw.symm)).resolve_left wy)).resolve_left wx))
  have count : R.card + 1 = ((S.erase s).erase t).card := card_erase_add_one
    (mem_erase.mpr ⟨ta.symm,mem_erase.mpr ⟨sa.symm,ha⟩⟩)
  have one := card_erase_add_one hs
  have two := card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have bound := cap _ fw
  rw [card_insert_of_notMem wo,card_insert_of_notMem uo,card_insert_of_notMem yo,
    card_insert_of_notMem xo] at bound
  omega

section
variable {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u w v : Fin n} {f g j : Fin n → Fin n}

/-- Each common partner contributes a distinct element of one of the two
neighbour lists. -/
private lemma crossRows61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t)
    (fi : Set.InjOn f D) (fr : ∀ a ∈ D, Row62 G v S s a (f a))
    (gi : Set.InjOn g E) (gr : ∀ a ∈ E, Row62 G v S t a (g a)) :
    (D ∩ E).card ≤ ((E.image g).filter (G.Adj u)).card +
      ((D.image f).filter (G.Adj w)).card := by
  let A := E.filter (fun a => G.Adj u (g a))
  let B := D.filter (fun a => G.Adj w (f a))
  have sub : D ∩ E ⊆ A ∪ B := by
    intro a ha
    obtain ⟨ad,ae⟩ := mem_inter.mp ha
    obtain ⟨as',sa,_⟩ : Partner62 G v S s a := (mem_filter.mp (ds ad)).2
    have ta := (mem_filter.mp (dt ae)).2.2.1
    rcases crossEdge61 G v S free stable cap s u t w a (f a) (g a) hs ps um ht pt wm st
      nonadj as' sa ta (fr a ad) (gr a ae) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ae,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ad,h⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨ae,h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ae,h⟩
    intro a ha b hb h
    exact gi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨ad,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ad,h⟩
  intro a ha b hb h
  exact fi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h

private lemma crossCapacity61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s) (B : Finset (Fin n))
    (ok : ∀ x ∈ B, G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S)) :
    1 + ((P ∩ D).biUnion (Q G S)).card + B.card ≤ 12 := by
  let A := (P ∩ D).biUnion (Q G S)
  have ns : s ∉ A := by
    intro h
    obtain ⟨a,_,m⟩ := mem_biUnion.mp h
    exact mem_compl.mp (mem_filter.mp m).1 hs
  have dis : Disjoint (insert s A) B := by
    apply Finset.disjoint_left.mpr
    intro x h b
    rcases mem_insert.mp h with rfl|h
    · exact (ok _ b).2.1 hs
    exact (ok _ b).2.2 h
  have sub : insert s A ∪ B ⊆ univ.filter (G.Adj u) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact (mem_filter.mp (old_block free stable hs um).1).2
      obtain ⟨a,ha,m⟩ := mem_biUnion.mp h
      have pa := (mem_filter.mp (ds (mem_inter.mp ha).2)).2
      exact (force62 G v S free stable cap s u a x hs ps um pa m).1
    exact (ok x h).1
  have bound := (card_le_card sub).trans (deg u)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ns,add_comm A.card 1] at bound
  exact bound

private lemma crossFresh61 (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D)
    (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    {x : Fin n} (h : x ∈ (E.image g).filter (G.Adj u)) :
    G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S) := by
  obtain ⟨im,ux⟩ := mem_filter.mp h
  obtain ⟨a,ae,rfl⟩ := mem_image.mp im
  have row := gr a ae
  refine ⟨ux,row.2.1,?_⟩
  intro m
  obtain ⟨b,bp,mb⟩ := mem_biUnion.mp m
  exact noMateEdge61 ht pt (fun e => td (e.symm ▸ (mem_inter.mp bp).2)) mb row.2.2.2.1

end

/-- Two good anchors. Each mate must pay for the anchor itself, for all
distinct mates at its partners in P, and for its share of the cross edges. -/
lemma crossTwo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (D E : Finset (Fin n))
    (ds : D ⊆ partners62 G v S s) (dt : E ⊆ partners62 G v S t)
    (td : t ∉ D) (se : s ∉ E)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a)) :
    2 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      (D ∩ E).card ≤ 24 := by
  obtain ⟨f,fi,fr⟩ := fs
  obtain ⟨g,gi,gr⟩ := ft
  have both := crossRows61 free stable cap hs ps um ht pt wm st nonadj ds dt fi fr gi gr
  have first := crossCapacity61 (P := P) free stable cap deg hs ps um ds
    ((E.image g).filter (G.Adj u)) (fun _ h => crossFresh61 ht pt td gr h)
  have second := crossCapacity61 (P := P) free stable cap deg ht pt wm dt
    ((D.image f).filter (G.Adj w)) (fun _ h => crossFresh61 hs ps se fr h)
  omega

private lemma crossDouble61 {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u v : Fin n} {g j : Fin n → Fin n}
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s) (ds : D ⊆ partners62 G v S s)
    (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D) (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    (hr : r ∈ S) (pr : Pure G r) (rd : r ∉ D) (jr : ∀ a ∈ F, Row62 G v S r a (j a))
    (tr : t ≠ r) (tf : t ∉ F) :
    1 + ((P ∩ D).biUnion (Q G S)).card + ((E.image g).filter (G.Adj u)).card +
      ((F.image j).filter (G.Adj u)).card ≤ 12 := by
  let X := (E.image g).filter (G.Adj u)
  let Y := (F.image j).filter (G.Adj u)
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ae,ax⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,bf,bx⟩ := mem_image.mp (mem_filter.mp hy).1
    have ta : t ≠ b := fun e => tf (e.symm ▸ bf)
    have nt := noRowEdge61 ht pt tr ta (jr b bf)
    rw [bx,← ax] at nt
    exact nt (gr a ae).2.2.2.1
  rw [add_assoc _ X.card Y.card,← card_union_of_disjoint dis]
  apply crossCapacity61 free stable cap deg hs ps um ds
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact crossFresh61 ht pt td gr h
  exact crossFresh61 hr pr rd jr h

/-- With three good anchors, cross edges from two other lists are distinct
at every mate. This pays for all three pairwise intersections at once. -/
lemma crossThree61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w r z : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t)
    (hr : r ∈ S) (pr : Pure G r) (zm : z ∈ Q G S r)
    (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (uw : ¬ G.Adj u w) (uz : ¬ G.Adj u z) (wz : ¬ G.Adj w z)
    (D E F : Finset (Fin n)) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t) (dr : F ⊆ partners62 G v S r)
    (td : t ∉ D) (rd : r ∉ D) (se : s ∉ E) (re : r ∉ E) (sf : s ∉ F) (tf : t ∉ F)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a))
    (fr : ∃ j : Fin n → Fin n, Set.InjOn j F ∧ ∀ a ∈ F, Row62 G v S r a (j a)) :
    3 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      ((P ∩ F).biUnion (Q G S)).card + (D ∩ E).card + (D ∩ F).card + (E ∩ F).card ≤ 36 := by
  obtain ⟨f,fi,fx⟩ := fs
  obtain ⟨g,gi,gx⟩ := ft
  obtain ⟨j,ji,jx⟩ := fr
  have de := crossRows61 free stable cap hs ps um ht pt wm st uw ds dt fi fx gi gx
  have df := crossRows61 free stable cap hs ps um hr pr zm sr uz ds dr fi fx ji jx
  have ef := crossRows61 free stable cap ht pt wm hr pr zm tr wz dt dr gi gx ji jx
  have first := crossDouble61 (P := P) free stable cap deg hs ps um ds
    ht pt td gx hr pr rd jx tr tf
  have second := crossDouble61 (P := P) free stable cap deg ht pt wm dt
    hs ps se fx hr pr re jx sr sf
  have third := crossDouble61 (P := P) free stable cap deg hr pr zm dr
    hs ps sf fx ht pt tf gx st se
  omega

end Weighted151.P65

/- Excluding the first equality in the higher-threshold estimate via diameter and partner rows. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical



set_option maxHeartbeats 1700000 in
/-- The partner lists of two good anchors overlap in more entries than
the number of unsupported anchors. Thus the two anchors cannot themselves
be partners. -/
lemma commonEdge {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (hb : 13 ≤ b) (size : S.card = b) (sub : P ⊆ S) (q : P.card = 8)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ b)
    (eq : T ⊆ S \ P) (good : ∀ s ∈ T, Good G S s) (pure : ∀ s ∈ T, Pure G s)
    (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(b - 8 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 6)
    (count : ∀ s ∈ T, b - 3 ≤ (partners62 G v S s).card + f s + (skipped62 G v S s).card) :
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty) ∧
    (∀ s ∈ T, Disjoint (partners62 G v S s) T) := by
  let L := S \ P
  let K := P.filter fun a => Q G S a = ∅
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  have ls : L.card = b - 8 := by
    unfold L
    rw [card_sdiff_of_subset sub,size,q]
  have tl : T ⊆ L := eq
  have ts : T ⊆ S := tl.trans sdiff_subset
  have ps (s) : partners62 G v S s ⊆ S := filter_subset _ _
  have common (s) (st : s ∈ T) (t) (tt : t ∈ T) (ne : s ≠ t) :
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
    have pair : ({s,t} : Finset (Fin n)) ⊆ L :=
      insert_subset (tl st) (singleton_subset_iff.mpr (tl tt))
    have fees := sum_le_sum_of_subset pair (f := f)
    rw [sum_pair ne] at fees
    have omitBound : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ E := by
      have inc : ({s,t} : Finset (Fin n)) ⊆ S := pair.trans sdiff_subset
      have h := (skip62 G v S {s,t} inc (fun a ha => pure a (show a ∈ T from (show ({s,t} : Finset (Fin n)) ⊆ T from insert_subset st (singleton_subset_iff.mpr tt)) ha))).1 (card_pair ne).le
      rw [sum_pair ne] at h
      exact h
    by_contra none
    have inc : partners62 G v S s ∩ partners62 G v S t ⊆ K ∪ (L \ T) := by
      intro a ha
      obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have empty : Q G S a = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
      by_cases ap : a ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ps s sa,ap⟩,?_⟩)
      intro at'
      obtain ⟨x,xa,_⟩ := good a at'
      exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩
    have both := (card_le_card inc).trans (card_union_le _ _)
    rw [card_sdiff_of_subset tl] at both
    have either := card_le_card (union_subset (ps s) (ps t))
    have total := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
    have left := count s st
    have right := count t tt
    change 2*(b - 8 - T.card) + K.card + E + (∑ a ∈ L, f a) ≤ 6 at budget
    have := card_le_card tl
    omega
  refine ⟨common,?_⟩
  intro s st
  refine disjoint_left.mpr ?_
  intro t tp tt
  have part := (mem_filter.mp tp).2
  obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt part.2.1
  obtain ⟨u,um,light⟩ := good s st
  obtain ⟨w,wm,_⟩ := good t tt
  exact exclude62_pair G v S free stable (fun U h => (cap U h).trans_eq size.symm) s u t w r z
    (ts st) (pure s st) um light (ts tt) (pure t tt) wm sr tr zm part


section

variable {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = b) (star : S = univ.filter (G.Adj v))
    (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (tl : T ⊆ S \ P) (good : ∀ s ∈ T, Good G S s)
    (pure : ∀ s ∈ T, Pure G s)

include size star hp cap deg tl good pure

set_option maxHeartbeats 1700000 in
/-- Retaining the degree deficit on the left lets us recover full
degree when the allowance for this anchor is exhausted. -/
private lemma spanEdge (s : Fin n) (st : s ∈ T) :
    (b - 3 ≤ (partners62 G v S s).card + feeHigh b G v P s + (skipped62 G v S s).card) ∧
    ((univ.filter (G.Adj s)).card ≤
      (partners62 G v S s).card + (skipped62 G v S s).card + 2) ∧
    (Disjoint (partners62 G v S s) T →
      T.card + (b - (univ.filter (G.Adj s)).card) ≤
        2 + feeHigh b G v P s + (skipped62 G v S s).card) := by
  have ts : T ⊆ S := tl.trans sdiff_subset
  obtain ⟨u,mate,_⟩ : Good G S s := good s st
  have free : Free G S := by rw [star]; exact starCap65 G v
  have row := partner_count62 G v S star free (stableCap65 cap size)
    (fun U h => (cap U h).trans_eq size.symm) s u (ts st) (pure s st) mate
  obtain ⟨doubled,plus,sep⟩ := blocked_boundHigh G v S P star hp cap s (tl st)
  have ds := deg s
  unfold feeHigh
  refine ⟨by omega,row,?_⟩
  intro apart
  have inc : blocked62 G v P s ∪ partners62 G v S s ⊆ S \ T := by
    intro x hx
    rcases mem_union.mp hx with b|p
    · have xp := (mem_filter.mp b).1
      have xs : x ∈ S := by
        rw [star]
        rw [hp] at xp
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp xp).2.1⟩
      exact mem_sdiff.mpr ⟨xs,fun xt => (mem_sdiff.mp (tl xt)).2 xp⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,Finset.disjoint_left.mp apart p⟩
  have bound := card_le_card inc
  rw [card_union_of_disjoint sep,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega


end

section
variable {n : ℕ}


set_option maxHeartbeats 1700000 in
lemma missEdge (G : SimpleGraph (Fin n)) (hn : 75 ≤ n)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (sub : P ⊆ S) (q : P.card = 8) (pure : ∀ s ∈ S \ P, Pure G s)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (T : Finset (Fin n)) (inc : T ⊆ S \ P) (two : T.card = 2)
    (pairs : ∀ s ∈ T, ∀ t ∈ (S \ P) \ T, Partner62 G v S s t) :
    7 ≤ ((Sᶜ.erase v).filter fun x => ∀ s ∈ S \ P, ¬ G.Adj x s).card := by
  let L := S \ P
  let X := Sᶜ.erase v
  let d := fun x => (L.filter (G.Adj x)).card
  have four : L.card = 5 := by
    have := card_sdiff_add_card_eq_card sub
    unfold L
    omega
  have other : (L \ T).card = 3 := by
    have := card_sdiff_add_card_eq_card (show T ⊆ L from inc)
    omega
  have many := doubles62 G v S L T sdiff_subset pure inc pairs
  rw [two,other] at many
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have lo : 61 ≤ X.card := by
    have eq := card_erase_add_one out
    rw [card_compl,Fintype.card_fin] at eq
    unfold X
    omega
  have col (s) (hs : s ∈ L) : (X.filter (fun x => G.Adj x s)).card ≤ 12 := by
    have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
      from star ▸ (mem_sdiff.mp hs).1)).2
    have hit : insert v (X.filter (fun x => G.Adj x s)) ⊆ univ.filter (G.Adj s) := by
      apply insert_subset (mem_filter.mpr ⟨mem_univ _,vs.symm⟩)
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
    have absent : v ∉ X.filter (fun x => G.Adj x s) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have bound := (card_le_card hit).trans (deg s)
    rw [card_insert_of_notMem absent] at bound
    omega
  have hi : (∑ x ∈ X, d x) ≤ 60 := by
    calc
      _ = ∑ s ∈ L, (X.filter fun x => G.Adj x s).card :=
        (Block151.flip_count L X G.Adj).symm
      _ ≤ ∑ _s ∈ L, 12 := sum_le_sum col
      _ = _ := by simp [four]
  have count : X.card + (X.filter fun x => 2 ≤ d x).card ≤
      (∑ x ∈ X, d x) + (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card := by
    rw [card_filter,card_filter]
    have one : X.card = ∑ _x ∈ X, (1 : ℕ) := by simp
    rw [one,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro x _
    by_cases none : ∀ s ∈ L, ¬ G.Adj x s
    · simp only [if_pos none]
      split <;> omega
    push Not at none
    obtain ⟨s,h,xs⟩ := none
    have pos : 0 < d x := card_pos.mpr ⟨s,mem_filter.mpr ⟨h,xs⟩⟩
    split <;> split <;> omega
  change 2 * 3 ≤ (X.filter fun x => 2 ≤ d x).card at many
  change 7 ≤ (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card
  omega

set_option maxHeartbeats 1700000 in
lemma unionEdge {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (part : ∀ a ∈ P, Partner62 G v S s a)
    (support : ∀ a ∈ P, (Q G S a).Nonempty)
    (safe : ∀ a ∈ P, ∀ x, Q G S a = {x} → weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b))
    (light : ∀ x ∈ Sᶜ.erase v, weight G S x ≤ 4) :
    ((Sᶜ.erase v).filter fun x => ∀ y ∈ S \ P, ¬ G.Adj x y).card ≤ (P.biUnion (Q G S)).card := by
  have sep (a : Fin n) (ha : a ∈ P) (b : Fin n) (hb : b ∈ P)
      (x y : Fin n) (hx : x ∈ Q G S a) (hy : y ∈ Q G S b) : ¬ G.Adj x y := by
    obtain ⟨ux,lone⟩ := force_lone62 G v S free stable cap s u a x hs pure priv (part a ha) hx
    have uy := (force_lone62 G v S free stable cap s u b y hs pure priv (part b hb) hy).1
    exact fun xy => lone ⟨ux,y,uy,xy⟩
  have pick (a : Fin n) (ha : a ∈ P) : ∃ x, x ∈ Q G S a := support a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! m hm using pick
  have unique (a : Fin n) (ha : a ∈ P) : Q G S a = {m a} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hm a ha⟩
    intro hx
    by_contra ne
    exact sep a ha a ha x (m a) hx (hm a ha) (joined stable (sub ha) hx (hm a ha) ne).1
  have all := cover62 G S P free stable cap sub m unique
    (fun a ha => (safe a ha _ (unique a ha)).2)
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  apply card_le_card
  intro x hx
  obtain ⟨out,miss⟩ := mem_filter.mp hx
  have inside (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ P := by
    by_contra hp
    exact miss a (mem_sdiff.mpr ⟨ha,hp⟩) xa
  obtain ⟨a,ha,eq⟩ := all x (mem_compl.mp (mem_of_mem_erase out)) (light x out) inside
  exact mem_biUnion.mpr ⟨a,ha,eq.symm ▸ hm a ha⟩

section
variable {G : SimpleGraph (Fin n)} {S P D : Finset (Fin n)} {s u v : Fin n}
set_option maxHeartbeats 1700000 in
private lemma crossCapacityEdge (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s) (B : Finset (Fin n))
    (ok : ∀ x ∈ B, G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S)) :
    1 + ((P ∩ D).biUnion (Q G S)).card + B.card ≤ 13 := by
  let A := (P ∩ D).biUnion (Q G S)
  have ns : s ∉ A := by
    intro h
    obtain ⟨a,_,m⟩ := mem_biUnion.mp h
    exact mem_compl.mp (mem_filter.mp m).1 hs
  have dis : Disjoint (insert s A) B := by
    apply Finset.disjoint_left.mpr
    intro x h b
    rcases mem_insert.mp h with rfl|h
    · exact (ok _ b).2.1 hs
    exact (ok _ b).2.2 h
  have sub : insert s A ∪ B ⊆ univ.filter (G.Adj u) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact (mem_filter.mp (old_block free stable hs um).1).2
      obtain ⟨a,ha,m⟩ := mem_biUnion.mp h
      have pa := (mem_filter.mp (ds (mem_inter.mp ha).2)).2
      exact (force62 G v S free stable cap s u a x hs ps um pa m).1
    exact (ok x h).1
  have bound := (card_le_card sub).trans (deg u)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ns,add_comm A.card 1] at bound
  exact bound

end
set_option maxHeartbeats 1700000 in
lemma crossTwoEdge (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (s u t w : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (D E : Finset (Fin n))
    (ds : D ⊆ partners62 G v S s) (dt : E ⊆ partners62 G v S t)
    (td : t ∉ D) (se : s ∉ E)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a)) :
    2 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      (D ∩ E).card ≤ 26 := by
  obtain ⟨f,fi,fr⟩ := fs
  obtain ⟨g,gi,gr⟩ := ft
  have both := crossRows61 free stable cap hs ps um ht pt wm st nonadj ds dt fi fr gi gr
  have first := crossCapacityEdge (P := P) free stable cap deg hs ps um ds
    ((E.image g).filter (G.Adj u)) (fun _ h => crossFresh61 ht pt td gr h)
  have second := crossCapacityEdge (P := P) free stable cap deg ht pt wm dt
    ((D.image f).filter (G.Adj w)) (fun _ h => crossFresh61 hs ps se fr h)
  omega
end

end Weighted151.P65





/- A strict aggregate charge by excluding equality via a triangle-free link argument. -/

namespace Order61
open Finset SimpleGraph
open scoped Classical
def Goal1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  ∃ J : SimpleGraph (Fin n),
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v)

end Order61
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- If every vertex has at least two neighbours in the link and the total
degree is at most twice the order plus one, distinct edges of the link
can choose distinct incident vertices. -/
lemma assign (J : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (many : ∀ x ∈ P, 2 ≤ (P.filter (J.Adj x)).card)
    (few : ∑ x ∈ P, (P.filter (J.Adj x)).card ≤ 2*P.card + 1) :
    let E := {e : Finset (Fin n) // ∃ a ∈ P, ∃ b ∈ P, J.Adj a b ∧ e = {a,b}}
    ∃ f : E → Fin n, Function.Injective f ∧ ∀ x, f x ∈ x.val := by
  intro E
  let ends : E → Finset (Fin n) := fun e => e.val
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' ends).mp
  intro s
  let T := s.biUnion ends
  have tp : T ⊆ P := by
    intro a ha
    obtain ⟨e,_,ae⟩ := mem_biUnion.mp ha
    obtain ⟨x,xp,y,yp,_,eq⟩ := e.property
    change a ∈ e.val at ae
    rw [eq,mem_insert,mem_singleton] at ae
    rcases ae with rfl|rfl
    · exact xp
    exact yp
  have pair (e : E) (he : e ∈ s) : (T.filter fun x => x ∈ ends e).card = 2 := by
    have sub : ends e ⊆ T := fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
    have eq : (T.filter fun x => x ∈ ends e) = ends e := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun hx => sub hx)
    obtain ⟨a,_,b,_,ab,ee⟩ := e.property
    rw [eq,show ends e = {a,b} from ee,card_pair ab.ne]
  have localbound (x : Fin n) :
      (s.filter fun e => x ∈ ends e).card ≤ (P.filter (J.Adj x)).card := by
    let f := fun y : Fin n => ({x,y} : Finset (Fin n))
    rw [← card_image_of_injective _ (show Function.Injective (fun e : E => e.val) from Subtype.val_injective)]
    apply le_trans _ (card_image_le (f := f) (s := P.filter (J.Adj x)))
    apply card_le_card
    intro p hp
    obtain ⟨e,mem,rfl⟩ := mem_image.mp hp
    have hx : x ∈ e.val := (mem_filter.mp mem).2
    obtain ⟨a,ap,b,bp,ab,ee⟩ := e.property
    rw [ee,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bp,ab⟩,ee.symm⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ap,ab.symm⟩,(pair_comm _ _).trans ee.symm⟩
  have count : s.card * 2 ≤ ∑ x ∈ T, (P.filter (J.Adj x)).card := by
    calc
      _ = ∑ _e ∈ s, (2:ℕ) := by rw [sum_const,smul_eq_mul]
      _ = ∑ e ∈ s, (T.filter fun x => x ∈ ends e).card :=
        sum_congr rfl fun e he => (pair e he).symm
      _ = ∑ x ∈ T, (s.filter fun e => x ∈ ends e).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun x _ => localbound x
  have elsewhere : (P \ T).card * 2 ≤ ∑ x ∈ P \ T, (P.filter (J.Adj x)).card := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => many x (mem_sdiff.mp hx).1
  have eq := sum_sdiff (f := fun x => (P.filter (J.Adj x)).card) tp
  have card := card_sdiff_add_card_eq_card tp
  change s.card ≤ T.card
  omega

end Assignment61

/- Double coverage at every edge. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
lemma double_of_minimal {n : ℕ} (G J : SimpleGraph (Fin n)) (subG : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → 2 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card := by
  intro Good fail least x y edge
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  have none : ¬ ∃ c, F.Adj x c ∧ F.Adj y c := by
    rintro ⟨c,xc,yc⟩
    have cx := lt.le (sub xc)
    have cy := lt.le (sub yc)
    have only {z} (xz : J.Adj x z) (yz : J.Adj y z) : z = c := by
      apply (card_le_one.mp (show ((univ.filter (J.Adj x)).filter (J.Adj y)).card ≤ 1 by omega))
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xz⟩,yz⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cx⟩,cy⟩
    apply fail
    refine ⟨F,sub.trans lt.le,free,?_⟩
    intro t tg tj
    by_cases h : x ∈ t ∧ y ∈ t
    · have cl : G.IsClique (↑(insert c t) : Set (Fin n)) := by
        rw [coe_insert]
        apply tg.1.1.insert
        intro z hz cz
        by_cases ex : x = z
        · exact ex ▸ subG cx.symm
        by_cases ey : y = z
        · exact ey ▸ subG cy.symm
        exact (cz (only (tj h.1 hz ex) (tj h.2 hz ey)).symm).elim
      have hc := tg.1.2 cl (subset_insert c t) (mem_insert_self c t)
      exact ⟨x,h.1,c,hc,xc⟩
    exact hit _ tg (fun _ ha _ hb ne =>
      ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩)
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  have drop {c} (ac : R.Adj x c) (bc : R.Adj y c) : False := by
    refine none ⟨c,?_,?_⟩
    · exact ac.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
    · exact bc.resolve_right (fun q => q.elim (fun h => bc.ne h.2.symm) (fun h => ac.ne h.1.symm))
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (drop ac bc).elim
      exact (drop bc ac).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

end Assignment61

/- Strict link surplus at every nonempty minimal centre. -/
namespace Assignment61
open SimpleGraph Finset
open scoped Classical
theorem dense {n : ℕ}
    (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      (∀ x ∈ N, 2 ≤ (N.filter (J.Adj x)).card) →
      2*N.card + 2 ≤ ∑ x ∈ N, (N.filter (J.Adj x)).card := by
  intro Good sub bad minimal v u hvu N many
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  let E := {e : Finset (Fin n) // ∃ a ∈ N, ∃ b ∈ N, J.Adj a b ∧ e = {a,b}}
  obtain ⟨f,inj,mem⟩ := assign J N many (by omega)
  let red := fun e : E => ∃ a ∈ e.val, ∃ b ∈ e.val, R.Adj a b
  let A := N.filter (fun a => ∃ e : E, f e = a ∧ ¬ red e)
  have hA : A ⊆ N := filter_subset _ _
  have indep : R.IsIndepSet (A : Set (Fin n)) := by
    intro a ma b mb _ ab
    let e : E := ⟨{a,b},a,hA ma,b,hA mb,lt.le (rsub ab),rfl⟩
    have re : red e := ⟨a,mem_insert_self _ _,b,mem_insert_of_mem (mem_singleton_self _),ab⟩
    have h : f e ∈ ({a,b} : Finset _) := mem e
    have ga : f e ∈ A := by
      rw [mem_insert,mem_singleton] at h
      rcases h with ha|hb
      · exact ha.symm ▸ ma
      exact hb.symm ▸ mb
    obtain ⟨d,equal,no⟩ := (mem_filter.mp ga).2
    exact no ((inj equal).symm ▸ re)
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨a,ha,av⟩ := exists_mem_ne ht.2 v
      have na : a ∈ N := mem_filter.mpr ⟨mem_univ _,clique hv ha av.symm⟩
      have pair : ∃ b ∈ t, b ≠ v ∧ b ≠ a := by
        by_contra! no
        obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (many a na))
        obtain ⟨nz,az⟩ := mem_filter.mp hz
        have vz := (mem_filter.mp nz).2
        have cl : J.IsClique (↑(insert z t) : Set (Fin n)) := by
          rw [coe_insert]
          apply clique.insert
          intro x hx _
          by_cases eq : x = v
          · exact eq ▸ vz.symm
          exact (no x hx eq) ▸ az.symm
        have hzt : z ∈ t := hbig.1.2 cl (subset_insert z t) (mem_insert_self z t)
        exact az.ne (no z hzt vz.ne.symm).symm
      obtain ⟨b,hb,bv,ba⟩ := pair
      have nb : b ∈ N := mem_filter.mpr ⟨mem_univ _,clique hv hb bv.symm⟩
      let e : E := ⟨{a,b},a,na,b,nb,clique ha hb ba.symm,rfl⟩
      have subN : e.val ⊆ N := insert_subset na (singleton_subset_iff.mpr nb)
      have subt : e.val ⊆ t := insert_subset ha (singleton_subset_iff.mpr hb)
      by_cases re : red e
      · obtain ⟨z,hz,w,hw,zw⟩ := re
        exact ⟨z,subt hz,w,subt hw,Or.inl zw⟩
      have fe : f e ∈ A := mem_filter.mpr ⟨subN (mem e),e,rfl,re⟩
      exact ⟨v,hv,_,subt (mem e),Or.inr (Or.inl ⟨rfl,fe⟩)⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end Assignment61

open Finset SimpleGraph
open scoped Classical

theorem Order61.step1 : Order61.Goal1 := by
  intro n G bad
  obtain ⟨J,sub,fail,least,_tri,rigid⟩ := SignedCore151.minimal G bad
  have act := SignedCore151.active_of_minimal G J fail least
  have many := SignedCore151.many knownSeven151 G J sub fail least
  have hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card := by
    refine (Signed151.hall J rigid J.edgeFinset ?_).trans (card_le_card (filter_subset _ _))
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have xy : J.Adj x y := by simpa using he
      obtain ⟨z,xz,yz⟩ := act x y xy
      refine ⟨{x,y,z}, mem_cliqueFinset_iff.mpr
        (is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩),?_⟩
      exact SignedCore151.on_pair.mpr ⟨by simp,by simp,xy.ne⟩
  have two := Assignment61.double_of_minimal G J sub fail least
  refine ⟨J,sub,fail,least,hall,two,?_⟩
  intro v ne
  obtain ⟨u,hu⟩ := ne
  have vu : J.Adj v u := (mem_filter.mp hu).2
  refine ⟨(many v u vu).trans (card_le_card (filter_subset _ _)),?_⟩
  exact Assignment61.dense G J sub fail least v u vu
    (fun x hx => two v x (mem_filter.mp hx).2)


namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

-- The link count reuses @ThatServerGuy's earlier proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean#L1292-L1531
/-- Each edge of a link contributes at both ends. -/
lemma link_even61 (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (A.filter (J.Adj x)).card) = 2*m := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + (A.filter (J.Adj x)).card,?_⟩
    have count : (∑ y ∈ A, ((insert x A).filter (J.Adj y)).card) =
        (∑ y ∈ A, (A.filter (J.Adj y)).card) + (A.filter (J.Adj x)).card := by
      rw [card_filter (J.Adj x),← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [filter_insert,J.adj_comm y x]
      split
      · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
      simp
    rw [sum_insert hx,filter_insert,if_neg (J.irrefl (v := x)),count,hm]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
end Assignment61

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical



set_option maxHeartbeats 1700000 in
lemma tightAgain {n b k : ℕ} (G J : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = b)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (pj : P = univ.filter (J.Adj v)) (sub : J ≤ G) (free : Free G S)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (near : 2*b*b + 4*b ≤ 4*n + 85 + k)
    (score :
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
        L + t + 1 ≤ U + r) :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        8 + k + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y) := by
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, min 9 (p x)
  have PS : P ⊆ S := by
    rw [pj,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have core : R ≤ ∑ x ∈ P, p x := sum_le_sum fun _ _ => min_le_right _ _
  have psplit : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
  let loss := ∑ y ∈ S \ P, (b - d y)
  have Dbound : (∑ x ∈ S, d x) + 8 * b + loss = D + b*b := by
    have others : (∑ x ∈ S \ P, d x) + loss = (S \ P).card * b := by
      unfold loss
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
        _ = _ := by simp
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have cards := card_sdiff_add_card_eq_card PS
    rw [size,q] at cards
    have scaled := congrArg (fun m => m * b) cards
    change ((S \ P).card + 8) * b = b*b at scaled
    rw [Nat.add_mul] at scaled
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have wv : weight G S v = 2*b - 8 := by
    unfold weight
    have one : S.filter (G.Adj v) = S := by
      rw [star]
      exact filter_true_of_mem fun _ h => (mem_filter.mp h).2
    have two : S.filter (Active G v) = P := by
      ext y
      refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨PS h,?_⟩⟩
      · rw [hp]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      rw [hp] at h
      exact (mem_filter.mp h).2
    rw [one,two,size,q]
  have weighted := weighted_exact65 G S free
  rw [← sum_erase_add _ _ out,wv,size] at weighted
  change 3*P.card + 2*D + P.card*min 9 (univ.filter (Active G v)).card +
      (∑ x ∈ P, charge G (univ.filter (G.Adj v)) x) + 1 ≤
    M + 2*P.card*(univ.filter (G.Adj v)).card + R +
      ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v at score
  rw [← hp,← star,q,size,show min 9 (8 : ℕ) = 8 from rfl] at score
  rw [Nat.mul_assoc] at near
  unfold p at psplit core
  unfold loss d at Dbound
  omega


set_option maxHeartbeats 1700000 in
lemma budgetAgain {n b k : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        8 + k + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) +
      (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ k := by
  intro L T E B
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := by rw [star]; exact starCap65 G v
  obtain ⟨saved,_⟩ := save62 G S P free (stableCap65 cap size) sub
  have paid := paymentHigh G v S P star hp cap
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  have split : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [show S \ P = L from rfl] at paid money saved
  unfold B E
  have gap : 8 ≤ b := Nat.le_trans (by decide : 8 ≤ 13) hb
  rw [← Nat.sub_add_cancel gap] at size
  omega



end Weighted151.P65



/- A sharper 74-vertex restriction from rows with two inactive contacts. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}


set_option maxHeartbeats 1800000 in
lemma dark74 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ 13)
    (zero : ∀ s ∈ S \ P, feeHigh 13 G v P s = 0)
    (count : ((S \ P) \ T).card = 3) :
    ∃ x ∈ Sᶜ.erase v, 2 ≤ (((S \ P) \ T).filter (G.Adj x)).card := by
  let D := (S \ P) \ T
  have ds : D ⊆ S \ P := sdiff_subset
  have sp : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have link (a) (h : a ∈ S) : G.Adj v a :=
    (mem_filter.mp (show a ∈ univ.filter (G.Adj v) from star ▸ h)).2
  obtain ⟨s,sd⟩ := card_pos.mp (show 0 < D.card by rw [show D.card=3 from count]; decide)
  have sl := ds sd
  have sv := (link s (mem_sdiff.mp sl).1).symm
  have lone (x) (xs : G.Adj x s) : x ∉ S := by
    intro h
    have no := (mem_sdiff.mp sl).2
    apply no
    rw [hp]
    exact mem_filter.mpr ⟨mem_univ _,sv.symm,x,link x h,xs.symm⟩
  by_contra none
  let C := blocked62 G v P s ∪ D.erase s
  let N := univ.filter (G.Adj s)
  have centres (a) (h : a ∈ C) : G.Adj v a ∧ ¬ G.Adj a s ∧
      ∀ x, G.Adj a x → G.Adj s x → x = v := by
    rcases mem_union.mp h with b|d
    · exact ⟨link a (sp (mem_filter.mp b).1),(mem_filter.mp b).2⟩
    obtain ⟨ne,ad⟩ := mem_erase.mp d
    have hs := (mem_sdiff.mp (ds ad)).1
    refine ⟨link a hs,fun e => lone a e hs,?_⟩
    intro x ax sx
    by_contra xv
    have sub : ({a,s} : Finset (Fin n)) ⊆ D.filter (G.Adj x) :=
      insert_subset (mem_filter.mpr ⟨ad,ax.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨sd,sx.symm⟩))
    exact none ⟨x,mem_erase.mpr ⟨xv,mem_compl.mpr (lone x sx.symm)⟩,
      (card_pair ne).ge.trans (card_le_card sub)⟩
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,sv⟩
  have sep : Disjoint C (N.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (centres x hx).2.1 (mem_filter.mp (mem_of_mem_erase h)).2.symm
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G s t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  have dis : Disjoint (blocked62 G v P s) (D.erase s) := Finset.disjoint_left.mpr
    (fun _ ha h => (mem_sdiff.mp (ds (mem_of_mem_erase h))).2 (mem_filter.mp ha).1)
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  unfold C at size
  rw [card_union_of_disjoint dis,card_erase_of_mem sd] at size
  change D.card = 3 at count
  have fee : 2 * (13-N.card) - (blocked62 G v P s).card = 0 := zero s sl
  omega

set_option maxHeartbeats 1800000 in
lemma many74 (G : SimpleGraph (Fin n)) (v : Fin n) (S L T : Finset (Fin n))
    (inc : T ⊆ L) (two : T.card = 2) (three : (L \ T).card = 3)
    (pairs : ∀ s ∈ T, ∀ t ∈ L \ T, Partner62 G v S s t)
    (dark : ∃ x ∈ Sᶜ.erase v, 2 ≤ ((L \ T).filter (G.Adj x)).card)
    (few : ∀ x ∈ Sᶜ.erase v, (L.filter (G.Adj x)).card ≤ 2) :
    7 ≤ ((Sᶜ.erase v).filter fun x => 2 ≤ (L.filter (G.Adj x)).card).card := by
  obtain ⟨y,yx,yy⟩ := dark
  let A := (Sᶜ.erase v).filter fun x => 2 ≤ (L.filter (G.Adj x)).card
  have yl : (L \ T).filter (G.Adj y) = L.filter (G.Adj y) :=
    eq_of_subset_of_card_le (filter_subset_filter _ sdiff_subset) ((few y yx).trans yy)
  have ya : y ∈ A := mem_filter.mpr ⟨yx,yl ▸ yy⟩
  let B := T ×ˢ (L \ T)
  have witnesses (p : Fin n × Fin n) (hp : p ∈ B) : ∃ x, Row62 G v S p.1 p.2 x :=
    (pairs p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).2.2
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using witnesses
  have eq (p : Fin n × Fin n) (hp : p ∈ B) :
      f p ∈ Sᶜ.erase v ∧ L.filter (G.Adj (f p)) = {p.1,p.2} := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨bl,bt⟩ := mem_sdiff.mp b
    obtain ⟨xv,out,_,xs,xt,_⟩ := hf p hp
    have ne : p.1 ≠ p.2 := fun e => bt (e ▸ a)
    have sub : ({p.1,p.2} : Finset (Fin n)) ⊆ L.filter (G.Adj (f p)) :=
      insert_subset (mem_filter.mpr ⟨inc a,xs⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨bl,xt⟩))
    have xh := mem_erase.mpr ⟨xv,mem_compl.mpr out⟩
    exact ⟨xh,(eq_of_subset_of_card_le sub ((few _ xh).trans (card_pair ne).ge)).symm⟩
  have count : B.card ≤ (A.erase y).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a,b⟩ := mem_product.mp hp
      have ne : p.1 ≠ p.2 := fun e => (mem_sdiff.mp b).2 (e ▸ a)
      obtain ⟨xh,e⟩ := eq p hp
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨xh,by rw [e,card_pair ne]⟩⟩
      intro fy
      rw [fy,← yl] at e
      have h : p.1 ∈ (L \ T).filter (G.Adj y) := by rw [e]; simp
      exact (mem_sdiff.mp (mem_filter.mp h).1).2 a
    intro p hp q hq same
    have e := (eq p hp).2
    rw [same,(eq q hq).2] at e
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    have e1 : p.1 ∈ ({q.1,q.2} : Finset (Fin n)) := by rw [e]; simp
    have e2 : p.2 ∈ ({q.1,q.2} : Finset (Fin n)) := by rw [e]; simp
    exact Prod.ext ((mem_insert.mp e1).resolve_right (fun h =>
      (mem_sdiff.mp d).2 ((mem_singleton.mp h) ▸ a)))
      (mem_singleton.mp ((mem_insert.mp e2).resolve_left (fun h => (mem_sdiff.mp b).2 (h.symm ▸ c))))
  unfold B at count
  rw [card_product,two,three] at count
  change 7 ≤ A.card
  have := card_erase_add_one ya
  omega

set_option maxHeartbeats 1800000 in
lemma miss74 (G : SimpleGraph (Fin n)) (hn : 74 ≤ n)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (sub : P ⊆ S) (q : P.card = 8) (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ 13)
    (zero : ∀ s ∈ S \ P, feeHigh 13 G v P s = 0)
    (few : ∀ x ∈ Sᶜ.erase v, ((S \ P).filter (G.Adj x)).card ≤ 2)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (T : Finset (Fin n)) (inc : T ⊆ S \ P) (two : T.card = 2)
    (pairs : ∀ s ∈ T, ∀ t ∈ (S \ P) \ T, Partner62 G v S s t) :
    7 ≤ ((Sᶜ.erase v).filter fun x => ∀ s ∈ S \ P, ¬ G.Adj x s).card := by
  let L := S \ P
  let X := Sᶜ.erase v
  let d := fun x => (L.filter (G.Adj x)).card
  have four : L.card = 5 := by
    have := card_sdiff_add_card_eq_card sub
    unfold L
    omega
  have other : (L \ T).card = 3 := by
    have := card_sdiff_add_card_eq_card (show T ⊆ L from inc)
    omega
  have many := many74 G v S L T inc two other pairs (dark74 G v S P T star hp cap zero other) few
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have lo : 60 ≤ X.card := by
    have eq := card_erase_add_one out
    rw [card_compl,Fintype.card_fin] at eq
    unfold X
    omega
  have col (s) (hs : s ∈ L) : (X.filter (fun x => G.Adj x s)).card ≤ 12 := by
    have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
      from star ▸ (mem_sdiff.mp hs).1)).2
    have hit : insert v (X.filter (fun x => G.Adj x s)) ⊆ univ.filter (G.Adj s) := by
      apply insert_subset (mem_filter.mpr ⟨mem_univ _,vs.symm⟩)
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
    have absent : v ∉ X.filter (fun x => G.Adj x s) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have bound := (card_le_card hit).trans (deg s)
    rw [card_insert_of_notMem absent] at bound
    omega
  have hi : (∑ x ∈ X, d x) ≤ 60 := by
    calc
      _ = ∑ s ∈ L, (X.filter fun x => G.Adj x s).card :=
        (Block151.flip_count L X G.Adj).symm
      _ ≤ ∑ _s ∈ L, 12 := sum_le_sum col
      _ = _ := by simp [four]
  have count : X.card + (X.filter fun x => 2 ≤ d x).card ≤
      (∑ x ∈ X, d x) + (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card := by
    rw [card_filter,card_filter]
    have one : X.card = ∑ _x ∈ X, (1 : ℕ) := by simp
    rw [one,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro x _
    by_cases none : ∀ s ∈ L, ¬ G.Adj x s
    · simp only [if_pos none]
      split <;> omega
    push Not at none
    obtain ⟨s,h,xs⟩ := none
    have pos : 0 < d x := card_pos.mpr ⟨s,mem_filter.mpr ⟨h,xs⟩⟩
    split <;> split <;> omega
  change 7 ≤ (X.filter fun x => 2 ≤ d x).card at many
  change 7 ≤ (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card
  omega

set_option maxHeartbeats 1800000 in
lemma two74 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (hn : 74 ≤ n) (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (ps : P ⊆ S) (q : P.card = 8) (tl : T ⊆ S \ P) (two : T.card = 2)
    (pure : ∀ s ∈ T, Pure G s)
    (hp : P = univ.filter (Active G v))
    (zero : ∀ s ∈ S \ P, feeHigh 13 G v P s = 0)
    (few : ∀ x ∈ Sᶜ.erase v, ((S \ P).filter (G.Adj x)).card ≤ 2)
    (priv : ∀ s ∈ T, ∃ u, Private G S s u)
    (cap : ∀ U, Free G U → U.card ≤ 13)
    (full : ∀ s ∈ T, 13 ≤ (univ.filter (G.Adj s)).card)
    (skip : ∀ s ∈ T, (skipped62 G v S s).card = 0)
    (apart : ∀ s ∈ T, Disjoint (partners62 G v S s) T)
    (common : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty)
    (support : ∀ a ∈ P, (Q G S a).Nonempty)
    (safe : ∀ a ∈ P, ∀ x, Q G S a = {x} → weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b))
    (light : ∀ x ∈ Sᶜ.erase v, weight G S x ≤ 4) : False := by
  have free : Free G S := star ▸ starCap65 G v
  have stable := stableCap65 cap size
  have top (U) (ok : Free G U) := (cap U ok).trans_eq size.symm
  have deg (x) := cap _ (starCap65 G x)
  have ts : T ⊆ S := tl.trans sdiff_subset
  let D := S \ T
  have d : D.card = 11 := by
    unfold D
    rw [card_sdiff_of_subset ts,size,two]
  have pd : P ⊆ D := fun a ha =>
    mem_sdiff.mpr ⟨ps ha,fun at' => (mem_sdiff.mp (tl at')).2 ha⟩
  have lift (s) (st : s ∈ T) :
      D ⊆ partners62 G v S s ∧
        ∃ g : Fin n → Fin n, Set.InjOn g D ∧ ∀ a ∈ D, Row62 G v S s a (g a) := by
    obtain ⟨u,hu⟩ := priv s st
    obtain ⟨E,inc,lo,rest⟩ := select61 G v S free stable top s u (ts st) (pure s st)
      (priv_Q G S free s u hu)
    have sub : E ⊆ D := fun a h => mem_sdiff.mpr
      ⟨(mem_filter.mp (inc h)).1,Finset.disjoint_left.mp (apart s st) (inc h)⟩
    have := full s st
    rw [skip s st] at lo
    have eq := eq_of_subset_of_card_le sub (show D.card ≤ E.card by omega)
    rw [← eq]
    exact ⟨inc,rest⟩
  have miss := miss74 G hn v S P star size ps q hp cap zero few deg T tl two
    (fun s st _ h => (mem_filter.mp ((lift s st).1
      (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩))).2)
  obtain ⟨s,t,ne,eq⟩ := card_eq_two.mp two
  have st : s ∈ T := by simp [eq]
  have tt : t ∈ T := by simp [eq]
  obtain ⟨u,hu⟩ := priv s st
  obtain ⟨w,hw⟩ := priv t tt
  obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt ne
  have sp := pure s st
  have tp := pure t tt
  have nonadj : ¬ G.Adj u w := by
    obtain ⟨uz,lone⟩ := force_lone62 G v S free stable top s u r z (ts st) sp hu sr zm
    have wz := (force_lone62 G v S free stable top t w r z (ts tt) tp hw tr zm).1
    exact fun uw => lone ⟨uz,w,uw,wz.symm⟩
  have union := unionEdge G v S P free stable top ps s u (ts st) sp hu
    (fun a ha => (mem_filter.mp ((lift s st).1 (pd ha))).2) support safe light
  have lim := crossTwoEdge G v S P free stable top deg s u t w (ts st) sp (priv_Q G S free s u hu)
    (ts tt) tp (priv_Q G S free t w hw) ne nonadj D D (lift s st).1 (lift t tt).1
    (fun h => (mem_sdiff.mp h).2 tt) (fun h => (mem_sdiff.mp h).2 st)
    (lift s st).2 (lift t tt).2
  rw [inter_eq_left.mpr pd,inter_self,d] at lim
  omega


set_option maxHeartbeats 1800000 in
lemma budget74 {n b : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        17 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    (2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) +
      (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ 9) ∧ (T.card=3 → 5 ≤ (∑ s ∈ L, (univ.filter (Active G s)).card) → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L T E B
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := by rw [star]; exact starCap65 G v
  obtain ⟨saved,safe⟩ := save62 G S P free (stableCap65 cap size) sub
  have paid := paymentHigh G v S P star hp cap
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  have split : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [show S \ P = L from rfl] at paid money saved safe
  unfold B E
  have gap : 8 ≤ b := Nat.le_trans (by decide : 8 ≤ 13) hb
  rw [← Nat.sub_add_cancel gap] at size
  constructor
  · omega
  intro two pos
  apply safe
  omega


set_option maxHeartbeats 1800000 in
/-- The partner lists of two good anchors overlap in more entries than
the number of unsupported anchors. Thus the two anchors cannot themselves
be partners. -/
lemma few74 (G : SimpleGraph (Fin n)) (S L : Finset (Fin n))
    (sub : L ⊆ S)
    (sum : (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ 5)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (x : Fin n) (light : weight G S x ≤ 4) :
    (L.filter (G.Adj x)).card ≤ 2 := by
  let A := S.filter (Active G x)
  let N := S.filter (G.Adj x)
  let B := L.filter (G.Adj x)
  have bn : B ⊆ N := filter_subset_filter _ sub
  have an : A ⊆ N := fun y h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have one : 5 * (A ∩ B).card ≤ ∑ s ∈ L, (univ.filter (Active G s)).card := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    have inc : A ∩ B ⊆ L := inter_subset_right.trans (filter_subset _ _)
    apply le_trans _ (sum_le_sum_of_subset inc)
    apply sum_le_sum
    intro y h
    obtain ⟨xy,z,xz,yz⟩ := (mem_filter.mp (mem_inter.mp h).1).2
    have yes : 0 < (univ.filter (Active G y)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xy.symm,z,yz,xz⟩⟩
    exact (pos y).resolve_left yes.ne'
  have union := card_union_add_card_inter A B
  have small := card_le_card (union_subset an bn)
  have cnt := card_le_card bn
  change 2*N.card-A.card ≤ 4 at light
  change B.card ≤ 2
  omega


set_option maxHeartbeats 1800000 in
private lemma zero74 {b u t B K E f a m : ℕ}
    (b13 : b = 13) (two : t = 2)
    (allow : 2*(b-8-u) + (B+K) + E + f + a ≤ 9)
    (cover : 5*(u-t) ≤ a) (tall : 5 ≤ a)
    (bound : 2*(b-8-t) + B + K + E + f ≤ 6) (skip : 2*m ≤ 3*E) :
    u=3 ∧ B=0 ∧ K=0 ∧ E=0 ∧ f=0 ∧ a ≤ 5 ∧ m=0 := by omega

set_option maxHeartbeats 1800000 in
private lemma cases74 {b t B K E f g m : ℕ}
    (b13 : b=13)
    (bound : 2*(b-8-t) + B + K + E + f ≤ 6)
    (spent : g ≤ f) (skip : 2*m ≤ 3*E)
    (total : t*t ≤ t*2 + g + m) :
    t = 2 ∨ (t = 3 ∧ B=0 ∧ E < m) := by
  by_cases three : t = 3
  · rw [three] at total
    omega
  by_cases four : t = 4
  · rw [four] at total
    omega
  by_cases five : 5 ≤ t
  · have := Nat.mul_le_mul_left t five
    omega
  omega

end Weighted151.P65



/- Positive-score centres of order 74. A path of partners forbids an excess
one row in the omission count. Four-cycles then rule out all partnerships. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

set_option maxHeartbeats 1800000 in
/-- Abstract partner incidence count. Here z is the degree within T, d the degree
deficit and a the unused part of the blocked-centre bound. -/
lemma apart74 (T : Finset (Fin n)) (maxT : T.card ≤ 5) (N : Fin n → Finset (Fin n)) (a d : Fin n → ℕ)
    (sub : ∀ s ∈ T, N s ⊆ T)
    (sym : ∀ s ∈ T, ∀ t ∈ N s, s ∈ N t)
    (tfree : ∀ s ∈ T, ∀ t ∈ N s, Disjoint (N s) (N t))
    (lo : ∀ s ∈ T, 1 ≤ a s + d s)
    (large : ∀ s ∈ T, ∀ t ∈ N s, 3 ≤ (N s).card + (N t).card)
    (path : ∀ s ∈ T, ∀ t ∈ N s, ∀ u ∈ N s, t ≠ u →
      T.card + 1 + d u + a s + a t ≤ (N s).card + (N t).card + (N u).card)
    (square : ∀ s ∈ T, ∀ t ∈ N s, ∀ u ∈ N s, t ≠ u →
      ∀ r ∈ N t, u ∈ N r → r ≠ s →
      2*T.card + d u + d r + a s + a t ≤
        1 + (N s).card + (N t).card + (N u).card + (N r).card) :
    ∀ s ∈ T, N s = ∅ := by
  let z := fun s => (N s).card
  have edge (s) (hs : s ∈ T) (t) (ht : t ∈ N s) :
      z s + z t ≤ T.card := by
    have le := card_le_card (union_subset (sub s hs) (sub t (sub s hs ht)))
    rwa [card_union_of_disjoint (tfree s hs t ht)] at le
  have bound (s) (hs : s ∈ T) (h : 2 ≤ z s) : z s + 2 ≤ T.card ∧
      (z s + 2 = T.card → a s = 0) := by
    obtain ⟨t,ht,u,hu,ne⟩ := one_lt_card.mp (show 1 < (N s).card from h)
    have left := path s hs t ht u hu ne
    have right := path s hs u hu t ht ne.symm
    have lt := lo t (sub s hs ht)
    have lu := lo u (sub s hs hu)
    have et := edge s hs t ht
    have eu := edge s hs u hu
    unfold z at *
    omega
  intro x hx
  by_contra ne
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨s,hs,top⟩ := exists_max_image T z ⟨x,hx⟩
  have h2 : 2 ≤ z s := by
    have one := top x hx
    have two := top y (sub x hx hy)
    have high : 3 ≤ z x + z y := large x hx y hy
    omega
  obtain ⟨t,ht,u,hu,tu⟩ := one_lt_card.mp (show 1 < (N s).card from h2)
  have ts := sub s hs ht
  have us := sub s hs hu
  have st := edge s hs t ht
  have su := edge s hs u hu
  have tall : T.card + 2 ≤ 3 * z s := by
    have lt := lo t ts
    have lu := lo u us
    have left := path s hs t ht u hu tu
    have right := path s hs u hu t ht tu.symm
    have et := top t ts
    have eu := top u us
    unfold z at *
    omega
  have le5 : T.card ≤ 5 := by omega
  have sat : z s + 2 = T.card := by have := (bound s hs h2).1; omega
  have az := (bound s hs h2).2 sat
  have equal (p q : Fin n) (hp : p ∈ N s) (hq : q ∈ N s) (pq : p ≠ q) :
      z p = 2 ∧ d q + a p = 1 := by
    have lt := lo p (sub s hs hp)
    have lu := lo q (sub s hs hq)
    have left := path s hs p hp q hq pq
    have right := path s hs q hq p hp pq.symm
    have et := edge s hs p hp
    have eu := edge s hs q hq
    unfold z at *
    omega
  obtain ⟨zt,sum⟩ := equal t u ht hu tu
  have zu := (equal u t hu ht tu.symm).1
  have outside (p) (hp : p ∈ N s) (zp : z p = 2) : N p = T \ N s := by
    refine eq_of_subset_of_card_le (fun _ h => mem_sdiff.mpr ⟨sub p (sub s hs hp) h,?_⟩) ?_
    · exact fun h' => disjoint_left.mp (tfree s hs p hp) h' h
    rw [card_sdiff_of_subset (sub s hs)]
    unfold z at *
    omega
  have same := (outside t ht zt).trans (outside u hu zu).symm
  obtain ⟨r,rt,rs⟩ := exists_mem_ne (show 1 < (N t).card from by change 1 < z t; omega) s
  have hr := sub t ts rt
  have ru : r ∈ N u := same ▸ rt
  have bound4 := square s hs t ht u hu tu r rt (sym u us r ru) rs
  have high : z r = z s ∧ d r = 0 := by
    have := top r hr
    unfold z at *
    omega
  have zero := (bound r hr (by omega)).2 (by omega)
  have := lo r hr
  omega


section
variable {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v s t u x : Fin n}

set_option maxHeartbeats 1800000 in
private lemma avoidMate74 (ht : t ∈ S) (pt : Pure G t) (ts : t ≠ s) (xt : G.Adj x t) :
    x ∉ Q G S s := by
  intro xm
  exact pt x (internal_active G _ (mem_filter.mp xm).2
    (mem_insert_of_mem (mem_erase.mpr ⟨ts,ht⟩)) (mem_insert_self _ _) xt.symm)

set_option maxHeartbeats 1800000 in
private lemma noThird74 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t) (su : s ≠ u)
    (row : Row62 G v S t u x) : ¬ G.Adj x s := by
  intro xs
  rcases row.2.2.2.2.2 with ⟨_,A,_,all⟩|all
  · obtain ⟨_,z,xz,sz⟩ := (all s hs st su xs).2
    exact ps x ⟨xs.symm,z,sz,xz⟩
  exact ps u ⟨(all s hs st su xs).symm,x,xs.symm,row.2.2.2.2.1.symm⟩

set_option maxHeartbeats 1800000 in
private lemma symPartner74 (hs : s ∈ S) (ps : Pure G s) (pt : Pure G t)
    (p : Partner62 G v S s t) : Partner62 G v S t s := by
  obtain ⟨_,st,x,xv,xo,_,xs,xt,h⟩ := p
  refine ⟨hs,st.symm,x,xv,xo,avoidMate74 hs ps st xs,xt,xs,.inl ⟨?_,?_⟩⟩
  · rintro ⟨_,y,xy,sy⟩
    exact ps x ⟨xs.symm,y,sy,xy⟩
  rcases h with ⟨_,A,small,h⟩|h
  · exact ⟨A,small,fun a ha at' as' xa => h a ha as' at' xa⟩
  exact ⟨∅,by simp,fun a ha at' as' xa =>
    (pt a ⟨h a ha as' at' xa,x,xt.symm,xa.symm⟩).elim⟩

set_option maxHeartbeats 1800000 in
/-- A row of weight six cannot touch a good anchor and two of its pure partners.
Removing the three contacts releases the row, the mate and two designated rows. -/
private lemma noFork74 (free : Free G S) (stable : Stable G S)
    (cap : ∀ U, Free G U → U.card ≤ S.card)
    (hs : s ∈ S) (good : Good G S s) (ps : Pure G s)
    (pt : Pure G t) (pu : Pure G u) (p : Partner62 G v S s t)
    (q : Partner62 G v S s u) (tu : t ≠ u) (xo : x ∉ S) (w : weight G S x = 6)
    (xs : G.Adj x s) (xt : G.Adj x t) (xu : G.Adj x u) : False := by
  obtain ⟨m,mm,_⟩ := good
  obtain ⟨ht,st,y,yr⟩ := p
  obtain ⟨hu,su,z,zr⟩ := q
  let C : Finset (Fin n) := {s,t,u}
  have size : C.card = 3 := by simp [C,st,su,tu]
  let A := S.filter (Active G x)
  have sep : Disjoint C A := by
    apply Finset.disjoint_left.mpr
    intro a ha h
    have pure : Pure G a := by
      simp only [C,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption
    obtain ⟨xa,b,xb,ab⟩ := (mem_filter.mp h).2
    exact pure x ⟨xa.symm,b,ab,xb⟩
  have sub : C ⊆ S.filter (G.Adj x) := insert_subset (mem_filter.mpr ⟨hs,xs⟩)
    (insert_subset (mem_filter.mpr ⟨ht,xt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,xu⟩)))
  have mA : A ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have bound := card_le_card (union_subset sub mA)
  rw [card_union_of_disjoint sep] at bound
  change 2*(S.filter (G.Adj x)).card - A.card = 6 at w
  have equal := eq_of_subset_of_card_le sub (by omega)
  let R := S \ C
  have rem (a) (h : a ∈ R) : a ∈ S ∧ a ≠ s ∧ a ≠ t ∧ a ≠ u := by
    simpa [R,C] using h
  have base : Free G (insert m R) := by
    intro D cl inc
    apply (mem_filter.mp mm).2 D cl
    exact inc.trans (insert_subset_insert m (fun a ha => mem_erase.mpr ⟨(rem a ha).2.1,(rem a ha).1⟩))
  have ms := (mem_filter.mp (old_block free stable hs mm).1).2
  have first : Free G (insert y (insert m R)) := by
    apply insert_partner62 ps yr base
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact .inl ms
    obtain ⟨aS,as',at',_⟩ := rem a h
    exact .inr (mem_erase.mpr ⟨at',mem_erase.mpr ⟨as',aS⟩⟩)
  have second : Free G (insert z (insert y (insert m R))) := by
    apply insert_partner62 ps zr first
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact .inl yr.2.2.2.1
    rcases mem_insert.mp h with rfl|h
    · exact .inl ms
    obtain ⟨aS,as',_,au⟩ := rem a h
    exact .inr (mem_erase.mpr ⟨au,mem_erase.mpr ⟨as',aS⟩⟩)
  have third : Free G (insert x (insert z (insert y (insert m R)))) := by
    by_contra bad
    obtain ⟨D,cl,inc,xd⟩ := blocked second (Subset.refl _) bad
    obtain ⟨a,ad,xa⟩ := exists_mem_ne cl.2 x
    have adj := cl.1.1 xd ad xa.symm
    rcases mem_insert.mp ((mem_insert.mp (inc ad)).resolve_left xa) with rfl|h
    · exact separates62 ps xs zr.2.2.2.1 adj
    rcases mem_insert.mp h with rfl|h
    · exact separates62 ps xs yr.2.2.2.1 adj
    rcases mem_insert.mp h with rfl|h
    · exact separates62 ps xs ms adj
    exact (mem_sdiff.mp h).2 (equal.symm ▸ mem_filter.mpr ⟨(rem a h).1,adj⟩)
  have mo : m ∉ R := fun h => mem_compl.mp (mem_filter.mp mm).1 (rem _ h).1
  have yo : y ∉ insert m R := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact yr.2.2.1 mm
    exact yr.2.1 (rem _ h).1
  have zo : z ∉ insert y (insert m R) := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact noThird74 ht pt st.symm tu zr yr.2.2.2.2.1
    rcases mem_insert.mp h with rfl|h
    · exact zr.2.2.1 mm
    exact zr.2.1 (rem _ h).1
  have out : x ∉ insert z (insert y (insert m R)) := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact noThird74 ht pt st.symm tu zr xt
    rcases mem_insert.mp h with rfl|h
    · exact noThird74 hu pu su.symm tu.symm yr xu
    rcases mem_insert.mp h with rfl|h
    · exact avoidMate74 ht pt st.symm xt mm
    exact xo (rem _ h).1
  have total := cap _ third
  rw [card_insert_of_notMem out,card_insert_of_notMem zo,card_insert_of_notMem yo,
    card_insert_of_notMem mo] at total
  have rest : R.card + C.card = S.card :=
    card_sdiff_add_card_eq_card (sub.trans (filter_subset _ _))
  omega
end

/-- A 74-vertex obstruction as extracted by shape74. -/
structure Setup74 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n)) : Prop where
  star : S = univ.filter (G.Adj v)
  hp : P = univ.filter (Active G v)
  cap : ∀ U, Free G U → U.card ≤ 13
  size : S.card = 13
  q : P.card = 8
  pure : ∀ s ∈ S \ P, Pure G s
  defT : T = (S \ P).filter (Good G S)
  budget :
    ( (S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card + (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) +
      (∑ s ∈ S \ P, feeHigh 13 G v P s) < 2*T.card

namespace Setup74
variable {G : SimpleGraph (Fin n)} {v : Fin n} {S P T : Finset (Fin n)} (h : Setup74 G v S P T)

noncomputable def near (G : SimpleGraph (Fin n)) (v : Fin n) (S T : Finset (Fin n))
    (s : Fin n) := T.filter (Partner62 G v S s)
noncomputable def deficit (G : SimpleGraph (Fin n)) (s : Fin n) :=
  13 - (univ.filter (G.Adj s)).card
noncomputable def spare (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n)) (s : Fin n) :=
  1 + deficit G s - (blocked62 G v P s).card
noncomputable def excess (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) :=
  ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
noncomputable def lost (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :=
  ( (S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card
noncomputable def emptyQ (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :=
  P.filter fun a => Q G S a = ∅

include h
set_option maxHeartbeats 1800000 in
lemma ps : P ⊆ S := by
  rw [h.hp,h.star]
  exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
set_option maxHeartbeats 1800000 in
lemma tl : T ⊆ S \ P := by rw [h.defT]; exact filter_subset _ _
set_option maxHeartbeats 1800000 in
lemma ts : T ⊆ S := h.tl.trans sdiff_subset
set_option maxHeartbeats 1800000 in
lemma full (s) (m : s ∈ T) : Good G S s := (mem_filter.mp (h.defT ▸ m)).2
set_option maxHeartbeats 1800000 in
lemma clean (s) (m : s ∈ T) : Pure G s := h.pure s (h.tl m)
set_option maxHeartbeats 1800000 in
lemma free : Free G S := by rw [h.star]; exact starCap65 G v
set_option maxHeartbeats 1800000 in
lemma top (U) (fr : Free G U) : U.card ≤ S.card := (h.cap _ fr).trans_eq h.size.symm
set_option maxHeartbeats 1800000 in
lemma stable : Stable G S := stableCap65 h.cap h.size
set_option maxHeartbeats 1800000 in
lemma lc : (S \ P).card = 5 := by rw [card_sdiff_of_subset h.ps,h.size,h.q]
set_option maxHeartbeats 1800000 in
lemma five : T.card ≤ 5 := (card_le_card h.tl).trans_eq h.lc
set_option maxHeartbeats 1800000 in
lemma sym (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s) : s ∈ near G v S T t :=
  mem_filter.mpr ⟨hs,symPartner74 (h.ts hs) (h.clean s hs)
    (h.clean t (mem_filter.mp ht).1) (mem_filter.mp ht).2⟩

set_option maxHeartbeats 1800000 in
lemma fork (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s)
    (u) (hu : u ∈ near G v S T s) (tu : t ≠ u)
    (x) (xo : x ∈ Sᶜ.erase v) (w : weight G S x = 6) :
    G.Adj x s → G.Adj x t → G.Adj x u → False :=
  noFork74 h.free h.stable h.top (h.ts hs) (h.full s hs) (h.clean s hs)
    (h.clean t (mem_filter.mp ht).1) (h.clean u (mem_filter.mp hu).1)
    (mem_filter.mp ht).2 (mem_filter.mp hu).2 tu (mem_compl.mp (mem_of_mem_erase xo)) w

set_option maxHeartbeats 1800000 in
lemma path (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s)
    (u) (hu : u ∈ near G v S T s) (tu : t ≠ u) :
    (skipped62 G v S s).card + (skipped62 G v S t).card + (skipped62 G v S u).card +
      feeHigh 13 G v P s + feeHigh 13 G v P t + feeHigh 13 G v P u +
      (emptyQ G S P).card + lost G S P < 2*T.card := by
  have st := (mem_filter.mp ht).2.2.1
  have su := (mem_filter.mp hu).2.2.1
  have sub : ({s,t,u} : Finset (Fin n)) ⊆ T := insert_subset hs
    (insert_subset (mem_filter.mp ht).1 (singleton_subset_iff.mpr (mem_filter.mp hu).1))
  have om := (skip62 G v S {s,t,u} (sub.trans h.ts) (fun a m => h.clean a (sub m))).2.2
  have bound := le_of_not_gt (mt om (by
    rintro ⟨x,xo,w,size⟩
    have eq := eq_of_subset_of_card_le (filter_subset (G.Adj x) ({s,t,u} : Finset (Fin n)))
      ((show ({s,t,u} : Finset (Fin n)).card ≤ 3 by simp [st,su,tu]).trans size)
    exact h.fork s hs t ht u hu tu x xo w
      (mem_filter.mp (eq.symm ▸ (show s ∈ ({s,t,u} : Finset (Fin n)) by simp))).2
      (mem_filter.mp (eq.symm ▸ (show t ∈ ({s,t,u} : Finset (Fin n)) by simp))).2
      (mem_filter.mp (eq.symm ▸ (show u ∈ ({s,t,u} : Finset (Fin n)) by simp))).2))
  have fees := sum_le_sum_of_subset (sub.trans h.tl) (f := feeHigh 13 G v P)
  simp [st,su,tu] at bound fees
  have pay := h.budget
  unfold emptyQ lost
  omega

set_option maxHeartbeats 1800000 in
lemma square (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s)
    (u) (hu : u ∈ near G v S T s) (tu : t ≠ u)
    (r) (hr : r ∈ near G v S T t) (ur : u ∈ near G v S T r) (rs : r ≠ s) :
    (skipped62 G v S s).card + (skipped62 G v S t).card + (skipped62 G v S u).card +
      (skipped62 G v S r).card + feeHigh 13 G v P s + feeHigh 13 G v P t +
      feeHigh 13 G v P u + feeHigh 13 G v P r + (emptyQ G S P).card + lost G S P < 2*T.card := by
  have st := (mem_filter.mp ht).2.2.1
  have su := (mem_filter.mp hu).2.2.1
  have tr := (mem_filter.mp hr).2.2.1
  have ru := (mem_filter.mp ur).2.2.1
  have tt := (mem_filter.mp ht).1
  have ut := (mem_filter.mp hu).1
  have rt := (mem_filter.mp hr).1
  have sub : ({s,t,u,r} : Finset (Fin n)) ⊆ T := insert_subset hs
    (insert_subset tt (insert_subset ut (singleton_subset_iff.mpr rt)))
  have om := (skip62 G v S {s,t,u,r} (sub.trans h.ts) (fun a m => h.clean a (sub m))).2.2
  have bound := le_of_not_gt (mt om (by
    rintro ⟨x,xo,w,size⟩
    have f1 := h.fork s hs t ht u hu tu x xo w
    have f2 := h.fork t tt s (h.sym _ hs _ ht) r hr rs.symm x xo w
    have f3 := h.fork u ut s (h.sym _ hs _ hu) r (h.sym _ rt _ ur) rs.symm x xo w
    have f4 := h.fork r rt t (h.sym _ tt _ hr) u ur tu x xo w
    rw [card_filter] at size
    rw [sum_insert (by simp [st,su,rs.symm]),sum_insert (by simp [tu,tr]),sum_pair ru.symm] at size
    split_ifs at size <;> first | omega | solve_by_elim))
  have fees := sum_le_sum_of_subset (sub.trans h.tl) (f := feeHigh 13 G v P)
  simp [st,su,tu,tr,ru.symm,rs.symm] at bound fees
  have pay := h.budget
  unfold emptyQ lost
  omega

set_option maxHeartbeats 1800000 in
lemma clashes (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s) :
    partners62 G v S s ∩ partners62 G v S t ⊆ emptyQ G S P ∪ ((S \ P) \ T) := by
  intro a ha
  obtain ⟨sa,ta⟩ := mem_inter.mp ha
  have tt := (mem_filter.mp ht).1
  have empty : Q G S a = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨z,zm⟩
    obtain ⟨u,um,light⟩ := h.full s hs
    obtain ⟨w,wm,_⟩ := h.full t tt
    exact exclude62_pair G v S h.free h.stable h.top s u t w a z (h.ts hs) (h.clean s hs)
      um light (h.ts tt) (h.clean t tt) wm (mem_filter.mp sa).2 (mem_filter.mp ta).2 zm
      (mem_filter.mp ht).2
  by_cases ap : a ∈ P
  · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp sa).1,ap⟩,?_⟩)
  intro at'
  obtain ⟨x,xa,_⟩ := h.full a at'
  exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩

set_option maxHeartbeats 1800000 in
lemma slots (s) (hs : s ∈ T) :
    (partners62 G v S s).card + deficit G s + (skipped62 G v S s).card ≥ 11 ∧
    1 + feeHigh 13 G v P s = spare G v P s + deficit G s ∧
    T.card + deficit G s ≤ 2 + (near G v S T s).card + feeHigh 13 G v P s +
      (skipped62 G v S s).card := by
  obtain ⟨u,mate,_⟩ := h.full s hs
  have row := partner_count62 G v S h.star h.free h.stable h.top s u (h.ts hs) (h.clean s hs) mate
  obtain ⟨dbl,one,sep⟩ := blocked_boundHigh G v S P h.star h.hp h.cap s (h.tl hs)
  have inc : blocked62 G v P s ∪ partners62 G v S s ⊆ (S \ T) ∪ near G v S T s := by
    intro x hx
    rcases mem_union.mp hx with b|p
    · have xp := (mem_filter.mp b).1
      exact mem_union_left _ (mem_sdiff.mpr ⟨h.ps xp,fun xt => (mem_sdiff.mp (h.tl xt)).2 xp⟩)
    by_cases xt : x ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨xt,(mem_filter.mp p).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp p).1,xt⟩)
  have bound := (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint sep,card_sdiff_of_subset h.ts,h.size] at bound
  have high := h.five
  unfold feeHigh spare deficit
  omega

set_option maxHeartbeats 1800000 in
lemma both (s) (hs : s ∈ T) (t) (ht : t ∈ near G v S T s) :
    4 + 2*T.card ≤ (near G v S T s).card + (near G v S T t).card +
      deficit G s + deficit G t + (skipped62 G v S s).card + (skipped62 G v S t).card +
      (emptyQ G S P).card := by
  have tt := (mem_filter.mp ht).1
  have inter := (card_le_card (h.clashes s hs t ht)).trans (card_union_le _ _)
  rw [card_sdiff_of_subset h.tl,h.lc] at inter
  have inc (x) : partners62 G v S x ⊆ (S \ T) ∪ near G v S T x := by
    intro a ha
    by_cases at' : a ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨at',(mem_filter.mp ha).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp ha).1,at'⟩)
  have all : partners62 G v S s ∪ partners62 G v S t ⊆
      (S \ T) ∪ (near G v S T s ∪ near G v S T t) := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp (inc s a) with c|c
      · exact mem_union_left _ c
      exact mem_union_right _ (mem_union_left _ c)
    rcases mem_union.mp (inc t a) with c|c
    · exact mem_union_left _ c
    exact mem_union_right _ (mem_union_right _ c)
  have up := (card_le_card all).trans (card_union_le _ _)
  have up' := card_union_le (near G v S T s) (near G v S T t)
  rw [card_sdiff_of_subset h.ts,h.size] at up
  have left := (h.slots s hs).1
  have right := (h.slots t tt).1
  have both := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
  have := h.five
  omega

set_option maxHeartbeats 1800000 in
theorem apart : ∀ s ∈ T, ∀ t ∈ T, ¬ Partner62 G v S s t := by
  have rule : ∀ s ∈ T, near G v S T s = ∅ := by
    apply apart74 T h.five (near G v S T) (spare G v P) (deficit G) (fun _ _ => filter_subset _ _) h.sym
    · intro s hs t ht
      refine Finset.disjoint_left.mpr ?_
      intro a m l
      have sa := (mem_filter.mp m).2
      have ta := (mem_filter.mp l).2
      have z := h.clashes s hs t ht (x := a)
        (mem_inter.mpr ⟨mem_filter.mpr ⟨sa.1,sa⟩,mem_filter.mpr ⟨ta.1,ta⟩⟩)
      have at' := (mem_filter.mp m).1
      rcases mem_union.mp z with x|x
      · exact (mem_sdiff.mp (h.tl at')).2 (mem_filter.mp x).1
      exact (mem_sdiff.mp x).2 at'
    · intro s hs
      exact (Nat.le_add_right _ _).trans_eq (h.slots s hs).2.1
    · intro s hs t ht
      have tt := (mem_filter.mp ht).1
      have both := h.both s hs t ht
      have st := (mem_filter.mp ht).2.2.1
      have pair : ({s,t} : Finset (Fin n)) ⊆ S \ P :=
        insert_subset (h.tl hs) (singleton_subset_iff.mpr (h.tl tt))
      have fees := sum_le_sum_of_subset pair (f := feeHigh 13 G v P)
      rw [sum_pair st] at fees
      have omitBound : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ excess G v S := by
        have z := (skip62 G v S {s,t} (pair.trans sdiff_subset)
          (fun a ha => h.pure _ (pair ha))).1 (card_pair st).le
        rw [sum_pair st] at z
        exact z
      have pay := h.budget
      have fs := (h.slots s hs).2.1
      have ft := (h.slots t tt).2.1
      unfold excess at omitBound
      unfold emptyQ at both
      omega
    · intro s hs t ht u hu tu
      have both := h.both s hs t ht
      have lim := h.path s hs t ht u hu tu
      have fs := (h.slots s hs).2.1
      have ft := (h.slots t (mem_filter.mp ht).1).2.1
      have fu := (h.slots u (mem_filter.mp hu).1).2.2
      omega
    · intro s hs t ht u hu tu r hr ur rs
      have both := h.both s hs t ht
      have lim := h.square s hs t ht u hu tu r hr ur rs
      have fs := (h.slots s hs).2.1
      have ft := (h.slots t (mem_filter.mp ht).1).2.1
      have fu := (h.slots u (mem_filter.mp hu).1).2.2
      have fr := (h.slots r (mem_filter.mp hr).1).2.2
      omega
  intro s hs t tt part
  have m : t ∈ near G v S T s := mem_filter.mpr ⟨tt,part⟩
  rw [rule s hs] at m
  exact notMem_empty t m

end Setup74
end Weighted151.P65



/- Simultaneous exchange of a pure anchor and an arbitrary subset of its
distinct matched partners. Any vertex away from the anchor and its mate
must touch an unmatched anchor. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}



set_option maxHeartbeats 1800000 in
/-- A row avoiding both the pure anchor and its mate cannot have
all its contacts within a matched partner set. Exchange only the
partners it actually sees. -/
lemma exchange74 {G : SimpleGraph (Fin n)} {v s u : Fin n} {S D : Finset (Fin n)}
    (free : Free G S) (stable : Stable G S) (top : ∀ U, Free G U → U.card ≤ S.card)
    (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (f : Fin n → Fin n) (inj : Set.InjOn f D)
    (rows : ∀ a ∈ D, Row62 G v S s a (f a))
    (x : Fin n) (xo : x ∉ S) (xs : ¬ G.Adj x s) (xu : ¬ G.Adj x u)
    (only : ∀ a ∈ S, G.Adj x a → a ∈ D) : False := by
  let A := S.filter (G.Adj x)
  let R := (S.erase s) \ A
  let C := A.image f
  have ad : A ⊆ D := fun a ha => only a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have ai : A ⊆ S.erase s := by
    intro a ha
    obtain ⟨as',xa⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨fun h => xs (h ▸ xa),as'⟩
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have uo := mem_compl.mp (mem_filter.mp um).1
  have ct (y : Fin n) (hy : y ∈ C) :
      G.Adj y s ∧ y ∉ S ∧ y ∉ Q G S s ∧ ∃ a ∈ A, G.Adj y a := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨_,yo,no,ys,ya,_⟩ := rows a (ad ha)
    exact ⟨ys,yo,no,a,ha,ya⟩
  have re : R ⊆ S.erase s := sdiff_subset
  have rs : R ⊆ S := re.trans (erase_subset _ _)
  have loose : Free G (insert u R) := by
    intro T h sub
    exact (mem_filter.mp um).2 T h (sub.trans (insert_subset_insert u re))
  have ok : Free G (C ∪ insert u R) := by
    intro T h sub
    by_cases inside : T ⊆ insert u R
    · exact loose T h inside
    obtain ⟨y,hy,no⟩ := not_subset.mp inside
    have yc := (mem_union.mp (sub hy)).resolve_right no
    obtain ⟨a,ha,rfl⟩ := mem_image.mp yc
    have good : Free G (insert (f a) (insert u R)) := by
      apply insert_partner62 pure (rows a (ad ha)) loose
      intro z hz
      rcases mem_insert.mp hz with rfl|zr
      · exact .inl us
      exact .inr (mem_erase.mpr ⟨fun e => (mem_sdiff.mp zr).2 (e.symm ▸ ha),re zr⟩)
    apply good T h
    intro z hz
    by_cases same : z = f a
    · exact mem_insert.mpr (.inl same)
    rcases mem_union.mp (sub hz) with zc|zur
    · exact (pure z ⟨(ct z zc).1.symm,f a,(ct _ yc).1.symm,h.1.1 hz hy same⟩).elim
    exact mem_insert_of_mem zur
  have larger : Free G (insert x (C ∪ insert u R)) := by
    by_contra bad
    obtain ⟨T,h,sub,xt⟩ := blocked ok (Subset.refl _) bad
    have see (z) (hz : z ∈ T) (zx : z ≠ x) : z ∈ C := by
      have xz := h.1.1 xt hz zx.symm
      apply (mem_union.mp ((mem_insert.mp (sub hz)).resolve_left zx)).resolve_right
      intro zur
      rcases mem_insert.mp zur with rfl|zr
      · exact xu xz
      exact (mem_sdiff.mp zr).2 (mem_filter.mpr ⟨rs zr,xz⟩)
    obtain ⟨y,hy,yx⟩ := exists_mem_ne h.2 x
    have yc := see y hy yx
    obtain ⟨a,ha,ya⟩ := (ct y yc).2.2.2
    obtain ⟨z,hz,az⟩ := misses h a
    have zx : z ≠ x := fun e => az (e.symm ▸ (mem_filter.mp ha).2.symm)
    have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
    exact pure z ⟨(ct z (see z hz zx)).1.symm,y,(ct y yc).1.symm,h.1.1 hz hy zy⟩
  have dis : Disjoint C (insert u R) := by
    apply Finset.disjoint_left.mpr
    intro y yc yur
    rcases mem_insert.mp yur with rfl|yr
    · exact (ct _ yc).2.2.1 um
    exact (ct y yc).2.1 (rs yr)
  have ur : u ∉ R := fun h => uo (rs h)
  have far : x ∉ C ∪ insert u R := by
    intro hx
    rcases mem_union.mp hx with xc|xu'
    · exact xs (ct _ xc).1
    rcases mem_insert.mp xu' with rfl|xr
    · exact xs us
    exact xo (rs xr)
  have h := top _ larger
  rw [card_insert_of_notMem far,card_union_of_disjoint dis,card_insert_of_notMem ur] at h
  have c : C.card = A.card := card_image_of_injOn (inj.mono ad)
  have r : R.card + A.card = (S.erase s).card := card_sdiff_add_card_eq_card ai
  have := card_erase_add_one hs
  omega

set_option maxHeartbeats 1800000 in
/-- A pure anchor with a replacement has a small matched set. Its
unmatched contacts together with its mate must cover the whole exterior. -/
lemma coverPartners74 {G : SimpleGraph (Fin n)} {v s u : Fin n} {S D : Finset (Fin n)}
    (cap : ∀ U, Free G U → U.card ≤ 13)
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s)
    (f : Fin n → Fin n) (inj : Set.InjOn f D)
    (rows : ∀ a ∈ D, Row62 G v S s a (f a)) :
    n + 12*D.card ≤ 13 + 12*13 + (univ.filter (G.Adj s)).card := by
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have deg (y) := cap _ (starCap65 G y)
  let X := Sᶜ.erase v
  let B := (S \ D).erase s
  let K := fun a => X.filter fun x => G.Adj x a
  have matchS : D ⊆ S := ds.trans (filter_subset _ _)
  have sc : s ∈ S \ D :=
    mem_sdiff.mpr ⟨hs,fun h => (mem_filter.mp (ds h)).2.2.1 rfl⟩
  have bs : B ⊆ S := (erase_subset _ _).trans sdiff_subset
  have vo : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have away (a b : Fin n) (bX : b ∉ X) (ba : G.Adj b a) :
      (K a).card + 1 ≤ (univ.filter (G.Adj a)).card := by
    have inc : insert b (K a) ⊆ univ.filter (G.Adj a) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ba.symm⟩)
        (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩)
    have miss : b ∉ K a := fun h => bX (mem_filter.mp h).1
    simpa only [card_insert_of_notMem miss] using card_le_card inc
  have col (a) (ha : a ∈ S) : (K a).card + 1 ≤ (univ.filter (G.Adj a)).card :=
    away a v (notMem_erase _ _) (mem_filter.mp (star ▸ ha)).2
  have ku := away u s (fun h => mem_compl.mp (mem_of_mem_erase h) hs) us.symm
  have covers : X ⊆ (K s ∪ K u) ∪ B.biUnion K := by
    intro x hx
    by_cases xs : G.Adj x s
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,xs⟩))
    by_cases xu : G.Adj x u
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,xu⟩))
    apply mem_union_right
    by_contra miss
    apply exchange74 free stable (fun U h => (cap U h).trans_eq size.symm) hs pure um f inj rows
      x (mem_compl.mp (mem_of_mem_erase hx)) xs xu
    intro a ha xa
    by_contra ad
    have ab : a ∈ B :=
      mem_erase.mpr ⟨fun e => xs (e ▸ xa),mem_sdiff.mpr ⟨ha,ad⟩⟩
    exact miss (mem_biUnion.mpr ⟨a,ab,mem_filter.mpr ⟨hx,xa⟩⟩)
  have a := (card_le_card covers).trans (card_union_le _ _)
  have c := card_union_le (K s) (K u)
  have b : (B.biUnion K).card ≤ B.card * 12 := by
    apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _i ∈ B, 12 := sum_le_sum fun i hi => by
        have := (col i (bs hi)).trans (deg i)
        omega
      _ = _ := by simp
  have cx : X.card + 1 = n - S.card := by
    rw [show X = Sᶜ.erase v from rfl,card_erase_add_one vo,card_compl,Fintype.card_fin]
  have cb : B.card + 1 = S.card - D.card := by
    rw [show B = (S \ D).erase s from rfl,card_erase_add_one sc,card_sdiff_of_subset matchS]
  have := card_le_card matchS
  have := col s hs
  have := deg u
  omega

set_option maxHeartbeats 1800000 in
lemma spends74 {G : SimpleGraph (Fin n)} {v : Fin n} {S P : Finset (Fin n)}
    (hn : 74 ≤ n) (cap : ∀ U, Free G U → U.card ≤ 13)
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v))
    (s : Fin n) (hs : s ∈ S \ P) (pure : Pure G s) (good : Good G S s) :
    2 ≤ feeHigh 13 G v P s + (skipped62 G v S s).card := by
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have h := (mem_sdiff.mp hs).1
  obtain ⟨u,um,_⟩ := good
  obtain ⟨D,inc,lb,f,inj,rows⟩ := select61 G v S free stable
    (fun U a => (cap U a).trans_eq size.symm) s u h pure um
  have upper := coverPartners74 cap star size h pure um inc f inj rows
  have block := (blocked_boundHigh G v S P star hp cap s hs).2.1
  have deg := cap _ (starCap65 G s)
  unfold feeHigh
  omega

set_option maxHeartbeats 1800000 in
/-- The two-anchor case, also valid for a singleton or no good anchor. -/
theorem noTwo74 (G : SimpleGraph (Fin n))
    (hn : 74 ≤ n) (cap : ∀ U, Free G U → U.card ≤ 13)
    (v : Fin n) (S P T : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v)) (eq : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)
    (budget : (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) +
      (∑ s ∈ S \ P, feeHigh 13 G v P s) < 2*T.card) (two : T.card ≤ 2) : False := by
  have tl : T ⊆ S \ P := eq ▸ filter_subset _ _
  have big : 2*T.card ≤ (∑ s ∈ T, feeHigh 13 G v P s) +
      (∑ s ∈ T, (skipped62 G v S s).card) := by
    rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun s st =>
      spends74 hn cap star size hp s (tl st) (pure s (tl st)) (mem_filter.mp (eq ▸ st)).2
  have skips := (skip62 G v S T (tl.trans sdiff_subset) (fun s h => pure s (tl h))).1 two
  have fees := sum_le_sum_of_subset tl (f := feeHigh 13 G v P)
  omega

set_option maxHeartbeats 1800000 in
/-- A weight-six row on three pure anchors is impossible even if one
of the three mates is not private, provided the three partners overlap. -/
private lemma tripleWithOne74 (G : SimpleGraph (Fin n)) (v : Fin n) (S T : Finset (Fin n))
    (sub : T ⊆ S) (size : T.card = 3)
    (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (pv : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (∃ u, Private G S s u) ∨ (∃ w, Private G S t w))
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ S.card)
    (common : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty)
    (row : ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) :
    False := by
  obtain ⟨x,xout,wt,high⟩ := row
  have xS := mem_compl.mp (mem_of_mem_erase xout)
  have eq : T.filter (G.Adj x) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have sees (s : Fin n) (st : s ∈ T) : G.Adj x s :=
    (mem_filter.mp (show s ∈ T.filter (G.Adj x) by rw [eq]; exact st)).2
  have unique : S.filter (G.Adj x) = T := by
    let A := S.filter (Active G x)
    have sep : Disjoint T A := by
      refine Finset.disjoint_left.mpr ?_
      intro s st sa
      obtain ⟨xs,y,xy,sy⟩ := (mem_filter.mp sa).2
      exact pure s st x ⟨xs.symm,y,sy,xy⟩
    have inc : T ∪ A ⊆ S.filter (G.Adj x) := by
      intro s h
      rcases mem_union.mp h with st|sa
      · exact mem_filter.mpr ⟨sub st,sees s st⟩
      exact mem_filter.mpr ⟨(mem_filter.mp sa).1,(mem_filter.mp sa).2.1⟩
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2*(S.filter (G.Adj x)).card - A.card = 6 at wt
    exact (eq_of_subset_of_card_le (fun s st => mem_filter.mpr ⟨sub st,sees s st⟩)
      (by omega : (S.filter (G.Adj x)).card ≤ T.card)).symm
  let : Nonempty (Fin n) := ⟨v⟩
  have pick (s : Fin n) (st : s ∈ T) :
      ∃ u ∈ Q G S s, (∃ w, Private G S s w) → Private G S s u := by
    by_cases p : ∃ w, Private G S s w
    · obtain ⟨w,hw⟩ := p
      exact ⟨w,priv_Q G S free s w hw,fun _ => hw⟩
    obtain ⟨w,hw,_⟩ := good s st
    exact ⟨w,hw,fun h => (p h).elim⟩
  choose! f hf using pick
  have adj (s) (st : s ∈ T) := (mem_filter.mp (old_block free stable (sub st) (hf s st).1).1).2
  have separate (s : Fin n) (st : s ∈ T) (t : Fin n) (tt : t ∈ T) :
      ¬ G.Adj (f s) (f t) := by
    intro edge
    have ne : s ≠ t := fun h => edge.ne (congrArg f h)
    obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt ne
    rcases pv s st t tt ne with ps | pt
    · obtain ⟨uz,lone⟩ := force_lone62 G v S free stable cap s (f s) r z
        (sub st) (pure s st) ((hf s st).2 ps) sr zm
      have wz := (force62 G v S free stable cap t (f t) r z
        (sub tt) (pure t tt) (hf t tt).1 tr zm).1
      exact lone ⟨uz,f t,edge,wz.symm⟩
    obtain ⟨wz,lone⟩ := force_lone62 G v S free stable cap t (f t) r z
      (sub tt) (pure t tt) ((hf t tt).2 pt) tr zm
    have uz := (force62 G v S free stable cap s (f s) r z
      (sub st) (pure s st) (hf s st).1 sr zm).1
    exact lone ⟨wz,f s,edge.symm,uz.symm⟩
  let R := insert x (T.image f)
  have outside (u : Fin n) (ur : u ∈ R) : u ∉ S := by
    rcases mem_insert.mp ur with rfl|m
    · exact xS
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    exact mem_compl.mp (mem_filter.mp (hf s st).1).1
  have iso (u : Fin n) (ur : u ∈ R) (w : Fin n) (wr : w ∈ R) : ¬ G.Adj u w := by
    have xm (s : Fin n) (st : s ∈ T) : ¬ G.Adj x (f s) := by
      intro e
      exact pure s st x ⟨(sees s st).symm, f s,(adj s st).symm,e⟩
    rcases mem_insert.mp ur with e|m
    · rw [e]
      rcases mem_insert.mp wr with h|m
      · rw [h]; exact G.irrefl
      obtain ⟨s,st,rfl⟩ := mem_image.mp m
      exact xm s st
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    rcases mem_insert.mp wr with h|m
    · rw [h]; exact fun e => xm s st e.symm
    obtain ⟨t,tt,rfl⟩ := mem_image.mp m
    exact separate s st t tt
  have single (s t) (st : s ∈ T) (tt : t ∈ T) (ne : s ≠ t) : ¬ G.Adj (f t) s := by
    intro edge
    have p := (mem_filter.mp (hf t tt).1).2
    exact pure s st (f t) (internal_active G _ p
      (mem_insert_of_mem (mem_erase.mpr ⟨ne,sub st⟩)) (mem_insert_self _ _) edge.symm)
  have ok : Free G ((S \ T) ∪ R) := by
    intro K cl inside
    by_cases old : K ⊆ S \ T
    · exact free K cl (old.trans sdiff_subset)
    obtain ⟨u,uk,no⟩ := not_subset.mp old
    have ur := (mem_union.mp (inside uk)).resolve_left no
    have rem (w) (wk : w ∈ K) (wu : w ≠ u) : w ∈ S \ T :=
      (mem_union.mp (inside wk)).resolve_right fun wr => iso u ur w wr (cl.1.1 uk wk wu.symm)
    rcases mem_insert.mp ur with rfl|m
    · obtain ⟨w,wk,wu⟩ := exists_mem_ne cl.2 u
      obtain ⟨ws,nt⟩ := mem_sdiff.mp (rem w wk wu)
      apply nt
      rw [← unique]
      exact mem_filter.mpr ⟨ws,cl.1.1 uk wk wu.symm⟩
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    apply (mem_filter.mp (hf s st).1).2 K cl
    intro w wk
    by_cases same : w = f s
    · exact mem_insert.mpr (.inl same)
    obtain ⟨ws,nt⟩ := mem_sdiff.mp (rem w wk same)
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => nt (e.symm ▸ st),ws⟩)
  have inject : Set.InjOn f (T : Set (Fin n)) := by
    intro s st t tt e
    by_contra ne
    exact single s t st tt ne (e ▸ adj s st)
  have fresh : x ∉ T.image f := by
    intro m
    obtain ⟨s,st,e⟩ := mem_image.mp m
    obtain ⟨t,tt,ts⟩ := exists_mem_ne (show 1 < T.card by omega) s
    exact single t s tt st ts (e.symm ▸ sees t tt)
  have dis : Disjoint (S \ T) R :=
    Finset.disjoint_left.mpr (fun u h ur => outside u ur (mem_sdiff.mp h).1)
  have bound := cap _ ok
  have rc : R.card = T.card + 1 := by
    unfold R
    rw [card_insert_of_notMem fresh,card_image_of_injOn inject]
  rw [card_union_of_disjoint dis,rc,card_sdiff_of_subset sub] at bound
  omega

set_option maxHeartbeats 1800000 in
/-- If there is no partnership within the good anchors, then the two
partner lists must overlap at some supported anchor. -/
lemma overlap74 (G : SimpleGraph (Fin n)) (cap : ∀ U, Free G U → U.card ≤ 13)
    (v : Fin n) (S P T : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (eq : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)
    (budget : (P.filter fun a => Q G S a = ∅).card +
      (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) +
      (∑ s ∈ S \ P, feeHigh 13 G v P s) < 2*T.card)
    (apart : ∀ s ∈ T, ∀ t ∈ T, ¬ Partner62 G v S s t)
    (s : Fin n) (st : s ∈ T) (t : Fin n) (tt : t ∈ T) (ne : s ≠ t) :
    ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
  let L := S \ P
  let K := P.filter fun a => Q G S a = ∅
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have tl : T ⊆ L := eq ▸ filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have ls : L.card = 5 := by unfold L; rw [card_sdiff_of_subset sub,size,q]
  have pair : ({s,t} : Finset (Fin n)) ⊆ L :=
    insert_subset (tl st) (singleton_subset_iff.mpr (tl tt))
  have fees := sum_le_sum_of_subset pair (f := feeHigh 13 G v P)
  rw [sum_pair ne] at fees
  have omitted : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ E := by
    have inc : ({s,t} : Finset (Fin n)) ⊆ S := pair.trans sdiff_subset
    have h := (skip62 G v S {s,t} inc (fun a ha => pure a (pair ha))).1 (card_pair ne).le
    rw [sum_pair ne] at h
    exact h
  have ps (a) (at' : a ∈ T) : partners62 G v S a ⊆ S \ T :=
    fun y h => mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun yt => apart a at' y yt (mem_filter.mp h).2⟩
  have count := countHigh G v S P T size star hp cap (fun a => cap _ (starCap65 G a)) eq pure
  by_contra none
  have inc : partners62 G v S s ∩ partners62 G v S t ⊆ K ∪ (L \ T) := by
    intro a ha
    obtain ⟨sa,ta⟩ := mem_inter.mp ha
    have empty : Q G S a = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
    by_cases ap : a ∈ P
    · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_filter.mp sa).1,ap⟩,(mem_sdiff.mp (ps s st sa)).2⟩)
  have both := (card_le_card inc).trans (card_union_le _ _)
  rw [card_sdiff_of_subset tl] at both
  have either := card_le_card (union_subset (ps s st) (ps t tt))
  rw [card_sdiff_of_subset ts] at either
  have total := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
  have left := count s st
  have right := count t tt
  change K.card + E + (∑ a ∈ L, feeHigh 13 G v P a) < 2*T.card at budget
  have := card_le_card tl
  omega

set_option maxHeartbeats 1800000 in
/-- Among at most two nonprivate good anchors discard at most one so
that the remaining rows have pairwise independent mates. -/
private lemma discard74 (G : SimpleGraph (Fin n)) (S P T : Finset (Fin n))
    (eq : T = (S \ P).filter (Good G S)) :
    let B := ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card
    B ≤ 2 → ∃ U ⊆ T, 2*T.card ≤ 2*U.card + B ∧
      ∀ s ∈ U, ∀ t ∈ U, s ≠ t → (∃ u, Private G S s u) ∨ (∃ w, Private G S t w) := by
  let D := (S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u
  intro B small
  have skip (s) (st : s ∈ T) (no : ¬ ∃ u, Private G S s u) : s ∈ D := by
    obtain ⟨h,g⟩ := mem_filter.mp (show s ∈ (S \ P).filter (Good G S) from eq ▸ st)
    exact mem_filter.mpr ⟨h,g,no⟩
  have b : D.card = B := rfl
  by_cases two : D.card = 2
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    have xt : x ∈ T := by
      rw [eq]
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    refine ⟨T.erase x,erase_subset _ _,by have := card_erase_add_one xt; omega,?_⟩
    intro s sh t th ne
    by_contra bad
    have no := not_or.mp bad
    have sm : s ∈ D.erase x :=
      mem_erase.mpr ⟨(mem_erase.mp sh).1,skip s (mem_of_mem_erase sh) no.1⟩
    have tm : t ∈ D.erase x :=
      mem_erase.mpr ⟨(mem_erase.mp th).1,skip t (mem_of_mem_erase th) no.2⟩
    have := card_erase_add_one hx
    exact ne (card_le_one.mp (by omega : (D.erase x).card ≤ 1) s sm t tm)
  refine ⟨T,Subset.refl _,by omega,?_⟩
  intro s sh t th ne
  by_contra bad
  have no := not_or.mp bad
  exact ne (card_le_one.mp (by omega : D.card ≤ 1) s (skip s sh no.1) t (skip t th no.2))

set_option maxHeartbeats 1800000 in
/-- The full strict budget is incompatible with pairwise absence of
partnerships within T. No assumption on the size of T is needed. -/
theorem finishApart74 (G : SimpleGraph (Fin n))
    (hn : 74 ≤ n) (cap : ∀ U, Free G U → U.card ≤ 13)
    (v : Fin n) (S P T : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (eq : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)
    (budget : ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card +
      (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) +
      (∑ s ∈ S \ P, feeHigh 13 G v P s) < 2*T.card)
    (apart : ∀ s ∈ T, ∀ t ∈ T, ¬ Partner62 G v S s t) : False := by
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have tl : T ⊆ S \ P := eq ▸ filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have five := card_le_card tl
  rw [card_sdiff_of_subset sub,size,q] at five
  have full (a) (ha : a ∈ T) : Good G S a := (mem_filter.mp (eq ▸ ha)).2
  have clean (a) (ha : a ∈ T) := pure a (tl ha)
  have vc := overlap74 G cap v S P T star size hp q eq pure (by omega) apart
  have big (U) (ut : U ⊆ T) :
      2*U.card ≤ (∑ s ∈ S \ P, feeHigh 13 G v P s) +
      (∑ s ∈ U, (skipped62 G v S s).card) := by
    apply le_trans _ (Nat.add_le_add
      (sum_le_sum_of_subset (ut.trans tl) (f := feeHigh 13 G v P)) (le_refl _))
    rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun s su =>
      spends74 hn cap star size hp s (tl (ut su)) (clean s (ut su)) (full s (ut su))
  have charge := big T (Subset.refl _)
  have skip := (skip62 G v S T ts clean).2.1
  obtain ⟨U,ut,count,pv⟩ := discard74 G S P T eq (by omega)
  have high := big U ut
  have us := ut.trans ts
  obtain ⟨x,hx,wt,touch⟩ := (skip62 G v S U us (fun s su => clean s (ut su))).2.2 (by omega)
  obtain ⟨Y,ys,three⟩ := Finset.exists_subset_card_eq touch
  have yu : Y ⊆ U := ys.trans (filter_subset _ _)
  have yt := yu.trans ut
  apply tripleWithOne74 G v S Y (yt.trans ts) three
    (fun s sy => clean s (yt sy)) (fun s sy => full s (yt sy))
    (fun s sy t ty => pv s (yu sy) t (yu ty)) free stable
    (fun A h => (cap A h).trans_eq size.symm) (fun s sy t ty => vc s (yt sy) t (yt ty))
  refine ⟨x,hx,wt,?_⟩
  have all : Y.filter (G.Adj x) = Y := filter_true_of_mem fun a ha => (mem_filter.mp (ys ha)).2
  rw [all]
  exact three.ge

end Weighted151.P65


/- A saving for each blocked anchor. An unmatched active anchor has
two neighbours outside the rows counted in the exterior cover. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}


set_option maxHeartbeats 2800000 in
/-- Restricted neighbourhoods anticomplete to a free part can be
combined with it at no risk of a new clique. -/
lemma addAway67 {G : SimpleGraph (Fin n)} {S Y A : Finset (Fin n)} {y : Fin n}
    (cap : ∀ U, Free G U → U.card ≤ 13) (free : Free G S) (sub : A ⊆ S)
    (ext : ∀ z ∈ Y, z ∉ S ∧ G.Adj z y ∧ ∀ a ∈ A, ¬ G.Adj z a) :
    Y.card + A.card ≤ 13 := by
  have dis : Disjoint Y A :=
    disjoint_left.mpr (fun z hz za => (ext z hz).1 (sub za))
  rw [← card_union_of_disjoint dis]
  apply cap
  intro T ht inc
  by_cases int : T ⊆ S
  · exact free T ht int
  obtain ⟨z,hz,out⟩ := not_subset.mp int
  have zy := (mem_union.mp (inc hz)).resolve_right (fun za => out (sub za))
  apply starCap65 G y T ht
  intro w hw
  have wy := (mem_union.mp (inc hw)).resolve_right (fun wa =>
    (ext z zy).2.2 w wa (ht.1.1 hz hw (fun e => out (e.symm ▸ sub wa))))
  exact mem_filter.mpr ⟨mem_univ _,(ext w wy).2.1.symm⟩

set_option maxHeartbeats 2800000 in
/-- Deduct one exterior contact for each active unmatched anchor in C. -/
lemma coverPartners67 {G : SimpleGraph (Fin n)} {v s u : Fin n} {S D C : Finset (Fin n)}
    (cap : ∀ U, Free G U → U.card ≤ 13)
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s)
    (f : Fin n → Fin n) (inj : Set.InjOn f D)
    (rows : ∀ a ∈ D, Row62 G v S s a (f a)) :
    (∀ a ∈ C, Active G v a ∧ a ∉ D) →
    n + 10*D.card + C.card ≤ 159 ∧ (D.card = 9 → C.card = 2 → n ≤ 66) := by
  intro act
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have deg (y) := cap _ (starCap65 G y)
  let X := Sᶜ.erase v
  let B := (S \ D).erase s
  let K := fun a => X.filter fun x => G.Adj x a
  have matchS : D ⊆ S := ds.trans (filter_subset _ _)
  have sc : s ∈ S \ D :=
    mem_sdiff.mpr ⟨hs,fun h => (mem_filter.mp (ds h)).2.2.1 rfl⟩
  have bs : B ⊆ S := (erase_subset _ _).trans sdiff_subset
  have vo : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have away (a b : Fin n) (bX : b ∉ X) (ba : G.Adj b a) :
      (K a).card + 1 ≤ (univ.filter (G.Adj a)).card := by
    have inc : insert b (K a) ⊆ univ.filter (G.Adj a) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ba.symm⟩)
        (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩)
    have miss : b ∉ K a := fun h => bX (mem_filter.mp h).1
    simpa only [card_insert_of_notMem miss] using card_le_card inc
  have col (a) (ha : a ∈ S) : (K a).card + 1 ≤ (univ.filter (G.Adj a)).card :=
    away a v (notMem_erase _ _) (mem_filter.mp (star ▸ ha)).2
  have covers : X ⊆ (K s ∪ K u) ∪ B.biUnion K := by
    intro x hx
    by_cases xs : G.Adj x s
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,xs⟩))
    by_cases xu : G.Adj x u
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,xu⟩))
    apply mem_union_right
    by_contra miss
    apply exchange74 free stable (fun U h => (cap U h).trans_eq size.symm) hs pure um f inj rows
      x (mem_compl.mp (mem_of_mem_erase hx)) xs xu
    intro a ha xa
    by_contra ad
    have ab : a ∈ B :=
      mem_erase.mpr ⟨fun e => xs (e ▸ xa),mem_sdiff.mpr ⟨ha,ad⟩⟩
    exact miss (mem_biUnion.mpr ⟨a,ab,mem_filter.mpr ⟨hx,xa⟩⟩)
  let Y := fun a => K a \ B.biUnion K
  have info (a z) (hz : z ∈ Y a) :
      z ∉ S ∧ G.Adj z a ∧ ∀ t ∈ B, ¬ G.Adj z t := by
    obtain ⟨inK,miss⟩ := mem_sdiff.mp hz
    obtain ⟨zx,za⟩ := mem_filter.mp inK
    exact ⟨mem_compl.mp (mem_of_mem_erase zx),za,
      fun t ht zt => miss (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨zx,zt⟩⟩)⟩
  have left := addAway67 cap free bs (info s)
  have right : (Y u).card + (insert s B).card ≤ 13 := by
    apply addAway67 (y := u) cap free (insert_subset hs bs)
    intro z hz
    obtain ⟨out,zu,rest⟩ := info u z hz
    refine ⟨out,zu,?_⟩
    intro t ht zt
    rcases mem_insert.mp ht with rfl|tb
    · exact pure u ⟨us.symm,z,zt.symm,zu.symm⟩
    exact rest _ tb zt
  rw [card_insert_of_notMem (show s ∉ B from notMem_erase _ _)] at right
  have full : X ⊆ Y s ∪ Y u ∪ B.biUnion K := by
    intro z hz
    by_cases h : z ∈ B.biUnion K
    · exact mem_union_right _ h
    apply mem_union_left
    rcases mem_union.mp ((mem_union.mp (covers hz)).resolve_right h) with a|b
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨b,h⟩)
  have a := (card_le_card full).trans (card_union_le _ _)
  have c := card_union_le (Y s) (Y u)
  have cb' : C ⊆ B := by
    intro a ha
    obtain ⟨⟨va,z,vz,az⟩,ad⟩ := act a ha
    have ne : a ≠ s := by
      intro e
      subst a
      exact pure v ⟨va.symm,z,az,vz⟩
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨by rw [star]; exact mem_filter.mpr ⟨mem_univ _,va⟩,ad⟩⟩
  have tight (a) (ha : a ∈ C) : (K a).card + 2 ≤ 13 := by
    obtain ⟨⟨va,z,vz,az⟩,_⟩ := act a ha
    have zs : z ∈ S := by rw [star];exact mem_filter.mpr ⟨mem_univ _,vz⟩
    have zk : z ∉ K a :=
      fun h => mem_compl.mp (mem_of_mem_erase (mem_filter.mp h).1) zs
    have vk : v ∉ insert z (K a) := by
      intro h
      exact notMem_erase v Sᶜ (mem_filter.mp ((mem_insert.mp h).resolve_left vz.ne)).1
    have inc : insert v (insert z (K a)) ⊆ univ.filter (G.Adj a) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,va.symm⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,az⟩)
          (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩))
    simpa only [card_insert_of_notMem vk,card_insert_of_notMem zk] using
      (card_le_card inc).trans (deg a)
  have partialB (B : Finset (Fin n)) (cb' : C ⊆ B) (bs : B ⊆ S) : (B.biUnion K).card + C.card ≤ B.card * 12 := by
    have eq : C.card = ∑ i ∈ B, if i ∈ C then 1 else 0 := by
      rw [← sum_filter]
      have same : B.filter (· ∈ C) = C := by
        ext i
        exact mem_filter.trans ⟨And.right,fun h => ⟨cb' h,h⟩⟩
      simp [same]
    rw [eq]
    apply le_trans (Nat.add_le_add_right card_biUnion_le _)
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ B, 12 := by
        apply sum_le_sum
        intro i hi
        split
        · rename_i h
          have := tight i h
          omega
        have := (col i (bs hi)).trans (deg i)
        omega
      _ = _ := by simp
  have b := partialB B cb' bs
  have cx : X.card + 1 = n - S.card := by
    rw [show X = Sᶜ.erase v from rfl,card_erase_add_one vo,card_compl,Fintype.card_fin]
  have cb : B.card + 1 = S.card - D.card := by
    rw [show B = (S \ D).erase s from rfl,card_erase_add_one sc,card_sdiff_of_subset matchS]
  have := card_le_card matchS
  refine ⟨by omega,?_⟩
  intro d9 c2
  have missing : ¬ B ⊆ C := fun h => by
    have := card_le_card h
    omega
  obtain ⟨t,tb,tc⟩ := not_subset.mp missing
  let L := B.erase t
  have lc : L.card + 1 = B.card := card_erase_add_one tb
  have ls : L ⊆ S := (erase_subset _ _).trans bs
  have cl : C ⊆ L := fun z hz =>
    mem_erase.mpr ⟨fun e => tc (e ▸ hz),cb' hz⟩
  have subcap := partialB L cl ls
  let R := K t \ L.biUnion K
  have rcap : R.card + L.card ≤ 13 := by
    apply addAway67 (y := t) cap free ls
    intro z hz
    obtain ⟨inK,miss⟩ := mem_sdiff.mp hz
    obtain ⟨zx,zt⟩ := mem_filter.mp inK
    exact ⟨mem_compl.mp (mem_of_mem_erase zx),zt,
      fun w hw zw => miss (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨zx,zw⟩⟩)⟩
  have inc : B.biUnion K ⊆ R ∪ L.biUnion K := by
    intro z hz
    by_cases h : z ∈ L.biUnion K
    · exact mem_union_right _ h
    obtain ⟨w,wb,zw⟩ := mem_biUnion.mp hz
    have wt : w = t := by
      by_contra ne
      exact h (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨ne,wb⟩,zw⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨wt ▸ zw,h⟩)
  have rc := (card_le_card inc).trans (card_union_le _ _)
  omega

set_option maxHeartbeats 2800000 in
lemma spends67 {G : SimpleGraph (Fin n)} {v : Fin n} {S P : Finset (Fin n)}
    (hn : 67 ≤ n) (cap : ∀ U, Free G U → U.card ≤ 13)
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v))
    (s : Fin n) (hs : s ∈ S \ P) (pure : Pure G s) (good : Good G S s) :
    2 ≤ feeHigh 13 G v P s + (skipped62 G v S s).card := by
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have h := (mem_sdiff.mp hs).1
  obtain ⟨u,um,_⟩ := good
  obtain ⟨D,inc,lb,f,inj,rows⟩ := select61 G v S free stable
    (fun U a => (cap U a).trans_eq size.symm) s u h pure um
  obtain ⟨block,apart⟩ := (blocked_boundHigh G v S P star hp cap s hs).2
  have upper := coverPartners67 (C := blocked62 G v P s) cap star size h pure um inc f inj rows
    (by
      intro a ha
      have ap : a ∈ P := (mem_filter.mp ha).1
      rw [hp] at ap
      exact ⟨(mem_filter.mp ap).2,fun ad => disjoint_left.mp apart ha (inc ad)⟩)
  have ext := upper.2
  have deg := cap _ (starCap65 G s)
  unfold feeHigh
  omega

end Weighted151.P65

/- Excluding an impure neighbour under the relaxed budget of twelve. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical


set_option maxHeartbeats 2800000 in
private lemma counts {t l u B K E f c m w : ℕ}
    (size : l = 5) (less : t < l) (uc : u ≤ l) (tc : t ≤ u)
    (tall : 5 ≤ c) (cover : 5*(u-t) ≤ c)
    (allow : 2*(5-u) + (B+K) + E + f + c ≤ 13)
    (hard : 2*(5-u) + (B+K) + E + f + c ≤ 12 ∨ 6 ≤ c ∨ u=t)
    (skip : 2*m ≤ 3*E) (small : t ≤ 2 → m ≤ E)
    (high : 2*t ≤ w) (total : w ≤ f + m) :
    E < m ∧ B ≤ 1 ∧ (∀ a : ℕ, 2*(t-2) + a ≤ w → a + K + (l-u) ≤ 6) := by
  have lower : 3 ≤ t := by
    by_contra! low
    have := small (by omega)
    omega
  refine ⟨by omega,by omega,?_⟩
  intro a h
  omega

set_option maxHeartbeats 2800000 in
lemma pure13_structure {n b k : ℕ} (hk : k ≤ 13) (G : SimpleGraph (Fin n)) (b13 : b=13) (hn : 67 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        8 + k + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    ∀ s ∈ S \ P, ¬ Pure G s →
      k=13 ∧ Good G S s ∧ (univ.filter (Active G s)).card = 5 ∧
      (∑ x ∈ S \ P, (univ.filter (Active G x)).card) = 5 := by
  subst b
  let b : ℕ := 13
  let L := S \ P
  let U := L.filter (Good G S)
  let T := U.filter (Pure G)
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card
  let K := (P.filter fun a => Q G S a = ∅).card
  let f := feeHigh b G v P
  let c := fun s => (univ.filter (Active G s)).card
  have allow := budgetAgain (k := k) G (by omega) cap v S P star hp size q money
  change 2*(b-8-U.card) + (B + K) + E + (∑ s ∈ L, f s) + (∑ s ∈ L, c s) ≤ k at allow
  have ul : U ⊆ L := filter_subset _ _
  have tu : T ⊆ U := filter_subset _ _
  have tl := tu.trans ul
  have ts : T ⊆ S := tl.trans sdiff_subset
  have ps : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have deg (x) := cap _ (starCap65 G x)
  have lc : L.card + P.card = S.card := card_sdiff_add_card_eq_card ps
  have uc := card_le_card ul
  have tc := card_le_card tu
  have cover : 5*(U.card-T.card) ≤ ∑ s ∈ L, c s := by
    rw [← card_sdiff_of_subset tu,mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show U \ T ⊆ L from sdiff_subset.trans ul))
    apply sum_le_sum
    intro s h
    obtain ⟨su,st⟩ := mem_sdiff.mp h
    refine (pos s).resolve_left fun h0 => st (mem_filter.mpr ⟨su,?_⟩)
    intro y sy
    exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,sy⟩⟩).ne' h0
  intro y yl impure
  have cy : 5 ≤ c y := by
    refine (pos y).resolve_left ?_
    intro zero
    apply impure
    intro z yz
    exact (card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,yz⟩⟩).ne' zero
  have tall := cy.trans (single_le_sum (s := L) (f := c) (fun _ _ => Nat.zero_le _) yl)
  have pure (s) (st : s ∈ T) : Pure G s := (mem_filter.mp st).2
  have good (s) (st : s ∈ T) : Good G S s := (mem_filter.mp (tu st)).2
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have span := spanEdge G v S P T size star hp cap deg tl good pure
  let g := fun s => f s + (skipped62 G v S s).card
  have charge (s) (st : s ∈ T) : 2 ≤ g s :=
    spends67 hn cap star size hp s (tl st) (pure s st) (good s st)
  have all (Y) (yt : Y ⊆ T) : 2*Y.card ≤ ∑ s ∈ Y, g s := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => charge x (yt hx)
  have high := all T (Subset.refl _)
  obtain ⟨small,skip,_⟩ := skip62 G v S T ts pure
  let m := ∑ s ∈ T, (skipped62 G v S s).card
  change T.card ≤ 2 → m ≤ E at small
  change 2*m ≤ 3*E at skip
  have total : (∑ s ∈ T, g s) ≤ (∑ s ∈ L, f s) + m := by
    unfold g
    rw [sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum_of_subset tl) _
  have less : T.card < L.card := by
    by_contra! h
    exact impure (pure y ((eq_of_subset_of_card_le tl h).symm ▸ yl))
  have five : L.card = 5 := by omega
  by_contra failed
  have hard : k ≤ 12 ∨ 6 ≤ ∑ s ∈ L, c s ∨ U.card = T.card := by
    by_contra! soft
    have exactc : (∑ s ∈ L, c s) = 5 := by omega
    have up := single_le_sum (s := L) (f := c) (fun _ _ => Nat.zero_le _) yl
    have yg : Good G S y := by
      by_contra bad
      have out : y ∉ U \ T := fun h => bad (mem_filter.mp (mem_sdiff.mp h).1).2
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U \ T).card by
        rw [card_sdiff_of_subset tu]; exact Nat.sub_pos_of_lt (lt_of_le_of_ne tc (Ne.symm soft.2.2)))
      obtain ⟨au,nt⟩ := mem_sdiff.mp ha
      have ne : y ≠ a := fun h => out (h.symm ▸ ha)
      have hi : 5 ≤ c a := by
        refine (pos a).resolve_left fun h0 => nt (mem_filter.mpr ⟨au,?_⟩)
        intro w aw
        exact (card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,aw⟩⟩).ne' h0
      have pair : ({y,a} : Finset (Fin n)) ⊆ L := insert_subset yl (singleton_subset_iff.mpr (ul au))
      have h := sum_le_sum_of_subset pair (f := c)
      rw [sum_pair ne] at h
      omega
    exact failed ⟨by omega,yg,show c y = 5 by omega,exactc⟩
  obtain ⟨many,one,cost⟩ := counts five less uc tc tall cover (allow.trans hk)
    (hard.imp_left (fun h => allow.trans h)) skip small high total
  have save : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (∃ u, Private G S s u) ∨ (∃ w, Private G S t w) := by
    intro s st t tt ne
    by_contra! neither
    have sub : ({s,t} : Finset (Fin n)) ⊆ L.filter (fun a => Good G S a ∧ ¬ ∃ u, Private G S a u) :=
      insert_subset (mem_filter.mpr ⟨tl st,good s st,not_exists.mpr neither.1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨tl tt,good t tt,not_exists.mpr neither.2⟩))
    have : 2 ≤ B := (card_pair ne).ge.trans (card_le_card sub)
    omega
  have common (s) (st : s ∈ T) (t) (tt : t ∈ T) (ne : s ≠ t) :
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
    have pair : ({s,t} : Finset (Fin n)) ⊆ T :=
      insert_subset st (singleton_subset_iff.mpr tt)
    have rest := all _ (show T \ {s,t} ⊆ T from sdiff_subset)
    rw [card_sdiff_of_subset pair,card_pair ne] at rest
    have paid := sum_sdiff pair (f := g)
    rw [sum_pair ne] at paid
    have enough := cost (g s + g t) ((Nat.add_le_add_right rest _).trans_eq paid)
    by_contra none
    have sub : partners62 G v S s ∩ partners62 G v S t ⊆
        (P.filter fun a => Q G S a = ∅) ∪ (L \ U) := by
      intro a ha
      obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have empty : Q G S a = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
      by_cases ap : a ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp sa).1,ap⟩,?_⟩)
      intro au
      obtain ⟨x,xa,_⟩ := (mem_filter.mp au).2
      exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩
    have both := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset ul] at both
    have subS (a) : partners62 G v S a ⊆ S := filter_subset _ _
    have either := card_le_card (union_subset (subS s) (subS t))
    have cnt := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
    have left : 10 ≤ (partners62 G v S s).card + g s := by
      unfold g
      rw [← Nat.add_assoc]
      exact (span s st).1
    have right : 10 ≤ (partners62 G v S t).card + g t := by
      unfold g
      rw [← Nat.add_assoc]
      exact (span t tt).1
    omega
  obtain ⟨x,hx,wt,touch⟩ := (skip62 G v S T ts pure).2.2 many
  obtain ⟨Y,ys,three⟩ := Finset.exists_subset_card_eq touch
  have yt := ys.trans (filter_subset _ _)
  apply tripleWithOne74 G v S Y (yt.trans ts) three
    (fun s sy => pure s (yt sy)) (fun s sy => good s (yt sy))
    (fun s sy t ty => save s (yt sy) t (yt ty)) free stable
    (fun A h => (cap A h).trans_eq size.symm) (fun s sy t ty => common s (yt sy) t (yt ty))
  refine ⟨x,hx,wt,?_⟩
  have full : Y.filter (G.Adj x) = Y := filter_true_of_mem fun a ha => (mem_filter.mp (ys ha)).2
  rw [full]
  exact three.ge

set_option maxHeartbeats 2800000 in
lemma pure12 {n b : ℕ} (G : SimpleGraph (Fin n)) (b13 : b=13) (hn : 67 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        20 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    ∀ s ∈ S \ P, Pure G s := by
  intro s hs
  by_contra imp
  have impossible := (pure13_structure (k := 12) (by decide) G b13 hn cap pos v S P star hp size q money s hs imp).1
  contradiction

end Weighted151.P65

/-
At order 73, a local four-unit saving forces more than half of the
nonisolated vertices in the minimal obstruction to have degree eight.
-/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

def load151 (q d a : ℕ) : ℕ :=
  3*q + q * min 9 a + 14*(13-d) + (if q<a then 6 else 0)

set_option maxHeartbeats 2800000 in
private lemma score_num {n k h q d a U L : ℕ}
    (kh : k+h=13) (dk : d ≤ k) (qh : 8 ≤ q)
    (ineq : U + 4*n + 2*q + q*min 9 a + 2*d + 2*13*q + (if k=13 then q else 0) + (if q<a then 6 else 0) ≤
      L + 2*(h+1)*k + 4*k + 2*13*k + 4 + 2*q*d) :
    U + (4*n + load151 q d a) ≤ L + 394 := by
  have rhs : 2*(h+1)*k + 4*k + 2*13*k + (2*(h*h) + 6*h) = 2*13*13 + 6*13 := by
    nlinarith only [congrArg (fun t : ℕ => t*t) kh,kh]
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ 13 by omega)
  have penalty : 2*13 + 2*q*d + 14*δ ≤ 2*d + 2*13*q := by
    nlinarith only [Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd]
  unfold load151
  by_cases full : k=13
  · rw [if_pos full] at ineq
    omega
  have extra : 2*13 + 2*q*d + 14*δ + q ≤ 2*d + 2*13*q + 8 := by
    have nonnegative : 1 ≤ δ := by omega
    nlinarith only [mul_le_mul_of_nonneg_right nonnegative (Nat.zero_le q), Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd, qh, mul_le_mul nonnegative qh (by decide) (Nat.zero_le _), Nat.sub_add_cancel nonnegative, Nat.mul_le_mul_left (δ-1) qh, congrArg (fun t : ℕ => t*q) (Nat.sub_add_cancel nonnegative)]
  rw [if_neg full] at ineq
  have : 1 ≤ h*h := Nat.mul_pos (by omega) (by omega)
  omega

set_option maxHeartbeats 2800000 in
private lemma score_all {n : ℕ} (G J : SimpleGraph (Fin n))
    (positive : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ 13)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card)
 :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r + (4*n + load151 q (univ.filter (G.Adj v)).card (univ.filter (Active G v)).card) ≤ L + t + 394 := by
  let b := 13
  change ∀ x, (univ.filter (G.Adj x)).card ≤ b at deg
  change ∀ T, Free G T → T.card ≤ b at cap
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  let t := ∑ x ∈ P, charge G N x
  let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  have Rbound : R + A.card ≤ (∑ x ∈ S, g x) + P.card := by
    have core : R ≤ ∑ x ∈ P, g x := sum_le_sum fun _ _ => le_rfl
    have extra : (A \ P).card ≤ ∑ x ∈ S \ P, g x := by
      calc
        (A \ P).card = ∑ _x ∈ A \ P, 1 := by simp
        _ ≤ ∑ x ∈ A \ P, g x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          exact le_min (by decide) (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩)
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff (ofA.trans NS) (Subset.refl _))
    have split : (∑ x ∈ S \ P, g x) + (∑ x ∈ P, g x) = ∑ x ∈ S, g x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have paid : r ≤ 2 * ∑ y ∈ N \ P, (b - d y) := by
    have bound := traffic_general G J sub cap act v
    rw [← hp] at bound
    exact bound
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + r ≤ 2*D + 2*b*S.card := by
    have paidS : r ≤ 2 * ∑ y ∈ S \ P, (b - d y) :=
      paid.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (sdiff_subset_sdiff NS (Subset.refl P))))
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M ≤ ∑ x ∈ N, i x := by
    calc
      _ ≤ ∑ x ∈ P, i x := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PN
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost : (∑ x ∈ Sᶜ, (4 - weight G S x)) + (if S.card=b then P.card else 0) ≤
      2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) + t := by
    split
    · rename_i sz
      have paid' : (∑ x ∈ P, charge G S x) ≤ t := by
        refine sum_le_sum fun x _ => ?_
        unfold charge
        split
        · rename_i wit
          obtain ⟨y,yo,xy,lone,only⟩ := wit
          rw [if_pos ⟨y,fun m => yo (NS m),xy,lone,fun z m => only z (NS m)⟩]
        exact Nat.zero_le _
      have saved := save G S P fr (stableCap65 cap sz) PS
      have zero : h=0 := by unfold h; omega
      rw [zero]
      omega
    · have pay := universal_slack G S h fr maximal (fun T f => by
        have := cap T f
        unfold h
        omega)
      change (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) at pay
      omega
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  have rise' (ha : P.card < A.card) : R + A.card + 4 ≤ (∑ x ∈ S, g x) + P.card := by
    have extra : (A \ P).card * 5 ≤ ∑ x ∈ S \ P, g x := by
      calc
        _ = ∑ _x ∈ A \ P, 5 := by simp
        _ ≤ ∑ x ∈ A \ P, g x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          have pos : 0 < p x := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,y,xy,vy⟩⟩
          exact le_min (by decide) ((positive x).resolve_left pos.ne')
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff (ofA.trans NS) (Subset.refl P))
    have split : (∑ x ∈ S \ P, g x) + R = ∑ x ∈ S, g x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have bonus (ha : P.card < A.card) : M + 2 ≤ ∑ x ∈ N, i x := by
    let j := fun x => (N.filter (G.Adj x)).card
    have base : M ≤ ∑ x ∈ P, j x := by
      refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PN (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
    obtain ⟨x,xa,xp⟩ := not_subset.mp
      (show ¬ A ⊆ P from fun h => ha.not_ge (card_le_card h))
    obtain ⟨_,y,vy,xy⟩ := (mem_filter.mp xa).2
    have pos : 0 < j x := card_pos.mpr ⟨y,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,vy⟩,xy⟩⟩
    have lo := single_le_sum (s := N \ P) (f := j)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ofA xa,xp⟩)
    have eq : (∑ x ∈ N \ P, j x) + (∑ x ∈ P, j x) = ∑ x ∈ N, j x := sum_sdiff PN
    have high : (∑ x ∈ N, j x) ≤ ∑ x ∈ N, i x := by
      exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ NS)
    obtain ⟨l,hl⟩ := Assignment61.link_even61 J P
    obtain ⟨r',hr⟩ := Assignment61.link_even61 G N
    change M = 2*l at hl
    change (∑ x ∈ N, j x) = 2*r' at hr
    omega
  apply score_num total (card_le_card NS) hq
  change M + 2*P.card*N.card + R + r + 4*n + 2*P.card + P.card*min 9 A.card + 2*N.card + 2*b*P.card + (if S.card=b then P.card else 0) + (if P.card<A.card then 6 else 0) ≤
      3*P.card + 2*D + P.card*min 9 A.card + t + 2*(h+1)*S.card + 4*S.card + 2*b*S.card + 4 + 2*P.card*N.card
  by_cases ha : P.card < A.card
  · rw [if_pos ha]
    have := rise' ha
    have := bonus ha
    omega
  rw [if_neg ha]
  omega

def Saved {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ J : SimpleGraph (Fin n), J ≤ G →
  (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) →
  ∀ v, (univ.filter (J.Adj v)).card = 8 →
    (univ.filter (Weighted151.Active G v)).card = 8 →
    (univ.filter (G.Adj v)).card = 13 →
      let P := univ.filter (J.Adj v)
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Weighted151.Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r ≤ L + t + 4

open Assignment61
end Weighted151.P65.Strong73b

/-
Retain the difference between the number of triangles and the number
of edges, as well as unused degree costs, at order 73.
-/

namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical
open Assignment61
def Surplus {n : ℕ} (G J : SimpleGraph (Fin n)) : Prop :=
  let q := fun x => (univ.filter (J.Adj x)).card
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  let E := B.filter fun x => q x = 8
  let H := B.filter fun x => 9 ≤ q x
  let C := B.filter fun x => q x = 8 ∧ p x = 8 ∧ d x = 13
  let loss := fun x => (if 9 ≤ q x ∧ q x < p x then 6 else 0) +
    14*(if p x = 8 then 12 - d x else 13 - d x)
  let cost := 6*((J.cliqueFinset 3).card - J.edgeFinset.card) + ∑ x ∈ B, loss x
  let good := fun L : SimpleGraph (Fin n) =>
    ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ x ∈ B, 8 ≤ q x) ∧
  (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧
  B.Nonempty ∧
  (6 * B.card + 12 * (∑ x ∈ B, (q x - 9)) + cost ≤ 10 * E.card) ∧
  (6 * H.card + 12 * (∑ x ∈ B, (q x - 9)) + cost ≤ 4 * C.card)

set_option maxHeartbeats 2800000 in
theorem surplus_of_no_hit {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : n=73) (saved : Saved G)
    (positive : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (cap : ∀ T, Free G T → T.card ≤ 13)
    (nh : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ J : SimpleGraph (Fin n), Surplus G J := by
  obtain ⟨J,sub,fail,least,hall,two,many⟩ := Order61.step1 n G nh
  have act (v x) (vx : J.Adj v x) : ∃ z, J.Adj v z ∧ J.Adj x z := by
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two v x vx))
    exact ⟨z,(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  let excess := 6*((J.cliqueFinset 3).card - J.edgeFinset.card)
  have enough : (∑ v, 3 * q v) + excess ≤ ∑ v, M v := by
    have z := SignedCore151.count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    unfold excess
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let t := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
  let r := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
  have tr : ∑ v, t v = ∑ v, r v := by
    unfold t r N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
  let a := fun v => 3*q v + 2*D v + q v*g v + t v
  let up := fun v => M v + 2*q v*d v + R v + r v
  have all : (∑ v, a v) + excess ≤ ∑ v, up v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a up
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr,tr]
    rw [← mul_sum] at enough
    omega

  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  have big (x) (m : x ∈ B) : 8 ≤ q x := (many x (card_pos.mp (mem_filter.mp m).2)).1
  have deg (x) := cap _ (starCap65 G x)
  have nonempty : B.Nonempty := by
    by_contra empty
    apply fail
    refine ⟨⊥,bot_le,?_,?_⟩
    · intro t ht
      obtain ⟨x,y,z,xy,_⟩ := is3Clique_iff.mp ht
      exact xy
    intro t ht cl
    obtain ⟨x,y,xt,yt,ne⟩ := one_lt_card_iff.mp ht.2
    have xy : J.Adj x y := cl xt yt ne
    exact (empty ⟨x,mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩⟩⟩⟩).elim
  refine ⟨J,sub,fail,least,hall,big,act,nonempty,?_⟩
  let E := B.filter fun x => q x = 8
  let H := B.filter fun x => 9 ≤ q x
  let C := B.filter fun x => q x = 8 ∧ p x = 8 ∧ d x = 13
  let loss := fun x => (if 9 ≤ q x ∧ q x < p x then 6 else 0) +
    14*(if p x = 8 then 12 - d x else 13 - d x)
  let cost := excess + ∑ x ∈ B, loss x
  have bd : (∑ x ∈ B, (up x + (if 9 ≤ q x then 6 else 0) + 12 * (q x - 9) + loss x)) ≤
      ∑ x ∈ B, (a x + (if q x = 8 ∧ p x = 8 ∧ d x = 13 then 4 else 0)) := by
    refine sum_le_sum fun x hx => ?_
    have qx := big x hx
    have px : q x ≤ p x := by
      refine card_le_card fun y hy => ?_
      have e := (mem_filter.mp hy).2
      obtain ⟨z,e1,e2⟩ := act x y e
      exact mem_filter.mpr ⟨mem_univ _,sub e,z,sub e1,sub e2⟩
    have h := score_all G J positive sub cap deg act x (N x) rfl qx
    change up x + (4*n + load151 (q x) (d x) (p x)) ≤ a x + 394 at h
    unfold load151 at h
    unfold loss
    have dx : d x ≤ 13 := deg x
    by_cases high : 9 ≤ p x
    · rw [min_eq_left high] at h
      split_ifs at h ⊢ <;> omega
    have qp : q x = 8 := by omega
    have pp : p x = 8 := by omega
    by_cases full : d x = 13
    · have best : up x ≤ a x + 4 := saved J sub act x qp pp full
      split_ifs <;> omega
    rw [min_eq_right (by omega),pp] at h
    split_ifs at h ⊢ <;> omega
  have comp : (∑ v ∈ B, a v) + excess ≤ ∑ v ∈ B, up v := by
    apply le_trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) excess)
    apply all.trans
    apply le_of_eq
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ vo
    have h : (N v) = ∅ := not_nonempty_iff_eq_empty.mp (fun m => vo (mem_filter.mpr ⟨mem_univ _,card_pos.mpr m⟩))
    simp [up,M,q,R,r,h]
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at bd
  have hc : C.card ≤ E.card :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have he : H.card + E.card = B.card := by
    have same : B.filter (fun x => ¬ 9 ≤ q x) = E :=
      filter_congr fun x m => by have := big x m; omega
    rw [← same]
    exact card_filter_add_card_filter_not (s := B) (fun x => 9 ≤ q x)
  change (∑ x ∈ B, up x) + H.card * 6 + (∑ x ∈ B, 12 * (q x - 9)) + (∑ x ∈ B, loss x) ≤
      (∑ x ∈ B, a x) + C.card * 4 at bd
  rw [← mul_sum] at bd
  change (6 * B.card + 12 * (∑ x ∈ B, (q x - 9)) + cost ≤ 10 * E.card) ∧
         (6 * H.card + 12 * (∑ x ∈ B, (q x - 9)) + cost ≤ 4 * C.card)
  unfold cost
  omega

end Weighted151.P65.Strong73b

/- Edge-count restriction for the order 73 obstruction. -/

namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
theorem sparse {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73) (h : Surplus G J) :
  let q := fun x => (univ.filter (J.Adj x)).card
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  let loss := fun x => (if 9 ≤ q x ∧ q x < p x then 6 else 0) +
    14*(if p x = 8 then 12 - d x else 13 - d x)
  let cost := 6*((J.cliqueFinset 3).card - J.edgeFinset.card) + ∑ x ∈ B, loss x
  20*J.edgeFinset.card + 2*(∑ x ∈ B, (q x - 9)) + cost ≤ 84*B.card ∧ J.edgeFinset.card ≤ 306 := by
  intro q d p B loss cost
  obtain ⟨_,_,_,_,big,_,_,budget,_⟩ := h
  change 6 * B.card + 12 * (∑ x ∈ B, (q x - 9)) + cost ≤ 10 * (B.filter fun x => q x = 8).card at budget
  have size : B.card ≤ 73 := by
    have m := card_le_univ B
    rw [Fintype.card_fin] at m
    omega
  have sum : (∑ x ∈ B, q x) = 2*J.edgeFinset.card := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (by
      intro x _ hx
      exact Nat.eq_zero_of_not_pos fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))]
    rw [← J.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun x _ => ?_
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext y
    simp
  have link : (∑ x ∈ B, (q x + if q x = 8 then 1 else 0)) =
      ∑ x ∈ B, (9 + (q x - 9)) := by
    refine sum_congr rfl fun x hx => ?_
    have qq : 8 ≤ q x := big x hx
    split <;> omega
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at link
  omega

end Weighted151.P65.Strong73b

/- Bounds on local surplus and degree counts at order 73. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

set_option maxHeartbeats 2800000 in
lemma tightSave {n b k : ℕ} (G J : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = b)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (pj : P = univ.filter (J.Adj v)) (sub : J ≤ G) (free : Free G S)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (near : 2*b*b + 4*b ≤ 4*n + 85 + k)
    (score :
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
        L + t + 5 ≤ U + r) :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        4 + k + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y) := by
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, min 9 (p x)
  have PS : P ⊆ S := by
    rw [pj,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have core : R ≤ ∑ x ∈ P, p x := sum_le_sum fun _ _ => min_le_right _ _
  have psplit : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
  let loss := ∑ y ∈ S \ P, (b - d y)
  have Dbound : (∑ x ∈ S, d x) + 8 * b + loss = D + b*b := by
    have others : (∑ x ∈ S \ P, d x) + loss = (S \ P).card * b := by
      unfold loss
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
        _ = _ := by simp
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have cards := card_sdiff_add_card_eq_card PS
    rw [size,q] at cards
    have scaled := congrArg (fun m => m * b) cards
    change ((S \ P).card + 8) * b = b*b at scaled
    rw [Nat.add_mul] at scaled
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have wv : weight G S v = 2*b - 8 := by
    unfold weight
    have one : S.filter (G.Adj v) = S := by
      rw [star]
      exact filter_true_of_mem fun _ h => (mem_filter.mp h).2
    have two : S.filter (Active G v) = P := by
      ext y
      refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨PS h,?_⟩⟩
      · rw [hp]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      rw [hp] at h
      exact (mem_filter.mp h).2
    rw [one,two,size,q]
  have weighted := weighted_exact65 G S free
  rw [← sum_erase_add _ _ out,wv,size] at weighted
  change 3*P.card + 2*D + P.card*min 9 (univ.filter (Active G v)).card +
      (∑ x ∈ P, charge G (univ.filter (G.Adj v)) x) + 5 ≤
    M + 2*P.card*(univ.filter (G.Adj v)).card + R +
      ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v at score
  rw [← hp,← star,q,size,show min 9 (8 : ℕ) = 8 from rfl] at score
  rw [Nat.mul_assoc] at near
  unfold p at psplit core
  unfold loss d at Dbound
  omega


set_option maxHeartbeats 2800000 in
lemma purityAt73 {n b : ℕ} (G : SimpleGraph (Fin n)) (b13 : b=13) (hn : 67 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        17 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    ∀ s ∈ S \ P, Pure G s := by
  let L := S \ P
  let U := L.filter (Good G S)
  let T := U.filter (Pure G)
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card
  let K := (P.filter fun a => Q G S a = ∅).card
  let f := feeHigh b G v P
  let c := fun s => (univ.filter (Active G s)).card
  obtain ⟨allow,_⟩ := budget74 G (by omega) cap v S P star hp size q money
  change 2*(b-8-U.card) + (B + K) + E + (∑ s ∈ L, f s) + (∑ s ∈ L, c s) ≤ 9 at allow
  have ul : U ⊆ L := filter_subset _ _
  have tu : T ⊆ U := filter_subset _ _
  have tl := tu.trans ul
  have ts : T ⊆ S := tl.trans sdiff_subset
  have ps : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have deg (x) := cap _ (starCap65 G x)
  have lc : L.card + P.card = S.card := card_sdiff_add_card_eq_card ps
  have uc := card_le_card ul
  have tc := card_le_card tu
  have cover : 5*(U.card-T.card) ≤ ∑ s ∈ L, c s := by
    rw [← card_sdiff_of_subset tu,mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show U \ T ⊆ L from sdiff_subset.trans ul))
    apply sum_le_sum
    intro s h
    obtain ⟨su,st⟩ := mem_sdiff.mp h
    refine (pos s).resolve_left fun h0 => st (mem_filter.mpr ⟨su,?_⟩)
    intro y sy
    exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,sy⟩⟩).ne' h0
  intro y yl
  by_contra impure
  have cy : 5 ≤ c y := by
    refine (pos y).resolve_left ?_
    intro zero
    apply impure
    intro z yz
    exact (card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,yz⟩⟩).ne' zero
  have tall := cy.trans (single_le_sum (s := L) (f := c) (fun _ _ => Nat.zero_le _) yl)
  have bound : 2*(b-8-T.card) + B + K + E + (∑ s ∈ L, f s) ≤ 6 := by omega
  have pure (s) (st : s ∈ T) : Pure G s := (mem_filter.mp st).2
  have good (s) (st : s ∈ T) : Good G S s := (mem_filter.mp (tu st)).2
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have span := spanEdge G v S P T size star hp cap deg tl good pure
  obtain ⟨common,apart⟩ := commonEdge G v S P T (by omega) size ps q free stable cap tl good pure f
    (show 2*(b-8-T.card) + K + E + (∑ s ∈ L, f s) ≤ 6 by omega) (fun s st => (span s st).1)
  have lower (s) (st : s ∈ T) :
      T.card + (b - (univ.filter (G.Adj s)).card) ≤ 2 + f s + (skipped62 G v S s).card :=
    (span s st).2.2 (apart s st)
  have priv (zero : B = 0) (s) (hs : s ∈ T) : ∃ u, Private G S s u := by
    by_contra absent
    have yes : 0 < B := card_pos.mpr ⟨s,mem_filter.mpr ⟨tl hs,good s hs,absent⟩⟩
    omega
  have total := sum_le_sum (s := T) (fun s st =>
    show T.card ≤ 2 + f s + (skipped62 G v S s).card from
      (Nat.le_add_right _ _).trans (lower s st))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have spent := sum_le_sum_of_subset tl (f := f)
  obtain ⟨_,skip,exception⟩ := skip62 G v S T ts pure
  let m := ∑ s ∈ T, (skipped62 G v S s).card
  change 2*m ≤ 3*E at skip
  change T.card * T.card ≤ T.card * 2 + (∑ s ∈ T, f s) + m at total
  have two : T.card = 2 := by
    rcases cases74 b13 bound spent skip total with ok | ⟨three,empty,more⟩
    · exact ok
    exact (three62 G v S T star ts three pure (priv empty) free stable
      (fun _ h => (cap _ h).trans_eq size.symm) common (exception more)).elim
  obtain ⟨uc3,eb,ek,ee,ef,ea,em⟩ := zero74 b13 two allow cover tall bound skip
  clear spent skip total allow bound cover
  have zero (a) (h : a ∈ L) : feeHigh b G v P a = 0 := by
    change f a = 0
    have := single_le_sum (s := L) (f := f) (fun _ _ => Nat.zero_le _) h
    omega
  have sk (s) (st : s ∈ T) : (skipped62 G v S s).card = 0 := by
    have yes : (skipped62 G v S s).card ≤ m := single_le_sum
      (s := T) (f := fun s => (skipped62 G v S s).card) (fun _ _ => Nat.zero_le _) st
    omega
  obtain ⟨s,st⟩ := card_pos.mp (by omega : 0 < T.card)
  subst b
  have spend := spends67 hn cap star size hp s (tl st) (pure s st) (good s st)
  rw [zero s (tl st),sk s st] at spend
  omega

set_option maxHeartbeats 2800000 in
theorem finishApart67 (G : SimpleGraph (Fin n))
    (hn : 67 ≤ n) (cap : ∀ U, Free G U → U.card ≤ 13)
    (v : Fin n) (S P T : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 13)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (eq : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)
    (budget : ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card +
      (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) +
      (∑ s ∈ S \ P, feeHigh 13 G v P s) < 2*T.card)
    (apart : ∀ s ∈ T, ∀ t ∈ T, ¬ Partner62 G v S s t) : False := by
  have free : Free G S := by rw [star]; exact starCap65 G v
  have stable := stableCap65 cap size
  have tl : T ⊆ S \ P := eq ▸ filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have five := card_le_card tl
  rw [card_sdiff_of_subset sub,size,q] at five
  have full (a) (ha : a ∈ T) : Good G S a := (mem_filter.mp (eq ▸ ha)).2
  have clean (a) (ha : a ∈ T) := pure a (tl ha)
  have vc := overlap74 G cap v S P T star size hp q eq pure (by omega) apart
  have big (U) (ut : U ⊆ T) :
      2*U.card ≤ (∑ s ∈ S \ P, feeHigh 13 G v P s) +
      (∑ s ∈ U, (skipped62 G v S s).card) := by
    apply le_trans _ (Nat.add_le_add
      (sum_le_sum_of_subset (ut.trans tl) (f := feeHigh 13 G v P)) (le_refl _))
    rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun s su =>
      spends67 hn cap star size hp s (tl (ut su)) (clean s (ut su)) (full s (ut su))
  have charge := big T (Subset.refl _)
  have skip := (skip62 G v S T ts clean).2.1
  obtain ⟨U,ut,count,pv⟩ := discard74 G S P T eq (by omega)
  have high := big U ut
  have us := ut.trans ts
  obtain ⟨x,hx,wt,touch⟩ := (skip62 G v S U us (fun s su => clean s (ut su))).2.2 (by omega)
  obtain ⟨Y,ys,three⟩ := Finset.exists_subset_card_eq touch
  have yu : Y ⊆ U := ys.trans (filter_subset _ _)
  have yt := yu.trans ut
  apply tripleWithOne74 G v S Y (yt.trans ts) three
    (fun s sy => clean s (yt sy)) (fun s sy => full s (yt sy))
    (fun s sy t ty => pv s (yu sy) t (yu ty)) free stable
    (fun A h => (cap A h).trans_eq size.symm) (fun s sy t ty => vc s (yt sy) t (yt ty))
  refine ⟨x,hx,wt,?_⟩
  have all : Y.filter (G.Adj x) = Y := filter_true_of_mem fun a ha => (mem_filter.mp (ys ha)).2
  rw [all]
  exact three.ge


set_option maxHeartbeats 2800000 in
theorem saved73 (G : SimpleGraph (Fin n)) (hn : n=73) (cap : ∀ T, Free G T → T.card ≤ 13)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card) :
    Strong73b.Saved G := by
  intro J sub act v q pa size P qq D M R L U t r
  by_contra! score
  let S := univ.filter (G.Adj v)
  have sq : S.card = 13 := size
  have pq : P.card = 8 := q
  have hp : P = univ.filter (Active G v) := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    have vx := (mem_filter.mp hx).2
    obtain ⟨z,vz,xz⟩ := act v x vx
    exact mem_filter.mpr ⟨mem_univ _,sub vx,z,sub vz,sub xz⟩
  have money := tightSave (b:=13) (k:=13) G J v S P rfl sq hp pq rfl sub
    (starCap65 G v) (fun x => cap _ (starCap65 G x)) (by omega)
    (show L + t + 5 ≤ U + r by omega)
  have pure := purityAt73 G rfl (by omega) cap pos v S P rfl hp sq pq money
  have big := budgetAgain (k:=9) G (by decide) cap v S P rfl hp sq pq money
  let T := (S \ P).filter (Good G S)
  have ps : P ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have lc : (S \ P).card = 5 := by rw [card_sdiff_of_subset ps,sq,pq]
  have tc := card_le_card (filter_subset (Good G S) (S \ P))
  have setup : Setup74 G v S P T := by
    refine ⟨rfl,hp,cap,sq,pq,pure,rfl,?_⟩
    dsimp only at big
    unfold T
    omega
  exact finishApart67 G (by omega) cap v S P T rfl sq hp pq rfl pure setup.budget setup.apart

end Weighted151.P65

/- The total capacity outside the active set at order 73. -/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
theorem cutSum {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13) (h : Surplus G J) :
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let z := fun x => (Bᶜ.filter (G.Adj x)).card
  11 * B.card + 6 * (∑ x ∈ B, (q x - 8)) + 6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    3*(∑ x ∈ B, z x) → B.card ≤ 56 ∧ J.edgeFinset.card ≤ 228 := by
  intro q B z lower
  have inc : (∑ x ∈ B, z x) = ∑ y ∈ Bᶜ, (B.filter (G.Adj y)).card := by
    unfold z
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      sum_congr rfl fun y _ => by simp only [G.adj_comm y x]
  have out : (∑ x ∈ B, z x) ≤ Bᶜ.card * 13 := by
    rw [inc]
    calc
      _ ≤ ∑ _y ∈ Bᶜ, 13 := sum_le_sum fun y _ =>
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans (deg y)
      _ = _ := by simp
  rw [card_compl,Fintype.card_fin] at out
  have size : B.card ≤ 73 := by
    have m := card_le_univ B
    rw [Fintype.card_fin] at m
    omega
  have bound := (sparse G J hn h).1
  have upper : 20 * J.edgeFinset.card ≤ 84 * B.card :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) bound
  obtain ⟨_,_,_,_,big,_,_,_,_⟩ := h
  have sum : (∑ x ∈ B, q x) = 2*J.edgeFinset.card := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (by
      intro x _ hx
      exact Nat.eq_zero_of_not_pos fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))]
    rw [← J.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun x _ => ?_
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext y
    simp
  have link : (∑ x ∈ B, q x) = ∑ x ∈ B, (8 + (q x - 8)) :=
    sum_congr rfl fun x hx => (Nat.add_sub_of_le (big x hx)).symm
  rw [sum, sum_add_distrib, sum_const, smul_eq_mul] at link
  omega

end Weighted151.P65.Strong73b

/- A degree bound on a cut with exterior of bounded independence number. -/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- In any vertex set the vertices with no earlier neighbour and those with
no later neighbour form two independent sets. Each vertex outside one of
these sets spends a corresponding unit of its degree on the same side. -/
theorem exteriorCap {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ S, Free G S → S.card ≤ 13) (B : Finset (Fin n)) :
    (∑ x ∈ B, (Bᶜ.filter (G.Adj x)).card) ≤ 11 * Bᶜ.card + 26 := by
  let P := fun x => ∀ y ∈ Bᶜ, G.Adj x y → x < y
  let Q := fun x => ∀ y ∈ Bᶜ, G.Adj x y → y < x
  have lo : (Bᶜ.filter P).card ≤ 13 := by
    apply cap
    intro T ht sub
    obtain ⟨x,y,xt,yt,ne⟩ := one_lt_card_iff.mp ht.2
    have xy := ht.1.1 xt yt ne
    obtain ⟨xb,xp⟩ := mem_filter.mp (sub xt)
    obtain ⟨yb,yp⟩ := mem_filter.mp (sub yt)
    exact (xp y yb xy).not_ge (yp x xb xy.symm).le
  have hi : (Bᶜ.filter Q).card ≤ 13 := by
    apply cap
    intro T ht sub
    obtain ⟨x,y,xt,yt,ne⟩ := one_lt_card_iff.mp ht.2
    have xy := ht.1.1 xt yt ne
    obtain ⟨xb,xp⟩ := mem_filter.mp (sub xt)
    obtain ⟨yb,yp⟩ := mem_filter.mp (sub yt)
    exact (xp y yb xy).not_ge (yp x xb xy.symm).le
  have row (x : Fin n) :
      (B.filter (G.Adj x)).card ≤ 11 + (if P x then 1 else 0) + if Q x then 1 else 0 := by
    let D := Bᶜ.filter (G.Adj x)
    have bound : (B.filter (G.Adj x)).card + D.card ≤ 13 := by
      have sep : Disjoint (B.filter (G.Adj x)) D := disjoint_left.mpr fun _ h g =>
        mem_compl.mp (mem_filter.mp g).1 (mem_filter.mp h).1
      rw [← card_union_of_disjoint sep]
      apply le_trans _ (cap _ (starCap65 G x))
      exact card_le_card (union_subset (filter_subset_filter _ (subset_univ _))
        (filter_subset_filter _ (subset_univ _)))
    by_cases p : P x
    · rw [if_pos p]
      by_cases q : Q x
      · rw [if_pos q]; omega
      rw [if_neg q]
      unfold Q at q
      push Not at q
      obtain ⟨y,hy,xy,_⟩ := q
      have : 0 < D.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,xy⟩⟩
      omega
    rw [if_neg p]
    unfold P at p
    push Not at p
    obtain ⟨y,hy,xy,yx⟩ := p
    have ym : y ∈ D := mem_filter.mpr ⟨hy,xy⟩
    by_cases q : Q x
    · rw [if_pos q]
      have : 0 < D.card := card_pos.mpr ⟨y,ym⟩
      omega
    rw [if_neg q]
    unfold Q at q
    push Not at q
    obtain ⟨z,hz,xz,zx⟩ := q
    have ne : y ≠ z := by
      rintro rfl
      exact xy.ne (le_antisymm zx yx)
    have : 2 ≤ D.card := one_lt_card_iff.mpr ⟨y,z,ym,mem_filter.mpr ⟨hz,xz⟩,ne⟩
    omega
  have inc : (∑ x ∈ B, (Bᶜ.filter (G.Adj x)).card) = ∑ y ∈ Bᶜ, (B.filter (G.Adj y)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      sum_congr rfl fun y _ => by simp only [G.adj_comm y x]
  rw [inc]
  have total := sum_le_sum (s := Bᶜ) (fun x _ => row x)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at total
  simp only [card_filter] at lo hi
  omega

set_option maxHeartbeats 2800000 in
theorem cutCap {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ S, Free G S → S.card ≤ 13) (h : Surplus G J) :
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let z := fun x => (Bᶜ.filter (G.Adj x)).card
  11 * B.card + 6 * (∑ x ∈ B, (q x - 8)) + 6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    3*(∑ x ∈ B, z x) → B.card ≤ 56 ∧ J.edgeFinset.card ≤ 225 := by
  intro q B z lower
  have out : (∑ x ∈ B, z x) ≤ 11 * Bᶜ.card + 26 := exteriorCap G cap B
  rw [card_compl,Fintype.card_fin] at out
  have size : B.card ≤ 56 := (cutSum G J hn (fun x => cap _ (starCap65 G x)) h lower).1
  obtain ⟨_,_,_,_,big,_,_,_,_⟩ := h
  have sum : (∑ x ∈ B, q x) = 2*J.edgeFinset.card := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (by
      intro x _ hx
      exact Nat.eq_zero_of_not_pos fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))]
    rw [← J.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun x _ => ?_
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext y
    simp
  have link : (∑ x ∈ B, q x) = ∑ x ∈ B, (8 + (q x - 8)) :=
    sum_congr rfl fun x hx => (Nat.add_sub_of_le (big x hx)).symm
  rw [sum, sum_add_distrib, sum_const, smul_eq_mul] at link
  omega

end Weighted151.P65.Strong73b

/- Count neighbours outside the support of the minimal obstruction. -/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

private def price (q d a : ℕ) := 3*q + q * min 9 a + 14*(13-d)

set_option maxHeartbeats 2800000 in
private lemma numericCut {n k h q d a U L : ℕ}
    (kh : k+h=13) (dk : d ≤ k) (qh : 8 ≤ q)
    (ineq : U + 4*n + 2*q + q*min 9 a + 2*d + 2*13*q + (if k=13 then q else 0) ≤
      L + 2*(h+1)*k + 4*k + 2*13*k + 4 + 2*q*d) :
    U + (4*n + price q d a) ≤ L + 394 := by
  have rhs : 2*(h+1)*k + 4*k + 2*13*k + (2*(h*h) + 6*h) = 2*13*13 + 6*13 := by
    nlinarith only [congrArg (fun t : ℕ => t*t) kh,kh]
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ 13 by omega)
  have penalty : 2*13 + 2*q*d + 14*δ ≤ 2*d + 2*13*q := by
    nlinarith only [Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd]
  unfold price
  by_cases full : k=13
  · rw [if_pos full] at ineq
    omega
  have extra : 2*13 + 2*q*d + 14*δ + q ≤ 2*d + 2*13*q + 8 := by
    have nonnegative : 1 ≤ δ := by omega
    nlinarith only [mul_le_mul_of_nonneg_right nonnegative (Nat.zero_le q), Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd, qh, mul_le_mul nonnegative qh (by decide) (Nat.zero_le _), Nat.sub_add_cancel nonnegative, Nat.mul_le_mul_left (δ-1) qh, congrArg (fun t : ℕ => t*q) (Nat.sub_add_cancel nonnegative)]
  rw [if_neg full] at ineq
  have : 1 ≤ h*h := Nat.mul_pos (by omega) (by omega)
  omega

set_option maxHeartbeats 2800000 in
private lemma account {n : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ 13)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card) (B : Finset (Fin n))
    (many : ∀ x ∈ B, 8 ≤ (univ.filter (J.Adj x)).card)
 :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r + 8 * (((univ.filter (G.Adj v)) \ P) ∩ B).card + (4*n + price q (univ.filter (G.Adj v)).card (univ.filter (Active G v)).card) ≤ L + t + 394 := by
  let b := 13
  change ∀ x, (univ.filter (G.Adj x)).card ≤ b at deg
  change ∀ T, Free G T → T.card ≤ b at cap
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  let t := ∑ x ∈ P, charge G N x
  let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  let I := (N \ P) ∩ B
  have Rbound : R + 8 * I.card ≤ ∑ x ∈ S, g x := by
    have extra : 8 * I.card ≤ ∑ x ∈ S \ P, g x := by
      have incl : I ⊆ S \ P := inter_subset_left.trans (sdiff_subset_sdiff NS (Subset.refl P))
      apply le_trans _ (sum_le_sum_of_subset incl)
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => le_min (by decide) ?_
      apply (many x (mem_inter.mp hx).2).trans
      refine card_le_card fun y hy => ?_
      have e := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,sub e,act _ _ e⟩
    have split : (∑ x ∈ S \ P, g x) + R = ∑ x ∈ S, g x := sum_sdiff PS
    omega
  have paid : r ≤ 2 * ∑ y ∈ N \ P, (b - d y) := by
    have bound := traffic_general G J sub cap act v
    rw [← hp] at bound
    exact bound
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + r ≤ 2*D + 2*b*S.card := by
    have paidS : r ≤ 2 * ∑ y ∈ S \ P, (b - d y) :=
      paid.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (sdiff_subset_sdiff NS (Subset.refl P))))
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M + A.card ≤ (∑ x ∈ N, i x) + P.card := by
    have base : M ≤ ∑ x ∈ P, i x := by
      refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
    have extra : (A \ P).card ≤ ∑ x ∈ N \ P, i x := by
      apply le_trans _ (sum_le_sum_of_subset (sdiff_subset_sdiff ofA (Subset.refl P)))
      conv_lhs => rw [← mul_one (A \ P).card, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨_,y,vy,xy⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨NS (mem_filter.mpr ⟨mem_univ _,vy⟩),xy⟩⟩
    have split : (∑ x ∈ N \ P, i x) + (∑ x ∈ P, i x) = ∑ x ∈ N, i x := sum_sdiff PN
    have card := card_sdiff_add_card_eq_card PA
    omega
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost : (∑ x ∈ Sᶜ, (4 - weight G S x)) + (if S.card=b then P.card else 0) ≤
      2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) + t := by
    split
    · rename_i sz
      have paid' : (∑ x ∈ P, charge G S x) ≤ t := by
        refine sum_le_sum fun x _ => ?_
        unfold charge
        split
        · rename_i wit
          obtain ⟨y,yo,xy,lone,only⟩ := wit
          rw [if_pos ⟨y,fun m => yo (NS m),xy,lone,fun z m => only z (NS m)⟩]
        exact Nat.zero_le _
      have saved := save G S P fr (stableCap65 cap sz) PS
      have zero : h=0 := by unfold h; omega
      rw [zero]
      omega
    · have pay := universal_slack G S h fr maximal (fun T f => by
        have := cap T f
        unfold h
        omega)
      change (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) at pay
      omega
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  apply numericCut total (card_le_card NS) hq
  change M + 2*P.card*N.card + R + r + 8 * I.card + 4*n + 2*P.card + P.card*min 9 A.card + 2*N.card + 2*b*P.card + (if S.card=b then P.card else 0) ≤
      3*P.card + 2*D + P.card*min 9 A.card + t + 2*(h+1)*S.card + 4*S.card + 2*b*S.card + 4 + 2*P.card*N.card
  omega


set_option maxHeartbeats 2800000 in
private lemma arithmetic {q p d i z u a : ℕ} (hq : 8 ≤ q)
    (qp : q ≤ p) (pd : p ≤ d) (bd : d ≤ 13) (count : i + z + q = d)
    (basic : u + 8*i + (4*73 + price q d p) ≤ a + 394)
    (old : u + (4*73 + load151 q d p) ≤ a + 394)
    (best : q = 8 → p = 8 → d = 13 → u ≤ a + 4)
    (narrow : q = 8 → p = 8 → d = 13 → 0 < i → u ≤ a) :
    u + 11 + 6 * (q - 8) ≤ a + 3*z := by
  unfold price at basic
  unfold load151 at old
  by_cases hi : 9 ≤ p
  · rw [min_eq_left hi] at basic old
    split at old <;> omega
  rw [min_eq_right (by omega)] at basic
  have eq : p = 8 := by omega
  have q8 : q = 8 := by omega
  rw [eq] at basic
  by_cases y : d=13
  · have := best q8 eq y
    have := narrow q8 eq y
    omega
  omega

set_option maxHeartbeats 2800000 in
theorem per_vertex {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ 13)
    (act : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (pj : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card) (B : Finset (Fin n))
    (many : ∀ x ∈ B, 8 ≤ (univ.filter (J.Adj x)).card)
    (pb : P ⊆ B) :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r + 11 + 6*(q - 8) ≤ L + t + 3*(Bᶜ.filter (G.Adj v)).card := by
  intro q D M R L U t r
  let S := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let I := (S \ P) ∩ B
  have deg (x) := cap _ (starCap65 G x)
  have incl (x) : univ.filter (J.Adj x) ⊆ univ.filter (Active G x) := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    obtain ⟨z,xz,yz⟩ := act x y xy
    exact mem_filter.mpr ⟨mem_univ _,sub xy,z,sub xz,sub yz⟩
  have pa : P ⊆ A := pj ▸ incl v
  have ast : A ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have split : (S \ P) \ B = Bᶜ.filter (G.Adj v) := by
    ext y
    simp only [S,mem_sdiff,mem_filter,mem_univ,true_and,mem_compl]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,fun a => h.1 (pb a)⟩,h.1⟩⟩
  have card : I.card + (Bᶜ.filter (G.Adj v)).card + q = S.card := by
    rw [← split,add_comm I.card,show I = (S \ P) ∩ B from rfl,card_sdiff_add_card_inter]
    exact card_sdiff_add_card_eq_card (pa.trans ast)
  have base := account G J sub cap deg act v P pj hq B many
  have old := score_all G J pos sub cap deg act v P pj hq
  rw [show 4*n = 4*73 by omega] at base old
  refine arithmetic hq (card_le_card pa) (card_le_card ast) (deg v) card base old ?_ ?_
  · intro q8 p8 full
    subst P
    exact saved73 G hn cap pos J sub act v q8 p8 full
  intro q8 p8 full ne
  by_contra! fail
  have hp : P = A := eq_of_subset_of_card_le pa (by unfold q at q8; omega)
  have money := tightAgain (b:=13) (k:=13) G J v S P rfl full hp q8 pj sub (starCap65 G v)
    deg (by omega) (show L + t + 1 ≤ U + r by omega)
  obtain ⟨x,hx⟩ := card_pos.mp ne
  obtain ⟨xl,xb⟩ := mem_inter.mp hx
  have lb := (many x xb).trans (card_le_card (incl x))
  have impure : ¬ Pure G x := by
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) lb)
    exact fun h => h y (mem_filter.mp hy).2
  have more := pure13_structure (k:=13) le_rfl G rfl (by omega) cap pos v S P rfl hp full q8 money x xl impure
  omega


end Weighted151.P65.Strong73b

/- A cut bound and the resulting restrictions at threshold fourteen. -/

namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical
open Assignment61

def Lower {n : ℕ} (G J : SimpleGraph (Fin n)) : Prop :=
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let z := fun x => (Bᶜ.filter (G.Adj x)).card
  11 * B.card + 6 * (∑ x ∈ B, (q x - 8)) + 6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    3*(∑ x ∈ B, z x)

set_option maxHeartbeats 2800000 in
theorem lower {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (positive : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (cap : ∀ T, Free G T → T.card ≤ 13)
    (h : Surplus G J) : Lower G J := by
  obtain ⟨sub,_,_,hall,many,act,_,_,_⟩ := h
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  let excess := 6*((J.cliqueFinset 3).card - J.edgeFinset.card)
  have enough : (∑ v, 3 * q v) + excess ≤ ∑ v, M v := by
    have z := SignedCore151.count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    unfold excess
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let t := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
  let r := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
  have tr : ∑ v, t v = ∑ v, r v := by
    unfold t r N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
  let a := fun v => 3*q v + 2*D v + q v*g v + t v
  let up := fun v => M v + 2*q v*d v + R v + r v
  have all : (∑ v, a v) + excess ≤ ∑ v, up v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a up
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr,tr]
    rw [← mul_sum] at enough
    omega

  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  have comp : (∑ v ∈ B, a v) + excess ≤ ∑ v ∈ B, up v := by
    apply le_trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) excess)
    apply all.trans
    apply le_of_eq
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ vo
    have h : (N v) = ∅ := not_nonempty_iff_eq_empty.mp (fun m => vo (mem_filter.mpr ⟨mem_univ _,card_pos.mpr m⟩))
    simp [up,M,q,R,r,h]
  let z := fun x => (Bᶜ.filter (G.Adj x)).card
  have bd : (∑ x ∈ B, (up x + 11 + 6*(q x - 8))) ≤
      ∑ x ∈ B, (a x + 3*z x) := by
    refine sum_le_sum fun x hx => ?_
    have pb : N x ⊆ B := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hy).2.symm⟩⟩⟩
    exact per_vertex G J hn positive sub cap act x (N x) rfl (many x hx) B many pb
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at bd
  change 11 * B.card + 6 * (∑ x ∈ B, (q x - 8)) + excess ≤ 3*(∑ x ∈ B, z x)
  omega
end Weighted151.P65.Strong73b

/- Local bounds on contacts with the vertices of a minimal obstruction.
Every centre is allowed, even one with triangles and degree below the
free-set cap. We retain the link edges above one per active neighbour. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- For any P of active spokes retain all their internal contacts.
The truncated active degree and degree deficit are charged on all neighbours. -/
lemma cut_weight {n b : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v : Fin n) (P : Finset (Fin n)) (pa : P ⊆ univ.filter (Active G v)) :
    let N := univ.filter (G.Adj v)
    let d := fun x => (univ.filter (G.Adj x)).card
    let p := fun x => (univ.filter (Active G x)).card
    4*n + 2*N.card + (∑ x ∈ N, (min 9 (p x) + 2*(b - d x))) +
      (∑ x ∈ P, (N.filter (G.Adj x)).card) ≤ 2*b*b+6*b+4+P.card := by
  intro N d p
  let A := univ.filter (Active G v)
  let W := fun x => min 9 (p x) + 2*(b - d x)
  have an : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  let pool := univ.filter fun T : Finset (Fin n) => N ⊆ T ∧ Free G T
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,starCap65 G v⟩
  obtain ⟨S,hs,most⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨ns,fr⟩ := (mem_filter.mp hs).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have le := most (insert x S)
      (mem_filter.mpr ⟨mem_univ _,ns.trans (subset_insert x S),f⟩)
    rw [card_insert_of_notMem hx] at le
    omega
  let h := b - S.card
  have size := cap S fr
  have eq : S.card + h = b := Nat.add_sub_of_le size
  have slack := universal_slack G S h fr maximal (fun T ft => (cap T ft).trans_eq eq.symm)
  have w := weighted_exact65 G S fr
  let i := fun x => (S.filter (G.Adj x)).card
  let k := fun x => (N.filter (G.Adj x)).card
  have ai : A.card + (∑ x ∈ P, k x) ≤ (∑ x ∈ N, i x) + P.card := by
    calc
      _ = ∑ x ∈ A, (1 + if x ∈ P then k x else 0) := by
        rw [sum_add_distrib,← sum_filter]
        have e : A.filter (· ∈ P) = P := by
          ext x
          exact mem_filter.trans ⟨And.right,fun hx => ⟨pa hx,hx⟩⟩
        simp [e]
      _ ≤ ∑ x ∈ A, (i x + if x ∈ P then 1 else 0) := by
        apply sum_le_sum
        intro x ha
        split
        · have ki : k x ≤ i x := card_le_card (filter_subset_filter _ ns)
          omega
        obtain ⟨_,_,y,vy,xy⟩ := mem_filter.mp ha
        have pos : 0 < i x := card_pos.mpr
          ⟨y,mem_filter.mpr ⟨ns (mem_filter.mpr ⟨mem_univ _,vy⟩),xy⟩⟩
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter]
        have e : A.filter (· ∈ P) = P := by
          ext x
          exact mem_filter.trans ⟨And.right,fun hx => ⟨pa hx,hx⟩⟩
        simpa [e] using Nat.add_le_add_right (sum_le_sum_of_subset an (f := i)) P.card
  have total : (∑ x ∈ S, W x) + (∑ x ∈ S, (p x - 9)) + 2*(∑ x ∈ S, d x) =
      (∑ x ∈ S, p x) + 2*b*S.card := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib, mul_comm (2*b),← smul_eq_mul,← sum_const,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have deg : d x ≤ b := cap _ (starCap65 G x)
    unfold W
    omega
  have cost : 2*(h+1)*S.card + 4*S.card + 2*b*S.card ≤ 2*b*b + 6*b := by
    rw [← eq]
    nlinarith only [Nat.zero_le h, Nat.zero_le (h*h)]
  have mid := centre_allowance G v S fr ns
  change 2*N.card ≤ 4+A.card+(∑ y ∈ Sᶜ, (weight G S y - 4)) + ∑ x ∈ S \ N, i x at mid
  have join := sum_sdiff ns (f := i)
  have inc := sum_le_sum_of_subset ns (f := W)
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) + (∑ y ∈ Sᶜ, (weight G S y - 4)) =
    (∑ y ∈ Sᶜ, (4 - weight G S y)) + 4*S.card + 2*(∑ x ∈ S, d x) at w
  change (∑ y ∈ Sᶜ, (4 - weight G S y)) ≤ 2*(h+1)*S.card + ∑ x ∈ S, (p x - 9) at slack
  change 4*n + 2*N.card + (∑ x ∈ N, W x) + (∑ x ∈ P, k x) ≤ _
  omega

set_option maxHeartbeats 2800000 in
/-- Count contacts with an arbitrary set of vertices having at least
eight active spokes. -/
lemma cut_count {n b : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ b)
    (B : Finset (Fin n)) (big : ∀ x ∈ B, 8 ≤ (univ.filter (Active G x)).card)
    (v : Fin n) (P : Finset (Fin n)) (pa : P ⊆ univ.filter (Active G v)) :
    let N := univ.filter (G.Adj v)
    4*n + 2*N.card + 8*(B.filter (G.Adj v)).card +
      (∑ x ∈ P, (N.filter (G.Adj x)).card) ≤ 2*b*b+6*b+4+P.card := by
  intro N
  let w := fun x => min 9 (univ.filter (Active G x)).card +
     2*(b - (univ.filter (G.Adj x)).card)
  have inc : B.filter (G.Adj v) ⊆ N :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have low : 8*(B.filter (G.Adj v)).card ≤ ∑ x ∈ N, w x := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset inc)
    apply sum_le_sum
    intro x hx
    have := big x (mem_filter.mp hx).1
    unfold w
    omega
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left low _) _) (cut_weight G cap v P pa)

set_option maxHeartbeats 2800000 in
/-- At order at least 73 even a centre outside B has at most twelve
neighbours in B. No purity, degree equality or minimality is required. -/
theorem cut_twelve {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 73 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ 13)
    (B : Finset (Fin n)) (big : ∀ x ∈ B, 8 ≤ (univ.filter (Active G x)).card)
    (v : Fin n) : (B.filter (G.Adj v)).card ≤ 12 := by
  have inc : B.filter (G.Adj v) ⊆ univ.filter (G.Adj v) :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have h := cut_count G cap B big v ∅ (empty_subset _)
  simp only [sum_empty,card_empty] at h
  have := card_le_card inc
  omega

end Weighted151.P65

namespace Weighted151.P65

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- Keep the whole link of J at each vertex. B is the support of J. -/
lemma cut_obstruction {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13)
    (sub : J ≤ G)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (big : ∀ x, 0 < (univ.filter (J.Adj x)).card → 8 ≤ (univ.filter (J.Adj x)).card) :
    let P := fun x => univ.filter (J.Adj x)
    let q := fun x => (P x).card
    let B := univ.filter fun x => 0 < q x
    let d := fun x => (univ.filter (G.Adj x)).card
    let r := fun x => (B.filter (G.Adj x)).card
    let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
    let g := fun x => min 9 (univ.filter (Active G x)).card + 2*(13-d x)
    (∀ x ∈ B, 8 ≤ q x ∧ q x ≤ r x ∧ 8 ≤ g x) ∧
    (∀ v, r v ≤ 12) ∧
    (∀ v, 2*d v + (∑ x ∈ B.filter (G.Adj v), g x) + M v ≤ 128 + q v) := by
  intro P q B d r M g
  have inc (v) : P v ⊆ univ.filter (Active G v) := by
    intro x hx
    have vx := (mem_filter.mp hx).2
    obtain ⟨y,vy,xy⟩ := active v x vx
    exact mem_filter.mpr ⟨mem_univ _,sub vx,y,sub vy,sub xy⟩
  have high (x) (hx : x ∈ B) : 8 ≤ q x := big x (mem_filter.mp hx).2
  have bound (x) (hx : x ∈ B) : 8 ≤ (univ.filter (Active G x)).card :=
    (high x hx).trans (card_le_card (inc x))
  refine ⟨?_, cut_twelve G hn.ge cap B bound, ?_⟩
  · intro x hx
    refine ⟨high x hx,?_,?_⟩
    · apply card_le_card
      intro a ha
      have xa := (mem_filter.mp ha).2
      have pos : 0 < q a := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xa.symm⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos⟩,sub xa⟩
    · have := bound x hx
      unfold g
      omega
  intro v
  let N := univ.filter (G.Adj v)
  have loss : (∑ x ∈ B.filter (G.Adj v), g x) ≤ ∑ x ∈ N, g x :=
    sum_le_sum_of_subset (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  have link : M v ≤ ∑ x ∈ P v, (N.filter (G.Adj x)).card := by
    apply sum_le_sum
    intro x _
    apply card_le_card
    intro y hy
    obtain ⟨ha,xy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp ha).2⟩,sub xy⟩
  have h := cut_weight G cap v (P v) (inc v)
  change 4*n + 2*d v + (∑ x ∈ N, g x) + (∑ x ∈ P v, (N.filter (G.Adj x)).card) ≤
    420 + q v at h
  omega

set_option maxHeartbeats 2800000 in
/-- At vertices of the support the residual link saves at least ten more
units. In particular every vertex in B has at most eleven G-neighbours in B. -/
theorem cut_eleven {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13) (sub : J ≤ G) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    let P := fun x => univ.filter (J.Adj x)
    let q := fun x => (P x).card
    let B := univ.filter fun x => 0 < q x
    ¬ Good J → (∀ L, L < J → Good L) → (∀ x ∈ B, 8 ≤ q x) →
    (∀ v, (B.filter (G.Adj v)).card ≤ 12) ∧
    (∀ v ∈ B, (B.filter (G.Adj v)).card ≤ 11) := by
  intro Good P q B bad least big
  have two := Assignment61.double_of_minimal G J sub bad least
  have active (v x) (vx : J.Adj v x) : ∃ y, J.Adj v y ∧ J.Adj x y := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two v x vx))
    exact ⟨y,(mem_filter.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩
  obtain ⟨info,glob,localBound⟩ := cut_obstruction G J hn cap sub active
    (fun x hx => big x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  refine ⟨glob,?_⟩
  intro v hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < q v from (mem_filter.mp hv).2)
  have vx : J.Adj v x := (mem_filter.mp hx).2
  have dense := Assignment61.dense G J sub bad least v x vx (fun a ha => two v a (mem_filter.mp ha).2)
  let d := fun x => (univ.filter (G.Adj x)).card
  let g := fun x => min 9 (univ.filter (Active G x)).card + 2*(13-d x)
  have sum : 8*(B.filter (G.Adj v)).card ≤ ∑ x ∈ B.filter (G.Adj v), g x := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => (info y (mem_filter.mp hy).1).2.2
  have inc : (B.filter (G.Adj v)).card ≤ d v :=
    card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  have h := localBound v
  change 2*d v + (∑ x ∈ B.filter (G.Adj v), g x) +
    (∑ x ∈ P v, ((P v).filter (J.Adj x)).card) ≤ 128 + q v at h
  change 2*q v + 2 ≤ ∑ x ∈ P v, ((P v).filter (J.Adj x)).card at dense
  have := big v hv
  omega

end Weighted151.P65

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- Aggregate the contact inequality over the support of J. Every
edge leaving the support costs at most twelve contacts per exterior
vertex. Active degree and total degree are charged at the other end. -/
theorem cut_support {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13) (sub : J ≤ G)
    (hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) :
    let P := fun x => univ.filter (J.Adj x)
    let q := fun x => (P x).card
    let B := univ.filter fun x => 0 < q x
    let d := fun x => (univ.filter (G.Adj x)).card
    (∀ x ∈ B, 8 ≤ q x) →
    82*B.card + 8*J.edgeFinset.card + 6*((J.cliqueFinset 3).card-J.edgeFinset.card) +
      6*(∑ x ∈ B, (13-d x)) ≤ 7008 ∧ B.card ≤ 61 ∧
    (20*J.edgeFinset.card ≤ 84*B.card → J.edgeFinset.card ≤ 252) := by
  intro P q B d big
  let p := fun x => (univ.filter (Active G x)).card
  let r := fun x => (B.filter (G.Adj x)).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let g := fun x => min 9 (p x) + 2*(13-d x)
  have deg (x) : d x ≤ 13 := cap _ (starCap65 G x)
  have rd (x) : r x ≤ d x :=
    card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  have qp (x) : q x ≤ p x := by
    apply card_le_card
    intro y hy
    have xy := (mem_filter.mp hy).2
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact mem_filter.mpr ⟨mem_univ _,sub xy,z,sub xz,sub yz⟩
  obtain ⟨info,glob,localBound⟩ := cut_obstruction G J hn cap sub active
    (fun x hx => big x (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have zero (x) (hx : x ∉ B) : q x = 0 :=
    Nat.eq_zero_of_not_pos fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have sumq : (∑ x ∈ B, q x) = 2 * J.edgeFinset.card := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (fun x _ hx => zero x hx)]
    rw [← J.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun x _ => ?_
    rw [← J.card_neighborFinset_eq_degree]
    unfold q P
    apply congrArg Finset.card
    ext y
    simp
  have six : 6 * (J.cliqueFinset 3).card ≤ ∑ x ∈ B, M x := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (by
      intro x _ hx
      have empty : P x = ∅ := card_eq_zero.mp (zero x hx)
      simp [M,empty])]
    exact SignedCore151.count_six J
  have enough : 8*B.card ≤ ∑ x ∈ B, q x := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum big
  have swap (f : Fin n → ℕ) :
      (∑ v ∈ B, ∑ x ∈ B.filter (G.Adj v), f x) = ∑ x ∈ B, r x*f x := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, G.Adj v x ↔ G.Adj x v from fun v => G.adj_comm v x]
    rw [← sum_filter,sum_const,smul_eq_mul]
  have high : (∑ v ∈ B, (2*d v + (∑ x ∈ B.filter (G.Adj v), g x) + M v)) ≤
      ∑ v ∈ B, (128 + q v) := sum_le_sum (fun v _ => localBound v)
  rw [sum_add_distrib, sum_add_distrib, swap, sum_add_distrib,
    sum_const, smul_eq_mul, ← mul_sum] at high
  have exterior : (∑ v ∈ B, d v) ≤ (∑ v ∈ B, r v) + 12*(73-B.card) := by
    have all : (∑ v ∈ B, d v) = ∑ x, r x := by
      unfold d r
      simp only [card_filter]
      rw [sum_comm]
      simp only [G.adj_comm]
    have outside : (∑ v ∈ Bᶜ, r v) ≤ 12*(73-B.card) := by
      apply le_trans (sum_le_sum (s := Bᶜ) (g := fun _ => 12) (fun v _ => glob v))
      simp [card_compl,hn,mul_comm]
    rw [all,← sum_add_sum_compl B r]
    exact Nat.add_le_add_left outside _
  have low : (∑ x ∈ B, (114+6*(13-d x)+2*q x+8*r x)) ≤
      ∑ x ∈ B, (10*d x+r x*g x) := by
    apply sum_le_sum
    intro x hx
    have qr : q x ≤ r x := (info x hx).2.1
    have eight := big x hx
    have px := qp x
    have dx := deg x
    have rx := rd x
    have f := Nat.mul_le_mul_right (13-d x) (show 8 ≤ r x by omega)
    unfold g
    rw [mul_add, mul_left_comm (r x) 2]
    by_cases eq : q x = 8
    · have lo := Nat.mul_le_mul_left (r x) (show 8 ≤ min 9 (p x) by omega)
      omega
    rw [min_eq_left (show 9 ≤ p x by omega)]
    omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at low
  omega

end Weighted151.P65

/-
Keep the full degree cost outside the positive support of J.
The local argument uses a maximal free extension without private charges.
-/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
private lemma raw_numeric {n k h q d a U L i z f : ℕ}
    (hn : n = 73) (kh : k+h=13) (dk : d ≤ k) (qh : 8 ≤ q)
    (qa : q ≤ a) (count : i+z+q=d)
    (ineq : U + 8*i + f + 4*n + 2*q + q*min 9 a + 2*d + 2*13*q ≤
      L + 2*(h+1)*k + 4*k + 2*13*k + 4 + 2*q*d) :
    U + 18 + (3*(q-8) + (if 9 ≤ a then 8 else 0) + 6*(13-d)) + f ≤ L + 8*z := by
  have rhs : 2*(h+1)*k + 4*k + 2*13*k + (2*(h*h) + 6*h) = 2*13*13 + 6*13 := by
    nlinarith only [congrArg (fun t : ℕ => t*t) kh,kh]
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ 13 by omega)
  have penalty : 2*13 + 2*q*d + 14*δ ≤ 2*d + 2*13*q := by
    nlinarith only [Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd]

  by_cases hi : 9 ≤ a
  · rw [min_eq_left hi] at ineq
    rw [if_pos hi]
    omega
  rw [min_eq_right (show a ≤ 9 by omega),show a = 8 by omega] at ineq
  rw [if_neg hi]
  omega

set_option maxHeartbeats 2800000 in
private lemma raw_star {n : ℕ} (G J : SimpleGraph (Fin n))
    (hn : n=73) (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ 13)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 13)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card) (B : Finset (Fin n))
    (many : ∀ x ∈ B, 8 ≤ (univ.filter (J.Adj x)).card)
    (pb : P ⊆ B) :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let g := fun x => min 9 (univ.filter (Active G x)).card
      let d := fun x => (univ.filter (G.Adj x)).card
      U + 18 + (3*(q-8) + (if 9 ≤ (univ.filter (Active G v)).card then 8 else 0) + 6*(13-d v)) +
        (∑ x ∈ Bᶜ.filter (G.Adj v), (g x + 2*(13-d x))) ≤ L + 8*(Bᶜ.filter (G.Adj v)).card := by
  let b := 13
  change ∀ x, (univ.filter (G.Adj x)).card ≤ b at deg
  change ∀ T, Free G T → T.card ≤ b at cap
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  let I := (N \ P) ∩ B
  let Z := Bᶜ.filter (G.Adj v)
  have splitZ : (N \ P) \ B = Z := by
    ext y
    simp only [N,Z,mem_sdiff,mem_filter,mem_univ,true_and,mem_compl]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,fun a => h.1 (pb a)⟩,h.1⟩⟩
  have count : I.card + Z.card + P.card = N.card := by
    rw [← splitZ,add_comm I.card,show I = (N \ P) ∩ B from rfl,card_sdiff_add_card_inter]
    exact card_sdiff_add_card_eq_card PN
  have zp : Z ⊆ S \ P := by
    rw [← splitZ]
    exact sdiff_subset.trans (sdiff_subset_sdiff NS (Subset.refl _))
  have Rbound : R + 8 * I.card + (∑ x ∈ Z, g x) ≤ ∑ x ∈ S, g x := by
    have extra : 8 * I.card ≤ ∑ x ∈ I, g x := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => le_min (by decide) ?_
      apply (many x (mem_inter.mp hx).2).trans
      refine card_le_card fun y hy => ?_
      have e := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,sub e,act _ _ e⟩
    have all : (∑ x ∈ N \ P, g x) ≤ ∑ x ∈ S \ P, g x :=
      sum_le_sum_of_subset (sdiff_subset_sdiff NS (Subset.refl _))
    have zi : (∑ x ∈ Z, g x) + (∑ x ∈ I, g x) = ∑ x ∈ N \ P, g x := by
      have z_eq : Z = (N \ P) \ I := by
        rw [← splitZ]
        ext x
        simp only [I,mem_sdiff,mem_inter]
        tauto
      rw [z_eq]
      exact sum_sdiff (show I ⊆ N \ P from inter_subset_left)
    have split : (∑ x ∈ S \ P, g x) + R = ∑ x ∈ S, g x := sum_sdiff PS
    omega
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + 2*(∑ x ∈ Z, (b-d x)) ≤ 2*D + 2*b*S.card := by
    have paidS : (∑ y ∈ Z, (b-d y)) ≤ ∑ y ∈ S \ P, (b - d y) := sum_le_sum_of_subset zp
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M + A.card ≤ (∑ x ∈ N, i x) + P.card := by
    have base : M ≤ ∑ x ∈ P, i x := by
      refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
    have extra : (A \ P).card ≤ ∑ x ∈ N \ P, i x := by
      apply le_trans _ (sum_le_sum_of_subset (sdiff_subset_sdiff ofA (Subset.refl P)))
      conv_lhs => rw [← mul_one (A \ P).card, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨_,y,vy,xy⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨NS (mem_filter.mpr ⟨mem_univ _,vy⟩),xy⟩⟩
    have split : (∑ x ∈ N \ P, i x) + (∑ x ∈ P, i x) = ∑ x ∈ N, i x := sum_sdiff PN
    have card := card_sdiff_add_card_eq_card PA
    omega
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost : (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) :=
    universal_slack G S h fr maximal (fun T f => by
      have := cap T f
      omega)
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  apply raw_numeric hn total (card_le_card NS) hq (card_le_card PA) count
  change M + 2*P.card*N.card + R + 8*I.card + (∑ x ∈ Z, (g x + 2*(b-d x))) +
    4*n + 2*P.card + P.card*min 9 A.card + 2*N.card + 2*b*P.card ≤
      3*P.card + 2*D + P.card*min 9 A.card + 2*(h+1)*S.card + 4*S.card + 2*b*S.card + 4 + 2*P.card*N.card
  rw [sum_add_distrib,← mul_sum]
  omega

set_option maxHeartbeats 2800000 in
theorem uncharged_full {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13) (h : Surplus G J) :
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let g := fun y => min 9 (univ.filter (Active G y)).card
  let d := fun y => (univ.filter (G.Adj y)).card
  let k := fun y => (B.filter (G.Adj y)).card
  18*B.card + (∑ x ∈ B, (3*(q x-8) + (if 9 ≤ (univ.filter (Active G x)).card then 8 else 0) + 6*(13-d x))) +
    6*((J.cliqueFinset 3).card - J.edgeFinset.card) +
    (∑ y ∈ Bᶜ, k y * (g y + 2*(13-d y))) ≤ 8*(∑ y ∈ Bᶜ, k y) := by
  obtain ⟨sub,_,_,hall,many,act,_,_,_⟩ := h
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  let excess := 6*((J.cliqueFinset 3).card - J.edgeFinset.card)
  have enough : (∑ v, 3 * q v) + excess ≤ ∑ v, M v := by
    have z := SignedCore151.count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    unfold excess
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let a := fun v => 3*q v + 2*D v + q v*g v
  let up := fun v => M v + 2*q v*d v + R v
  have all : (∑ v, a v) + excess ≤ ∑ v, up v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a up
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr]
    rw [← mul_sum] at enough
    omega

  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  have comp : (∑ v ∈ B, a v) + excess ≤ ∑ v ∈ B, up v := by
    apply le_trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) excess)
    apply all.trans
    apply le_of_eq
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ vo
    have h : (N v) = ∅ := not_nonempty_iff_eq_empty.mp (fun m => vo (mem_filter.mpr ⟨mem_univ _,card_pos.mpr m⟩))
    simp [up,M,q,R,h]
  let z := fun x => (Bᶜ.filter (G.Adj x)).card

  let k := fun y => (B.filter (G.Adj y)).card
  let f := fun y => g y + 2*(13-d y)
  let extra := fun x => 3*(q x-8) + (if 9 ≤ p x then 8 else 0) + 6*(13-d x)
  let w := fun x => ∑ y ∈ Bᶜ.filter (G.Adj x), f y
  have bd : (∑ x ∈ B, (up x + 18 + extra x + w x)) ≤ ∑ x ∈ B, (a x + 8*z x) := by
    refine sum_le_sum fun x hx => ?_
    have pb : N x ⊆ B := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hy).2.symm⟩⟩⟩
    exact raw_star G J hn sub cap (fun v => cap _ (starCap65 G v)) act x (N x) rfl (many x hx) B many pb
  have swapCut (F : Fin n → ℕ) :
      (∑ x ∈ B, ∑ y ∈ Bᶜ.filter (G.Adj x), F y) = ∑ y ∈ Bᶜ, k y * F y := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
    rw [← sum_filter,sum_const,smul_eq_mul]
  have zs : (∑ x ∈ B, z x) = ∑ y ∈ Bᶜ, k y := by
    simpa only [sum_const,smul_eq_mul,mul_one,z] using swapCut (fun _ => 1)
  have ws : (∑ x ∈ B, w x) = ∑ y ∈ Bᶜ, k y * f y := swapCut f
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at bd
  change 18*B.card + (∑ x ∈ B, extra x) + excess + (∑ y ∈ Bᶜ, k y * f y) ≤ 8*(∑ y ∈ Bᶜ, k y)
  omega

set_option maxHeartbeats 2800000 in
theorem uncharged {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13) (h : Surplus G J) :
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let g := fun y => min 9 (univ.filter (Active G y)).card
  let d := fun y => (univ.filter (G.Adj y)).card
  let k := fun y => (B.filter (G.Adj y)).card
  18*B.card + (∑ y ∈ Bᶜ, k y * (g y + 2*(13-d y))) ≤ 8*(∑ y ∈ Bᶜ, k y) := by
  intro q B g d k
  apply le_trans _ (uncharged_full G J hn cap h)
  exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _

end Weighted151.P65.Strong73b

/- A bound on lone edges between an independent neighbourhood and its exterior. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
/-- Across two independent sets, supporting every crossing edge rules out
any nontrivial maximal clique in their union. -/
private lemma twoSides {n : ℕ} {G : SimpleGraph (Fin n)} {X A : Finset (Fin n)}
    (ix : ∀ x ∈ X, ∀ z ∈ X, ¬ G.Adj x z)
    (ia : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (contact : ∀ x ∈ X, ∀ a ∈ A, G.Adj x a → Active G x a) :
    Free G (X ∪ A) := by
  intro t ht sub
  obtain ⟨u,v,ut,vt,ne⟩ := one_lt_card_iff.mp ht.2
  have uv := ht.1.1 ut vt ne
  have both : ∃ x ∈ t, ∃ a ∈ t, x ∈ X ∧ a ∈ A ∧ G.Adj x a := by
    rcases mem_union.mp (sub ut) with ux|ua <;> rcases mem_union.mp (sub vt) with vx|va
    · exact (ix u ux v vx uv).elim
    · exact ⟨u,ut,v,vt,ux,va,uv⟩
    · exact ⟨v,vt,u,ut,vx,ua,uv.symm⟩
    exact (ia u ua v va uv).elim
  obtain ⟨x,xt,a,at',xx,aa,xa⟩ := both
  obtain ⟨_,z,xz,az⟩ := contact x xx a aa xa
  apply starCap65 G z t ht
  intro w wt
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp (sub wt) with wx|wa
  · have e : x = w := by_contra fun ne => ix x xx w wx (ht.1.1 xt wt ne)
    exact e ▸ xz.symm
  have e : a = w := by_contra fun ne => ia a aa w wa (ht.1.1 at' wt ne)
  exact e ▸ az.symm

set_option maxHeartbeats 2800000 in
theorem loneCount {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13) (B : Finset (Fin n))
    (big : ∀ x ∈ B, 8 ≤ (univ.filter (Active G x)).card)
    (y : Fin n) (py : Pure G y) :
    let A := univ.filter (G.Adj y)
    let U := Aᶜ.filter (fun x => ∀ a ∈ A, G.Adj x a → Active G x a)
    11 ≤ A.card →
    2*(73-A.card-U.card) + A.card + 8*(B.filter (G.Adj y)).card ≤
      13*A.card + A.card*(14-A.card) + 2 := by
  intro A U high
  let X := Aᶜ \ U
  let r := fun x a => G.Adj x a ∧ ¬ Active G x a
  let L := fun x => A.filter (r x)
  let K := fun a => X.filter (fun x => L x = {a})
  have ya (a) (ha : a ∈ A) := (mem_filter.mp ha).2
  have stable (a) (ha : a ∈ A) (b) (hb : b ∈ A) (ab : G.Adj a b) : False :=
    py a ⟨ya a ha,b,ya b hb,ab⟩
  have group (a) (ha : a ∈ A) : (K a).card ≤ 14-A.card := by
    have lone (x) (hx : x ∈ K a) : r x a := by
      have mem : a ∈ L x := by rw [(mem_filter.mp hx).2]; simp
      exact (mem_filter.mp mem).2
    have alone (x) (hx : x ∈ K a) (z) (hz : z ∈ K a) (xz : G.Adj x z) : False :=
      (lone x hx).2 ⟨(lone x hx).1,z,xz,(lone z hz).1.symm⟩
    have cross (x) (hx : x ∈ K a) (b) (hb : b ∈ A.erase a) (xb : G.Adj x b) : Active G x b := by
      by_contra none
      have mem : b ∈ L x := mem_filter.mpr ⟨mem_of_mem_erase hb,xb,none⟩
      rw [(mem_filter.mp hx).2] at mem
      exact (mem_erase.mp hb).1 (mem_singleton.mp mem)
    have free := twoSides alone (fun b hb c hc =>
      stable b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)) cross
    have dis : Disjoint (K a) (A.erase a) := disjoint_left.mpr fun _ hx hb =>
      mem_compl.mp (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_of_mem_erase hb)
    have bd := cap _ free
    rw [card_union_of_disjoint dis] at bd
    have := card_erase_add_one ha
    omega
  have singles : (∑ x ∈ X, (A.filter (fun a => L x = {a})).card) ≤ A.card*(14-A.card) := by
    have c := sum_le_sum (s := A) group
    simp only [K,card_filter,sum_const,smul_eq_mul] at c ⊢
    rw [sum_comm]
    exact c
  have col (a) (_ha : a ∈ A) :
      (X.filter (fun x => r x a)).card + (if a ∈ B then 8 else 0) ≤ 13 := by
    let O := X.filter (fun x => r x a)
    let I := univ.filter (Active G a)
    have dis : Disjoint O I := by
      refine disjoint_left.mpr ?_
      intro x xo xi
      obtain ⟨ax,z,az,xz⟩ := (mem_filter.mp xi).2
      exact (mem_filter.mp xo).2.2 ⟨ax.symm,z,xz,az⟩
    have sub : O ∪ I ⊆ univ.filter (G.Adj a) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with xo|xi
      · exact (mem_filter.mp xo).2.1.symm
      exact (mem_filter.mp xi).2.1
    have bd := (card_le_card sub).trans (cap _ (starCap65 G a))
    rw [card_union_of_disjoint dis] at bd
    refine le_trans (Nat.add_le_add_left ?_ _) bd
    split
    · exact big _ ‹_›
    exact Nat.zero_le _
  have upper : (∑ x ∈ X, (L x).card) + 8*(B.filter (G.Adj y)).card ≤ 13*A.card := by
    have h := sum_le_sum (s := A) col
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at h
    have eq : (∑ a ∈ A, if a ∈ B then 8 else 0) = (B.filter (G.Adj y)).card * 8 := by
      rw [← sum_filter]
      have same : A.filter (· ∈ B) = B.filter (G.Adj y) := by ext; simp [A,and_comm]
      rw [same,sum_const,smul_eq_mul]
    rw [eq] at h
    simp only [L,card_filter] at h ⊢
    rw [sum_comm (s := X),mul_comm 8,mul_comm 13]
    exact h
  have outside : y ∈ Aᶜ := mem_compl.mpr fun hy => G.irrefl (ya y hy)
  have yx : y ∈ X := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_sdiff.mpr ⟨outside,fun h => py a ((mem_filter.mp h).2 a ha (ya a ha))⟩
  have row (x) (hx : x ∈ X) :
      2 + (if x=y then A.card-2 else 0) ≤
        (L x).card + (A.filter (fun a => L x = {a})).card := by
    by_cases eq : x=y
    · subst x
      have all : L y = A := filter_true_of_mem fun a ha => ⟨ya a ha,py a⟩
      rw [if_pos rfl,all]
      omega
    rw [if_neg eq]
    have non : 0 < (L x).card := by
      obtain ⟨outside,miss⟩ := mem_sdiff.mp hx
      by_contra! zero
      apply miss
      refine mem_filter.mpr ⟨outside,?_⟩
      intro a ha xa
      by_contra notact
      exact (card_pos.mpr (show (L x).Nonempty from ⟨a,mem_filter.mpr ⟨ha,xa,notact⟩⟩)).not_ge zero
    by_cases one : (L x).card = 1
    · obtain ⟨a,ha⟩ := card_eq_one.mp one
      have am : a ∈ A := (mem_filter.mp (show a ∈ L x by rw [ha];simp)).1
      have extra : 0 < (A.filter fun b => L x = {b}).card :=
        card_pos.mpr ⟨a,mem_filter.mpr ⟨am,ha⟩⟩
      omega
    omega
  have lower := sum_le_sum (s := X) row
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos yx] at lower
  have count : X.card = 73-A.card-U.card := by
    unfold X
    rw [card_sdiff_of_subset (show U ⊆ Aᶜ from filter_subset _ _),card_compl,Fintype.card_fin]
    omega
  omega

end Weighted151.P65

/-
Independent stars and outside vertices without lone contacts.
When every pair in a set obstructs joint insertion, its witnesses in
the star must be different at an anchored vertex. For a star of size
eleven the same argument applies to the non-neighbours of any vertex.
-/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A U T : Finset (Fin n)}

set_option maxHeartbeats 2800000 in
/-- An outside vertex with no lone contact can be added to the star. -/
lemma loneSingle (ind : ∀ x ∈ A, ∀ z ∈ A, ¬ G.Adj x z)
    {x : Fin n} (act : ∀ a ∈ A, G.Adj x a → Active G x a) :
    Free G (insert x A) := by
  intro t ht sub
  obtain ⟨a,ha,ax⟩ := exists_mem_ne ht.2 x
  have inA (z) (hz : z ∈ t) (zx : z ≠ x) : z ∈ A :=
    (mem_insert.mp (sub hz)).resolve_left zx
  have aa := inA a ha ax
  obtain ⟨b,hb,ba⟩ := exists_mem_ne ht.2 a
  have bx : b = x := by
    by_contra diff
    exact ind b (inA b hb diff) a aa (ht.1.1 hb ha ba)
  subst b
  obtain ⟨_,y,xy,ay⟩ := act a aa (ht.1.1 hb ha ax.symm)
  obtain ⟨c,hc,miss⟩ := misses ht y
  have cx : c ≠ x := fun e => miss (e.symm ▸ xy.symm)
  have ca : c ≠ a := fun e => miss (e.symm ▸ ay.symm)
  exact ind c (inA c hc cx) a aa (ht.1.1 hc ha ca)

set_option maxHeartbeats 2800000 in
/-- At each vertex of T there are at least |T|-1 distinct contacts in A.
The maximal clique witnessing a given pair must contain their common
contact in A once the pair has a common neighbour in T. -/
lemma loneWitness (ind : ∀ x ∈ A, ∀ z ∈ A, ¬ G.Adj x z)
    (single : ∀ x ∈ T, Free G (insert x A))
    (pairs : ∀ x ∈ T, ∀ z ∈ T, x ≠ z → ¬ Free G (insert x (insert z A))) :
    (∀ x ∈ T, ∀ z ∈ T, x ≠ z → G.Adj x z) ∧
    (3 ≤ T.card → ∀ x ∈ T, (T.erase x).card ≤ (A.filter (G.Adj x)).card) := by
  have both (x) (hx : x ∈ T) (z) (hz : z ∈ T) (xz : x ≠ z) :
      ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x (insert z A) ∧ x ∈ t ∧ z ∈ t := by
    obtain ⟨t,ht,inc,xt⟩ := blocked (single z hz) (Subset.refl _) (pairs x hx z hz xz)
    refine ⟨t,ht,inc,xt,?_⟩
    by_contra no
    apply single x hx t ht
    intro a ha
    rcases mem_insert.mp (inc ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => no (e ▸ ha)))
  have cl (x) (hx : x ∈ T) (z) (hz : z ∈ T) (xz : x ≠ z) : G.Adj x z := by
    obtain ⟨t,ht,_,xt,zt⟩ := both x hx z hz xz
    exact ht.1.1 xt zt xz
  refine ⟨cl,?_⟩
  intro three x hx
  have witnesses (z) (hz : z ∈ T.erase x) :
      ∃ a ∈ A.filter (G.Adj x), G.Adj z a ∧
        ∀ w ∈ T.erase x, w ≠ z → ¬ G.Adj w a := by
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    obtain ⟨t,ht,inc,xt,zt'⟩ := both x hx z zt zx.symm
    have other : 1 < (T.erase x).card := by
      have := card_erase_add_one hx
      omega
    obtain ⟨y,hy,yz⟩ := exists_mem_ne other z
    obtain ⟨yx,yt⟩ := mem_erase.mp hy
    obtain ⟨a,ha,ya⟩ := misses ht y
    have ax : a ≠ x := fun e => ya (e.symm ▸ cl y yt x hx yx)
    have az : a ≠ z := fun e => ya (e.symm ▸ cl y yt z zt yz)
    have aa : a ∈ A :=
      (mem_insert.mp ((mem_insert.mp (inc ha)).resolve_left ax)).resolve_left az
    refine ⟨a,mem_filter.mpr ⟨aa,ht.1.1 xt ha ax.symm⟩,ht.1.1 zt' ha az.symm,?_⟩
    intro w hw wz wa
    obtain ⟨wx,wt⟩ := mem_erase.mp hw
    obtain ⟨b,hb,wb⟩ := misses ht w
    have bx : b ≠ x := fun e => wb (e.symm ▸ cl w wt x hx wx)
    have bz : b ≠ z := fun e => wb (e.symm ▸ cl w wt z zt wz)
    have ba : b ≠ a := fun e => wb (e.symm ▸ wa)
    have bb : b ∈ A :=
      (mem_insert.mp ((mem_insert.mp (inc hb)).resolve_left bx)).resolve_left bz
    exact ind b bb a aa (ht.1.1 hb ha ba)
  have : Nonempty (Fin n) := ⟨x⟩
  choose! f hf using witnesses
  apply card_le_card_of_injOn f
  · exact fun z hz => (hf z hz).1
  intro z hz w hw same
  by_contra ne
  exact (hf z hz).2.2 w hw (Ne.symm ne) (same.symm ▸ (hf w hw).2.1)

set_option maxHeartbeats 2800000 in
private lemma addMarked {x : Fin n} (cap : ∀ T, Free G T → T.card ≤ 13)
    (out : ∀ y ∈ U, y ∉ A) :
    (A.filter (G.Adj x)).card + (U.filter (G.Adj x)).card ≤ 13 := by
  have dis : Disjoint (A.filter (G.Adj x)) (U.filter (G.Adj x)) :=
    disjoint_left.mpr fun y ha hu => out y (mem_filter.mp hu).1 (mem_filter.mp ha).1
  rw [← card_union_of_disjoint dis]
  apply le_trans _ (cap _ (starCap65 G x))
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with a|u
  · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩

set_option maxHeartbeats 2800000 in
/-- With eleven neighbours, take a largest non-neighbourhood in U.
The number of distinct star witnesses offsets its size in the degree
bound at any one of its members. -/
theorem loneSharp (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 13) (y : Fin n) (py : Pure G y) :
    let A := univ.filter (G.Adj y)
    let U := Aᶜ.filter (fun x => ∀ a ∈ A, G.Adj x a → Active G x a)
    (A.card = 13 → U.card = 0) ∧ (A.card = 12 → U.card ≤ 7) ∧
    (A.card = 11 → U.card ≤ 16) := by
  intro A U
  have out (x) (hx : x ∈ U) : x ∉ A := mem_compl.mp (mem_filter.mp hx).1
  have ind (x) (hx : x ∈ A) (z) (hz : z ∈ A) : ¬ G.Adj x z :=
    fun e => py x ⟨(mem_filter.mp hx).2,z,(mem_filter.mp hz).2,e⟩
  have single (x) (hx : x ∈ U) : Free G (insert x A) :=
    loneSingle ind (mem_filter.mp hx).2
  have count (x) (hx : x ∈ U) (z) (hz : z ∈ U) (xz : x ≠ z) :
      (insert x (insert z A)).card = A.card+2 := by
    rw [card_insert_of_notMem (by simp [xz,out x hx]),card_insert_of_notMem (out z hz)]
  refine ⟨?_,?_,?_⟩
  · intro deg
    by_contra nz
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    have h := cap _ (single x hx)
    rw [card_insert_of_notMem (out x hx)] at h
    omega
  · intro deg
    by_contra! large
    have pairs (x) (hx : x ∈ U) (z) (hz : z ∈ U) (xz : x ≠ z) :
        ¬ Free G (insert x (insert z A)) := by
      intro f
      have h := cap _ f
      rw [count x hx z hz xz] at h
      omega
    obtain ⟨cl,high⟩ := loneWitness ind single pairs
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    have left := high (by omega) x hx
    have right : (U.erase x).card ≤ (U.filter (G.Adj x)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨zx,zu⟩ := mem_erase.mp hz
      exact mem_filter.mpr ⟨zu,cl x hx z zu zx.symm⟩
    have := addMarked (x := x) cap out
    have := card_erase_add_one hx
    omega
  intro deg
  by_contra! large
  let T := fun z => (U.erase z).filter fun x => ¬ G.Adj z x
  have cover (z) (hz : z ∈ U) :
      (T z).card + (U.filter (G.Adj z)).card + 1 = U.card := by
    have same : (U.erase z).filter (G.Adj z) = U.filter (G.Adj z) := by
      ext a
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    have eq := card_filter_add_card_filter_not (s := U.erase z) (G.Adj z)
    rw [same] at eq
    have := card_erase_add_one hz
    unfold T
    omega
  obtain ⟨z,hz,maximal⟩ := U.exists_max_image (fun z => (T z).card)
    (card_pos.mp (by omega : 0 < U.card))
  have three : 3 ≤ (T z).card := by
    have := cover z hz
    have := addMarked (x := z) cap out
    omega
  have subset : T z ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
  have pairs (x) (hx : x ∈ T z) (w) (hw : w ∈ T z) (xw : x ≠ w) :
      ¬ Free G (insert x (insert w A)) := by
    intro free
    obtain ⟨hx',zx⟩ := mem_filter.mp hx
    obtain ⟨hw',zw⟩ := mem_filter.mp hw
    obtain ⟨xz,xu⟩ := mem_erase.mp hx'
    obtain ⟨wz,wu⟩ := mem_erase.mp hw'
    have larger : Free G (insert z (insert x (insert w A))) := by
      by_contra bad
      obtain ⟨t,ht,sub,zt⟩ := blocked free (Subset.refl _) bad
      apply single z hz t ht
      intro b hb
      rcases mem_insert.mp (sub hb) with e|h
      · exact mem_insert.mpr (.inl e)
      apply mem_insert_of_mem
      rcases mem_insert.mp h with e|h
      · exact (zx (ht.1.1 zt (e ▸ hb) xz.symm)).elim
      rcases mem_insert.mp h with e|h
      · exact (zw (ht.1.1 zt (e ▸ hb) wz.symm)).elim
      exact h
    have bound := cap _ larger
    rw [card_insert_of_notMem (by simp [xz.symm,wz.symm,out z hz]),count x xu w wu xw] at bound
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T z).card by omega)
  have high := (loneWitness ind (fun a ha => single a (subset ha)) pairs).2 three x hx
  have low := maximal x (subset hx)
  have := card_erase_add_one hx
  have := cover x (subset hx)
  have := addMarked (x := x) cap out
  omega

set_option maxHeartbeats 2800000 in
theorem loneLimit (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 13) (y : Fin n) (py : Pure G y) :
    let A := univ.filter (G.Adj y)
    let U := Aᶜ.filter (fun x => ∀ a ∈ A, G.Adj x a → Active G x a)
    (A.card = 13 → U.card = 0) ∧ (A.card = 12 → U.card ≤ 7) ∧
    (A.card = 11 → U.card ≤ 21) := by
  obtain ⟨first,second,third⟩ := loneSharp G cap y py
  exact ⟨first,second,fun h => (third h).trans (by decide)⟩

end Weighted151.P65

/- Combine two estimates on the number of edges leaving the support. -/
namespace Weighted151.P65.Strong73b
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2800000 in
private lemma feeBound {g k d u : ℕ} (k12 : k ≤ 12) (kd : k ≤ d) (d13 : d ≤ 13)
    (info : g = 0 →
      (11 ≤ d → 2*(73-d-u) + d + 8*k ≤ 13*d + d*(14-d) + 2) ∧
      (d = 13 → u = 0) ∧ (d = 12 → u ≤ 7) ∧ (d = 11 → u ≤ 21))
    (pos : g = 0 ∨ 5 ≤ g) :
    30*k ≤ 180 + 3*(k*(min 9 g + 2*(13-d))) := by
  rcases pos with zero | large
  · obtain ⟨bound,h13,h12,h11⟩ := info zero
    have m : min 9 g = 0 := by omega
    rw [m,zero_add]
    by_cases ge : 11 ≤ d
    · have h := bound ge
      interval_cases d <;> norm_num at h ⊢ <;> omega
    have le := Nat.mul_le_mul_left k (by omega : 6 ≤ 2*(13-d))
    omega
  have le := Nat.mul_le_mul_left k (by omega : 5 ≤ min 9 g + 2*(13-d))
  omega


set_option maxHeartbeats 2800000 in
theorem aggregate {n : ℕ} (G J : SimpleGraph (Fin n)) (hn : n = 73)
    (cap : ∀ T, Free G T → T.card ≤ 13)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (h : Surplus G J) (lower : Lower G J) :
    let q := fun x => (univ.filter (J.Adj x)).card
    let B := univ.filter fun x => 0 < q x
    let H := B.filter fun x => 9 ≤ q x
    76*B.card + 21*(∑ x ∈ B, (q x - 8)) + 24*H.card +
      30*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤ 180*Bᶜ.card ∧
      B.card ≤ 51 ∧ J.edgeFinset.card ≤ 205 := by
  intro q B H
  let k := fun y => (B.filter (G.Adj y)).card
  let p := fun y => (univ.filter (Active G y)).card
  let g := fun y => min 9 (p y)
  let d := fun y => (univ.filter (G.Adj y)).card
  let cost := fun y => k y * (g y + 2*(13-d y))
  let delta := fun x => 3*(q x-8) + (if 9 ≤ p x then 8 else 0) + 6*(13-d x)
  let z := fun x => (Bᶜ.filter (G.Adj x)).card
  have total := uncharged_full G J hn cap h
  change 18*B.card + (∑ x ∈ B, delta x) + 6*((J.cliqueFinset 3).card - J.edgeFinset.card) +
    (∑ y ∈ Bᶜ, cost y) ≤ 8*(∑ y ∈ Bᶜ, k y) at total
  have sp := (sparse G J hn h).1
  change 20*J.edgeFinset.card + _ + _ ≤ 84*B.card at sp
  obtain ⟨sub,bad,least,_,big,act,_,budget,_⟩ := h
  obtain ⟨twelve,eleven⟩ := cut_eleven G J hn cap sub bad least big
  have inc (x) : univ.filter (J.Adj x) ⊆ univ.filter (Active G x) := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    obtain ⟨z,xz,yz⟩ := act x y xy
    exact mem_filter.mpr ⟨mem_univ _,sub xy,z,sub xz,sub yz⟩
  have many (x) (hx : x ∈ B) := (big x hx).trans (card_le_card (inc x))
  have localBound (y) (_hy : y ∈ Bᶜ) : 30*k y ≤ 180 + 3*cost y := by
    let A := univ.filter (G.Adj y)
    let U := Aᶜ.filter (fun x => ∀ a ∈ A, G.Adj x a → Active G x a)
    refine feeBound (g:=p y) (d:=d y) (u:=U.card) (twelve y)
      (card_le_card (filter_subset_filter _ (subset_univ _))) (cap _ (starCap65 G y)) ?_ (pos y)
    intro pure
    have py : Pure G y := by
      intro x yx
      have ne : 0 < p y := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,yx⟩⟩
      omega
    exact ⟨loneCount G hn cap B many y py,loneLimit G cap y py⟩
  have pay := sum_le_sum localBound
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at pay
  have swap : (∑ x ∈ B, z x) = ∑ y ∈ Bᶜ, k y := by
    unfold z k
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ =>
      sum_congr rfl fun y _ => by simp only [G.adj_comm y x]
  change 11 * B.card + 6 * (∑ x ∈ B, (q x - 8)) + 6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    3*(∑ x ∈ B, z x) at lower
  have charge : (∑ x ∈ B, (3*(q x - 8) + if 9 ≤ q x then 8 else 0)) ≤ ∑ x ∈ B, delta x := by
    refine sum_le_sum fun x _ => ?_
    have qp : q x ≤ p x := card_le_card (inc x)
    unfold delta
    split_ifs <;> omega
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at charge
  change 3*(∑ x ∈ B, (q x - 8)) + H.card*8 ≤ ∑ x ∈ B, delta x at charge
  have upper : 76*B.card + 21*(∑ x ∈ B, (q x - 8)) + 24*H.card +
      30*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤ 180*Bᶜ.card := by omega
  refine ⟨upper,?_⟩
  clear charge total pay lower swap
  have sz := card_le_univ B
  rw [Fintype.card_fin] at sz
  rw [card_compl,Fintype.card_fin] at upper
  have sum : (∑ x ∈ B, q x) = 2*J.edgeFinset.card := by
    rw [sum_subset (s₂ := univ) (subset_univ _) (by
      intro x _ hx
      exact Nat.eq_zero_of_not_pos fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))]
    rw [← J.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun x _ => ?_
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext y
    simp
  have link : (∑ x ∈ B, q x) = ∑ x ∈ B, (8 + (q x - 8)) :=
    sum_congr rfl fun x hx => (Nat.add_sub_of_le (big x hx)).symm
  rw [sum, sum_add_distrib, sum_const, smul_eq_mul] at link

  have dh : (∑ x ∈ B, (q x - 8)) ≤ ∑ x ∈ B, (if 9 ≤ q x then 3 else 0) := by
    refine sum_le_sum fun x hx => ?_
    have le : q x ≤ 11 := by
      apply le_trans _ (eleven x hx)
      refine card_le_card fun y hy => ?_
      have xy := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_filter.mpr
        ⟨mem_univ _,xy.symm⟩⟩⟩,sub xy⟩
    split <;> omega
  rw [← sum_filter, sum_const, smul_eq_mul] at dh
  change (∑ x ∈ B, (q x - 8)) ≤ H.card * 3 at dh
  omega

end Weighted151.P65.Strong73b

namespace ExcessSupport151
open Finset SimpleGraph Assignment61 Weighted151.P65 Weighted151.P65.Strong73b
open scoped Classical

def H3 : Prop := ∀ (n b : ℕ) (G : SimpleGraph (Fin n)),
  let p := fun v => (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  (∀ v, p v = 0 ∨ 5 ≤ p v) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  ∃ J : SimpleGraph (Fin n),
    let q := fun x => (univ.filter (J.Adj x)).card
    let B := univ.filter fun x => 0 < q x
    let good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
    J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
    (∀ x ∈ B, 8 ≤ q x) ∧
    (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧ B.Nonempty ∧
    (n = 73 → b = 13 → B.card ≤ 51 ∧ J.edgeFinset.card ≤ 205 ∧
      6*B.card ≤ 10*(B.filter fun x => q x = 8).card)

set_option maxHeartbeats 2500000 in
theorem third : H3 := by
  intro n b G p cap positive nh
  have pe (v) : p v = (univ.filter (Weighted151.Active G v)).card := by
    unfold p
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,Weighted151.Active]
  have pos (v) : (univ.filter (Weighted151.Active G v)).card = 0 ∨
      5 ≤ (univ.filter (Weighted151.Active G v)).card := by
    rw [← pe v]
    exact positive v
  by_cases special : n = 73 ∧ b = 13
  · obtain ⟨hn,rfl⟩ := special
    obtain ⟨J,h⟩ := surplus_of_no_hit G hn (saved73 G hn cap pos) pos cap nh
    have bd := lower G J hn pos cap h
    obtain ⟨size,edges⟩ := (aggregate G J hn cap pos h bd).2
    obtain ⟨sub,fail,least,hall,big,act,nonempty,budget,_⟩ := h
    refine ⟨J,sub,fail,least,hall,big,act,nonempty,fun _ _ => ⟨size,edges,?_⟩⟩
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) budget
  obtain ⟨J,sub,fail,least,hall,two,many⟩ := Order61.step1 n G nh
  have act (v x) (vx : J.Adj v x) : ∃ z, J.Adj v z ∧ J.Adj x z := by
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two v x vx))
    exact ⟨z,(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let B := univ.filter fun x => 0 < q x
  have big (x) (m : x ∈ B) : 8 ≤ q x := (many x (card_pos.mp (mem_filter.mp m).2)).1
  have nonempty : B.Nonempty := by
    by_contra empty
    apply fail
    refine ⟨⊥,bot_le,?_,?_⟩
    · intro t ht
      obtain ⟨x,y,z,xy,_⟩ := is3Clique_iff.mp ht
      exact xy
    intro t ht cl
    obtain ⟨x,y,xt,yt,ne⟩ := one_lt_card_iff.mp ht.2
    have xy : J.Adj x y := cl xt yt ne
    exact (empty ⟨x,mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩⟩⟩⟩).elim
  exact ⟨J,sub,fail,least,hall,big,act,nonempty,fun hn hb => (special ⟨hn,hb⟩).elim⟩

end ExcessSupport151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  exact ExcessSupport151.third
