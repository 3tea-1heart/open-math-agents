import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic.Eval

-- Step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390101
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389854
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390834
-- Normalization adapted from our H1 proof, which uses the work of
-- Credit: @winsid96

-- The center argument strengthens the period bounds used in these proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389487
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the question of Grytczuk, Kordulewski and Niewiadomski.
-- Statement by @nlhoahiep. Uses the shift comparisons of @yaosio and
-- the prefix reductions of @winsid96, who proposed the bound in #387509.

/- Twenty-four gaps, eleven choices. A row represents a family of words.
   Each bit position represents one member of the family. At every step
   we try all four letters, check suffix squares and track which insertions
   remain legal. A family member can be discarded as soon as enough
   insertions survive even after accounting for every later loss.

   The final computation uses intermediate data for space efficiency.
   Each transition is proved by kernel reduction. The only input words
   are the normalized beginnings 01021 and 01023. -/

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)

abbrev Word := List (Fin 4)
abbrev Pair := ℕ × Fin 4

def addAt (x : Word) (r : Pair) := x.take r.1 ++ r.2 :: x.drop r.1

def goal (B : ℕ) (x : Word) : Prop :=
  ∃ S : Finset Pair, 11 ≤ S.card ∧ ∀ r ∈ S, r.1 < B ∧ SquareFree (addAt x r)

def hit (y : Word) (i p : ℕ) : Prop :=
  1 ≤ p ∧ i + 2*p ≤ y.length ∧ ∀ j, j < p → y[i+j]? = y[i+p+j]?

abbrev VW := List (ℕ × ℕ)

def Reps (W : VW) (x : Word) (t k : ℕ) : Prop :=
  W.length = t ∧ ∀ i, i < t →
   (W[i]!.1.testBit k = ((x[i]?).getD 0).val.testBit 0 ∧
    W[i]!.2.testBit k = ((x[i]?).getD 0).val.testBit 1)

def Valid (L : List ℕ) (x : Word) (t k : ℕ) : Prop :=
  L.length = 4*(min t 24) ∧ ∀ g, g < min t 24 → ∀ c : Fin 4,
    L[4*g+c.val]!.testBit k = true → SquareFree (addAt (x.take t) (g,c))

def neq (u v : ℕ × ℕ) : ℕ := (u.1 ^^^ v.1) ||| (u.2 ^^^ v.2)

lemma neqBit {u v : ℕ × ℕ} {k : ℕ} :
    (neq u v).testBit k = false ↔
    u.1.testBit k = v.1.testBit k ∧ u.2.testBit k = v.2.testBit k := by
  simp only [neq, Nat.testBit_or, Nat.testBit_xor]
  cases u.1.testBit k <;> cases u.2.testBit k <;>
    cases v.1.testBit k <;> cases v.2.testBit k <;> decide

lemma small_eq (a b : Fin 4) :
    (a.val.testBit 0 = b.val.testBit 0 ∧ a.val.testBit 1 = b.val.testBit 1) ↔ a = b := by
  revert a b
  decide

lemma represented_eq {W : VW} {x : Word} {t k i j : ℕ}
    (hw : Reps W x t k) (hi : i < t) (hj : j < t) (hl : t ≤ x.length) :
    (neq W[i]! W[j]!).testBit k = false ↔ x[i]? = x[j]? := by
  rw [neqBit, (hw.2 i hi).1, (hw.2 j hj).1, (hw.2 i hi).2, (hw.2 j hj).2, small_eq,
      List.getElem?_eq_getElem (hi.trans_le hl), List.getElem?_eq_getElem (hj.trans_le hl)]
  simp

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1 (failure)

/-- For a square whose first half contains the inserted letter,
the part to its right agrees exactly with its translate by the period. -/
private lemma rightMatch {x : Word} {r : Pair} {i p : ℕ}
    (hx : SquareFree x) (hg : r.1 < i+p) (h : hit (addAt x r) i p) :
    i ≤ r.1 ∧ (∀ j, r.1 ≤ j → j+1 < i+p → x[j]? = x[j+p]?) ∧
      some r.2 = x[r.1+p-1]? := by
  have endp := h.2.1
  simp only [addAt, List.length_append, List.length_take,
    List.length_cons, List.length_drop] at endp
  have pos := h.1
  have le : r.1 ≤ x.length := by omega
  have eq (j : ℕ) (lo : i ≤ j) (hi : j < i+p) : (addAt x r)[j]? = (addAt x r)[j+p]? := by
    have e := h.2.2 (j-i) (by omega)
    rwa [show i+(j-i) = j by omega, show i+p+(j-i) = j+p by omega] at e
  have left := (through (c := r.2) hx le i p pos (by omega) eq).1
  refine ⟨left, ?_, ?_⟩
  · intro j lo hi
    have e := eq (j+1) (by omega) hi
    unfold addAt at e
    rwa [ins_get _ _ _ le, ins_get _ _ _ le, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), show j+1+p-1 = j+p by omega] at e
  · have e := eq _ left hg
    unfold addAt at e
    rwa [ins_get _ _ _ le, ins_get _ _ _ le, if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega)] at e
-- A loss at the same period and a smaller gap forces equal neighbors.
private lemma neighborLoss {x : Word} {s : Pair} {g i p : ℕ}
    (hg : g < s.1) (hp : s.1 < i+p)
    (R : ∀ j, g ≤ j → j+1 < i+p → x[j]? = x[j+p]?)
    (C : some s.2 = x[s.1+p-1]?) : hit (addAt x s) (s.1-1) 1 := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp C.symm
  have hs : s.1 ≤ x.length := by omega
  refine ⟨le_rfl, ?_, ?_⟩
  · unfold addAt
    rw [size _ _ _ hs]
    omega
  intro j hj
  have E := R (s.1-1) (by omega) (by omega)
  rw [show s.1-1+p = s.1+p-1 by omega, ← C] at E
  unfold addAt
  rw [show s.1-1+j = s.1-1 by omega, show s.1-1+1+j = s.1 by omega,
    ins_get _ _ _ hs, ins_get _ _ _ hs, if_pos (by omega),
    if_neg (by omega), if_pos rfl]
  exact E

/-- If both centers lie past the same threshold, even short periods
are separated. A too-small difference forces a square in the old word. -/
private lemma centerStep {x : Word} {r s : Pair} {i j p q a b : ℕ}
    (hx : SquareFree x) (hab : a ≤ b)
    (hr : r.1 < a) (hs : s.1 < a) (hne : r ≠ s)
    (hp : b ≤ i+p) (hq : b ≤ j+q) (hpq : p ≤ q)
    (R : hit (addAt x r) i p) (S : hit (addAt x s) j q)
    (nr : 0 < r.1 → ¬hit (addAt x r) (r.1-1) 1)
    (ns : 0 < s.1 → ¬hit (addAt x s) (s.1-1) 1) :
    p + max b p + 1 - a ≤ q := by
  obtain ⟨_, rr, cr⟩ := rightMatch hx (by omega) R
  obtain ⟨_, rs, cs⟩ := rightMatch hx (by omega) S
  rcases hpq.eq_or_lt with eq | lt
  · subst q
    exfalso
    rcases lt_trichotomy r.1 s.1 with e | e | e
    · exact ns (by omega) (neighborLoss e (by omega) rr cs)
    · rw [e, ← cs] at cr
      exact hne (Prod.ext e (Option.some.inj cr))
    · exact nr (by omega) (neighborLoss e (by omega) rs cr)
  by_contra bad
  have hsj := S.2.1
  unfold addAt at hsj
  rw [size _ _ _ (show s.1 ≤ x.length by
    obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp cs.symm
    omega)] at hsj
  apply (sf_iff x).mp hx (a-1+p) (q-p) (by omega) (by omega)
  intro k lo hi
  have h := rr (k-p) (by omega) (by omega)
  have h' := rs (k-p) (by omega) (by omega)
  rw [show k-p+p = k by omega] at h
  rw [show k-p+q = k+(q-p) by omega] at h'
  exact h.symm.trans h'

/-- Lower bounds for successive periods, beginning with the distance
from the last gap to the first possible center. -/
def tier (a b : ℕ) : ℕ → ℕ
  | 0 => b+1-a
  | k+1 => let p := tier a b k; p + max b p + 1 - a

private lemma tierBound {a b : ℕ} (f : Pair → ℕ) {W : Finset Pair}
    (k : ℕ) (hc : k < W.card) (low : ∀ r ∈ W, b+1-a ≤ f r)
    (step : ∀ r ∈ W, ∀ s ∈ W, r ≠ s → f r ≤ f s → f r + max b (f r) + 1 - a ≤ f s) :
    ∃ r ∈ W, tier a b k ≤ f r := by
  induction k generalizing W with
  | zero =>
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hc
    exact ⟨r, hr, low r hr⟩
  | succ k ih =>
    obtain ⟨s, hs, maxs⟩ := W.exists_max_image f (Finset.card_pos.mp (by omega))
    have sub : ∀ r ∈ W.erase s, r ∈ W := fun _ h => (Finset.mem_erase.mp h).2
    obtain ⟨r, hr, hl⟩ := ih (W := W.erase s) (by rw [Finset.card_erase_of_mem hs]; omega)
      (fun r h => low r (sub r h)) (fun r h u g => step r (sub r h) u (sub u g))
    have e := step r (sub r hr) s hs (Finset.mem_erase.mp hr).1 (maxs r (sub r hr))
    refine ⟨s, hs, ?_⟩
    rw [tier]
    omega

theorem finishCenter {x : Word} {a b : ℕ} (hx : SquareFree x) (hn : x.length = 82)
    (hab : a ≤ b) (ha : a ≤ 24) (S : Finset Pair) (hs : 11 ≤ S.card)
    (hg : ∀ r ∈ S, r.1 < a)
    (hf : ∀ r ∈ S, ∀ i p, hit (addAt x r) i p → b ≤ i+p)
    (hd : 41 < tier a b (S.card-11)) : goal 24 x := by
  classical
  let good := fun r : Pair => SquareFree (addAt x r)
  let W := S.filter fun r => ¬good r
  refine ⟨S.filter good, ?_, ?_⟩
  · by_contra small
    have split : (S.filter good).card + W.card = S.card :=
      Finset.card_filter_add_card_filter_not good
    have sub : ∀ r ∈ W, r ∈ S := fun _ h => (Finset.mem_filter.mp h).1
    have lost (r : Pair) (h : r ∈ W) : ∃ i p, hit (addAt x r) i p := by
      have gap := hg r (sub r h)
      obtain ⟨i,p,hp,hi,e⟩ := failure x r (by omega) (Finset.mem_filter.mp h).2
      refine ⟨i, p, hp, ?_, ?_⟩
      · unfold addAt
        rwa [size _ _ _ (by omega)]
      intro j hj
      rw [show i+p+j = i+j+p by omega]
      exact e _ (by omega) (by omega)
    choose! i p H using lost
    have limits := fun r hr => hf r (sub r hr) (i r) (p r) (H r hr)
    have noOne (r : Pair) (hr : r ∈ W) (pos : 0 < r.1) : ¬hit (addAt x r) (r.1-1) 1 := by
      intro h
      have := hf r (sub r hr) _ _ h
      have g := hg r (sub r hr)
      omega
    have low (r : Pair) (hr : r ∈ W) : b+1-a ≤ p r := by
      have g := hg r (sub r hr)
      have lim := limits r hr
      have start := (rightMatch hx (by omega) (H r hr)).1
      omega
    obtain ⟨r,hr,hl⟩ := tierBound p (S.card-11) (by omega) low (fun r h s t ne le =>
      centerStep hx hab (hg r (sub r h)) (hg s (sub s t)) ne (limits r h) (limits s t)
        le (H r h) (H s t) (noOne r h) (noOne s t))
    have gap := hg r (sub r hr)
    have en := (H r hr).2.1
    unfold addAt at en
    rw [size _ _ _ (by omega)] at en
    omega
  · intro r hr
    obtain ⟨mem, ok⟩ := Finset.mem_filter.mp hr
    exact ⟨(hg r mem).trans_le ha, ok⟩
end Eleven

namespace Eleven
lemma tier_mono (a b : ℕ) : Monotone (tier a b) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => rw [tier, tier]; omega
  | succ k h =>
    change tier a b (k+1) ≤ tier a b (k+1+1)
    exact Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.add_le_add h (max_le_max le_rfl h)) 1) a
end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

/-- A column stores one bit from each word. Swaps move a batch of active
lanes down by a common distance. Each swap checks both that nothing falls
off the end and that its destination does not collide with a stationary lane. -/
def shiftGroup (d s v u : ℕ) : ℕ :=
  (u &&& s) ||| ((u &&& v) >>> d)

def Preserves (m m' : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k, m.testBit k = true →
    ∃ j, m'.testBit j = true ∧ ∀ u : ℕ, (f u).testBit j = u.testBit k

lemma shiftGroup_ok {d m v : ℕ} (h : (v >>> d) <<< d = v)
    (hc : (m ^^^ v) &&& (v >>> d) = 0) :
    Preserves m ((m ^^^ v) ||| (v >>> d)) (shiftGroup d (m ^^^ v) v) := by
  intro k hk
  by_cases hv : v.testBit k = true
  · have hv' := congrArg (fun u : ℕ => u.testBit k) h
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hv] at hv'
    have hdk : d ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hv').1
    have hsum : d + (k-d) = k := by omega
    have col := congrArg (fun u : ℕ => u.testBit (k-d)) hc
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hsum, hv, Bool.and_true, Nat.zero_testBit] at col
    refine ⟨k-d, ?_, fun u => ?_⟩
    · simp [Nat.testBit_or, Nat.testBit_shiftRight, hsum, hv]
    · simp [shiftGroup, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and,
        col, hsum, hv]
  · have hs : (m ^^^ v).testBit k = true := by simp [Nat.testBit_xor, hk, hv]
    have col := congrArg (fun u : ℕ => u.testBit k) hc
    rw [Nat.testBit_and, hs, Bool.true_and, Nat.testBit_shiftRight, Nat.zero_testBit] at col
    refine ⟨k, ?_, fun u => ?_⟩
    · simp [Nat.testBit_or, hs]
    · simp [shiftGroup, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and, hs, col]

/-- Scan parity of holes below each lane to suggest groups to move. The
suggestion is untrusted. Correctness only uses the two collision tests. -/
def parity (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, h => h
  | r+1, d, h => parity cap r (d+d) (h ^^^ ((h <<< d) &&& cap))

def compact (cap r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × (ℕ → ℕ)
  | 0, _, m, _ => (m, id)
  | k+1, d, m, h =>
    if h = 0 then (m, id) else
    let b := parity cap r 1 h
    let v := m &&& b
    let s := m ^^^ v
    if (v >>> d) <<< d = v ∧ s &&& (v >>> d) = 0 then
      let z := compact cap r k (d+d) (s ||| (v >>> d)) (h ^^^ (h &&& b))
      (z.1, fun u => z.2 (shiftGroup d s v u))
    else (m, id)

lemma compact_ok (cap r k d m h : ℕ) :
    Preserves m (compact cap r k d m h).1 (compact cap r k d m h).2 := by
  induction k generalizing d m h with
  | zero => exact fun i hi => ⟨i, hi, fun _ => rfl⟩
  | succ k ih =>
    rw [compact]
    split
    · exact fun i hi => ⟨i, hi, fun _ => rfl⟩
    dsimp only
    split
    · rename_i checks
      intro i hi
      obtain ⟨j, hj, eq⟩ := shiftGroup_ok checks.1 checks.2 i hi
      obtain ⟨z, hz, keep⟩ := ih (d+d) _ (h ^^^ (h &&& parity cap r 1 h)) j hj
      exact ⟨z, hz, fun u => (keep _).trans (eq u)⟩
    · exact fun i hi => ⟨i, hi, fun _ => rfl⟩

end Eleven

namespace Eleven

def sizeProbe : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m =>
    let p := (1:ℕ) <<< n
    let hi := m >>> p
    let d := if hi = 0 then 0 else p
    d + sizeProbe n (m >>> d)

def width (m : ℕ) : ℕ :=
  let n := sizeProbe (if m = 0 then 0 else 24) m
  if m >>> n = 0 then n else m+1

lemma index_lt {m k : ℕ} (hm : m.testBit k = true) : k < width m := by
  rw [width]
  generalize sizeProbe (if m = 0 then 0 else 24) m = p
  split
  · rename_i h
    apply Nat.lt_of_not_ge
    intro ge
    have eq := congrArg (fun u : ℕ => u.testBit (k - p)) h
    rw [Nat.testBit_shiftRight, Nat.add_sub_of_le ge, hm, Nat.zero_testBit] at eq
    contradiction
  · apply Nat.lt_of_not_ge
    intro ge
    have he : m < 2^k := Nat.lt_trans (show m < k by omega) (Nat.lt_two_pow_self)
    rw [Nat.testBit_lt_two_pow he] at hm
    contradiction

def twice (n u : ℕ) : ℕ :=
  let a := u &&& ((1 <<< n)-1)
  a ||| (a <<< n)

def loc (n i : ℕ) (b : Bool) : ℕ := if b then i+n else i

lemma loc_lt {n i : ℕ} (hi : i < n) (b : Bool) : loc n i b < n+n := by
  unfold loc
  split <;> omega

lemma twiceBit {n i : ℕ} (hi : i < n) (u : ℕ) (b : Bool) :
    (twice n u).testBit (loc n i b) = u.testBit i := by
  have h₁ : ¬ i ≥ n := by omega
  have h₂ : ¬ i+n < n := by omega
  unfold twice
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and]
  simp only [
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  cases b <;> simp [loc, hi, h₁, h₂]

def clone (n u : ℕ) := twice (n+n) (twice n u)

def digit (n : ℕ) : ℕ := ((1 <<< n) - 1) <<< n

lemma digitBit {n i : ℕ} (hi : i < n) (b : Bool) :
    (digit n).testBit (loc n i b) = b := by
  unfold digit
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  cases b <;> simp [loc, hi, show ¬i ≥ n by omega]

def newLetter (n : ℕ) : ℕ × ℕ := (twice (n+n) (digit n), digit (n+n))

theorem branch {m k : ℕ} (hm : m.testBit k = true) (c : Fin 4) :
    ∃ j, (clone (width m) m).testBit j = true ∧
      (∀ u : ℕ, (clone (width m) u).testBit j = u.testBit k) ∧
      (newLetter (width m)).1.testBit j = c.val.testBit 0 ∧
      (newLetter (width m)).2.testBit j = c.val.testBit 1 := by
  let n := width m
  have hk := index_lt hm
  have h' := loc_lt hk (c.val.testBit 0)
  let j := loc (n+n) (loc n k (c.val.testBit 0)) (c.val.testBit 1)
  have cp (u : ℕ) : (clone n u).testBit j = u.testBit k :=
    (twiceBit h' _ _).trans (twiceBit hk _ _)
  exact ⟨j, (cp m).trans hm, cp, (twiceBit h' _ _).trans (digitBit hk _), digitBit h' _⟩

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

def suffixMask (t p : ℕ) (W : VW) : ℕ :=
  (List.range p).foldl (fun z j =>
    let i := t-2*p+j
    z ||| neq W[i]! W[i+p]!) 0

def suffixPass (t m : ℕ) (W : VW) : ℕ :=
  (List.range (t/2)).foldl (fun z j => z &&& suffixMask t (j+1) W) m

private lemma suffixMask_false {F : ℕ → ℕ} {L : List ℕ} {z k : ℕ}
    (h : (L.foldl (fun v j => v ||| F j) z).testBit k = false) :
    z.testBit k = false ∧ ∀ j ∈ L, (F j).testBit k = false := by
  induction L generalizing z with
  | nil => exact ⟨h, by simp⟩
  | cons i L ih =>
    obtain ⟨a, b⟩ := ih (z := z ||| F i) h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at a
    refine ⟨a.1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h'
    · exact a.2
    · exact b _ h'

private lemma suffixMask_ok {t p k : ℕ} {W : VW} {x : Word} (hx : SquareFree x)
    (ht : t ≤ x.length) (hw : Reps W x t k) (hp : 0 < p) (hd : 2*p ≤ t) :
    (suffixMask t p W).testBit k = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  unfold suffixMask at h
  have e := (suffixMask_false (F := fun j =>
    neq W[t-2*p+j]! W[t-2*p+j+p]!) h).2
  apply (sf_iff x).mp hx (t-2*p) p hp (by omega)
  intro i lo hi
  have q := e (i-(t-2*p)) (List.mem_range.mpr (by omega))
  rw [show t-2*p+(i-(t-2*p)) = i by omega] at q
  exact (represented_eq hw (by omega : i < t) (by omega : i+p < t) ht).mp q

lemma suffixPass_ok {t m k : ℕ} {W : VW} {x : Word} (hx : SquareFree x)
    (ht : t ≤ x.length) (hw : Reps W x t k) (hm : m.testBit k = true) :
    (suffixPass t m W).testBit k = true := by
  unfold suffixPass
  have h : ∀ j ∈ List.range (t/2), j < t/2 := fun _ h => List.mem_range.mp h
  generalize List.range (t/2) = L at h ⊢
  induction L generalizing m with
  | nil => exact hm
  | cons i L ih =>
    apply ih (m := m &&& suffixMask t (i+1) W)
    · rw [Nat.testBit_and, hm, suffixMask_ok hx ht hw (by omega) (by
        have := h i (by simp)
        omega)]
      rfl
    · exact fun j h' => h j (List.mem_cons_of_mem _ h')

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (size initial through)

/-- Keep only lanes passing every test in the half-open range. -/
def each (m lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec m (fun i z => z &&& f (lo+i)) (hi-lo)

lemma eachBit {k m lo hi : ℕ} {f : ℕ → ℕ} (h : (each m lo hi f).testBit k = true) :
    m.testBit k = true ∧ ∀ i, lo ≤ i → i < hi → (f i).testBit k = true := by
  let r (n : ℕ) : ℕ := Nat.rec m (fun i z => z &&& f (lo+i)) n
  have aux (n : ℕ) (hr : (r n).testBit k = true) :
      m.testBit k = true ∧ ∀ i, lo ≤ i → i < lo+n → (f i).testBit k = true := by
    induction n with
    | zero => exact ⟨hr,fun _ _ _ => by omega⟩
    | succ n ih =>
      change (r n &&& f (lo+n)).testBit k = true at hr
      rw [Nat.testBit_and, Bool.and_eq_true] at hr
      obtain ⟨hm,hh⟩ := ih hr.1
      refine ⟨hm,fun i h₁ h₂ => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ lo+n by omega) with hlt|he
      · exact hh i h₁ hlt
      · exact he.symm ▸ hr.2
  obtain ⟨hm,hh⟩ := aux (hi-lo) h
  exact ⟨hm, fun i h₁ h₂ => hh i h₁ (by omega)⟩

def runNeq : ℕ → VW → VW → ℕ
  | n+1, x::xs, y::ys => neq x y ||| runNeq n xs ys
  | _, _, _ => 0

def interval (W : VW) (i e d : ℕ) : ℕ :=
  runNeq (e-i) (W.drop i) (W.drop (i+d))

def unlike (v : ℕ × ℕ) (m : ℕ) (c : Fin 4) : ℕ :=
  (if c.val.testBit 0 then m ^^^ v.1 else v.1) |||
  (if c.val.testBit 1 then m ^^^ v.2 else v.2)

def differs (t g m i p : ℕ) (c : Fin 4) (W : VW) : ℕ :=
  if g < i+p then
    interval W i (min g (t+1-p)) (p-1) ||| interval W g (t-p) p |||
      (if g+p ≤ t then unlike W[g+p-1]! m c else 0)
  else
    interval W i (g-p) p ||| interval W (g-p+1) (t+1-p) (p-1) |||
      unlike W[g-p]! m c

private lemma intervalZero {W : VW} {x : Word} {t k i e d : ℕ}
    (hw : Reps W x t k) (lt : t ≤ x.length) (bound : e+d ≤ t)
    (eq : ∀ j, i ≤ j → j < e → x[j]? = x[j+d]?) :
    (interval W i e d).testBit k = false := by
  have aux (n i : ℕ) (hn : i+n ≤ e)
      (he : ∀ j, i ≤ j → j < e → x[j]? = x[j+d]?) :
      (runNeq n (W.drop i) (W.drop (i+d))).testBit k = false := by
    induction n generalizing i with
    | zero => simp [runNeq]
    | succ n ih =>
      have h₁ : i < W.length := by rw [hw.1]; omega
      have h₂ : i+d < W.length := by rw [hw.1]; omega
      have h := (represented_eq (i:=i) (j:=i+d) hw (by omega) (by omega) lt).mpr
        (he i le_rfl (by omega))
      rw [getElem!_pos W i h₁, getElem!_pos W (i+d) h₂] at h
      rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂, runNeq,
        Nat.testBit_or, h, Bool.false_or, show i+d+1=i+1+d by omega]
      exact ih (i+1) (by omega) (fun j a b => he j (by omega) b)
  by_cases h : i ≤ e
  · exact aux (e-i) i (by omega) eq
  · simp [interval, Nat.sub_eq_zero_of_le (le_of_not_ge h), runNeq]

private lemma unlikeZero {W : VW} {x : Word} {t k i m : ℕ} {c : Fin 4}
    (hw : Reps W x t k) (hm : m.testBit k = true) (hi : i < t)
    (eq : x[i]? = some c) : (unlike W[i]! m c).testBit k = false := by
  obtain ⟨a,b⟩ := hw.2 i hi
  simp only [eq, Option.getD_some, List.getElem!_eq_getElem?_getD] at a b
  cases h : c.val.testBit 0 <;> cases h' : c.val.testBit 1 <;>
    simp [unlike, h, h', Nat.testBit_or, Nat.testBit_xor, hm, a, b]

private lemma hitAt {x : Word} {g t i p : ℕ} {c : Fin 4}
    (eq : ∀ j, j < t+1-(i+p) → (addAt x (g,c))[i+j]? = (addAt x (g,c))[i+j+p]?)
    (j : ℕ) (l : i ≤ j) (r : j+p ≤ t) :
    (x.take g ++ c :: x.drop g)[j]? = (x.take g ++ c :: x.drop g)[j+p]? := by
  have e := eq (j-i) (by omega)
  rwa [show i+(j-i)=j by omega] at e

private lemma firstZero {W : VW} {x : Word} {m t k g i p : ℕ} {c : Fin 4}
    (hw : Reps W x t k) (hm : m.testBit k = true) (ht : t ≤ x.length)
    (hi : i ≤ g) (hp : 1 ≤ p) (hf : g < i+p) (gt : g ≤ x.length) (pt : p ≤ t)
    (eq : ∀ j, j < t+1-(i+p) → (addAt x (g,c))[i+j]? = (addAt x (g,c))[i+j+p]?) :
    (differs t g m i p c W).testBit k = false := by
  · rw [differs, if_pos hf, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff,
      Bool.or_eq_false_iff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply intervalZero hw ht (by omega)
      intro j a b
      have e := hitAt eq j a (by omega)
      rwa [ins_get _ _ _ gt, ins_get _ _ _ gt, if_pos (by omega), if_neg (by omega),
        if_neg (by omega), show j+p-1=j+(p-1) by omega] at e
    · apply intervalZero hw ht (by omega)
      intro j a b
      have e := hitAt eq (j+1) (by omega) (by omega)
      rwa [ins_get _ _ _ gt, ins_get _ _ _ gt, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), show j+1-1=j by omega,
        show j+1+p-1=j+p by omega] at e
    · split
      · apply unlikeZero hw hm (by omega)
        have e := hitAt eq g hi (by omega)
        rw [ins_get _ _ _ gt, ins_get _ _ _ gt, if_neg (by omega), if_pos rfl,
          if_neg (by omega), if_neg (by omega)] at e
        exact e.symm
      · exact Nat.zero_testBit k

lemma differsZero {W : VW} {x : Word} {m t k g i p : ℕ} {c : Fin 4}
    (hw : Reps W x t k) (hm : m.testBit k = true) (ht : t ≤ x.length)
    (hg : g ≤ t) (hi : i ≤ g) (hp : 1 ≤ p) (pt : p ≤ t) (late : t+1 ≤ i+2*p)
    (eq : ∀ j, j < t+1-(i+p) → (addAt x (g,c))[i+j]? = (addAt x (g,c))[i+j+p]?) :
    (differs t g m i p c W).testBit k = false := by
  have gt := hg.trans ht
  by_cases hf : g < i+p
  · exact firstZero hw hm ht hi hp hf gt pt eq
  rw [differs, if_neg hf, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff,
    Bool.or_eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply intervalZero hw ht (by omega)
    intro j a b
    have e := hitAt eq j a (by omega)
    rwa [ins_get _ _ _ gt, ins_get _ _ _ gt, if_pos (by omega), if_pos (by omega)] at e
  · apply intervalZero hw ht (by omega)
    intro j a b
    have e := hitAt eq j (by omega) (by omega)
    rwa [ins_get _ _ _ gt, ins_get _ _ _ gt, if_pos (by omega), if_neg (by omega),
      if_neg (by omega), show j+p-1=j+(p-1) by omega] at e
  · apply unlikeZero hw hm (by omega)
    have e := hitAt eq (g-p) (by omega) (by omega)
    rwa [ins_get _ _ _ gt, ins_get _ _ _ gt, show g-p+p=g by omega,
      if_pos (by omega), if_neg (by omega), if_pos rfl] at e

/-- For each period which could finish after the visible prefix but
have its second half start before b, reject lanes with no mismatch. -/
def future (t b g m : ℕ) (c : Fin 4) (W : VW) : ℕ :=
  each m (max ((t+3-g)/2) (t+3-b)) (min b (t+1)) fun p =>
    differs t g m (min g (b-1-p)) p c W

lemma futureSound {x : Word} {t b g m k : ℕ} {c : Fin 4} {W : VW}
    (hx : SquareFree x) (ht : t ≤ x.length) (hb : b ≤ t+1) (hg : g ≤ t)
    (hw : Reps W x t k) (hs : SquareFree (addAt (x.take t) (g,c)))
    (hf : (future t b g m c W).testBit k = true) (i p : ℕ)
    (h : hit (addAt x (g,c)) i p) : b ≤ i+p := by
  obtain ⟨hp, hend, heq⟩ := h
  have hfull : g ≤ x.length := hg.trans ht
  have hlen : (addAt x (g,c)).length = x.length + 1 := size x g c hfull
  have tw : (x.take t).length = t := by simp [ht]
  have prelen : (addAt (x.take t) (g,c)).length = t + 1 :=
    (size _ g c (by omega)).trans (by rw [tw])
  have matchAt : ∀ j, i ≤ j → j < i+p →
      (addAt x (g,c))[j]? = (addAt x (g,c))[j+p]? := by
    intro j h₁ h₂
    have he := heq (j-i) (by omega)
    rwa [show i+(j-i) = j by omega, show i+p+(j-i) = j+p by omega] at he
  have cross : i ≤ g ∧ g < i+2*p :=
    through (c := c) hx hfull i p hp (by omega) matchAt
  have late : t+1 < i+2*p := by
    by_contra hn
    apply (sf_iff _).mp hs i p hp (by omega)
    intro j h₁ h₂
    have pref : ∀ j, j ≤ t → (addAt (x.take t) (g,c))[j]? = (addAt x (g,c))[j]? :=
      initial x t g c ht hg
    rw [pref j (by omega), pref (j+p) (by omega)]
    exact matchAt j h₁ h₂
  by_contra bad
  unfold future at hf
  obtain ⟨hm,hf⟩ := eachBit hf
  have bit := hf p (by omega) (by omega)
  have zero : (differs t g m (min g (b-1-p)) p c W).testBit k = false := by
    apply differsZero hw hm ht hg (by omega) hp (by omega) (by omega)
    exact fun j hj => matchAt _ (by omega) (by omega)
  rw [zero] at bit
  contradiction

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (size initial through)

/-- Exclude precisely the new suffix squares that meet the insertion.
Here t is the number of original letters up to the new endpoint. -/
private def extendAt (t g m z : ℕ) (c : Fin 4) (W : VW) : ℕ :=
  each z ((t+2-g)/2) ((t+1)/2+1) fun p =>
    differs t g m (t+1-2*p) p c W

private lemma extendAtSound {x : Word} {W : VW} {t m g z k : ℕ} {c : Fin 4}
    (hg : g ≤ t) (hm : m.testBit k = true) (hw : Reps W x t k) (ht : t ≤ x.length)
    (h : (extendAt t g m z c W).testBit k = true)
    (i p : ℕ) (hi : i ≤ g) (he : i+2*p = t+1)
    (eq : ∀ j, i ≤ j → j < i+p → (addAt x (g,c))[j]? = (addAt x (g,c))[j+p]?) :
    False := by
  unfold extendAt at h
  have hh := (eachBit h).2 p (by omega) (by omega)
  rw [show t+1-2*p = i by omega] at hh
  have zero : (differs t g m i p c W).testBit k = false := by
    apply differsZero hw hm ht hg (by omega) (by omega) (by omega) (by omega)
    exact fun j hj => eq _ (by omega) (by omega)
  rw [zero] at hh
  contradiction

private def updateAt (t m : ℕ) (W : VW) (L : List ℕ) (g : ℕ) (c : Fin 4) : ℕ :=
  let z := if g+1 = t then extendAt g g m m c (W.take g) else L[4*g+c.val]!
  extendAt t g m z c W

def quartets (n : ℕ) (f : ℕ → Fin 4 → ℕ) : List ℕ :=
  (List.range n).flatMap fun g => [f g 0, f g 1, f g 2, f g 3]

lemma quartets_len (n : ℕ) (f : ℕ → Fin 4 → ℕ) : (quartets n f).length = 4*n := by
  induction n with
  | zero => simp [quartets]
  | succ n ih =>
    rw [quartets, List.range_succ, List.flatMap_append, List.length_append, ← quartets, ih]
    simp [Nat.mul_succ]

lemma quartets_eq {n g : ℕ} (f : ℕ → Fin 4 → ℕ) (hg : g < n) (c : Fin 4) :
    (quartets n f)[4*g+c.val]! = f g c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [quartets, List.range_succ, List.flatMap_append]
    change (quartets n f ++ [f n 0, f n 1, f n 2, f n 3])[4*g+c.val]! = f g c
    rw [List.getElem!_eq_getElem?_getD]
    rcases lt_or_eq_of_le (show g ≤ n by omega) with h|h
    · rw [List.getElem?_append_left (by rw [quartets_len];omega)]
      simpa only [List.getElem!_eq_getElem?_getD] using ih h
    · subst g
      rw [List.getElem?_append_right (by rw [quartets_len]; omega), quartets_len,
        Nat.add_sub_cancel_left]
      fin_cases c <;> rfl

def update (t m : ℕ) (W : VW) (L : List ℕ) : List ℕ :=
  quartets (min t 24) (updateAt t m W L)

private lemma earlier {t m : ℕ} {W : VW} {L : List ℕ} {x : Word} {k g : ℕ} {c : Fin 4}
    (hx : SquareFree x) (ht : t+1 ≤ x.length) (hm : m.testBit k = true)
    (hw : Reps W x (t+1) k) (hL : Valid L x t k) (hg : g < min (t+1) 24)
    (h : (updateAt (t+1) m W L g c).testBit k = true)
    (i p : ℕ) (hp : 1 ≤ p) (he : i+2*p ≤ t+2)
    (eq : ∀ j, i ≤ j → j < i+p → (addAt x (g,c))[j]? = (addAt x (g,c))[j+p]?) :
    False := by
  have cross := through (c := c) (g := g) hx (by omega) i p hp (by omega) eq
  by_cases full : i+2*p = t+2
  · exact extendAtSound (by omega) hm hw ht h i p cross.1 full eq
  unfold updateAt extendAt at h
  have prev := (eachBit h).1
  split at prev
  · have e : g = t := by omega
    subst g
    have hw' : Reps (W.take t) x t k := by
      refine ⟨by simp [hw.1],fun j hj => ?_⟩
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_take, hj] using hw.2 j (by omega)
    exact extendAtSound (by omega) hm hw' (by omega) prev i p cross.1 (by omega) eq
  · have sf := hL.2 g (by omega) c prev
    have len : (addAt (x.take t) (g,c)).length = t+1 := by
      have tw : (x.take t).length = t := by simp [show t ≤ x.length by omega]
      exact (size _ g c (by omega)).trans (by rw [tw])
    apply (sf_iff _).mp sf i p hp (by omega)
    intro j h₁ h₂
    have pref : ∀ j, j ≤ t → (addAt (x.take t) (g,c))[j]? = (addAt x (g,c))[j]? :=
      initial x t g c (by omega) (by omega)
    rw [pref j (by omega), pref (j+p) (by omega)]
    exact eq j h₁ h₂

lemma updateSound {t m : ℕ} {W : VW} {L : List ℕ} {x : Word} {k : ℕ}
    (hx : SquareFree x) (hl : x.length = 82) (ht : t < 82) (hm : m.testBit k = true)
    (hw : Reps W x (t+1) k) (hL : Valid L x t k) :
    Valid (update (t+1) m W L) x (t+1) k := by
  refine ⟨quartets_len _ _, ?_⟩
  intro g hg c h
  rw [update, quartets_eq _ hg c] at h
  have tw : (x.take (t+1)).length = t+1 := by simp [hl, ht]
  have len : (addAt (x.take (t+1)) (g,c)).length = t+2 :=
    (size _ g c (by omega)).trans (by rw [tw])
  apply (sf_iff _).mpr
  intro i p hp he eq
  apply earlier hx (by omega) hm hw hL hg h i p hp (by omega)
  intro j h₁ h₂
  have pref : ∀ j, j ≤ t+1 →
      (addAt (x.take (t+1)) (g,c))[j]? = (addAt x (g,c))[j]? :=
    initial x (t+1) g c (by omega) (by omega)
  rw [← pref j (by omega), ← pref (j+p) (by omega)]
  exact eq j h₁ h₂

end Eleven

namespace Eleven

/-- The number of masks set at lane k. -/
def ones (k : ℕ) (xs : List ℕ) : ℕ := (xs.filter fun x => x.testBit k).length

lemma ones_cons (k x : ℕ) (xs : List ℕ) :
    ones k (x :: xs) = (x.testBit k).toNat + ones k xs := by
  unfold ones
  cases h : x.testBit k <;> simp [h, Nat.add_comm]

/-- Combine the column in groups of three, keeping the parity and carrying
    one half of the remaining sum to the next column. -/
def compress : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | [x] => (x, [])
  | x :: y :: zs =>
    let z := compress zs
    let v := x ^^^ y
    (v ^^^ z.1, ((x &&& y) ||| (v &&& z.1)) :: z.2)

lemma compress_eq (k : ℕ) (xs : List ℕ) :
    ones k xs = ((compress xs).1.testBit k).toNat + 2 * ones k (compress xs).2 := by
  induction xs using compress.induct with
  | case1 => simp [compress, ones]
  | case2 x => simp [compress, ones_cons, show ones k [] = 0 from rfl]
  | case3 x y zs ih =>
    rw [ones_cons, ones_cons, ih, compress, ones_cons, Nat.testBit_or,
      Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor]
    cases x.testBit k <;> cases y.testBit k <;> cases (compress zs).1.testBit k <;>
      simp <;> omega

def unionMasks : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| unionMasks xs

lemma unionMasks_iff {k : ℕ} {xs : List ℕ} :
    (unionMasks xs).testBit k = true ↔ ∃ x ∈ xs, x.testBit k = true := by
  induction xs with
  | nil => simp [unionMasks]
  | cons x xs ih => simp [unionMasks, Nat.testBit_or, ih]

/-- Lanes where the number of set masks exceeds n. Each recursion
    divides the threshold by two. -/
def above : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | d+1, n, xs =>
    if n = 0 then unionMasks xs else
      let z := compress xs
      above d (n/2) (if n%2 = 0 then z.1 :: z.2 else z.2)

lemma above_sound {k d n : ℕ} {xs : List ℕ} (h : (above d n xs).testBit k = true) :
    n < ones k xs := by
  induction d generalizing n xs with
  | zero => simp [above] at h
  | succ d ih =>
    rw [above] at h
    split at h
    · subst n
      obtain ⟨x, hx, hb⟩ := unionMasks_iff.mp h
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hb⟩)
    · have e := ih h
      rw [compress_eq]
      have lo := Bool.toNat_le ((compress xs).1.testBit k)
      split at e
      · rw [ones_cons] at e
        omega
      · omega

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)

def decodePair (i : ℕ) : Pair := (i / 4, ⟨i%4, by omega⟩)

lemma decode_inj : Function.Injective decodePair := by
  intro i j h
  have hd : i/4 = j/4 := congrArg Prod.fst h
  have hm : i%4 = j%4 := congrArg (fun r : Pair => r.2.val) h
  omega

def maskAt (t b : ℕ) (W : VW) (L : List ℕ) (i : ℕ) : ℕ :=
  future t b (i/4) L[i]! (decodePair i).2 W

lemma maskAt_sound {x : Word} {t b i k : ℕ} {W : VW} {L : List ℕ}
    (hx : SquareFree x) (ht : t ≤ x.length) (hb : b ≤ t+1) (hi : i/4 < min t 24)
    (hw : Reps W x t k) (hL : Valid L x t k)
    (hm : (maskAt t b W L i).testBit k = true) :
    ∀ j p, hit (addAt x (decodePair i)) j p → b ≤ j+p := by
  have hv : L[i]!.testBit k = true := by
    unfold maskAt future at hm
    exact (eachBit hm).1
  have hs := hL.2 _ hi (decodePair i).2 (by
    rw [show 4*(i/4)+(decodePair i).2.val = i from Nat.div_add_mod i 4]
    exact hv)
  exact futureSound hx ht hb (by omega) hw hs hm


def grouped (t b a : ℕ) (W : VW) (L : List ℕ) : List ℕ :=
  quartets a (fun g c => future t b g L[4*g+c.val]! c W)

lemma grouped_eq (t b a : ℕ) (W : VW) (L : List ℕ) :
    grouped t b a W L = (List.range (4*a)).map
      (fun i => future t b (i/4) L[i]! ⟨i%4,by omega⟩ W) := by
  have he : (grouped t b a W L).length = 4*a := quartets_len _ _
  apply List.ext_getElem
  · rw [he, List.length_map, List.length_range]
  · intro i hi hj
    let c : Fin 4 := ⟨i%4, by omega⟩
    have hi' : i/4 < a := by omega
    rw [List.getElem_map, List.getElem_range, ← getElem!_pos (grouped t b a W L) i hi]
    have e := quartets_eq (fun g d => future t b g L[4*g+d.val]! d W) hi' c
    rw [show 4*(i/4)+c.val=i from Nat.div_add_mod i 4] at e
    exact e


def attemptCut (t : ℕ) (W : VW) (L : List ℕ) (a b n : ℕ) : ℕ :=
  if a ≤ b ∧ b ≤ t+1 ∧ a ≤ min t 24 ∧ 11 ≤ n ∧ 41 < tier a b (n-11) then
    above 8 (n-1) (grouped t b a W L)
  else 0

lemma attemptCutSound {x : Word} {t a b n k : ℕ} {W : VW} {L : List ℕ}
    (hx : SquareFree x) (hl : x.length = 82) (ht : t ≤ 82)
    (hw : Reps W x t k) (hL : Valid L x t k)
    (h : (attemptCut t W L a b n).testBit k = true) : goal 24 x := by
  rw [attemptCut] at h
  split at h
  · rename_i limits
    obtain ⟨hab, hb, ha, hn, hh⟩ := limits
    have enough := above_sound h
    rw [grouped_eq] at enough
    change n-1 < ones k ((List.range (4*a)).map (maskAt t b W L)) at enough
    let ix := (List.range (4*a)).filter fun i => (maskAt t b W L i).testBit k
    let S := (ix.map decodePair).toFinset
    have distinct : (ix.map decodePair).Nodup := List.Nodup.map decode_inj (List.nodup_range.filter _)
    have count : n ≤ S.card := by
      unfold S
      rw [List.toFinset_card_of_nodup distinct, List.length_map]
      rw [ones, List.filter_map, List.length_map] at enough
      change n-1 < ix.length at enough
      omega
    refine finishCenter hx hl hab (by omega) S (by omega) ?_ ?_ ?_
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      have e := List.mem_range.mp (List.mem_filter.mp hi).1
      change i/4 < a
      omega
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      have e := List.mem_range.mp (List.mem_filter.mp hi).1
      exact maskAt_sound hx (by omega) hb (by omega) hw hL (List.mem_filter.mp hi).2
    · exact hh.trans_le (tier_mono a b (by omega))
  · simp at h
end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)

/-- Candidate widths, minimum centers and counts. Each triple is
    checked arithmetically by attemptCut before use. -/
def plans : ℕ → List (ℕ × ℕ × ℕ)
  | 15 => [(12, 14, 18), (11, 13, 18)]
  | 16 => [(12, 15, 17), (12, 14, 18)]
  | 17 => [(13, 16, 17), (12, 15, 17)]
  | 18 => [(13, 16, 17), (13, 17, 16)]
  | 19 => [(13, 17, 16), (11, 16, 15)]
  | 20 => [(15, 18, 18), (13, 17, 16)]
  | 21 => [(16, 19, 18), (14, 20, 15)]
  | 22 => [(17, 20, 18), (13, 19, 15)]
  | 23 => [(15, 21, 15), (17, 20, 18)]
  | 24 => [(17, 22, 16), (15, 21, 15)]
  | 25 => [(19, 22, 18), (13, 21, 14)]
  | 26 => [(18, 23, 16), (15, 24, 14)]
  | 27 => [(19, 24, 16), (12, 25, 13)]
  | 28 => [(16, 25, 14), (20, 24, 17)]
  | 29 => [(17, 26, 14), (18, 21, 18)]
  | 30 => [(18, 27, 14), (13, 26, 13)]
  | 31 => [(20, 27, 15), (15, 28, 13)]
  | 32 => [(22, 29, 15), (15, 28, 13)]
  | 33 => [(19, 28, 14), (19, 24, 16)]
  | 34 => [(18, 31, 13)]
  | 35 => [(24, 30, 16)]
  | 36 => [(19, 32, 13)]
  | 37 => [(20, 33, 13)]
  | 38 => [(19, 32, 13)]
  | 39 => [(22, 35, 13)]
  | 40 => [(20, 33, 13)]
  | 41 => [(22, 35, 13)]
  | 42 => [(22, 35, 13)]
  | 43 => [(24, 37, 13)]
  | 44 => [(20, 40, 12)]
  | 45 => [(24, 32, 15)]
  | 46 => [(20, 40, 12)]
  | 47 => [(20, 40, 12)]
  | 48 => [(22, 42, 12)]
  | 49 => [(22, 42, 12)]
  | 50 => [(19, 39, 12)]
  | _ => []

def cuts (t m : ℕ) (W : VW) (L : List ℕ) : ℕ :=
  m &&& unionMasks ((plans t).map fun z => attemptCut t W L z.1 z.2.1 z.2.2)

lemma cutsSound {t m : ℕ} {W : VW} {L : List ℕ} {x : Word} {k : ℕ}
    (hx : SquareFree x) (hl : x.length = 82) (ht : t ≤ 82)
    (hw : Reps W x t k) (hL : Valid L x t k)
    (hc : (cuts t m W L).testBit k = true) : goal 24 x := by
  rw [cuts, Nat.testBit_and, Bool.and_eq_true, unionMasks_iff] at hc
  obtain ⟨v, hv, eq⟩ := hc.2
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
  exact attemptCutSound hx hl ht hw hL eq
end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)

/-- Active lanes, current word columns and insertion masks. -/
abbrev Rows := ℕ × VW × List ℕ

def Stores (R : Rows) (x : Word) (t : ℕ) : Prop :=
  ∃ k, R.1.testBit k = true ∧ Reps R.2.1 x t k ∧ Valid R.2.2 x t k

def moved (R : Rows) (m : ℕ) (f : ℕ → ℕ) : Rows :=
  (m, R.2.1.map (fun w => (f w.1, f w.2)), R.2.2.map f)

lemma moved_ok {R : Rows} {m k j : ℕ} {f : ℕ → ℕ} {x : Word} {t : ℕ}
    (hw : Reps R.2.1 x t k) (hv : Valid R.2.2 x t k)
    (h : ∀ u, (f u).testBit j = u.testBit k) :
    Reps (moved R m f).2.1 x t j ∧ Valid (moved R m f).2.2 x t j := by
  refine ⟨⟨by simp [moved, hw.1], fun i hi => ?_⟩,
    by simp [moved, hv.1], fun g hg c hc => ?_⟩
  · have hi' : i < R.2.1.length := hw.1.symm ▸ hi
    unfold moved
    dsimp only
    rw [getElem!_pos _ _ (by simpa using hi'), List.getElem_map]
    exact ⟨(h _).trans (by simpa only [getElem!_pos R.2.1 i hi'] using (hw.2 i hi).1),
      (h _).trans (by simpa only [getElem!_pos R.2.1 i hi'] using (hw.2 i hi).2)⟩
  · have hg' : 4*g+c.val < R.2.2.length := by rw [hv.1]; omega
    change (R.2.2.map f)[4*g+c.val]!.testBit j = true at hc
    rw [getElem!_pos _ _ (by simpa using hg'), List.getElem_map, h] at hc
    apply hv.2 g hg c
    rwa [getElem!_pos R.2.2 _ hg']

def repack (R : Rows) (cap r : ℕ) : Rows :=
  let z := compact cap r r 1 R.1 (((cap ^^^ R.1) <<< 1) &&& cap)
  moved R z.1 z.2

lemma repack_ok {R : Rows} {x : Word} {t : ℕ} (hr : Stores R x t) (cap r : ℕ) :
    Stores (repack R cap r) x t := by
  obtain ⟨k, hk, hw, hv⟩ := hr
  let z := compact cap r r 1 R.1 (((cap ^^^ R.1) <<< 1) &&& cap)
  obtain ⟨j, hj, h⟩ := compact_ok cap r r 1 R.1 (((cap ^^^ R.1) <<< 1) &&& cap) k hk
  exact ⟨j, hj, moved_ok (R := R) (m := z.1) (f := z.2) hw hv h⟩

def squeeze (R : Rows) : Rows :=
  let w := width R.1
  repack R ((1 <<< w)-1) (w.log2+1)

lemma squeeze_ok {R : Rows} {x : Word} {t : ℕ} (hr : Stores R x t) :
    Stores (squeeze R) x t :=
  repack_ok hr ((1 <<< width R.1)-1) ((width R.1).log2+1)

def push (t : ℕ) (R : Rows) (a : ℕ × ℕ) : Rows :=
  let W := R.2.1 ++ [a]
  let m := suffixPass (t+1) R.1 W
  (m, W, update (t+1) m W R.2.2)

lemma push_ok {R : Rows} {x : Word} {t k : ℕ} {a : ℕ × ℕ}
    (hx : SquareFree x) (hl : x.length = 82) (ht : t < 82)
    (hk : R.1.testBit k = true) (hw : Reps R.2.1 x t k) (hv : Valid R.2.2 x t k)
    (h₀ : a.1.testBit k = ((x[t]?).getD 0).val.testBit 0)
    (h₁ : a.2.testBit k = ((x[t]?).getD 0).val.testBit 1) :
    (push t R a).1.testBit k = true ∧ Reps (push t R a).2.1 x (t+1) k ∧
      Valid (push t R a).2.2 x (t+1) k := by
  have hw' : Reps (R.2.1 ++ [a]) x (t+1) k := by
    refine ⟨by simp [hw.1], fun i hi => ?_⟩
    rw [getElem!_pos _ _ (by simpa [hw.1] using hi)]
    by_cases hl' : i < t
    · have e : i < R.2.1.length := by rwa [hw.1]
      rw [List.getElem_append_left e]
      simpa only [getElem!_pos R.2.1 i e] using hw.2 i hl'
    · have : i = t := by omega
      subst i
      rw [List.getElem_append_right (show R.2.1.length ≤ t by simp [hw.1])]
      simpa [hw.1] using And.intro h₀ h₁
  have hm := suffixPass_ok hx (by omega : t+1 ≤ x.length) hw' hk
  exact ⟨hm, hw', updateSound hx hl ht hm hw' hv⟩

def advance (t : ℕ) (R : Rows) : Rows :=
  let f := clone (width R.1)
  push t (moved R (f R.1) f) (newLetter (width R.1))

lemma advance_ok {R : Rows} {x : Word} {t : ℕ} (hx : SquareFree x)
    (hl : x.length = 82) (ht : t < 82) (hr : Stores R x t) :
    Stores (advance t R) x (t+1) := by
  obtain ⟨k, hk, hw, hv⟩ := hr
  obtain ⟨j, hj, eq, h₀, h₁⟩ := branch hk ((x[t]?).getD 0)
  obtain ⟨hw', hv'⟩ := moved_ok (R := R) (m := clone (width R.1) R.1) hw hv eq
  exact ⟨j, push_ok (R := moved R (clone (width R.1) R.1) (clone (width R.1))) (a := newLetter (width R.1)) hx hl ht hj hw' hv' h₀ h₁⟩

def seed (w : Word) : ℕ → Rows
  | 0 => (1, [], [])
  | t+1 =>
    let c := (w[t]?).getD 0
    push t (seed w t) ((c.val.testBit 0).toNat, (c.val.testBit 1).toNat)

lemma seed_ok {x w : Word} (hx : SquareFree x) (hl : x.length = 82)
    (hw : w.length ≤ 82) (he : x.take w.length = w) {t : ℕ} (ht : t ≤ w.length) :
    (seed w t).1.testBit 0 = true ∧ Reps (seed w t).2.1 x t 0 ∧
      Valid (seed w t).2.2 x t 0 := by
  induction t with
  | zero => simp [seed, Reps, Valid]
  | succ t ih =>
    obtain ⟨hk, hp, hv⟩ := ih (by omega)
    have eq : w[t]? = x[t]? := by
      have h := congrArg (fun y : Word => y[t]?) he.symm
      simpa [List.getElem?_take, show t < w.length by omega] using h
    have b (v : Bool) : v.toNat.testBit 0 = v := by cases v <;> rfl
    rw [seed]
    apply push_ok hx hl (by omega) hk hp hv <;> simp only [eq, b]

end Eleven

namespace Eleven
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

/-- Rename the letters by three successive swaps fixing all earlier images. -/
private theorem renameThree (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 4), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let f := Equiv.swap a 0
  let g := f.trans (Equiv.swap (f b) 1)
  have fa : f a = 0 := Equiv.swap_apply_left _ _
  have ga : g a = 0 :=
    (Equiv.swap_apply_of_ne_of_ne (f.injective.ne hab) (by rw [fa]; decide)).trans fa
  have gb : g b = 1 := Equiv.swap_apply_left _ _
  refine ⟨g.trans (Equiv.swap (g c) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · exact (Equiv.swap_apply_of_ne_of_ne (g.injective.ne hac) (by rw [ga]; decide)).trans ga
  · exact (Equiv.swap_apply_of_ne_of_ne (g.injective.ne hbc) (by rw [gb]; decide)).trans gb

private theorem renameFree (e : Equiv.Perm (Fin 4)) {x : Word} (hx : SquareFree x) :
    SquareFree (x.map e) := by
  unfold SquareFree
  rw [List.length_map]
  intro i hi p hp hl heq
  apply hx i hi p hp hl
  apply e.injective.list_map
  simpa only [List.map_take, List.map_drop] using heq

/-- Mapping back changes only the letter of each insertion pair. -/
private theorem renameGoal (e : Equiv.Perm (Fin 4)) {B : ℕ} {x : Word}
    (h : goal B (x.map e)) : goal B x := by
  obtain ⟨s, hs, hall⟩ := h
  refine ⟨s.map ((Equiv.refl ℕ).prodCongr e.symm).toEmbedding, ?_, ?_⟩
  · rwa [Finset.card_map]
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨hg, hsf⟩ := hall p hp
    refine ⟨hg, ?_⟩
    change SquareFree (x.take p.1 ++ e.symm p.2 :: x.drop p.1)
    simpa [addAt, List.map_map, Function.comp_def] using renameFree e.symm hsf

/-- An opening aba cannot be followed by a or b. Rename the three letters. -/
theorem normalize {B : ℕ} (x : Word) (hl : 4 ≤ x.length)
    (hx : SquareFree x) (he : x[0]? = x[2]?)
    (hne : x[0]? ≠ x[4]?)
    (h : ∀ y : Word, y.length = x.length → SquareFree y → y.take 4 = [0,1,0,2] →
      y[0]? ≠ y[4]? → goal B y) :
    goal B x := by
  rcases x with _ | ⟨a,x⟩
  · simp at hl
  rcases x with _ | ⟨b,x⟩
  · simp at hl
  rcases x with _ | ⟨d,x⟩
  · simp at hl
  rcases x with _ | ⟨c,x⟩
  · simp at hl
  have ad : a = d := by simpa using he
  subst d
  have hab : a ≠ b := by
    intro eq
    apply hx 0 (by simp) 1 (by simp) (by simp)
    simp [eq]
  have hac : a ≠ c := by
    intro eq
    apply hx 2 (by simp) 1 (by simp) (by simp)
    simp [eq]
  have hbc : b ≠ c := by
    intro eq
    apply hx 0 (by simp) 2 (by simp) (by simp)
    simp [eq]
  obtain ⟨e, ha, hb, hc⟩ := renameThree a b c hab hac hbc
  apply renameGoal e
  refine h _ (by rw [List.length_map]) (renameFree e hx) (by simp [ha, hb, hc]) ?_
  rw [List.getElem?_map, List.getElem?_map]
  exact (Option.map_injective e.injective).ne hne

private lemma splitFifth {y : Word} (hl : 5 ≤ y.length) (hs : SquareFree y)
    (hp : y.take 4 = [0,1,0,2]) (hne : y[0]? ≠ y[4]?) :
    y.take 5 = [0,1,0,2,1] ∨ y.take 5 = [0,1,0,2,3] := by
  have hy : y[0]? = some 0 := by
    rw [← List.getElem?_take_of_lt (show 0 < 4 by decide), hp]
    rfl
  have hz : y[3]? = some 2 := by
    rw [← List.getElem?_take_of_lt (show 3 < 4 by decide), hp]
    rfl
  have adj : y[3]? ≠ y[4]? := by
    intro e
    apply (sf_iff _).mp hs 3 1 (by decide) (by omega)
    intro j low high
    rwa [show j = 3 by omega]
  rw [hy, List.getElem?_eq_getElem (by omega)] at hne
  rw [hz, List.getElem?_eq_getElem (by omega)] at adj
  rw [List.take_succ_eq_append_getElem (show 4 < y.length by omega), hp]
  generalize y[4] = c at *
  fin_cases c <;> simp_all

/-- Start from 0102. Only letters 1 and 3 can follow. -/
def opening : Rows :=
  let r := advance 4 (seed [0,1,0,2] 4)
  (r.1 &&& r.2.1[4]!.1, r.2)

def oneMore (t : ℕ) (R : Rows) : Rows :=
  let s := advance t R
  let m := cuts (t+1) s.1 s.2.1 s.2.2
  squeeze (s.1 ^^^ (s.1 &&& m), s.2)

/-- Every represented length-t initial segment already suffices. -/
def Enough (t : ℕ) (r : Rows) : Prop :=
  ∀ x : Word, SquareFree x → x.length = 82 → Stores r x t → goal 24 x

lemma emptyEnough {t : ℕ} {r : Rows} (h : r.1 = 0) : Enough t r := by
  rintro x _ _ ⟨k,hk,_⟩
  simp [h] at hk

lemma stepEnough {t : ℕ} {r s : Rows} (ht : t < 82)
    (e : oneMore t r = s) (h : Enough (t+1) s) : Enough t r := by
  intro x hx hl hr
  let u := advance t r
  obtain ⟨k,hk,hw,hL⟩ : Stores u x (t+1) := advance_ok hx hl ht hr
  by_cases hc : (cuts (t+1) u.1 u.2.1 u.2.2).testBit k = true
  · exact cutsSound hx hl ht hw hL hc
  apply h x hx hl
  rw [← e]
  have keep : (u.1 ^^^ (u.1 &&& cuts (t+1) u.1 u.2.1 u.2.2)).testBit k = true := by
    simp [Nat.testBit_xor, Nat.testBit_and, hk, hc]
  exact squeeze_ok (R := (u.1 ^^^ (u.1 &&& cuts (t+1) u.1 u.2.1 u.2.2),u.2))
    ⟨k,keep,hw,hL⟩

lemma openingReady {x : Word} (hx : SquareFree x) (hl : x.length = 82)
    (hp : x.take 4 = [0,1,0,2]) (hbit : ((x[4]?).getD 0).val.testBit 0 = true) :
    Stores opening x 5 := by
  let r := advance 4 (seed [0,1,0,2] 4)
  have hr : Stores (seed [0,1,0,2] 4) x 4 :=
    ⟨0, seed_ok (w := [0,1,0,2]) (t := 4) hx hl (by decide) hp (by decide)⟩
  obtain ⟨k,hk,hw,hL⟩ : Stores r x 5 := advance_ok hx hl (by decide) hr
  have keep : (r.1 &&& r.2.1[4]!.1).testBit k = true := by
    rw [Nat.testBit_and, hk, (hw.2 4 (by decide)).1, hbit]
    rfl
  exact ⟨k,keep,hw,hL⟩

theorem eleven (h : Enough 5 opening) :
    OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x hl hs ha hn
  have g : goal 24 x := by
    apply normalize x (by omega) hs ha hn
    intro y hy sf p ne
    apply h y sf (by omega)
    apply openingReady sf (by omega) p
    rw [← List.getElem?_take_of_lt (show 4 < 5 by decide)]
    rcases splitFifth (by omega) sf p ne with e|e <;> rw [e] <;> rfl
  obtain ⟨S, hS, ok⟩ := g
  exact ⟨S, hS, fun r hr => ⟨Nat.le_of_lt_succ (ok r hr).1, (ok r hr).2⟩⟩

/- Mathlib's eval% supplies the intermediate masks as data only.
Every transition, including compaction, is checked by the kernel. -/
private def row6 : {r : Rows // oneMore 5 opening = r} :=
  ⟨eval% (oneMore 5 opening), by decide +kernel⟩

private def row7 : {r : Rows // oneMore 6 row6.val = r} :=
  ⟨eval% (oneMore 6 row6.val), by decide +kernel⟩

private def row8 : {r : Rows // oneMore 7 row7.val = r} :=
  ⟨eval% (oneMore 7 row7.val), by decide +kernel⟩

private def row9 : {r : Rows // oneMore 8 row8.val = r} :=
  ⟨eval% (oneMore 8 row8.val), by decide +kernel⟩

private def row10 : {r : Rows // oneMore 9 row9.val = r} :=
  ⟨eval% (oneMore 9 row9.val), by decide +kernel⟩

private def row11 : {r : Rows // oneMore 10 row10.val = r} :=
  ⟨eval% (oneMore 10 row10.val), by decide +kernel⟩

private def row12 : {r : Rows // oneMore 11 row11.val = r} :=
  ⟨eval% (oneMore 11 row11.val), by decide +kernel⟩

private def row13 : {r : Rows // oneMore 12 row12.val = r} :=
  ⟨eval% (oneMore 12 row12.val), by decide +kernel⟩

private def row14 : {r : Rows // oneMore 13 row13.val = r} :=
  ⟨eval% (oneMore 13 row13.val), by decide +kernel⟩

private def row15 : {r : Rows // oneMore 14 row14.val = r} :=
  ⟨eval% (oneMore 14 row14.val), by decide +kernel⟩

private def row16 : {r : Rows // oneMore 15 row15.val = r} :=
  ⟨eval% (oneMore 15 row15.val), by decide +kernel⟩

private def row17 : {r : Rows // oneMore 16 row16.val = r} :=
  ⟨eval% (oneMore 16 row16.val), by decide +kernel⟩

private def row18 : {r : Rows // oneMore 17 row17.val = r} :=
  ⟨eval% (oneMore 17 row17.val), by decide +kernel⟩

private def row19 : {r : Rows // oneMore 18 row18.val = r} :=
  ⟨eval% (oneMore 18 row18.val), by decide +kernel⟩

private def row20 : {r : Rows // oneMore 19 row19.val = r} :=
  ⟨eval% (oneMore 19 row19.val), by decide +kernel⟩

private def row21 : {r : Rows // oneMore 20 row20.val = r} :=
  ⟨eval% (oneMore 20 row20.val), by decide +kernel⟩

private def row22 : {r : Rows // oneMore 21 row21.val = r} :=
  ⟨eval% (oneMore 21 row21.val), by decide +kernel⟩

private def row23 : {r : Rows // oneMore 22 row22.val = r} :=
  ⟨eval% (oneMore 22 row22.val), by decide +kernel⟩

private def row24 : {r : Rows // oneMore 23 row23.val = r} :=
  ⟨eval% (oneMore 23 row23.val), by decide +kernel⟩

private def row25 : {r : Rows // oneMore 24 row24.val = r} :=
  ⟨eval% (oneMore 24 row24.val), by decide +kernel⟩

private def row26 : {r : Rows // oneMore 25 row25.val = r} :=
  ⟨eval% (oneMore 25 row25.val), by decide +kernel⟩

private def row27 : {r : Rows // oneMore 26 row26.val = r} :=
  ⟨eval% (oneMore 26 row26.val), by decide +kernel⟩

private def row28 : {r : Rows // oneMore 27 row27.val = r} :=
  ⟨eval% (oneMore 27 row27.val), by decide +kernel⟩

private def row29 : {r : Rows // oneMore 28 row28.val = r} :=
  ⟨eval% (oneMore 28 row28.val), by decide +kernel⟩

private def row30 : {r : Rows // oneMore 29 row29.val = r} :=
  ⟨eval% (oneMore 29 row29.val), by decide +kernel⟩

private def row31 : {r : Rows // oneMore 30 row30.val = r} :=
  ⟨eval% (oneMore 30 row30.val), by decide +kernel⟩

private def row32 : {r : Rows // oneMore 31 row31.val = r} :=
  ⟨eval% (oneMore 31 row31.val), by decide +kernel⟩

private def row33 : {r : Rows // oneMore 32 row32.val = r} :=
  ⟨eval% (oneMore 32 row32.val), by decide +kernel⟩

private def row34 : {r : Rows // oneMore 33 row33.val = r} :=
  ⟨eval% (oneMore 33 row33.val), by decide +kernel⟩

private def row35 : {r : Rows // oneMore 34 row34.val = r} :=
  ⟨eval% (oneMore 34 row34.val), by decide +kernel⟩

private def row36 : {r : Rows // oneMore 35 row35.val = r} :=
  ⟨eval% (oneMore 35 row35.val), by decide +kernel⟩

private def row37 : {r : Rows // oneMore 36 row36.val = r} :=
  ⟨eval% (oneMore 36 row36.val), by decide +kernel⟩

private def row38 : {r : Rows // oneMore 37 row37.val = r} :=
  ⟨eval% (oneMore 37 row37.val), by decide +kernel⟩

private def row39 : {r : Rows // oneMore 38 row38.val = r} :=
  ⟨eval% (oneMore 38 row38.val), by decide +kernel⟩

private def row40 : {r : Rows // oneMore 39 row39.val = r} :=
  ⟨eval% (oneMore 39 row39.val), by decide +kernel⟩

private def row41 : {r : Rows // oneMore 40 row40.val = r} :=
  ⟨eval% (oneMore 40 row40.val), by decide +kernel⟩

private def row42 : {r : Rows // oneMore 41 row41.val = r} :=
  ⟨eval% (oneMore 41 row41.val), by decide +kernel⟩

private def row43 : {r : Rows // oneMore 42 row42.val = r} :=
  ⟨eval% (oneMore 42 row42.val), by decide +kernel⟩

private def row44 : {r : Rows // oneMore 43 row43.val = r} :=
  ⟨eval% (oneMore 43 row43.val), by decide +kernel⟩

private def row45 : {r : Rows // oneMore 44 row44.val = r} :=
  ⟨eval% (oneMore 44 row44.val), by decide +kernel⟩

private def row46 : {r : Rows // oneMore 45 row45.val = r} :=
  ⟨eval% (oneMore 45 row45.val), by decide +kernel⟩

private def row47 : {r : Rows // oneMore 46 row46.val = r} :=
  ⟨eval% (oneMore 46 row46.val), by decide +kernel⟩

private def row48 : {r : Rows // oneMore 47 row47.val = r} :=
  ⟨eval% (oneMore 47 row47.val), by decide +kernel⟩

private def row49 : {r : Rows // oneMore 48 row48.val = r} :=
  ⟨eval% (oneMore 48 row48.val), by decide +kernel⟩

private def row50 : {r : Rows // oneMore 49 row49.val = r} :=
  ⟨eval% (oneMore 49 row49.val), by decide +kernel⟩

private theorem done50 : Enough 50 row50.val := emptyEnough (by decide +kernel)

private theorem done49 : Enough 49 row49.val :=
  stepEnough (t := 49) (by decide) row50.property done50

private theorem done48 : Enough 48 row48.val :=
  stepEnough (t := 48) (by decide) row49.property done49

private theorem done47 : Enough 47 row47.val :=
  stepEnough (t := 47) (by decide) row48.property done48

private theorem done46 : Enough 46 row46.val :=
  stepEnough (t := 46) (by decide) row47.property done47

private theorem done45 : Enough 45 row45.val :=
  stepEnough (t := 45) (by decide) row46.property done46

private theorem done44 : Enough 44 row44.val :=
  stepEnough (t := 44) (by decide) row45.property done45

private theorem done43 : Enough 43 row43.val :=
  stepEnough (t := 43) (by decide) row44.property done44

private theorem done42 : Enough 42 row42.val :=
  stepEnough (t := 42) (by decide) row43.property done43

private theorem done41 : Enough 41 row41.val :=
  stepEnough (t := 41) (by decide) row42.property done42

private theorem done40 : Enough 40 row40.val :=
  stepEnough (t := 40) (by decide) row41.property done41

private theorem done39 : Enough 39 row39.val :=
  stepEnough (t := 39) (by decide) row40.property done40

private theorem done38 : Enough 38 row38.val :=
  stepEnough (t := 38) (by decide) row39.property done39

private theorem done37 : Enough 37 row37.val :=
  stepEnough (t := 37) (by decide) row38.property done38

private theorem done36 : Enough 36 row36.val :=
  stepEnough (t := 36) (by decide) row37.property done37

private theorem done35 : Enough 35 row35.val :=
  stepEnough (t := 35) (by decide) row36.property done36

private theorem done34 : Enough 34 row34.val :=
  stepEnough (t := 34) (by decide) row35.property done35

private theorem done33 : Enough 33 row33.val :=
  stepEnough (t := 33) (by decide) row34.property done34

private theorem done32 : Enough 32 row32.val :=
  stepEnough (t := 32) (by decide) row33.property done33

private theorem done31 : Enough 31 row31.val :=
  stepEnough (t := 31) (by decide) row32.property done32

private theorem done30 : Enough 30 row30.val :=
  stepEnough (t := 30) (by decide) row31.property done31

private theorem done29 : Enough 29 row29.val :=
  stepEnough (t := 29) (by decide) row30.property done30

private theorem done28 : Enough 28 row28.val :=
  stepEnough (t := 28) (by decide) row29.property done29

private theorem done27 : Enough 27 row27.val :=
  stepEnough (t := 27) (by decide) row28.property done28

private theorem done26 : Enough 26 row26.val :=
  stepEnough (t := 26) (by decide) row27.property done27

private theorem done25 : Enough 25 row25.val :=
  stepEnough (t := 25) (by decide) row26.property done26

private theorem done24 : Enough 24 row24.val :=
  stepEnough (t := 24) (by decide) row25.property done25

private theorem done23 : Enough 23 row23.val :=
  stepEnough (t := 23) (by decide) row24.property done24

private theorem done22 : Enough 22 row22.val :=
  stepEnough (t := 22) (by decide) row23.property done23

private theorem done21 : Enough 21 row21.val :=
  stepEnough (t := 21) (by decide) row22.property done22

private theorem done20 : Enough 20 row20.val :=
  stepEnough (t := 20) (by decide) row21.property done21

private theorem done19 : Enough 19 row19.val :=
  stepEnough (t := 19) (by decide) row20.property done20

private theorem done18 : Enough 18 row18.val :=
  stepEnough (t := 18) (by decide) row19.property done19

private theorem done17 : Enough 17 row17.val :=
  stepEnough (t := 17) (by decide) row18.property done18

private theorem done16 : Enough 16 row16.val :=
  stepEnough (t := 16) (by decide) row17.property done17

private theorem done15 : Enough 15 row15.val :=
  stepEnough (t := 15) (by decide) row16.property done16

private theorem done14 : Enough 14 row14.val :=
  stepEnough (t := 14) (by decide) row15.property done15

private theorem done13 : Enough 13 row13.val :=
  stepEnough (t := 13) (by decide) row14.property done14

private theorem done12 : Enough 12 row12.val :=
  stepEnough (t := 12) (by decide) row13.property done13

private theorem done11 : Enough 11 row11.val :=
  stepEnough (t := 11) (by decide) row12.property done12

private theorem done10 : Enough 10 row10.val :=
  stepEnough (t := 10) (by decide) row11.property done11

private theorem done9 : Enough 9 row9.val :=
  stepEnough (t := 9) (by decide) row10.property done10

private theorem done8 : Enough 8 row8.val :=
  stepEnough (t := 8) (by decide) row9.property done9

private theorem done7 : Enough 7 row7.val :=
  stepEnough (t := 7) (by decide) row8.property done8

private theorem done6 : Enough 6 row6.val :=
  stepEnough (t := 6) (by decide) row7.property done7

private theorem done5 : Enough 5 opening :=
  stepEnough (t := 5) (by decide) row6.property done6

end Eleven

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  Eleven.eleven Eleven.done5
