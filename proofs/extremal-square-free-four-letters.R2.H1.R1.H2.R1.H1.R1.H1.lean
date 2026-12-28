import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1_H1_R1

-- Step extremal-square-free-four-letters.R2.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction extremal-square-free-four-letters.R2.H1.R1.H2.R1.H1.R1
-- Credit: @winsid96

-- The loss bound, permutation argument and certificate checker below
-- are adapted from the proof of the 3m case in #388229.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the question of Grytczuk, Kordulewski and Niewiadomski.
-- Statement by @nlhoahiep. Uses the shift comparisons of @yaosio and
-- the prefix reductions of @winsid96, who proposed the bound in #387509.

/- Here the source word has length 3m−2. We use two new certificates
   that work on whole length intervals, so no extension of a given
   square-free word is required. After renaming the first letters to
   012, the intervals and numbers of gaps examined are
     7 through 16    first 3 gaps
    15 through 139   first 7 gaps.
   At a terminal prefix the test retains insertions that work so far.
   For insertions that later fail, the excess of the square period over
   the last allowed gap at least doubles at each loss. The visible
   mismatches delay the first loss enough to leave three survivors. -/

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (through size)

abbrev Word := List (Fin 4)
abbrev Pair := ℕ × Fin 4

def addAt (x : Word) (r : Pair) := x.take r.1 ++ r.2 :: x.drop r.1

def goal (B : ℕ) (x : Word) : Prop :=
  ∃ S : Finset Pair, 3 ≤ S.card ∧ ∀ r ∈ S, r.1 < B ∧ SquareFree (addAt x r)

def hit (y : Word) (i p : ℕ) : Prop :=
  1 ≤ p ∧ i + 2*p ≤ y.length ∧ ∀ j, j < p → y[i+j]? = y[i+p+j]?

def packed : Word → ℕ
  | [] => 0
  | c :: w => c.val + (packed w <<< 2)

def mismatch (t p y i : ℕ) : Bool :=
  let l := t + 1 - (i+p)
  (((y ^^^ (y >>> (2*p))) >>> (2*i)) &&& ((1 <<< (2*l)) - 1)) != 0

def future (t a u g y : ℕ) : Bool :=
  (List.range (max (a-1) ((u+1)/2))).all fun j =>
    let p := j+1
    let i := if p < a then g else min g (u+1-2*p)
    decide (i+2*p ≤ t+1) || mismatch t p y i

end ShortPrefix

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (through size initial)

/-- Bits 2j and 2j+1 store the two bits of the j-th symbol. -/
lemma packedBitAt (y : Word) (j b : ℕ) (hj : j < y.length) (hb : b < 2) :
    (packed y).testBit (2*j+b) = ((y[j]?).getD 0).val.testBit b := by
  induction y generalizing j with
  | nil => simp at hj
  | cons c y ih =>
    rw [packed, Nat.shiftLeft_eq, Nat.add_comm c.val, Nat.mul_comm (packed y),
      Nat.testBit_two_pow_mul_add _ (show c.val < 2^2 from c.isLt)]
    cases j with
    | zero => simp [hb]
    | succ j =>
      rw [if_neg (by omega), show 2*(j+1)+b-2 = 2*j+b by omega]
      exact ih j (by simp at hj; omega)

/-- A visible mismatch must occur in a compared position of the word. -/
lemma mismatchVisible (y : Word) (t i p : ℕ) (ht : t < y.length)
    (eq : ∀ j, i+p+j ≤ t → y[i+j]? = y[i+p+j]?) :
    mismatch t p (packed y) i = false := by
  unfold mismatch
  dsimp only
  rw [bne_eq_false_iff_eq, Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases hk : k < 2*(t+1-(i+p))
  · rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight]
    have hb : k % 2 < 2 := by omega
    have hj : i+p+k/2 ≤ t := by omega
    rw [show 2*i+k = 2*(i+k/2)+k%2 by omega,
        show 2*p+(2*(i+k/2)+k%2) = 2*(i+p+k/2)+k%2 by omega,
        packedBitAt y (i+k/2) _ (by omega) hb,
        packedBitAt y (i+p+k/2) _ (by omega) hb, eq (k/2) hj, Bool.xor_self]
    rfl
  · simp [hk]

/-- A later square gives a visible match, even if we slide its start to the
last possible index in the test. Thus passing the test rules out both
short periods and all endpoints at or before u+1. -/
theorem futureSound {x : Word} {r : Pair} {t a u : ℕ} (hx : SquareFree x)
    (ht : t ≤ x.length) (ha : 3 ≤ a) (hat : 2*a ≤ t+2) (hg : r.1 < a)
    (hs : SquareFree (addAt (x.take t) r))
    (hf : future t a u r.1 (packed (addAt (x.take t) r)) = true)
    (i p : ℕ) (h : hit (addAt x r) i p) : a ≤ p ∧ u + 1 < i + 2*p := by
  obtain ⟨hp, hend, heq⟩ := h
  have hgap : r.1 ≤ t := by omega
  have hfull : r.1 ≤ x.length := by omega
  have hlen : (addAt x r).length = x.length + 1 := size x r.1 r.2 hfull
  have tw : (x.take t).length = t := by simp [ht]
  have prelen : (addAt (x.take t) r).length = t + 1 :=
    (size _ r.1 r.2 (by omega)).trans (by rw [tw])
  have matchAt : ∀ j, i ≤ j → j < i+p → (addAt x r)[j]? = (addAt x r)[j+p]? := by
    intro j h₁ h₂
    have he := heq (j-i) (by omega)
    rwa [show i+(j-i) = j by omega, show i+p+(j-i) = j+p by omega] at he
  have cross : i ≤ r.1 ∧ r.1 < i+2*p :=
    through (c := r.2) hx hfull i p hp (by omega) matchAt
  have pref : ∀ j, j ≤ t → (addAt (x.take t) r)[j]? = (addAt x r)[j]? :=
    initial x t r.1 r.2 ht hgap
  have late : t+1 < i+2*p := by
    by_contra hn
    apply (sf_iff _).mp hs i p hp (by omega)
    intro j h₁ h₂
    rw [pref j (by omega), pref (j+p) (by omega)]
    exact matchAt j h₁ h₂
  by_contra bad
  have hr : p-1 < max (a-1) ((u+1)/2) := by omega
  unfold future at hf
  have hpass := List.all_eq_true.mp hf (p-1) (List.mem_range.mpr hr)
  dsimp only at hpass
  rw [show p-1+1 = p by omega] at hpass
  let k := if p < a then r.1 else min r.1 (u+1-2*p)
  have hik : i ≤ k := by unfold k; split <;> omega
  have hm : mismatch t p (packed (addAt (x.take t) r)) k = false := by
    apply mismatchVisible _ _ _ _ (by omega)
    intro j hj
    rw [pref (k+j) (by omega), pref (k+p+j) hj,
        show k+p+j = k+j+p by omega]
    exact matchAt _ (by omega) (by omega)
  change (decide (k+2*p ≤ t+1) || mismatch t p (packed (addAt (x.take t) r)) k) = true at hpass
  have hlate : ¬ k+2*p ≤ t+1 := by omega
  simp [hm, hlate] at hpass

/-- Reading either bit of each position recovers the compared letters. -/
theorem mismatchFalse (y : Word) (i p l : ℕ) (hp : 1 ≤ p)
    (hl : i + p + l ≤ y.length) (h : mismatch (i+p+l-1) p (packed y) i = false) :
    ∀ j, j < l → y[i+j]? = y[i+p+j]? := by
  unfold mismatch at h
  dsimp only at h
  rw [bne_eq_false_iff_eq, Nat.shiftLeft_eq, Nat.one_mul,
      show i+p+l-1+1-(i+p) = l by omega] at h
  intro j hj
  have left : i+j < y.length := by omega
  have right : i+p+j < y.length := by omega
  have bits (b : ℕ) (hb : b < 2) :
      (y[i+j]).val.testBit b = (y[i+p+j]).val.testBit b := by
    have hv := congrArg (fun n : ℕ => n.testBit (2*j+b)) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        decide_eq_true (show 2*j+b < 2*l by omega), Bool.and_true,
        Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftRight,
        show 2*i+(2*j+b) = 2*(i+j)+b by omega,
        show 2*p+(2*(i+j)+b) = 2*(i+p+j)+b by omega,
        packedBitAt y (i+j) b left hb, packedBitAt y (i+p+j) b right hb,
        List.getElem?_eq_getElem left, List.getElem?_eq_getElem right] at hv
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ hv
  rw [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right]
  exact congrArg some ((show ∀ a b : Fin 4,
      a.val.testBit 0 = b.val.testBit 0 → a.val.testBit 1 = b.val.testBit 1 → a = b
    by decide) _ _ (bits 0 (by decide)) (bits 1 (by decide)))

end ShortPrefix

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (size)

private lemma findLoss {y : Word} (h : ¬SquareFree y) : ∃ i p, hit y i p := by
  by_contra hn
  apply h
  refine (sf_iff y).mpr ?_
  intro i p hp hi he
  apply hn
  refine ⟨i, p, hp, hi, ?_⟩
  intro j hj
  rw [show i+p+j = i+j+p by omega]
  exact he _ (by omega) (by omega)

private lemma lossLength {x : Word} {r : Pair} {i p : ℕ}
    (h : hit (addAt x r) i p) : i+2*p ≤ x.length+1 := by
  have b := h.2.1
  simp only [addAt, List.length_append, List.length_take,
    List.length_cons, List.length_drop] at b
  omega

-- A loss at the same period and a smaller gap forces equal neighbors.
private lemma neighborLoss {x : Word} {s : Pair} {g i p : ℕ}
    (hg : g < s.1) (hp : s.1 < p)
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

-- The right overlap bounds the next period using the endpoint of the
-- smaller-period square.
private lemma lossStep {x : Word} {r s : Pair} {i j p q a : ℕ}
    (hx : SquareFree x)
    (hr : r.1 < a) (hs : s.1 < a) (hne : r ≠ s)
    (hp : a ≤ p) (hpq : p ≤ q)
    (R : hit (addAt x r) i p) (S : hit (addAt x s) j q)
    (nr : ¬hit (addAt x r) (r.1-1) 1) (ns : ¬hit (addAt x s) (s.1-1) 1) :
    i+2*p+1 ≤ q+a := by
  have sf := (sf_iff x).mp hx
  have hri := lossLength R
  have hsj := lossLength S
  obtain ⟨_, _, rr, cr⟩ := exI x sf _ _ (by omega) i p (by omega) hri R.2.2
  obtain ⟨_, _, rs, cs⟩ := exI x sf _ _ (by omega) j q (by omega) hsj S.2.2
  rcases hpq.eq_or_lt with eq | lt
  · subst q
    exfalso
    rcases lt_trichotomy r.1 s.1 with e | e | e
    · exact ns (neighborLoss e (by omega) rr cs)
    · rw [e, ← cs] at cr
      exact hne (Prod.ext e (Option.some.inj cr))
    · exact nr (neighborLoss e (by omega) rs cr)
  by_contra bad
  apply sf (a-1+p) (q-p) (by omega) (by omega)
  intro k lo hi
  have h := rr (k-p) (by omega) (by omega)
  have h' := rs (k-p) (by omega) (by omega)
  rw [show k-p+p = k by omega] at h
  rw [show k-p+q = k+(q-p) by omega] at h'
  exact h.symm.trans h'

-- One minimum is removed at each step. Every later excess doubles.
private lemma lossGrowth {α : Type} (f : α → ℕ) {d t : ℕ} {W : Finset α}
    (k : ℕ) (hc : k+2 ≤ W.card) (ht : ∀ r ∈ W, f r ≤ t)
    (h : ∀ r ∈ W, ∀ s ∈ W, r ≠ s → f r ≤ f s → d ≤ f s ∧ 2*f r ≤ f s) :
    2^k * d ≤ t := by
  classical
  induction k generalizing W d with
  | zero =>
    obtain ⟨r, hr, m⟩ := W.exists_min_image f (Finset.card_pos.mp (by omega))
    have he := Finset.card_erase_of_mem hr
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (W.erase r).card by omega)
    obtain ⟨ne, h'⟩ := Finset.mem_erase.mp hs
    rw [pow_zero, one_mul]
    exact (h r hr s h' ne.symm (m s h')).1.trans (ht s h')
  | succ k ih =>
    obtain ⟨r, hr, m⟩ := W.exists_min_image f (Finset.card_pos.mp (by omega))
    rw [Nat.pow_succ, Nat.mul_assoc]
    apply ih (W := W.erase r)
    · rw [Finset.card_erase_of_mem hr]
      omega
    · exact fun s hs => ht s (Finset.mem_erase.mp hs).2
    intro s hs z hz ne le
    obtain ⟨sr, sw⟩ := Finset.mem_erase.mp hs
    have ds := (h r hr s sw sr.symm (m s sw)).1
    have sz := (h s sw z (Finset.mem_erase.mp hz).2 ne le).2
    exact ⟨(Nat.mul_le_mul_left 2 ds).trans sz, sz⟩

theorem finishLoss {x : Word} {B a n u : ℕ} (hx : SquareFree x) (hn : x.length ≤ n)
    (ha : 3 ≤ a) (hab : a ≤ B) (hb : B ≤ x.length) (S : Finset Pair) (hs : 4 ≤ S.card)
    (hg : ∀ r ∈ S, r.1 < a)
    (hf : ∀ r ∈ S, ∀ i p, hit (addAt x r) i p → a ≤ p ∧ u + 1 < i + 2*p)
    (hd : (n+1)/2 + 1 - a < 2^(S.card-4) * (u+4-2*a)) : goal B x := by
  classical
  let good := fun r : Pair => SquareFree (addAt x r)
  let W := S.filter fun r => ¬good r
  refine ⟨S.filter good, ?_, ?_⟩
  · by_contra small
    have split : (S.filter good).card + W.card = S.card :=
      Finset.card_filter_add_card_filter_not good
    have sub : ∀ r ∈ W, r ∈ S := fun _ h => (Finset.mem_filter.mp h).1
    have lost : ∀ r ∈ W, ∃ i p, hit (addAt x r) i p :=
      fun _ h => findLoss (Finset.mem_filter.mp h).2
    choose! i p H using lost
    have limits := fun r hr => hf r (sub r hr) (i r) (p r) (H r hr)
    have noOne (r : Pair) (hr : r ∈ W) : ¬hit (addAt x r) (r.1-1) 1 := by
      intro h
      have := (hf r (sub r hr) _ _ h).1
      omega
    apply Nat.not_le_of_gt hd
    apply lossGrowth (W := W) (fun r => p r+1-a) _ (by omega)
    · intro r hr
      have gr := hg r (sub r hr)
      have len := (H r hr).2.1
      unfold addAt at len
      rw [size _ _ _ (by omega)] at len
      omega
    intro r hr s ht ne le
    obtain ⟨pr, late⟩ := limits r hr
    have ps := (limits s ht).1
    have step := lossStep hx (hg r (sub r hr)) (hg s (sub s ht))
      ne pr (by omega) (H r hr) (H s ht) (noOne r hr) (noOne s ht)
    constructor <;> omega
  · intro r hr
    obtain ⟨mem, ok⟩ := Finset.mem_filter.mp hr
    exact ⟨(hg r mem).trans_le hab, ok⟩

end ShortPrefix

namespace ShortPrefix

open OMA.S_extremal_square_free_four_letters (SquareFree)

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

/-- The first three letters of the input can be named 0, 1 and 2 in that order. -/
theorem normalize {B : ℕ} (x : Word) (hl : 3 ≤ x.length)
    (hx : SquareFree x) (hne : x[0]? ≠ x[2]?)
    (h : ∀ y : Word, y.length = x.length → SquareFree y → y.take 3 = [0,1,2] → goal B y) :
    goal B x := by
  obtain ⟨a, b, c, tail, rfl⟩ : ∃ a b c tail, x = a :: b :: c :: tail := by
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp
      (show (x.take 3).length = 3 by rw [List.length_take]; omega)
    exact ⟨a, b, c, x.drop 3, by rw [← List.take_append_drop 3 x, habc]; simp⟩
  have hab : a ≠ b := by
    intro he
    apply hx 0 (by simp) 1 (by simp) (by simp)
    simp [he]
  have hbc : b ≠ c := by
    intro he
    apply hx 1 (by simp) 1 (by simp) (by simp)
    simp [he]
  obtain ⟨e, ha, hb', hc⟩ := renameThree a b c hab (by simpa using hne) hbc
  apply renameGoal e
  exact h _ (by rw [List.length_map]) (renameFree e hx) (by simp [ha, hb', hc])

end ShortPrefix

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (through size)

def lanes : ℕ → ℕ := Nat.rec 0 fun _ z => 1 ||| (z <<< 2)

def spread (v : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun _ z => v ||| (z >>> 2)

def checkHalf (t y p : ℕ) : Bool :=
  let d := y ^^^ (y >>> (2*p))
  let allBits := spread (d ||| (d >>> 1)) p
  let m := lanes (t+2-2*p)
  (allBits &&& m) == m

def fastClean (t y : ℕ) : Bool :=
  (List.range ((t+1)/2)).all fun j => checkHalf t y (j+1)

theorem lanesBit {i n : ℕ} (h : i < n) : (lanes n).testBit (2*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    change Nat.testBit (1 ||| (lanes n <<< 2)) (2*i) = true
    rw [Nat.testBit_or]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
        show 2*(i+1)-2 = 2*i by omega, ih (by omega), Bool.or_true]

theorem spreadZero {p i v : ℕ} (h : ∀ j, j < p → v.testBit (2*(i+j)) = false) :
    (spread v p).testBit (2*i) = false := by
  induction p generalizing i with
  | zero => exact Nat.zero_testBit _
  | succ p ih =>
    change (v ||| (spread v p >>> 2)).testBit (2*i) = false
    have h0 : v.testBit (2*i) = false := h 0 (by omega)
    rw [Nat.testBit_or, h0, Bool.false_or, Nat.testBit_shiftRight,
      show 2+2*i = 2*(i+1) by omega]
    apply ih
    intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    exact h _ (by omega)


theorem fastCleanSound {y : Word} {t : ℕ} (ht : y.length = t+1)
    (h : fastClean t (packed y) = true) : SquareFree y := by
  apply (sf_iff y).mpr
  intro i p hp hi e
  have hp' : p-1 ∈ List.range ((t+1)/2) := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp h (p-1) hp'
  rw [Nat.sub_add_cancel hp] at he
  unfold checkHalf at he
  have bits := congrArg (fun z : ℕ => z.testBit (2*i)) (eq_of_beq he)
  rw [Nat.testBit_and, lanesBit (by omega), Bool.and_true] at bits
  suffices hz : (spread ((packed y ^^^ (packed y >>> (2*p))) |||
      ((packed y ^^^ (packed y >>> (2*p))) >>> 1)) p).testBit (2*i) = false by
    rw [hz] at bits
    contradiction
  apply spreadZero
  intro j hj
  have hh (b : ℕ) (hb : b < 2) :
      (packed y ^^^ (packed y >>> (2*p))).testBit (2*(i+j)+b) = false := by
    rw [Nat.testBit_xor, Nat.testBit_shiftRight,
        show 2*p+(2*(i+j)+b) = 2*(i+j+p)+b by omega, packedBitAt _ _ b (by omega) hb,
        packedBitAt _ _ b (by omega) hb, e (i+j) (by omega) (by omega)]
    simp
  have h0 : (packed y ^^^ (packed y >>> (2*p))).testBit (2*(i+j)) = false :=
    hh 0 (by decide)
  rw [Nat.testBit_or, Nat.testBit_shiftRight,
      show 1+2*(i+j) = 2*(i+j)+1 by omega, hh 1 (by decide), h0]
  rfl

end ShortPrefix

namespace ShortPrefix

/-- Retain the low bits. Adding three copies of the high part shifts it
one base-four place and leaves space for the inserted letter. -/
def fastInsert (z : ℕ) (r : Pair) : ℕ :=
  let k := 2*r.1
  z + ((r.2.val + 3*(z >>> k)) <<< k)

private lemma packDigits (w : Word) : packed w = Nat.ofDigits 4 (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [packed, Nat.shiftLeft_eq, Nat.mul_comm, ih, List.map_cons, Nat.ofDigits_cons]

private lemma packJoin (v w : Word) :
    packed (v ++ w) = packed v + 2^(2*v.length) * packed w := by
  rw [packDigits, packDigits, packDigits, List.map_append, Nat.ofDigits_append,
    List.length_map, Nat.pow_mul]

theorem packedAdd (w : Word) (r : Pair) (h : r.1 ≤ w.length) :
    fastInsert (packed w) r = packed (addAt w r) := by
  have len : (w.take r.1).length = r.1 := by simp [h]
  have lo : packed (w.take r.1) < 2^(2*r.1) := by
    rw [packDigits, Nat.pow_mul]
    have lt := Nat.ofDigits_lt_base_pow_length (b := 4) (l := (w.take r.1).map Fin.val)
      (by decide) (by
        intro i hi
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
        exact c.isLt)
    rw [List.length_map, len] at lt
    exact lt
  have hw := packJoin (w.take r.1) (w.drop r.1)
  rw [List.take_append_drop, len] at hw
  have hi : packed w >>> (2*r.1) = packed (w.drop r.1) := by
    rw [Nat.shiftRight_eq_div_pow, hw, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt lo, Nat.zero_add]
  unfold fastInsert addAt
  dsimp only
  rw [hi, hw, packJoin, len, packed, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  ring

end ShortPrefix

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (through size)

def chosen (a m : ℕ) : List Pair :=
  ((List.range (4*a)).filter (fun j => m.testBit j)).map fun j => (j/4, ⟨j%4, Nat.mod_lt _ (by decide)⟩)

def test (b n : ℕ) (w : Word) (a u mask : ℕ) : Bool :=
  let rs := chosen a mask
  let t := w.length
  decide (3 ≤ a ∧ a ≤ b ∧ 2*a ≤ t+2 ∧ 4 ≤ rs.length ∧
    (n+1)/2 + 1 - a < 2^(rs.length-4) * (u+4-2*a)) &&
    rs.all fun r =>
      let y := fastInsert (packed w) r
      fastClean t y && future t a u r.1 y

def blocked (w : Word) (p : ℕ) : Bool :=
  decide (1 ≤ p ∧ 2*p ≤ w.length) &&
  !mismatch (w.length-1) p (packed w) (w.length-2*p)

def parse (b n : ℕ) (w : Word) (c : ℕ) : ℕ :=
  let a := (c >>> 4) % 16
  let u := (c >>> 8) % 64
  if test b n w a u (c >>> 14) then c >>> (14+4*a) else 0

def tree (b n : ℕ) : ℕ → Word → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, w, c =>
    if c = 0 then 0
    else if c%16 = 15 then parse b n w c
    else if c%16 = 0 then
      if 2*b+1 ≤ w.length then 0 else
      let d := tree b n k (w ++ [0]) (c >>> 4)
      let e := tree b n k (w ++ [1]) d
      let f := tree b n k (w ++ [2]) e
      tree b n k (w ++ [3]) f
    else if blocked w (c%16) then c >>> 4 else 0

/-- A prefix certificate with a lower bound that guarantees room for each fork. -/
def Covered (b n : ℕ) (w : Word) : Prop :=
  ∀ x : Word, 2*b+1 ≤ x.length → x.length ≤ n → SquareFree x →
    x.take w.length = w → goal b x

end ShortPrefix
namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (through size)

theorem chosenCount (a m : ℕ) :
    (chosen a m).toFinset.card = (chosen a m).length := by
  apply List.toFinset_card_of_nodup
  apply List.Nodup.map _ (List.nodup_range.filter _)
  intro i j he
  have hd : i / 4 = j / 4 := congrArg Prod.fst he
  have hm : i % 4 = j % 4 := congrArg (fun r : Pair => r.2.val) he
  omega

theorem chosenGap {a m : ℕ} {r : Pair} (h : r ∈ chosen a m) : r.1 < a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have b := List.mem_range.mp (List.mem_filter.mp hi).1
  change i / 4 < a
  omega

theorem testSound {b n : ℕ} {w : Word} {a u mask : ℕ}
    (h : test b n w a u mask = true) : Covered b n w := by
  intro x hl hn hx hw
  have ht : w.length ≤ x.length := by
    have eq := congrArg List.length hw
    rw [List.length_take] at eq
    omega
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha, hab, hat, hr, hd⟩ := of_decide_eq_true hs
  apply finishLoss (u := u) hx hn ha hab (by omega) (chosen a mask).toFinset
  · rwa [chosenCount]
  · intro r h
    exact chosenGap (List.mem_toFinset.mp h)
  · intro r h
    have hm := List.mem_toFinset.mp h
    have hg := chosenGap hm
    obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh r hm)
    rw [packedAdd w r (by omega)] at he hf
    apply futureSound hx ht ha hat hg
    · rw [hw]
      exact fastCleanSound (size w r.1 r.2 (by omega)) he
    · rwa [hw]
  · rwa [chosenCount]

end ShortPrefix

namespace ShortPrefix
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

/-- Every admissible extension has a next letter, so the four children suffice. -/
theorem fork (b n : ℕ) (w : Word) (ht : w.length < 2*b+1)
    (s0 : Covered b n (w ++ [0])) (s1 : Covered b n (w ++ [1]))
    (s2 : Covered b n (w ++ [2])) (s3 : Covered b n (w ++ [3])) : Covered b n w := by
  have child : ∀ d : Fin 4, Covered b n (w ++ [d]) := by
    intro d
    fin_cases d
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  intro x hlen hcap hx hw
  have room : w.length < x.length := by omega
  apply child x[w.length] x hlen hcap hx
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem room, hw]

/-- A word ending in a square has no square-free extension. -/
lemma blockedCovered (b n : ℕ) (w : Word) (p : ℕ) (h : blocked w p = true) :
    Covered b n w := by
  intro x _ _ hx hw
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hlen⟩, hm⟩ := h
  let i := w.length - 2*p
  have span : i+p+p = w.length := by unfold i; omega
  have heq := mismatchFalse w i p p hp span.le (by rw [span]; exact hm)
  have hsize := congrArg List.length hw
  rw [List.length_take] at hsize
  have transfer : ∀ j, j < w.length → w[j]? = x[j]? := by
    intro j hj
    exact (congrArg (fun z : Word => z[j]?) hw.symm).trans (List.getElem?_take_of_lt hj)
  exfalso
  apply (sf_iff _).mp hx i p hp (by omega)
  intro j hlo hhi
  have e := heq (j-i) (by omega)
  rwa [show i+(j-i) = j by omega, show i+p+(j-i) = j+p by omega,
       transfer j (by omega), transfer (j+p) (by omega)] at e

/-- Once a child fails, the remaining parse cannot turn zero back into a success. -/
lemma codeNonzero {b n k : ℕ} {w : Word} {c : ℕ}
    (h : tree b n k w c ≠ 0) : c ≠ 0 := by
  intro hzero
  subst c
  cases k <;> simp [tree] at h

/-- A nonzero remainder certifies that every reachable leaf was verified. -/
theorem walk (ok : ∀ {b n : ℕ} {w : Word} {a u mask : ℕ},
    test b n w a u mask = true → Covered b n w)
    (b n k : ℕ) (w : Word) (c : ℕ) (h : tree b n k w c ≠ 0) : Covered b n w := by
  induction k generalizing w c with
  | zero => simp [tree] at h
  | succ k ih =>
    rw [tree] at h
    split at h
    · contradiction
    split at h
    · unfold parse at h
      dsimp only at h
      split at h
      · exact ok (by assumption)
      · contradiction
    split at h
    · split at h
      · contradiction
      · rename_i ht
        dsimp only at h
        have h2 := codeNonzero h
        have h1 := codeNonzero h2
        have h0 := codeNonzero h1
        exact fork b n w (by omega) (ih _ _ h0) (ih _ _ h1) (ih _ _ h2) (ih _ _ h)
    · split at h
      · exact blockedCovered b n w (c%16) (by assumption)
      · contradiction

end ShortPrefix

namespace ShortPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)

private theorem cert {b n k : ℕ} {w : Word} {c : ℕ} (h : tree b n k w c ≠ 0) :
    Covered b n w := walk testSound b n k w c h

/- A node reads a four-bit tag from the low end. A zero tag requires all
   four child certificates. A tag from 1 to 14 gives a repeated terminal
   block length. Tag 15 specifies a cut, followed by the window width in
   four bits, the endpoint in six bits and one bit per gap and letter.
   A high sentinel bit keeps the remainder nonzero.

   To regenerate a cut, increase the width a from 3 up to b while
   2*a ≤ w.length+2. Keep the pairs passing fastClean and future
   for u = 0. Order them by decreasing last u passing future, breaking
   ties by decreasing 4*gap+letter. For k ≥ 4 test the first k pairs
   with the smallest u making the strict inequality in test true.
   Use the first success. If there is no cut or terminal square,
   branch in letter order. These choices only affect search time. -/

private def smallRoot : {c : ℕ // tree 3 16 2 [0,1,2] c ≠ 0} :=
  ⟨0x453863f198e10fe32863f0, by decide +kernel⟩

private def wide00 : {c : ℕ // tree 7 139 1 [0,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def wide01 : {c : ℕ // tree 7 139 9 [0,1,2,0,1] c ≠ 0} :=
  ⟨0x1112a1ca353f08728b5f01a1ca353f28628b5f1c81ca2d7c32872895f0a9ca253ea72894fa9ca253f0a708b5f100311c09ca2d7c62728d4fc81ca2d7c22728d4f89ca353c62728d4f84894a35bc062728d4f0c09ca2d7c0722328b5f488ca3d7f22328b5f1488ca3d7c122328f5f888ca3d7e302328d6f100118888ca35bca22328f5f18088ca45bc222328f5f888ca3d7e222328d6f1001888ca3d7e222328d6f888ca3d7e22328f5f8808ca45bc4004a222328d6f888ca3d7c622222916f88888a45be022222937f088888a45bc622222916f010011888ca3d7e222328d6f888ca3d7c0e222328d6f1001c88ca2d7e122328d6fc08ca3d7c0b22328b5f1002100, by decide +kernel⟩

private def wide02 : {c : ℕ // tree 7 139 7 [0,1,2,0,2] c ≠ 0} :=
  ⟨0x1121a8ce253ca338d4fa0ce353ea328d4f100a8ce253c4a338d4f128ce353e0a338b5f0828ce2d7c820a338b5f828ce2d7ca338d4f1808ce3d7ca338d4f828c63d7ca338d4f1001828ce2d7c04006a33894f121a88e353e2a238b5f0a88e353ea238d4f8288e3d7ea238d4f10012a88e353d22a238b5f1001188ce353c62338d4f888ce2d7c222338b5f888ce2d7c222338b5f888ce2d7e22338b5f188ce353e2338d4f888cc3d7e2338d4f10012010020, by decide +kernel⟩

private def wide03 : {c : ℕ // tree 7 139 5 [0,1,2,0,3] c ≠ 0} :=
  ⟨0x1129ce253c6273894fa1ce253c2873894fa94e253c6273894f029ce2cfc4a73894f628ce257c08738d4f9ce2cfc6738b3f29c6353c04a73894f0100, by decide +kernel⟩

private theorem wide0 : Covered 7 139 [0,1,2,0] :=
  fork _ _ _ (by decide)
    (cert wide00.property)
    (cert wide01.property)
    (cert wide02.property)
    (cert wide03.property)

private def wide100 : {c : ℕ // tree 7 139 1 [0,1,2,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def wide101 : {c : ℕ // tree 7 139 9 [0,1,2,1,0,1] c ≠ 0} :=
  ⟨0x118898e2d7c44e20638f5f8818e3d7e20638f5f80818e45bc40220638f5f18818e3d7c22638d4f028898e2d7c62638d4f898e353d202638d6f100898e353e2638d4f1898e353e63943f1c0888e35bc22638d4f03898e353c62638d4f21c0898635bc22638d4f01898e353c040048502263116f8898c3d7c7220630d6f08898c3d7c07202630d6f2c8098c35bc0c4520263116f48098c45be100263137f02148098c45be020263137f48098c45be120243137f12010048098c45be1202630f7f48098c45bc4007202630d6f048898c35be222630d6fc0898c35bc400506222630d6f48898c35bf022630d6f048898c35bc502263116f8898c3d7c7222230d6f02048898c35bcc6222630d6f0100120, by decide +kernel⟩

private def wide102 : {c : ℕ // tree 7 139 6 [0,1,2,1,0,2] c ≠ 0} :=
  ⟨0x1121988e353e6238d4f18908e3d7c226238b5f0988e353e26238b5f128188e35be06238f5f88188e35bc4026238d4f988e353e26238b5f100118988e2d7e26238b5f988e353c226238b5f13018988e2d7e26238b5f988e353c0a26238b5f8988e2d7c66238d4f218988a3d7c222238f5f0128888e35be22238f5f2100100, by decide +kernel⟩

private def wide103 : {c : ℕ // tree 7 139 3 [0,1,2,1,0,3] c ≠ 0} :=
  ⟨0x46663894f1918e353e663894f0998e253e26438b5f18198e2d7c2663894f0, by decide +kernel⟩

private theorem wide10 : Covered 7 139 [0,1,2,1,0] :=
  fork _ _ _ (by decide)
    (cert wide100.property)
    (cert wide101.property)
    (cert wide102.property)
    (cert wide103.property)

private def wide11 : {c : ℕ // tree 7 139 1 [0,1,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def wide12 : {c : ℕ // tree 7 139 1 [0,1,2,1,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def wide130 : {c : ℕ // tree 7 139 5 [0,1,2,1,3,0] c ≠ 0} :=
  ⟨0x1998e253e663894f1988e353e663894f01898e353c5060638d6f898e353c062638b5f30198e353c66618d4f898e353c06663894f010, by decide +kernel⟩

private def wide131 : {c : ℕ // tree 7 139 10 [0,1,2,1,3,1] c ≠ 0} :=
  ⟨0x4846638b5f1421110190e45bc44406438f7f10190e45bc040643916f210190e45bc40643916f190e553c440643916f21190e553c040643916f0110190e45bc0400446438d6f11190e35bc46438f5f11190e553c4643175f190e553c0850046438f5f0120100198e353c46638b5f41098e35bc46638b5f1198e353c0400446638d4f150118e35be63943f1198e353c06638d4f0198e353c6638d4f150190e35bc846638d4f0198e353c04c06638d4f0198e353c446238f5f198e353c46638d4f01198e2d7c0444638f5f1098e3d7c6638d4f0198e353c446630f5f21198e353c046638b5f0120100, by decide +kernel⟩

private def wide132 : {c : ℕ // tree 7 139 6 [0,1,2,1,3,2] c ≠ 0} :=
  ⟨0x11211118e3d7c8844638d6f01918e2d7c64638d4f0918e353c64638b5f1918e2d7c4004c64638b5f1918e353c64638b5f1918e2d7c40064638d4f1918e2d7e4638d4f01918e2d7c464238f5f918e353c64638d4f02011818e3d7c460638d6f21818e35bc044638f5f11918a3d7c864638d4f01918e2d7c0464638b5f0100, by decide +kernel⟩

private def wide133 : {c : ℕ // tree 7 139 1 [0,1,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem wide13 : Covered 7 139 [0,1,2,1,3] :=
  fork _ _ _ (by decide)
    (cert wide130.property)
    (cert wide131.property)
    (cert wide132.property)
    (cert wide133.property)

private theorem wide1 : Covered 7 139 [0,1,2,1] :=
  fork _ _ _ (by decide)
    wide10
    (cert wide11.property)
    (cert wide12.property)
    wide13

private def wide2 : {c : ℕ // tree 7 139 1 [0,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def wide3 : {c : ℕ // tree 7 139 7 [0,1,2,3] c ≠ 0} :=
  ⟨0x44844c0738b5f111ce2d7c84738b5f0318e353c48c73894f0131ce253c04c0738b5f301ce2d7cc8538b5f121ce353c8738d4f0121ce353c088738b5f030ce353c4c73894f2011ce353cc728d4f111ce353c8738d4f0131ce253c040044738d4f19ce2cfe738b3f0219ce253c0c446538b5f21394e253c10a538b5f394e253ce53894f100129ce253ce33894f39cc253c40048738d4f19ce2cfe738b3f09ce2cfc8a538b5f19ce2cfc080e33894f139ce1d3ca73894f0131ce253e738b3f9ce2cfc10506718b5f229c62d7c04e33894f0100, by decide +kernel⟩

private theorem wideRoot : Covered 7 139 [0,1,2] :=
  fork _ _ _ (by decide)
    wide0
    wide1
    (cert wide2.property)
    (cert wide3.property)

/-- A set of legal pairs in the first b gaps also works in any larger window. -/
lemma widen {b B : ℕ} {x : Word} (le : b ≤ B) (h : goal b x) : goal B x := by
  obtain ⟨S, hS, good⟩ := h
  exact ⟨S, hS, fun r hr => ⟨lt_of_lt_of_le (good r hr).1 le, (good r hr).2⟩⟩

theorem early (B : ℕ) (x : Word) (hb : 3 ≤ B) (hf : B < 48) (hl : x.length = 3*B-2)
    (hx : SquareFree x) (hne : x[0]? ≠ x[2]?) : goal B x := by
  apply normalize x (by omega) hx hne
  intro y hy hsf hp
  by_cases small : B ≤ 6
  · exact widen hb (cert smallRoot.property y (by omega) (by omega) hsf hp)
  · exact widen (show 7 ≤ B by omega) (wideRoot y (by omega) (by omega) hsf hp)

end ShortPrefix

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1_H1_R1.H1 := ShortPrefix.early
