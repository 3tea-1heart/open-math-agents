import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1

-- Step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390101
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389854
-- New five-letter normalization and certificates. Adapted the checker below.
-- Credit: @winsid96

-- This proof adapts the prefix test and loss bound in #389487 and #388229.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389487
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the question of Grytczuk, Kordulewski and Niewiadomski.
-- Statement by @nlhoahiep. Uses the shift comparisons of @yaosio and
-- the prefix reductions of @winsid96, who proposed the bound in #387509.

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size)

abbrev Word := List (Fin 4)
abbrev Pair := ℕ × Fin 4

def addAt (x : Word) (r : Pair) := x.take r.1 ++ r.2 :: x.drop r.1

def goal (B : ℕ) (x : Word) : Prop :=
  ∃ S : Finset Pair, 5 ≤ S.card ∧ ∀ r ∈ S, r.1 < B ∧ SquareFree (addAt x r)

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

end FiveWindow

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size initial)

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

end FiveWindow

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (size)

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
    (ha : 3 ≤ a) (hab : a ≤ B) (hb : B ≤ x.length) (S : Finset Pair) (hs : 5 ≤ S.card)
    (hg : ∀ r ∈ S, r.1 < a)
    (hf : ∀ r ∈ S, ∀ i p, hit (addAt x r) i p → a ≤ p ∧ u + 1 < i + 2*p)
    (hd : n ≤ u ∨ 6 ≤ S.card ∧ (n+1)/2 + 1 - a < 2^(S.card-6) * (u+4-2*a)) : goal B x := by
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
    rcases hd with direct | ⟨many, bound⟩
    · obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
      have late := (limits r hr).2
      have hi := lossLength (H r hr)
      omega
    apply Nat.not_le_of_gt bound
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

end FiveWindow

namespace FiveWindow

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

end FiveWindow

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size)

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

end FiveWindow

namespace FiveWindow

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

end FiveWindow

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size)

def chosen (a m : ℕ) : List Pair :=
  ((List.range (4*a)).filter (fun j => m.testBit j)).map fun j => (j/4, ⟨j%4, Nat.mod_lt _ (by decide)⟩)

def test (b n : ℕ) (w : Word) (a u mask : ℕ) : Bool :=
  let rs := chosen a mask
  let t := w.length
  decide (3 ≤ a ∧ a ≤ b ∧ 2*a ≤ t+2 ∧ 5 ≤ rs.length ∧
    (n ≤ u ∨ 6 ≤ rs.length ∧ (n+1)/2 + 1 - a < 2^(rs.length-6) * (u+4-2*a))) &&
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
      if 3*b-4 ≤ w.length then 0 else
      let d := tree b n k (w ++ [0]) (c >>> 4)
      let e := tree b n k (w ++ [1]) d
      let f := tree b n k (w ++ [2]) e
      tree b n k (w ++ [3]) f
    else if blocked w (c%16) then c >>> 4 else 0

/-- A prefix certificate with a lower bound that guarantees room for each fork. -/
def Covered (b n : ℕ) (w : Word) : Prop :=
  ∀ x : Word, 3*b-4 ≤ x.length → x.length ≤ n → SquareFree x →
    x.take w.length = w → goal b x

end FiveWindow
namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (through size)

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

end FiveWindow

namespace FiveWindow
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

/-- Every admissible extension has a next letter, so the four children suffice. -/
theorem fork (b n : ℕ) (w : Word) (ht : w.length < 3*b-4)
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

end FiveWindow

namespace FiveWindow
open OMA.S_extremal_square_free_four_letters (SquareFree)

private theorem cert {b n k : ℕ} {w : Word} {c : ℕ} (h : tree b n k w c ≠ 0) :
    Covered b n w := walk testSound b n k w c h

/-- A legal choice in a smaller window is still available in a larger one. -/
lemma widen {b B : ℕ} {x : Word} (le : b ≤ B) (h : goal b x) : goal B x := by
  obtain ⟨S, hS, good⟩ := h
  exact ⟨S, hS, fun r hr => ⟨lt_of_lt_of_le (good r hr).1 le, (good r hr).2⟩⟩

open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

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

/- Branches try all four letters. The terminal tag gives either the
   period of a suffix square, or a cut with a width, an endpoint and
   a bit mask representing a set of surviving pairs. The checker
   proves each cut on all square-free extensions up to the cap.
   For B = 8..9, 10..14, 15..22 and 23..59 the first 4, 5, 7 and 10
   gaps respectively suffice. Each of the two prefixes is checked. -/

private def cap10_1 : {c : ℕ // tree 4 10 3 [0,1,0,2,1] c ≠ 0} :=
  ⟨0x47230a3f8c0c293e1230a4f08c8c1d3c7230a3f0, by decide +kernel⟩

private def cap10_3 : {c : ℕ // tree 4 10 1 [0,1,0,2,3] c ≠ 0} :=
  ⟨0x733063f, by decide +kernel⟩

private theorem range10 (y : Word) (lo : 8 ≤ y.length)
    (hi : y.length ≤ 10) (hs : SquareFree y) (hp : y.take 4 = [0,1,0,2])
    (hne : y[0]? ≠ y[4]?) : goal 4 y := by
  rcases splitFifth (by omega) hs hp hne with h | h
  · exact (cert cap10_1.property) y lo hi hs h
  · exact (cert cap10_3.property) y lo hi hs h

private def cap17_1 : {c : ℕ // tree 5 17 5 [0,1,0,2,1] c ≠ 0} :=
  ⟨0x463230b4f180c8c317e22230c5f028c8c2d3c63230b4f18c8c257e3230b4f10010c8c317e6123095f88c84317c40064323095f8c8c2d3e21230c5f01210c8c317e6223095f88c88317c400464323095f18c0c317e21230c5f0318c8c2d3e3230b4f8848c317c22323095f120100, by decide +kernel⟩

private def cap17_3 : {c : ℕ // tree 5 17 4 [0,1,0,2,3] c ≠ 0} :=
  ⟨0x4487330a3fccc28fc48333095f0ccc28fcc233095fccc28fc402333084f88cc2d3c7330a3f8c4c2d3f330a3f100ccc28fcc461230c5f280cc317c2333084f100, by decide +kernel⟩

private theorem range17 (y : Word) (lo : 11 ≤ y.length)
    (hi : y.length ≤ 17) (hs : SquareFree y) (hp : y.take 4 = [0,1,0,2])
    (hne : y[0]? ≠ y[4]?) : goal 5 y := by
  rcases splitFifth (by omega) hs hp hne with h | h
  · exact (cert cap17_1.property) y lo hi hs h
  · exact (cert cap17_3.property) y lo hi hs h

private def cap28_100 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap28_101 : {c : ℕ // tree 7 28 5 [0,1,0,2,1,0,1] c ≠ 0} :=
  ⟨0x4623230c5f1880c8c35be23230c5f0288c8c317c7023030d6f088c8c317e323104f18848c457e323104f088c8c317c400623230c5f808c8c35be23230c5f0188c8c317e23230c5f88888c35be23230c5f100120, by decide +kernel⟩

private def cap28_102 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,0,2] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private def cap28_103 : {c : ℕ // tree 7 28 4 [0,1,0,2,1,0,3] c ≠ 0} :=
  ⟨0x1112810c8c35be43230c5f0190c8c317e43230c5f90c8c317f203220d6f10018c8c317e62230c5f13818c0c35be323104f10029848c317e23230c5f100, by decide +kernel⟩

private theorem cap28_10 : Covered 7 28 [0,1,0,2,1,0] :=
  fork _ _ _ (by decide)
    (cert cap28_100.property)
    (cert cap28_101.property)
    (cert cap28_102.property)
    (cert cap28_103.property)

private def cap28_11 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap28_120 : {c : ℕ // tree 7 28 5 [0,1,0,2,1,2,0] c ≠ 0} :=
  ⟨0x4643230c5f18c8c317e61230c5f019888c317e062230d6f9888c317c0662230c5f2088c8c317e23230c5f188c8c317e323104f188c88457e323104f0210010, by decide +kernel⟩

private def cap28_121 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,2,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap28_122 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap28_123 : {c : ℕ // tree 7 28 4 [0,1,0,2,1,2,3] c ≠ 0} :=
  ⟨0x112190c8c317e23230c5f018c8c317c63230c5f118c8c317e063030d6f8c8c413c40243230c5f9848c317e23230c5f100, by decide +kernel⟩

private theorem cap28_12 : Covered 7 28 [0,1,0,2,1,2] :=
  fork _ _ _ (by decide)
    (cert cap28_120.property)
    (cert cap28_121.property)
    (cert cap28_122.property)
    (cert cap28_123.property)

private def cap28_130 : {c : ℕ // tree 7 28 4 [0,1,0,2,1,3,0] c ≠ 0} :=
  ⟨0x4643230c5f18c8c317c80661230c5f41848c35be61230c5f019848c317e61230c5f258848835bc40223230c5f9888c317c663210c5f010, by decide +kernel⟩

private def cap28_131 : {c : ℕ // tree 7 28 5 [0,1,0,2,1,3,1] c ≠ 0} :=
  ⟨0x4863230c5f118c8c317c63230c5f11888c35bd423220d6f100118c8c413c44323115f8c8c413c063230c5f18c8c317c063230c5f1518c0c2dbd023230d6f050848c35bc63230c5f120100, by decide +kernel⟩

private def cap28_132 : {c : ℕ // tree 7 28 3 [0,1,0,2,1,3,2] c ≠ 0} :=
  ⟨0x11218c8c317e61230c5f0190c8c317e43230c5f9888c317e23230c5f100, by decide +kernel⟩

private def cap28_133 : {c : ℕ // tree 7 28 1 [0,1,0,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap28_13 : Covered 7 28 [0,1,0,2,1,3] :=
  fork _ _ _ (by decide)
    (cert cap28_130.property)
    (cert cap28_131.property)
    (cert cap28_132.property)
    (cert cap28_133.property)

private theorem cap28_1 : Covered 7 28 [0,1,0,2,1] :=
  fork _ _ _ (by decide)
    cap28_10
    (cert cap28_11.property)
    cap28_12
    cap28_13

private def cap28_30 : {c : ℕ // tree 7 28 4 [0,1,0,2,3,0] c ≠ 0} :=
  ⟨0x4483330c5f18ccc293e3330a4f08ccc293c80c461330c5f380cc317c4e1230c5f0284cc317c8e1320c5f1008ccc293e3330a4f18ccc293ce331095f210010, by decide +kernel⟩

private def cap28_31 : {c : ℕ // tree 7 28 4 [0,1,0,2,3,1] c ≠ 0} :=
  ⟨0x1110ccc317c63330a4f8ccc293c0a3330a4f184cc317e3330a4f1008ccc293c63330a4f288cc317c0483330c5f38c4c257e3330a4f100, by decide +kernel⟩

private def cap28_32 : {c : ℕ // tree 7 28 5 [0,1,0,2,3,2] c ≠ 0} :=
  ⟨0x484443330c5f10ccc317f330f3f2104cc35bc43330c5f10030ccc257c483330c5f30ccc257c43330c5f10020ccc317cc2330c5f110ccc317c8043330c5f308cc317c4c3320c5f0100, by decide +kernel⟩

private def cap28_33 : {c : ℕ // tree 7 28 1 [0,1,0,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap28_3 : Covered 7 28 [0,1,0,2,3] :=
  fork _ _ _ (by decide)
    (cert cap28_30.property)
    (cert cap28_31.property)
    (cert cap28_32.property)
    (cert cap28_33.property)

private theorem range28 (y : Word) (lo : 17 ≤ y.length)
    (hi : y.length ≤ 28) (hs : SquareFree y) (hp : y.take 4 = [0,1,0,2])
    (hne : y[0]? ≠ y[4]?) : goal 7 y := by
  rcases splitFifth (by omega) hs hp hne with h | h
  · exact cap28_1 y lo hi hs h
  · exact cap28_3 y lo hi hs h

private def cap80_100 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1010 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_1011 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_101200 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_101201 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,0,1,2,0,1] c ≠ 0} :=
  ⟨0x4622323116f2888c8c45bc62223230f7f0888c8c45be222123137f8088c8c4dfc400c46220323137f888c8c45be22323116f08888c8c3dfc6022323137f888c8c45bc622323116f38888c884dfc40222323116f02100, by decide +kernel⟩

private def cap80_1012020 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,2,0,2,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_10120210 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,0,2,1,0] c ≠ 0} :=
  ⟨0x46222223137f888888c4dfe0222223158f1888888c4dfc2222223137f0888888c4dfe222223137f10, by decide +kernel⟩

private def cap80_10120211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,2,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_10120212 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,0,2,1,2] c ≠ 0} :=
  ⟨0x11888888c4dfe222223137f8088888c563c6222223137f0888888c4dfc04a222223137f0, by decide +kernel⟩

private def cap80_10120213 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,0,2,1,3] c ≠ 0} :=
  ⟨0x11888888c4dfca0222223158f18888888c463c2222223137f888888c4dfe222223137f8808888c563c6222223137f0100, by decide +kernel⟩

private theorem cap80_1012021 : Covered 10 80 [0,1,0,2,1,0,1,2,0,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_10120210.property)
    (cert cap80_10120211.property)
    (cert cap80_10120212.property)
    (cert cap80_10120213.property)

private def cap80_1012022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,2,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1012023 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,0,2,3] c ≠ 0} :=
  ⟨0x4622323116f888c8c45be22323116f1888c8c45be22323116f8808c8c4dfc40222323116f888c8c45be022323137f100, by decide +kernel⟩

private theorem cap80_101202 : Covered 10 80 [0,1,0,2,1,0,1,2,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_1012020.property)
    cap80_1012021
    (cert cap80_1012022.property)
    (cert cap80_1012023.property)

private def cap80_101203 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,0,1,2,0,3] c ≠ 0} :=
  ⟨0x4622323116f1888c8c45be22323116f1888c8c45be22323116f8880c8c4dfc40222323116f01888c8c45bca022323137f0888c8c45bc622323116f8888c0c4dfe202323137f10028888c8c3dfe22323116f8088c8c4dfc622323116f0100, by decide +kernel⟩

private theorem cap80_10120 : Covered 10 80 [0,1,0,2,1,0,1,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_101200.property)
    (cert cap80_101201.property)
    cap80_101202
    (cert cap80_101203.property)

private def cap80_10121 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,1] c ≠ 0} :=
  ⟨0x11c88c8c35bf223230d6f488c8c45bf22123116f488c8c45bc40087223230d6f0, by decide +kernel⟩

private def cap80_10122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_10123 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,2,3] c ≠ 0} :=
  ⟨0x1121c88c8c35bd22323116fc8888c45be22323116f100c88c8c35be22323116f1c80c8c45bf22303116fc08c8c45bc403223230d6fc88c8c35bd22323116f8488c8c3dfc722321116f0100, by decide +kernel⟩

private theorem cap80_1012 : Covered 10 80 [0,1,0,2,1,0,1,2] :=
  fork _ _ _ (by decide)
    cap80_10120
    (cert cap80_10121.property)
    (cert cap80_10122.property)
    (cert cap80_10123.property)

private def cap80_101300 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_101301 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,0,1,3,0,1] c ≠ 0} :=
  ⟨0x13488c8c45bc522323116f488c8c45be122223137f8088c8c4dfc40046120323137f488c8c45bd22323116f08488c8c3dfc522323116f8088c8c4dfc522323116f38488c844dfc40122323116f02100, by decide +kernel⟩

private def cap80_1013020 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,3,0,2,0] c ≠ 0} :=
  ⟨0x1488c8c45bc8522323116f488c8c45be022323137f0488c8c45bc522323116f010, by decide +kernel⟩

private def cap80_10130210 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,3,0,2,1,0] c ≠ 0} :=
  ⟨0x46122123137f4048848c563e122123137f1848848c4dfc2122123137f0848848c4dfe122123137f10, by decide +kernel⟩

private def cap80_10130211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,3,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_10130212 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,3,0,2,1,2] c ≠ 0} :=
  ⟨0x11848848c4dfd0122123158f848848c4dfc6122123137f0848848c4dfc04a122123137f848848c4dfd2022123158f848848c4dfc6122123137f0100, by decide +kernel⟩

private def cap80_10130213 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,0,1,3,0,2,1,3] c ≠ 0} :=
  ⟨0x11848848c4dfca122123137f14848848c463c2122123137f0, by decide +kernel⟩

private theorem cap80_1013021 : Covered 10 80 [0,1,0,2,1,0,1,3,0,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_10130210.property)
    (cert cap80_10130211.property)
    (cert cap80_10130212.property)
    (cert cap80_10130213.property)

private def cap80_1013022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,3,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1013023 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,1,3,0,2,3] c ≠ 0} :=
  ⟨0x4522323116f488c8c45bd22323116f1488c8c45bd22323116f8408c8c4dfc40122323116f0, by decide +kernel⟩

private theorem cap80_101302 : Covered 10 80 [0,1,0,2,1,0,1,3,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_1013020.property)
    cap80_1013021
    (cert cap80_1013022.property)
    (cert cap80_1013023.property)

private def cap80_101303 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,0,1,3,0,3] c ≠ 0} :=
  ⟨0x11488c8c45bc522323116f488c8c45bc522323116f488c8c45be120323137f100488c8c45bd22323116f8088c8c4dfc40122323116f8488c8c3dfc522323116f8488c0c4dfe102323137f10020, by decide +kernel⟩

private theorem cap80_10130 : Covered 10 80 [0,1,0,2,1,0,1,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_101300.property)
    (cert cap80_101301.property)
    cap80_101302
    (cert cap80_101303.property)

private def cap80_10131 : {c : ℕ // tree 10 80 7 [0,1,0,2,1,0,1,3,1] c ≠ 0} :=
  ⟨0x4b223230d6f1c88c8c35bd22323116fc8888c45be22323116f1001c88c8c35bf223230d6f4c08c8c45bc702323116fc08c8c45bf02323116f40808c8c563cc702323116f0100120100, by decide +kernel⟩

private def cap80_10132 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,0,1,3,2] c ≠ 0} :=
  ⟨0x44b223230d6f488c8c45bf22123116f488c8c45bc4007223230d6f888c8c45bc720323116f0c88c8c35bf223230d6f14888c8c45be2223230f7f0888c8c45bc722322116f0100, by decide +kernel⟩

private def cap80_10133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_1013 : Covered 10 80 [0,1,0,2,1,0,1,3] :=
  fork _ _ _ (by decide)
    cap80_10130
    (cert cap80_10131.property)
    (cert cap80_10132.property)
    (cert cap80_10133.property)

private theorem cap80_101 : Covered 10 80 [0,1,0,2,1,0,1] :=
  fork _ _ _ (by decide)
    (cert cap80_1010.property)
    (cert cap80_1011.property)
    cap80_1012
    cap80_1013

private def cap80_102 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,2] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private def cap80_10300 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_10301 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,0,3,0,1] c ≠ 0} :=
  ⟨0x5263230d6f418c8c45bc66323105f98c8c417d26223116f488c8c45bc4004522323116f1488c8c45bd22323116f12480c8c4dfc122323116f0488c8c45bd22323116f12488c8c3dfc10106323116f198c8c417e6323105f1498c8445bc1263230d6f02100, by decide +kernel⟩

private def cap80_10302 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,0,3,0,2] c ≠ 0} :=
  ⟨0x11498c8c35be6323105f98c8c417c506323116f098c8c417c066323105f98c8c417c5526123116f49848c45bd26123116f12010098c8c417ca6323105f98c8c417c49223230f7f0100, by decide +kernel⟩

private def cap80_10303 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,3,0,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem cap80_1030 : Covered 10 80 [0,1,0,2,1,0,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_10300.property)
    (cert cap80_10301.property)
    (cert cap80_10302.property)
    (cert cap80_10303.property)

private def cap80_1031 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,0,3,1] c ≠ 0} :=
  ⟨0x11898c8c35bc9263230d6f0498c8c35bc66323105f898c8c35bc04d06323116f11c18c0c45bf06303116f2418c0c4dfc306303116f122818c0c4dfc0706303116f0818c8c45bcb02323116f100c18c8c35bf063230d6f120100, by decide +kernel⟩

private def cap80_10320 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,0,3,2,0] c ≠ 0} :=
  ⟨0x1131890c8c45bc8824323137f0890c8c45bc4a04323137f2890c0c4dfe24323116f10022890c8c3dfe24323116f890c8c45bc4a243230f7f0100c90c8c35bc524323116f890c8c45bc724223116f020c90c8c35bf243230d6f1c80c8c45bf243230d6f210010, by decide +kernel⟩

private def cap80_10321 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,3,2,1] c ≠ 0} :=
  ⟨0x11890c8c45bf243230d6f490c8c45bf24123116fc80c8c45bc403243230d6f12890c8c45bf24223116fc80c8c45bc4007243230d6f0, by decide +kernel⟩

private def cap80_10322 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_10323 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,0,3,2,3] c ≠ 0} :=
  ⟨0x44b243230d6f890c8c45bc704323116fc90c0c45bf20323116f1001490c8c45bf04323116f20c90c8c35bf243230d6f100, by decide +kernel⟩

private theorem cap80_1032 : Covered 10 80 [0,1,0,2,1,0,3,2] :=
  fork _ _ _ (by decide)
    (cert cap80_10320.property)
    (cert cap80_10321.property)
    (cert cap80_10322.property)
    (cert cap80_10323.property)

private def cap80_1033 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_103 : Covered 10 80 [0,1,0,2,1,0,3] :=
  fork _ _ _ (by decide)
    cap80_1030
    (cert cap80_1031.property)
    cap80_1032
    (cert cap80_1033.property)

private theorem cap80_10 : Covered 10 80 [0,1,0,2,1,0] :=
  fork _ _ _ (by decide)
    (cert cap80_100.property)
    cap80_101
    (cert cap80_102.property)
    cap80_103

private def cap80_11 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1200 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_120100 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_120101 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_1201020 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,0,1,0,2,0] c ≠ 0} :=
  ⟨0x1888c8c45bca22323116f10, by decide +kernel⟩

private def cap80_12010210 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,1,0,2,1,0] c ≠ 0} :=
  ⟨0x46222322137f8888c884dfca222322137f80888c88563c400e222322137f10, by decide +kernel⟩

private def cap80_12010211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12010212 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,2,1,2] c ≠ 0} :=
  ⟨0x16, by decide +kernel⟩

private def cap80_120102130 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,0,1,0,2,1,3,0] c ≠ 0} :=
  ⟨0x6222322137f8888c884dfe0222322158f10, by decide +kernel⟩

private def cap80_120102131 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,0,1,0,2,1,3,1] c ≠ 0} :=
  ⟨0x1288888c88463c6222322137f0, by decide +kernel⟩

private def cap80_120102132 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,1,0,2,1,3,2] c ≠ 0} :=
  ⟨0x11288088c88563e2022322158f1808088c885e7c22022322158f88088c88563e2022322158f88088c88563c620022322179f01001388088c88563c4a22022322139f0188088c88563c062022322158f808088c885e7e2022322158f088088c88563e2022322158f100, by decide +kernel⟩

private def cap80_120102133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_12010213 : Covered 10 80 [0,1,0,2,1,2,0,1,0,2,1,3] :=
  fork _ _ _ (by decide)
    (cert cap80_120102130.property)
    (cert cap80_120102131.property)
    (cert cap80_120102132.property)
    (cert cap80_120102133.property)

private theorem cap80_1201021 : Covered 10 80 [0,1,0,2,1,2,0,1,0,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_12010210.property)
    (cert cap80_12010211.property)
    (cert cap80_12010212.property)
    cap80_12010213

private def cap80_1201022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1201023 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,1,0,2,3] c ≠ 0} :=
  ⟨0x1121888c8c45be022323137f0888c8c45bd0202323158f18808c8c4dfe202323137f01888c8c45bc222323116f0, by decide +kernel⟩

private theorem cap80_120102 : Covered 10 80 [0,1,0,2,1,2,0,1,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_1201020.property)
    cap80_1201021
    (cert cap80_1201022.property)
    (cert cap80_1201023.property)

private def cap80_120103 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,1,0,3] c ≠ 0} :=
  ⟨0x11888c8c45bc622323116f40880c8c563c4a220323137f01888c8c45bc222323116f888c8c45be022323137f10018088c8c4dfca22323116f0888c8c45bc622323116f8808c8c4dfc062223230f7f028888c8c3dfe22323116f100, by decide +kernel⟩

private theorem cap80_12010 : Covered 10 80 [0,1,0,2,1,2,0,1,0] :=
  fork _ _ _ (by decide)
    (cert cap80_120100.property)
    (cert cap80_120101.property)
    cap80_120102
    (cert cap80_120103.property)

private def cap80_12011 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_120120 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,2,0] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private def cap80_120121 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,1,2,1] c ≠ 0} :=
  ⟨0x11888c8c45bc622323116f8088c8c4dfc22223230f7f888c8c45bc08622323116f0, by decide +kernel⟩

private def cap80_120122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_120123 : {c : ℕ // tree 10 80 7 [0,1,0,2,1,2,0,1,2,3] c ≠ 0} :=
  ⟨0x44862223230f7f888c8c45be22323116f8088c8c4dfc4006022323137f2888c8c45bc0c622323116f8808c8c4dfc0622323116f0888c8c45be22323116f1888c8c45be22323116f1288c8c657e222231a6f88848c69bc400622323116f0888c8c45bc222323116f100, by decide +kernel⟩

private theorem cap80_12012 : Covered 10 80 [0,1,0,2,1,2,0,1,2] :=
  fork _ _ _ (by decide)
    (cert cap80_120120.property)
    (cert cap80_120121.property)
    (cert cap80_120122.property)
    (cert cap80_120123.property)

private def cap80_120130 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,0,1,3,0] c ≠ 0} :=
  ⟨0x4622323116f18880c8c4dfe022323137f08888c8c3dfc80622323116f8808c8c4dfe22323116f018888c8c3dfd0222123158f12888848c4dfc0622323116f0888c8c45bc0e22323116f1888c8c45be22323116f1888c8c45bf0222321118f188c8c657c222323116f0210010, by decide +kernel⟩

private def cap80_120131 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,1,3,1] c ≠ 0} :=
  ⟨0x12888c8c45bc622323116f888c8c45be22323116f8808c8c4dfc400622323116f8888c8c3dfe22323116f100, by decide +kernel⟩

private def cap80_12013200 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,3,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12013201 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,1,3,2,0,1] c ≠ 0} :=
  ⟨0x510022323158f18088c8c4dfe022323137f018088c8c4dfe2022323118f2100, by decide +kernel⟩

private def cap80_12013202 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,1,3,2,0,2] c ≠ 0} :=
  ⟨0x46022323137f48008c8c563f0022323118f018088c8c4dfd0022323158f12c808888c463c06022323137f020, by decide +kernel⟩

private def cap80_12013203 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,1,3,2,0,3] c ≠ 0} :=
  ⟨0x46022323137f188080c8c563cc2022323137f88088c8c463c6022323137f028088c8c4dfe0022323158f100, by decide +kernel⟩

private theorem cap80_1201320 : Covered 10 80 [0,1,0,2,1,2,0,1,3,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_12013200.property)
    (cert cap80_12013201.property)
    (cert cap80_12013202.property)
    (cert cap80_12013203.property)

private def cap80_1201321 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,1,3,2,1] c ≠ 0} :=
  ⟨0x44e22323116f888c8c45bc222323116f128880c8c4dfc0622323116f0, by decide +kernel⟩

private def cap80_1201322 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1201323 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,0,1,3,2,3] c ≠ 0} :=
  ⟨0x1128888c8c3dfe22323116f0, by decide +kernel⟩

private theorem cap80_120132 : Covered 10 80 [0,1,0,2,1,2,0,1,3,2] :=
  fork _ _ _ (by decide)
    cap80_1201320
    (cert cap80_1201321.property)
    (cert cap80_1201322.property)
    (cert cap80_1201323.property)

private def cap80_120133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_12013 : Covered 10 80 [0,1,0,2,1,2,0,1,3] :=
  fork _ _ _ (by decide)
    (cert cap80_120130.property)
    (cert cap80_120131.property)
    cap80_120132
    (cert cap80_120133.property)

private theorem cap80_1201 : Covered 10 80 [0,1,0,2,1,2,0,1] :=
  fork _ _ _ (by decide)
    cap80_12010
    (cert cap80_12011.property)
    cap80_12012
    cap80_12013

private def cap80_12020 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_120210 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,2,1,0] c ≠ 0} :=
  ⟨0x4626223116f1889088c4dfe026223137f0889888c3dfe26223116f0189888c45be206223137f89888c45bc04e2262230f7f01809888c4dfe26223116f89888c45bc226223116f189888c45be222223137f012010, by decide +kernel⟩

private def cap80_120211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_120212 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,1,2] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private def cap80_1202130 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,2,1,3,0] c ≠ 0} :=
  ⟨0x626223116f89888c45bc5226223116f12a089808c463c0626223116f089888c45bc22262230f7f10, by decide +kernel⟩

private def cap80_1202131 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,2,1,3,1] c ≠ 0} :=
  ⟨0x1289888c45bc626223116f881888c4dfc0626223116f0, by decide +kernel⟩

private def cap80_1202132 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,2,1,3,2] c ≠ 0} :=
  ⟨0x112809888c4dfe2026223118f1809888c4dfc2026223137fa009808c563e026223137f100132009888c563c4a026223137f2809088c563e026223137f1001809888c4dfc06026223137f809888c4dfe8026223118f0809888c4dfe026223137f8809888c463c6026223137f0100, by decide +kernel⟩

private def cap80_1202133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_120213 : Covered 10 80 [0,1,0,2,1,2,0,2,1,3] :=
  fork _ _ _ (by decide)
    (cert cap80_1202130.property)
    (cert cap80_1202131.property)
    (cert cap80_1202132.property)
    (cert cap80_1202133.property)

private theorem cap80_12021 : Covered 10 80 [0,1,0,2,1,2,0,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_120210.property)
    (cert cap80_120211.property)
    (cert cap80_120212.property)
    cap80_120213

private def cap80_12022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1202300 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1202301 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,0,2,3,0,1] c ≠ 0} :=
  ⟨0x4626223116f189888c45be8026223118f089888c45be26223116f089888c45bc626223116f89888c45be0222223158f89888c45bc400626223116f89888c45bc626223116f9888c657c4a8226221118f0189888c45bc226223116f02100, by decide +kernel⟩

private def cap80_1202302 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,2,3,0,2] c ≠ 0} :=
  ⟨0x13112009888c563e26223116f89888c45bc226223116f1289888c45be0226023158f89888c45bc400626223116f089888c45bca26223116f89888c45bc66223195fa088888c463c0626223116f0100, by decide +kernel⟩

private def cap80_1202303 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,2,3,0,3] c ≠ 0} :=
  ⟨0x4626223116f189888c45be26223116f12a089088c463c0626223116f089888c45be0026223158f89888c45bc40226223116f89888c45bc626223116fa081888c463c0626223116f020, by decide +kernel⟩

private theorem cap80_120230 : Covered 10 80 [0,1,0,2,1,2,0,2,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_1202300.property)
    (cert cap80_1202301.property)
    (cert cap80_1202302.property)
    (cert cap80_1202303.property)

private def cap80_1202310 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,0,2,3,1,0] c ≠ 0} :=
  ⟨0x626223116f889888c3dfe2262230f7f10, by decide +kernel⟩

private def cap80_1202311 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12023120 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,2,3,1,2,0] c ≠ 0} :=
  ⟨0x46206223137f881888c4dfe8206223118f0881888c4dfe206223137f8881888c463c6206223137f010, by decide +kernel⟩

private def cap80_12023121 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,2,3,1,2,1] c ≠ 0} :=
  ⟨0x112801888c563e206223137fa081888c463c086206223137f0, by decide +kernel⟩

private def cap80_12023122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,3,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12023123 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,2,3,1,2,3] c ≠ 0} :=
  ⟨0x4486206223137f881888c4dfe2006223158f881888c4dfc400e206223137f8081888c563c6206223137f881888c4dfc2206223137f100, by decide +kernel⟩

private theorem cap80_1202312 : Covered 10 80 [0,1,0,2,1,2,0,2,3,1,2] :=
  fork _ _ _ (by decide)
    (cert cap80_12023120.property)
    (cert cap80_12023121.property)
    (cert cap80_12023122.property)
    (cert cap80_12023123.property)

private def cap80_1202313 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,0,2,3,1,3] c ≠ 0} :=
  ⟨0x1189888c45bc626223116f809888c4dfc0a26223116f0, by decide +kernel⟩

private theorem cap80_120231 : Covered 10 80 [0,1,0,2,1,2,0,2,3,1] :=
  fork _ _ _ (by decide)
    (cert cap80_1202310.property)
    (cert cap80_1202311.property)
    cap80_1202312
    (cert cap80_1202313.property)

private def cap80_120232 : {c : ℕ // tree 10 80 7 [0,1,0,2,1,2,0,2,3,2] c ≠ 0} :=
  ⟨0x1211809888c4dfe26223116f89888c45bc226223116f12889088c4dfc0626223116f089888c45bd06026223137f19888c657e026223137f9888c657c04a026223137f01809888c4dfc0822262230f7f100, by decide +kernel⟩

private def cap80_120233 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_12023 : Covered 10 80 [0,1,0,2,1,2,0,2,3] :=
  fork _ _ _ (by decide)
    cap80_120230
    cap80_120231
    (cert cap80_120232.property)
    (cert cap80_120233.property)

private theorem cap80_1202 : Covered 10 80 [0,1,0,2,1,2,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_12020.property)
    cap80_12021
    (cert cap80_12022.property)
    cap80_12023

private def cap80_12030 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,0,3,0] c ≠ 0} :=
  ⟨0x12898c8c35bc66323105f89848c45bc66323105f0898c8c35bc26323105f98c8c417c66323105f888c8c45be6323105f98c8c417c4006263230d6f010, by decide +kernel⟩

private def cap80_12031 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,0,3,1] c ≠ 0} :=
  ⟨0x466323105f1890c8c45be6323105f02898c8c35bc2263230d6f198c8c417d22063230f7f8818c8c3dfc4006263230d6f818c8c45bc62263030f7f888c8c45bc2263230d6f100, by decide +kernel⟩

private def cap80_12032 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,0,3,2] c ≠ 0} :=
  ⟨0x112898c8c35be6323105f0198c8c417e24323116f198c8c417c0e6323105f198c8c417e6323105f12809888c4dfc066323105f02098c8c417e6323105f198c8c417e022323137f98c8c417cc40066323105f0100, by decide +kernel⟩

private def cap80_12033 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_1203 : Covered 10 80 [0,1,0,2,1,2,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_12030.property)
    (cert cap80_12031.property)
    (cert cap80_12032.property)
    (cert cap80_12033.property)

private theorem cap80_120 : Covered 10 80 [0,1,0,2,1,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_1200.property)
    cap80_1201
    cap80_1202
    cap80_1203

private def cap80_121 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12300 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12301 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,0,1] c ≠ 0} :=
  ⟨0x1198c8c417c624323116f98c8c417c2263230d6f898c8c35bc048622323116f888c8c45bc06223230f7f40198c8c417e263230d6f01898c8c35be06323116f198c8c417e26321116f198c8c417c222323116f02100, by decide +kernel⟩

private def cap80_12302 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,0,2] c ≠ 0} :=
  ⟨0x1121890c8c45be6323105f098c8c417e06323116f198c8c417c0c066323105f89848c45bc66323105f098c8c417ca6323105f888c8c45bc66323105f0100, by decide +kernel⟩

private def cap80_12303 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,0,3] c ≠ 0} :=
  ⟨0x444a06323116f98c8c417c066323105f890c8c45bc66323105f0898c8c35bc26323105f818c8c45bc6263230d6f020, by decide +kernel⟩

private theorem cap80_1230 : Covered 10 80 [0,1,0,2,1,2,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_12300.property)
    (cert cap80_12301.property)
    (cert cap80_12302.property)
    (cert cap80_12303.property)

private def cap80_123100 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_123101 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,1,0,1] c ≠ 0} :=
  ⟨0x111018c8c4dfc606323116f818c8c45bc206323116f818c8c45bc606123137f818c8c45bc400606323116f1808c8c4dfe06323116f01818c8c45be06323116f181888c4dfe06323116f100120, by decide +kernel⟩

private def cap80_123102 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,1,0,2] c ≠ 0} :=
  ⟨0x448606323116f818c8c45bc206323116f818c8c45bc044406323137f818c8c45be06323116f061250818c0c463c606303137f1818c0c4dfc400606323116f0818c8c45bca06323116f1808c8c4dfc606323116f818c8c45bc0606323116f0100, by decide +kernel⟩

private def cap80_123103 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,1,0,3] c ≠ 0} :=
  ⟨0x11121018c8c4dfe06323116f01818c8c45bc604323137f12818c8c45bc0606323116f0818c8c45bc054006323118f1818c8c45be06323116f02818c8c45bc206323116f13021818c8c3dfc6063230f7f100, by decide +kernel⟩

private theorem cap80_12310 : Covered 10 80 [0,1,0,2,1,2,3,1,0] :=
  fork _ _ _ (by decide)
    (cert cap80_123100.property)
    (cert cap80_123101.property)
    (cert cap80_123102.property)
    (cert cap80_123103.property)

private def cap80_12311 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_123120 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,1,2,0] c ≠ 0} :=
  ⟨0x44490006323158f818c8c45bc0606323116f50810c8c463c4a06323116f01818c8c45bc206323116f0818c8c45be06323116f0818c8c45bc4406323137f181888c4dfc4a06323116f01818c8c45bc0806063230f7f1808c8c4dfc606323116f301818c8c45bc6063230f7f210010, by decide +kernel⟩

private def cap80_123121 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,1,2,1] c ≠ 0} :=
  ⟨0x111018c8c4dfc606323116f818c8c45bc206323116f818c8c45bc08606323116f818c8c45bc6063230f7f100, by decide +kernel⟩

private def cap80_123122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_123123 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,2,3] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private theorem cap80_12312 : Covered 10 80 [0,1,0,2,1,2,3,1,2] :=
  fork _ _ _ (by decide)
    (cert cap80_123120.property)
    (cert cap80_123121.property)
    (cert cap80_123122.property)
    (cert cap80_123123.property)

private def cap80_123130 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,1,3,0] c ≠ 0} :=
  ⟨0x44406323137f11810c8c4dfe06323116f0818c8c45bc8206323116f11018c8c4dfc606123137f12818c8c45bc0606323116f0818c8c45bc8602323137f1001818c8c3dfc602323137f1818c8c45be06323116f01818c8c45bc6063230f7f210010, by decide +kernel⟩

private def cap80_123131 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,3,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_1231320 : {c : ℕ // tree 10 80 2 [0,1,0,2,1,2,3,1,3,2,0] c ≠ 0} :=
  ⟨0x606323116f1818c8c3dfc6063230f7f10, by decide +kernel⟩

private def cap80_1231321 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,2,3,1,3,2,1] c ≠ 0} :=
  ⟨0x11818c8c3dfc604323137f12818c8c45bc0606323116f0, by decide +kernel⟩

private def cap80_1231322 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1231323 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,1,3,2,3] c ≠ 0} :=
  ⟨0x11241018c8c4dfc4406323137f40018c8c563c054006323118f1018c8c4dfc406323137f10011018c8c4dfd0006323158f201018c8c4dfc44406323118f1018c8c4dfc0406323137f11018c8c463c4406323137f0100, by decide +kernel⟩

private theorem cap80_123132 : Covered 10 80 [0,1,0,2,1,2,3,1,3,2] :=
  fork _ _ _ (by decide)
    (cert cap80_1231320.property)
    (cert cap80_1231321.property)
    (cert cap80_1231322.property)
    (cert cap80_1231323.property)

private def cap80_123133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_12313 : Covered 10 80 [0,1,0,2,1,2,3,1,3] :=
  fork _ _ _ (by decide)
    (cert cap80_123130.property)
    (cert cap80_123131.property)
    cap80_123132
    (cert cap80_123133.property)

private theorem cap80_1231 : Covered 10 80 [0,1,0,2,1,2,3,1] :=
  fork _ _ _ (by decide)
    cap80_12310
    (cert cap80_12311.property)
    cap80_12312
    cap80_12313

private def cap80_123200 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_123201 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,2,0,1] c ≠ 0} :=
  ⟨0x66323105f11088c8c4dfc422323137f11088c8c463c4422323137f030088c8c463c422323137f1088c8c4dfc40066323105f98c8c417c066323105f98c8c417c66323105f1098c884dfc4a6323105f0198c8c417c26323105f02100, by decide +kernel⟩

private def cap80_123202 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,2,0,2] c ≠ 0} :=
  ⟨0x466323105f98c8c417c406323137f198c8c417e6323105f0198c8c417c26323105f0198c8c417c426223137f1298c8c417c066323105f020, by decide +kernel⟩

private def cap80_123203 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,2,0,3] c ≠ 0} :=
  ⟨0x466323105f198c8c417cc024323118f1298c8c417c066323105f03098c8c417c4c004323158f98c8c417e6323105f0198c8c417e6323105f0198c8c417c26323105f0, by decide +kernel⟩

private theorem cap80_12320 : Covered 10 80 [0,1,0,2,1,2,3,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_123200.property)
    (cert cap80_123201.property)
    (cert cap80_123202.property)
    (cert cap80_123203.property)

private def cap80_123210 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,2,1,0] c ≠ 0} :=
  ⟨0x466323105f198c8c417cc024323118f1298c8c417c05026323105f098c8c417e6323105f01098c8c3dfc66323105f98c8c417c8422323137f10098c8c417c422323137f198c8c417e6323105f012010, by decide +kernel⟩

private def cap80_123211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12321200 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12321201 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,2,1,2,0,1] c ≠ 0} :=
  ⟨0x11090c8c4dfc44420323158f1090c8c4dfc424323137f011090c8c4dfcc0464323195f1090c8c4dfc424323137f01090c8c4dfc64323195f11090c8c463c4a4323195f0190c8c657c0424323137f02100, by decide +kernel⟩

private def cap80_12321202 : {c : ℕ // tree 10 80 7 [0,1,0,2,1,2,3,2,1,2,0,2] c ≠ 0} :=
  ⟨0x44424323137f11010c8c563c424323137f011090c8c4dfc48440424223179f10109088c5e7c4242231c7f800109088c62bc400424323137f90c8c657c049004424323137f020, by decide +kernel⟩

private def cap80_123212030 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,2,3,2,1,2,0,3,0] c ≠ 0} :=
  ⟨0x484024323158f190c8c657c44024323139f1290c8c657c064323195f010090c8c563c04024323158f110090c8c4e7c64323195f10090c8c563c044024323158f010, by decide +kernel⟩

private def cap80_123212031 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,2,1,2,0,3,1] c ≠ 0} :=
  ⟨0x1190c8c657ca4323195f100090c8c5e7c4024323158f100121110010c8c5e7e4323195f010090c8c563e4323195f0190c8c657c4024323158f0110090c8c563c4024323158f190c8c657c44024303179f1290c8c657c064323195f010090c8c563c04024323158f100, by decide +kernel⟩

private def cap80_123212032 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,2,3,2,1,2,0,3,2] c ≠ 0} :=
  ⟨0x4484024323158f90c8c657c40024323179f10090c8c563c40044024323158f310090c8c563c64323195f10090c8c563c4a4323195f0190c8c657c0804024323158f100, by decide +kernel⟩

private def cap80_123212033 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_12321203 : Covered 10 80 [0,1,0,2,1,2,3,2,1,2,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_123212030.property)
    (cert cap80_123212031.property)
    (cert cap80_123212032.property)
    (cert cap80_123212033.property)

private theorem cap80_1232120 : Covered 10 80 [0,1,0,2,1,2,3,2,1,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_12321200.property)
    (cert cap80_12321201.property)
    (cert cap80_12321202.property)
    cap80_12321203

private def cap80_1232121 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,2,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_1232122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1232123 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,1,2,3] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private theorem cap80_123212 : Covered 10 80 [0,1,0,2,1,2,3,2,1,2] :=
  fork _ _ _ (by decide)
    cap80_1232120
    (cert cap80_1232121.property)
    (cert cap80_1232122.property)
    (cert cap80_1232123.property)

private def cap80_123213 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,2,3,2,1,3] c ≠ 0} :=
  ⟨0x466323105f1398c8c417c08406323137f198c8c417e6323105f0198c8c417c26323105f1098c8c3dfe6323105f100, by decide +kernel⟩

private theorem cap80_12321 : Covered 10 80 [0,1,0,2,1,2,3,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_123210.property)
    (cert cap80_123211.property)
    cap80_123212
    (cert cap80_123213.property)

private def cap80_12322 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_12323 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,2,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem cap80_1232 : Covered 10 80 [0,1,0,2,1,2,3,2] :=
  fork _ _ _ (by decide)
    cap80_12320
    cap80_12321
    (cert cap80_12322.property)
    (cert cap80_12323.property)

private def cap80_1233 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_123 : Covered 10 80 [0,1,0,2,1,2,3] :=
  fork _ _ _ (by decide)
    cap80_1230
    cap80_1231
    cap80_1232
    (cert cap80_1233.property)

private theorem cap80_12 : Covered 10 80 [0,1,0,2,1,2] :=
  fork _ _ _ (by decide)
    cap80_120
    (cert cap80_121.property)
    (cert cap80_122.property)
    cap80_123

private def cap80_1300 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_1301 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,3,0,1] c ≠ 0} :=
  ⟨0x1112508c8c45bc62323116f01588c8c35bd623230d6f02188c8c45bc5623230d6f030198c8c35bc66323105f98c8c417d662230d6f588c8c35bc4004464323116f518c8c35be6323105f0118c8c45bc5866321116f1498c8445bc1623230d6f02100, by decide +kernel⟩

private def cap80_13020 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,3,0,2,0] c ≠ 0} :=
  ⟨0x1159848c35bd661230d6f249848c45bd62123116f1002158848c45bc962123116f158848c45bc162123116f059848c35bc5661230d6f010, by decide +kernel⟩

private def cap80_13021 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,0,2,1] c ≠ 0} :=
  ⟨0x50466123116f419848c3dfc66123116f01259848c35bc0449261230f7f449848c3dfd26123116f059848c35bd661230d6f100, by decide +kernel⟩

private def cap80_13022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_13023 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,0,2,3] c ≠ 0} :=
  ⟨0x112159848c35bd661230d6f051848c45bc66123116f159848c35bc048661230f7f419848c3dfc80d8621230f7f19848c45bc50661230f7f0100, by decide +kernel⟩

private theorem cap80_1302 : Covered 10 80 [0,1,0,2,1,3,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_13020.property)
    (cert cap80_13021.property)
    (cert cap80_13022.property)
    (cert cap80_13023.property)

private def cap80_13030 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,0,3,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_13031 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,0,3,1] c ≠ 0} :=
  ⟨0x45263230d6f242418c8c3dfd1063230f7f100198c8c417d06323116f98c8c417c066323105f498c8c35bc05263230d6f498c8c35bc51263030f7f488c8c45bc1263230d6f100, by decide +kernel⟩

private def cap80_13032 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,0,3,2] c ≠ 0} :=
  ⟨0x112498c8c35be6323105f011490c8c45bd1243230f7f490c8c45bc26323105f198c8c417c1263230d6f0, by decide +kernel⟩

private def cap80_13033 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_1303 : Covered 10 80 [0,1,0,2,1,3,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_13030.property)
    (cert cap80_13031.property)
    (cert cap80_13032.property)
    (cert cap80_13033.property)

private theorem cap80_130 : Covered 10 80 [0,1,0,2,1,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_1300.property)
    (cert cap80_1301.property)
    cap80_1302
    cap80_1303

private def cap80_13100 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_13101 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,3,1,0,1] c ≠ 0} :=
  ⟨0x11518c8c35bc9042323137f1508c8c45bd42323116f0140518c8c35bc046323116f1518c8c35bd463230d6f0120, by decide +kernel⟩

private def cap80_131020 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,0,2,0] c ≠ 0} :=
  ⟨0x11510c8c45bd06323116f418c8c45bc0942323116f118c8c45bc5463230d6f010, by decide +kernel⟩

private def cap80_131021 : {c : ℕ // tree 10 80 6 [0,1,0,2,1,3,1,0,2,1] c ≠ 0} :=
  ⟨0x155118c0c3dfc4946303116f0111418c0c4dfc50506303118f1418c0c4dfc0506303137f21418c0c4dfc506303137f1418c0c4dfc50106303158f010031518c0c3dfd46303116f120100, by decide +kernel⟩

private def cap80_131022 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_131023 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,0,2,3] c ≠ 0} :=
  ⟨0x45463230d6f51848c45bc46323116f14118c8c3dfc1463230d6f0, by decide +kernel⟩

private theorem cap80_13102 : Covered 10 80 [0,1,0,2,1,3,1,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_131020.property)
    (cert cap80_131021.property)
    (cert cap80_131022.property)
    (cert cap80_131023.property)

private def cap80_131030 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,1,0,3,0] c ≠ 0} :=
  ⟨0x125018c8c3dfc55061230f7f1018c8c4dfc506323116f04418c8c3dfc15023230f7f1418c8c3dfc51063230f7f010, by decide +kernel⟩

private def cap80_131031 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,0,3,1] c ≠ 0} :=
  ⟨0x1418c8c45bd4063230f7f1418c8c45bd06323116f0130, by decide +kernel⟩

private def cap80_131032 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,0,3,2] c ≠ 0} :=
  ⟨0x1125018c8c3dfd06323116f015410c8c3dfc5063230f7f1418c8c45bc106323116f1418c8c3dfd1063230f7f100, by decide +kernel⟩

private def cap80_131033 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_13103 : Covered 10 80 [0,1,0,2,1,3,1,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_131030.property)
    (cert cap80_131031.property)
    (cert cap80_131032.property)
    (cert cap80_131033.property)

private theorem cap80_1310 : Covered 10 80 [0,1,0,2,1,3,1,0] :=
  fork _ _ _ (by decide)
    (cert cap80_13100.property)
    (cert cap80_13101.property)
    cap80_13102
    cap80_13103

private def cap80_1311 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_13120 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,1,2,0] c ≠ 0} :=
  ⟨0x11518c8c35bd46123116f1418c8c3dfc5463230d6f0518c8c35bc046323116f151888c45bc46323116f1418c8c45bc080544323116f508c8c45bd46123116f0518c8c35bc5463230d6f010, by decide +kernel⟩

private def cap80_13121 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,1,2,1] c ≠ 0} :=
  ⟨0x1518c8c35bc84544323116f418c8c45bd06323116f0518c8c35bd463230d6f100, by decide +kernel⟩

private def cap80_13122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_131230 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,1,2,3,0] c ≠ 0} :=
  ⟨0x111118c8c3dfd4063230f7f20118c8c45bc54461230f7f118c8c45bc5006323137f04118c8c3dfc14423230f7f118c8c45bc50463230f7f010, by decide +kernel⟩

private def cap80_131231 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,2,3,1] c ≠ 0} :=
  ⟨0x1118c8c45bcc54063230f7f1118c8c3dfd0463230f7f100, by decide +kernel⟩

private def cap80_131232 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,1,2,3,2] c ≠ 0} :=
  ⟨0x1215110c8c3dfc46323116f14118c8c3dfc14063230f7f1118c8c3dfd0463230f7f100, by decide +kernel⟩

private def cap80_131233 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_13123 : Covered 10 80 [0,1,0,2,1,3,1,2,3] :=
  fork _ _ _ (by decide)
    (cert cap80_131230.property)
    (cert cap80_131231.property)
    (cert cap80_131232.property)
    (cert cap80_131233.property)

private theorem cap80_1312 : Covered 10 80 [0,1,0,2,1,3,1,2] :=
  fork _ _ _ (by decide)
    (cert cap80_13120.property)
    (cert cap80_13121.property)
    (cert cap80_13122.property)
    cap80_13123

private def cap80_1313 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,1,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem cap80_131 : Covered 10 80 [0,1,0,2,1,3,1] :=
  fork _ _ _ (by decide)
    cap80_1310
    (cert cap80_1311.property)
    cap80_1312
    (cert cap80_1313.property)

private def cap80_1320 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,3,2,0] c ≠ 0} :=
  ⟨0x444906323116f98c8c417c0524323116f98c8c417c66323105f030518c8c35bd263230d6f01190c8c45bd463230d6f98c8c417c0546223116f98c8c417c66323105f020588c8c35bc663230d6f1498c8c35bd663220d6f210010, by decide +kernel⟩

private def cap80_13210 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,2,1,0] c ≠ 0} :=
  ⟨0x44c243230f7f1490c8c45bd24323116f03410c8c3dfc5243230f7f12490c8c3dfc089243230f7f1490c8c3dfc400464323116f510c8c45bd24323116f01590c8c35bd643230d6f01580c8c45bd44323116f59048c45bc1643230d6f12010, by decide +kernel⟩

private def cap80_13211 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_132120 : {c : ℕ // tree 10 80 3 [0,1,0,2,1,3,2,1,2,0] c ≠ 0} :=
  ⟨0x4524323116f510c8c45bd24323116f0590c8c35bd643230d6f10, by decide +kernel⟩

private def cap80_132121 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,1,2,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_132122 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_132123 : {c : ℕ // tree 10 80 5 [0,1,0,2,1,3,2,1,2,3] c ≠ 0} :=
  ⟨0x4464323116f11110c8c4dfc864323116f0190c8c45bc4424323137f190c8c45bc64323116f10011090c8c4dfc64323116f20190c8c45bc44643230f7f190c8c45bc464323116f0190c8c45bc04643230f7f100, by decide +kernel⟩

private theorem cap80_13212 : Covered 10 80 [0,1,0,2,1,3,2,1,2] :=
  fork _ _ _ (by decide)
    (cert cap80_132120.property)
    (cert cap80_132121.property)
    (cert cap80_132122.property)
    (cert cap80_132123.property)

private def cap80_13213 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,1,3] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private theorem cap80_1321 : Covered 10 80 [0,1,0,2,1,3,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_13210.property)
    (cert cap80_13211.property)
    cap80_13212
    (cert cap80_13213.property)

private def cap80_1322 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_13230 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,2,3,0] c ≠ 0} :=
  ⟨0x1198c8c417c464323116f98c8c417c0663230d6f20118c8c45bc466123116f98c8c417c66323105f0198c8c35bc0462323116f98c8c417e6323105f098c8c417c4663230d6f010, by decide +kernel⟩

private def cap80_13231 : {c : ℕ // tree 10 80 4 [0,1,0,2,1,3,2,3,1] c ≠ 0} :=
  ⟨0x45044463230f7f118c8c45bc08c063230f7f2118c8c3dfc4463230f7f100198c8c35bc44c243230f7f98c8c417e6323105f0198c8c35bc663230d6f100, by decide +kernel⟩

private def cap80_13232 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,3,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_13233 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_1323 : Covered 10 80 [0,1,0,2,1,3,2,3] :=
  fork _ _ _ (by decide)
    (cert cap80_13230.property)
    (cert cap80_13231.property)
    (cert cap80_13232.property)
    (cert cap80_13233.property)

private theorem cap80_132 : Covered 10 80 [0,1,0,2,1,3,2] :=
  fork _ _ _ (by decide)
    (cert cap80_1320.property)
    cap80_1321
    (cert cap80_1322.property)
    cap80_1323

private def cap80_133 : {c : ℕ // tree 10 80 1 [0,1,0,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_13 : Covered 10 80 [0,1,0,2,1,3] :=
  fork _ _ _ (by decide)
    cap80_130
    cap80_131
    cap80_132
    (cert cap80_133.property)

private theorem cap80_1 : Covered 10 80 [0,1,0,2,1] :=
  fork _ _ _ (by decide)
    cap80_10
    (cert cap80_11.property)
    cap80_12
    cap80_13

private def cap80_300 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3010 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,0,1,0] c ≠ 0} :=
  ⟨0x1130ccc417c46333105f28ccc417c0e3330b5f428ccc35bc14461063310f7f418cc445bd06331116f038cc4417c50e3310d6f018428cc43dfd0a331116f428cc445bc08e331105f100210, by decide +kernel⟩

private def cap80_3011 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3012 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,0,1,2] c ≠ 0} :=
  ⟨0x4e3330b5f138ccc2d7ce3330b5f2388cc35bce3330b5f100, by decide +kernel⟩

private def cap80_3013 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,0,1,3] c ≠ 0} :=
  ⟨0x1138ccc2d7ce3330b5f608ccc35bd861330d6f118ccc417c863330d6f03100, by decide +kernel⟩

private theorem cap80_301 : Covered 10 80 [0,1,0,2,3,0,1] :=
  fork _ _ _ (by decide)
    (cert cap80_3010.property)
    (cert cap80_3011.property)
    (cert cap80_3012.property)
    (cert cap80_3013.property)

private def cap80_30200 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_30201 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,0,2,0,1] c ≠ 0} :=
  ⟨0x112304cc45bce133105f384cc417c86133116f384cc417c4008e1330d6f12384cc35bc4e133105f384cc417c8e132116f012184cc45be80a1330f7f02100, by decide +kernel⟩

private def cap80_30202 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,0,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_302030 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,0,2,0,3,0] c ≠ 0} :=
  ⟨0x4888a1330f7f182284cc3dfd0088a1330f7f2284cc45bc680a1330f7f010, by decide +kernel⟩

private def cap80_302031 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,0,2,0,3,1] c ≠ 0} :=
  ⟨0x112284cc45bca8821330f7f02284cc45bc48a133116fa22844c3dfc48a133116f80284cc4dfc08a133116f100, by decide +kernel⟩

private def cap80_302032 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,0,2,0,3,2] c ≠ 0} :=
  ⟨0x4488a133116f2284cc45bc480a133137f02284cc45bc888133137f2284cc45bc400488a1330f7f2284cc45bc48a133116f2284cc45bc48a133116f20284cc4dfc08a133116f100322284cc3dfc8a133116f100, by decide +kernel⟩

private def cap80_302033 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_30203 : Covered 10 80 [0,1,0,2,3,0,2,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_302030.property)
    (cert cap80_302031.property)
    (cert cap80_302032.property)
    (cert cap80_302033.property)

private theorem cap80_3020 : Covered 10 80 [0,1,0,2,3,0,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_30200.property)
    (cert cap80_30201.property)
    (cert cap80_30202.property)
    cap80_30203

private def cap80_30210 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,0,2,1,0] c ≠ 0} :=
  ⟨0x16284cc35bc4850e123116fa02848c4dfc10e123116f43848c45bc04d0a133116f2384cc417c4010e1330d6f10, by decide +kernel⟩

private def cap80_30211 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_30212 : {c : ℕ // tree 10 80 2 [0,1,0,2,3,0,2,1,2] c ≠ 0} :=
  ⟨0x14384cc35bc488e1330d6f0, by decide +kernel⟩

private def cap80_30213 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,0,2,1,3] c ≠ 0} :=
  ⟨0x116184cc35bc506133116f6084cc45be8860330f7f4184cc45bc400886133116f16084cc45be9061130f7f4184cc45bc401861330d6f0, by decide +kernel⟩

private theorem cap80_3021 : Covered 10 80 [0,1,0,2,3,0,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_30210.property)
    (cert cap80_30211.property)
    (cert cap80_30212.property)
    (cert cap80_30213.property)

private def cap80_3022 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3023 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,2,3] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private theorem cap80_302 : Covered 10 80 [0,1,0,2,3,0,2] :=
  fork _ _ _ (by decide)
    cap80_3020
    cap80_3021
    (cert cap80_3022.property)
    (cert cap80_3023.property)

private def cap80_3030 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,3,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_3031 : {c : ℕ // tree 10 80 6 [0,1,0,2,3,0,3,1] c ≠ 0} :=
  ⟨0x448a3330d6f2608ccc35bc10a3330d6f1428ccc35bc8a3330d6f01428ccc35bc4850a313116f2028c4c4dfc10a313116f428c4c45bc050a3330d6f28ccc417c10a3330d6f100, by decide +kernel⟩

private def cap80_3032 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,0,3,2] c ≠ 0} :=
  ⟨0x112620ccc35bc88333116f1420ccc45bd88313116f420ccc45bc401883330d6f01608ccc35bc8a3330d6f1428ccc35bc08a3330d6f128ccc417ca333105f2288cc45bc048a3330d6f20228ccc35bca333105f128ccc417c8a3330d6f2100100, by decide +kernel⟩

private def cap80_3033 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_303 : Covered 10 80 [0,1,0,2,3,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_3030.property)
    (cert cap80_3031.property)
    (cert cap80_3032.property)
    (cert cap80_3033.property)

private theorem cap80_30 : Covered 10 80 [0,1,0,2,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_300.property)
    cap80_301
    cap80_302
    cap80_303

private def cap80_310 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,1,0] c ≠ 0} :=
  ⟨0x1130ccc417c4e3330b5f38ccc2d7c1423330d6f128ccc35bc4c0e3330b5f041518c4c35bc4e3130d6f1138c4c35bcce313105f100528c4c35bc90e3130d6f100138ccc2d7d063330d6f38ccc2d7c0e3330b5f12010, by decide +kernel⟩

private def cap80_311 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_312 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,1,2] c ≠ 0} :=
  ⟨0x4e3330b5f1138ccc2d7c463330d6f38ccc2d7c084e3330b5f0138ccc2d7d4a3130d6f38ccc2d7c14e2330b6f138ccc2d7c80e3330b5f100, by decide +kernel⟩

private def cap80_31300 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,1,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_31301 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,1,3,0,1] c ≠ 0} :=
  ⟨0x1418ccc35bc6333105f118ccc417d063330d6f01418ccc35bc46333105f418cc445bc6333105f0118ccc417d02333116f02100, by decide +kernel⟩

private def cap80_31302 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,1,3,0,2] c ≠ 0} :=
  ⟨0x11211184cc45bd42133116f051844c45bd42133116f34184cc45bc4004463330d6f508ccc35bc86333105f100, by decide +kernel⟩

private def cap80_31303 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,1,3,0,3] c ≠ 0} :=
  ⟨0x11510ccc35bc46333105f508ccc35bc1423330d6f20, by decide +kernel⟩

private theorem cap80_3130 : Covered 10 80 [0,1,0,2,3,1,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_31300.property)
    (cert cap80_31301.property)
    (cert cap80_31302.property)
    (cert cap80_31303.property)

private def cap80_3131 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,1,3,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_3132 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,1,3,2] c ≠ 0} :=
  ⟨0x449443330d6f418ccc35bc04463330d6f118ccc35bc4463330d6f118ccc35bc6333105f100508ccc35bd462330d6f118ccc417c81063330d6f100, by decide +kernel⟩

private def cap80_3133 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_313 : Covered 10 80 [0,1,0,2,3,1,3] :=
  fork _ _ _ (by decide)
    cap80_3130
    (cert cap80_3131.property)
    (cert cap80_3132.property)
    (cert cap80_3133.property)

private theorem cap80_31 : Covered 10 80 [0,1,0,2,3,1] :=
  fork _ _ _ (by decide)
    (cert cap80_310.property)
    (cert cap80_311.property)
    (cert cap80_312.property)
    cap80_313

private def cap80_3200 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3201 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,0,1] c ≠ 0} :=
  ⟨0x11310ccc35bc4c3330d6f320ccc35bccc1330d6f130ccc417cc333105f030ccc417c400c333105f1130ccc35bc4c3330d6f21308cc3dfc4c333105f2031001320ccc35bc584c332116f230cc845bc04c43330d6f220ccc45bc8c333105f1002100, by decide +kernel⟩

private def cap80_32020 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def cap80_32021 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,0,2,1] c ≠ 0} :=
  ⟨0x4484333116f30ccc417c8c3330d6f030ccc417c4888333116f2030ccc3dfcc333105f1001230ccc35bc48c323116f30ccc417cc333105f013220ccc45bc0c333105f100, by decide +kernel⟩

private def cap80_32022 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3202300 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3202301 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,0,2,3,0,1] c ≠ 0} :=
  ⟨0x122308cc3dfc8c233116f12308cc45bc80c233137f012308cc45bc488c2330f7f2308cc45bc8c233116f012308cc45bc8c233116f02100, by decide +kernel⟩

private def cap80_3202302 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,2,0,2,3,0,2] c ≠ 0} :=
  ⟨0x13122108cc4dfc8c233116f12308cc45bc088c2330f7f0, by decide +kernel⟩

private def cap80_3202303 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,2,0,2,3,0,3] c ≠ 0} :=
  ⟨0x112308cc45bc48c233116f22208cc4dfc08c233116f20308cc4dfc48c233116f020, by decide +kernel⟩

private theorem cap80_320230 : Covered 10 80 [0,1,0,2,3,2,0,2,3,0] :=
  fork _ _ _ (by decide)
    (cert cap80_3202300.property)
    (cert cap80_3202301.property)
    (cert cap80_3202302.property)
    (cert cap80_3202303.property)

private def cap80_3202310 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,0,2,3,1,0] c ≠ 0} :=
  ⟨0x488c2330f7f1212308cc45be808c213118f042308cc45bc048c233116f2308cc45bc08c233116f10, by decide +kernel⟩

private def cap80_3202311 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3202312 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,2,0,2,3,1,2] c ≠ 0} :=
  ⟨0x1121800308cc563c80c233137f0320308cc4dfc044880c233118f20308cc4dfc80c233137f02120308cc4dfe800c223158f20308cc4dfc4004880c233118f20308cc4dfc80c233137f020308cc4dfc80c233137f20308cc4dfc6800c233118f0100, by decide +kernel⟩

private def cap80_3202313 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,2,0,2,3,1,3] c ≠ 0} :=
  ⟨0x112308cc45bc48c233116f22108cc4dfc088c233116f0, by decide +kernel⟩

private theorem cap80_320231 : Covered 10 80 [0,1,0,2,3,2,0,2,3,1] :=
  fork _ _ _ (by decide)
    (cert cap80_3202310.property)
    (cert cap80_3202311.property)
    (cert cap80_3202312.property)
    (cert cap80_3202313.property)

private def cap80_320232 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,3,2] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private def cap80_320233 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_32023 : Covered 10 80 [0,1,0,2,3,2,0,2,3] :=
  fork _ _ _ (by decide)
    cap80_320230
    cap80_320231
    (cert cap80_320232.property)
    (cert cap80_320233.property)

private theorem cap80_3202 : Covered 10 80 [0,1,0,2,3,2,0,2] :=
  fork _ _ _ (by decide)
    (cert cap80_32020.property)
    (cert cap80_32021.property)
    (cert cap80_32022.property)
    cap80_32023

private def cap80_32030 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,2,0,3,0] c ≠ 0} :=
  ⟨0x484c8133116f120ccc45bc88333116f01320ccc35bc88333116f2220ccc45bc400c83330d6f220ccc45bc4c0333116f2120ccc3dfc04c83330d6f010, by decide +kernel⟩

private def cap80_32031 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,0,3,1] c ≠ 0} :=
  ⟨0x44c0333116f2320ccc35bc0c83330d6f1320ccc35bc48333116f2120ccc3dfc448333116f20120ccc45bc4004c83330d6f2320c4c3dfc4c0333116f220ccc45bc0c83330d6f100, by decide +kernel⟩

private def cap80_32032 : {c : ℕ // tree 10 80 3 [0,1,0,2,3,2,0,3,2] c ≠ 0} :=
  ⟨0x1320ccc35bc4c83330d6f120ccc45bc4c83330d6f030, by decide +kernel⟩

private def cap80_32033 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_3203 : Covered 10 80 [0,1,0,2,3,2,0,3] :=
  fork _ _ _ (by decide)
    (cert cap80_32030.property)
    (cert cap80_32031.property)
    (cert cap80_32032.property)
    (cert cap80_32033.property)

private theorem cap80_320 : Covered 10 80 [0,1,0,2,3,2,0] :=
  fork _ _ _ (by decide)
    (cert cap80_3200.property)
    (cert cap80_3201.property)
    cap80_3202
    cap80_3203

private def cap80_3210 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,1,0] c ≠ 0} :=
  ⟨0x44c83330d6f130ccc35bc8c3330d6f015310c8c45bc4c323116f1330c0c45bc0c8323116f1230c8c3dfc4c323116f10011210ccc45bcc333105f30ccc417c0c333105f130320ccc35bc8c333105f100310ccc35bc4c3330d6f12010, by decide +kernel⟩

private def cap80_3211 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_3212 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,1,2] c ≠ 0} :=
  ⟨0x444c3330d6f130ccc35bc4c3330d6f130ccc35bc4c333105f30ccc417c0c333105f100121120ccc45bcc333105f30ccc417c044c233116f30ccc417cc333105f01110ccc45bcc333105f130ccc417c0804c3330d6f100, by decide +kernel⟩

private def cap80_32130 : {c : ℕ // tree 10 80 5 [0,1,0,2,3,2,1,3,0] c ≠ 0} :=
  ⟨0x44c0333116f310ccc35bc804c4133116f110ccc45bc84333116f01210ccc45bc84333116f12210ccc45bc0484333116f1210c8c4dfc84333116f100310ccc35bc0c43330d6f210ccc45bc444333116f3108cc45bc04c43330d6f010, by decide +kernel⟩

private def cap80_32131 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,2,1,3,1] c ≠ 0} :=
  ⟨0x12310ccc35bc444333116f310ccc35bc04c43330d6f310ccc35bc484333116f300ccc45bc044333116f100, by decide +kernel⟩

private def cap80_32132 : {c : ℕ // tree 10 80 4 [0,1,0,2,3,2,1,3,2] c ≠ 0} :=
  ⟨0x4c43330d6f13310ccc35bcc43330d6f1210ccc45bc80c43330d6f100, by decide +kernel⟩

private def cap80_32133 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_3213 : Covered 10 80 [0,1,0,2,3,2,1,3] :=
  fork _ _ _ (by decide)
    (cert cap80_32130.property)
    (cert cap80_32131.property)
    (cert cap80_32132.property)
    (cert cap80_32133.property)

private theorem cap80_321 : Covered 10 80 [0,1,0,2,3,2,1] :=
  fork _ _ _ (by decide)
    (cert cap80_3210.property)
    (cert cap80_3211.property)
    (cert cap80_3212.property)
    cap80_3213

private def cap80_322 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def cap80_323 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,2,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem cap80_32 : Covered 10 80 [0,1,0,2,3,2] :=
  fork _ _ _ (by decide)
    cap80_320
    cap80_321
    (cert cap80_322.property)
    (cert cap80_323.property)

private def cap80_33 : {c : ℕ // tree 10 80 1 [0,1,0,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem cap80_3 : Covered 10 80 [0,1,0,2,3] :=
  fork _ _ _ (by decide)
    cap80_30
    cap80_31
    cap80_32
    (cert cap80_33.property)

private theorem range80 (y : Word) (lo : 26 ≤ y.length)
    (hi : y.length ≤ 80) (hs : SquareFree y) (hp : y.take 4 = [0,1,0,2])
    (hne : y[0]? ≠ y[4]?) : goal 10 y := by
  rcases splitFifth (by omega) hs hp hne with h | h
  · exact cap80_1 y lo hi hs h
  · exact cap80_3 y lo hi hs h

/-- The first ten gaps suffice even at the largest scales in this range. -/
theorem five (B : ℕ) (x : Word) (lo : 8 ≤ B) (hi : B < 60)
    (len : x.length = B+2*B/5-2) (hs : SquareFree x) (ha : x[0]? = x[2]?)
    (hne : x[0]? ≠ x[4]?) : goal (2*B/5+1) x := by
  apply normalize x (by omega) hs ha hne
  intro y hy hsf hp hdiff
  by_cases up4 : B ≤ 9
  · exact widen (show 4 ≤ 2*B/5+1 by omega) (range10 y (by omega) (by omega) hsf hp hdiff)
  by_cases up5 : B ≤ 14
  · exact widen (show 5 ≤ 2*B/5+1 by omega) (range17 y (by omega) (by omega) hsf hp hdiff)
  by_cases up7 : B ≤ 22
  · exact widen (show 7 ≤ 2*B/5+1 by omega) (range28 y (by omega) (by omega) hsf hp hdiff)
  exact widen (show 10 ≤ 2*B/5+1 by omega) (range80 y (by omega) (by omega) hsf hp hdiff)

end FiveWindow

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro B x lo hi len hs ha hne
  obtain ⟨S, hS, ok⟩ := FiveWindow.five B x lo hi len hs ha hne
  exact ⟨S, hS, fun r hr => ⟨Nat.le_of_lt_succ (ok r hr).1, (ok r hr).2⟩⟩
