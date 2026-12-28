import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1_H1_R1

-- Step extremal-square-free-four-letters.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction extremal-square-free-four-letters.R2.H2.R1.H2.R1.H1.R1
-- Credit: @winsid96

-- This proof adapts the prefix test and loss bound in #389487 and #388229.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389487
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the question of Grytczuk, Kordulewski and Niewiadomski.
-- Statement by @nlhoahiep. Uses the shift comparisons of @yaosio and
-- the prefix reductions of @winsid96, who proposed the bound in #387509.

/- Square-freeness forces an opening of the form abac with a,b,c
   distinct. Rename it to 0102. For j = 3, 4, 5 we certify each
   length separately. For j = 6 through 9 the first seven gaps
   suffice, and for j = 10 through 22 the first eleven suffice.

   A cut stores insertion pairs that work on the visible prefix.
   Either the visible mismatches rule out all future losses, or
   there are at least six pairs. In the latter case the excess of
   each successive losing period over the last gap at least doubles.
   The endpoint bound ensures at least five pairs survive. -/

namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (through size)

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

end AbaPrefix

namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (through size initial)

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

end AbaPrefix

namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (size)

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

end AbaPrefix

namespace AbaPrefix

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
    (h : ∀ y : Word, y.length = x.length → SquareFree y → y.take 4 = [0,1,0,2] → goal B y) :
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
  exact h _ (by rw [List.length_map]) (renameFree e hx) (by simp [ha, hb, hc])

end AbaPrefix

namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (through size)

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

end AbaPrefix

namespace AbaPrefix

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

end AbaPrefix

namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (through size)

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

end AbaPrefix
namespace AbaPrefix
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (through size)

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

end AbaPrefix

namespace AbaPrefix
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

end AbaPrefix

namespace AbaPrefix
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
   ties by decreasing 4*gap+letter. For five pairs test u = n if it
   fits. For k ≥ 6 test the first k pairs with the smallest u making
   the strict inequality in test true.
   Use the first success. If there is no cut or terminal square,
   branch in letter order. These choices only affect search time. -/


private def block4_root : {c : ℕ // tree 4 8 4 [0,1,0,2] c ≠ 0} :=
  ⟨0x1ccc14fc4723083fc8c20fe123084f0888c213c723083f08cc20fca232084f100, by decide +kernel⟩

private def block5_root : {c : ℕ // tree 5 11 6 [0,1,0,2] c ≠ 0} :=
  ⟨0x11ccc1cff33073f84cc213c047230b3f1c8c2cfe2230b4f08c0c2d3f230b3f848c2d3e3210b4f1008c8c213c4b230b3f888c2d3e3220b4f10011c8c2cfe3030b4f848c2d3c0e323084f10018cc2cfe2130b4f88cc213c0a233084f8cc2cfc4602320b5f88c82d3e2320b4f042100100, by decide +kernel⟩

private def block6_root : {c : ℕ // tree 6 14 8 [0,1,0,2] c ≠ 0} :=
  ⟨0x4733083f8c4c253f33083f84cc253f33083f100118c8c253c603230a5f8c8c253c2323094f8c8c253e21230a5f8c8c253c402323094f128c8c253e22230a5f8c8c253c4004603230a5f8c8c253e323094f038c8c253c400482330a5f1808cc297e82320a5f088cc253e233094f18884c297c08a0330a5f88cc253c40086233094f88cc253ca0330a5f088cc253c444a02320e5f8008c839bc0602320e5f808c8397c222120e5f2880c8397e2320e4f10042100100, by decide +kernel⟩

private def block7_00 : {c : ℕ // tree 7 26 1 [0,1,0,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block7_01 : {c : ℕ // tree 7 26 10 [0,1,0,2,0,1] c ≠ 0} :=
  ⟨0x4682330b5f888cc2d7e82330b5fa80cc2d7ca2330b5f100288cc2d7c622330b5fa88c82d7c0444a20232116f8808c845bc7020212127f040808c849fe220032127fc8008c839fc4004620232116fc0808c839fd2202320e7f08808c845bc5020232127f88808c839fe20232116f100138808c845be20232116f180808c849fc0a20232116f88008c849fc4012202320e7f18808c845bc8220232116f1001888c8417c62232105f80888c839fc0a2232105f80880c849ff0022320e7f1001888c8417e2232105f40088c849fc062232105f888c8417c04d002232127f1888c8417e2232105f2c08884839fc4022232105f10028888c835bc62232105f888c8417ca22032116f100888c8417e2232105f148088c845bc602232116f18088c845bd002232127f8088c845bc092022320e7f100210010042100, by decide +kernel⟩

private def block7_02 : {c : ℕ // tree 7 26 1 [0,1,0,2,0,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block7_03 : {c : ℕ // tree 7 26 6 [0,1,0,2,0,3] c ≠ 0} :=
  ⟨0x1112a08cc2d7c8233105fa08cc2d7e82330b5f1001a08cc2d7e82330b5f12808cc35be82330b5f808cc417c40282330b5f0288cc2d7e22330b5f1888cc2d7ea2130b5f888cc2d7c4008a2330b5f188cc3d3e2330f4f188cc3d3ca2330b5f88cc3d3c40108a033105f280cc417c48a0330d6f0100288cc2d7e2330f4f11208cc417e2330f4f88cc3d3c22330f4f188cc3d3ca231105f02100100, by decide +kernel⟩

private theorem block7_0 : Covered 7 26 [0,1,0,2,0] :=
  fork _ _ _ (by decide)
    (cert block7_00.property)
    (cert block7_01.property)
    (cert block7_02.property)
    (cert block7_03.property)

private def block7_1 : {c : ℕ // tree 7 26 7 [0,1,0,2,1] c ≠ 0} :=
  ⟨0x4463230b5f190c8c2d7e43230b5f9888c2d7e23230b5f100218c8c2d7c463230b5f8c8c3d3c46303105f18c8c2d7c1421230d6f18c8c2d7c480400643230b5f18c8c2d7c80661230b5f41848c35be2123105f019848c2d7e61230b5f258848835bc40223230b5f9888c2d7c663210b5f0100190c8c2d7c63230b5f90c8c2d7e61230b5f88c8c2d7c40048643230b5f18c8c2d7e61230b5f019888c2d7e062230d6f9888c2d7c0662230b5f2088c8c2d7e23230b5f188c8c2d7e3230f4f188c88417e3230f4f021001001190c8c2d7c63230b5f9888c2d7c4e063030d6f8c8c3d3c400a61230b5f88c8c2d7c400c623230b5f28c8c3d3c7023030d6f088c8c2d7e3230f4f18848c417e3230f4f088c84417c40223230b5f18c8c3d3e23230b5f88888c35be2322105f100120100, by decide +kernel⟩

private def block7_2 : {c : ℕ // tree 7 26 1 [0,1,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block7_3 : {c : ℕ // tree 7 26 5 [0,1,0,2,3] c ≠ 0} :=
  ⟨0x112110ccc2d7cc2330b5f1ccc38fcc3230b5fccc38fc40083330b5f308cc2d7c443330b5f2010ccc2d7cc2330b5f130cc82d7c0400443330b5f2ccc38fc61330b5f8ccc293c4023330a4f18ccc293ca2330b5f0120ccc2d7ce313095f8ccc293c400483330b5f8ccc293c80c461330b5f380cc2d7c4e1230b5f0284cc2d7c8e1320b5f1008ccc293e3330a4f1ccc38fce331095f2100100, by decide +kernel⟩

private theorem block7_root : Covered 7 26 [0,1,0,2] :=
  fork _ _ _ (by decide)
    block7_0
    (cert block7_1.property)
    (cert block7_2.property)
    (cert block7_3.property)

private def block11_00 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0100 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0101 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_0102 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,2] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private def block11_010300 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_01030100 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_01030101 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,1,0,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_010301020 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,0,1,0,2,0] c ≠ 0} :=
  ⟨0x1148088c861fc5202232187f348088c861fd202232187f48088c861fc501202232159f48088c861fc8400401202232187f48088c861fc5202232187f4048088c8567d202232187f48088c861fc40045010022321b9f14040088c86e7d10100223217af034040088c86e7c1202232187f48088c861fc4009202232187f48088c861fd202232187f144008088c85ebd8840040085202232187f4048088c8567d202232187f048088c861fc5202232187f14008088c86e7c5002022321b9f44008088c85ebc110020223217af4008088c86e7c1202232187f3100184210010, by decide +kernel⟩

private def block11_010301021 : {c : ℕ // tree 11 65 8 [0,1,0,2,0,1,0,3,0,1,0,2,1] c ≠ 0} :=
  ⟨0x1148088c861fc5202232187f4048088c8567d202232187f48088c861fd202232187f14048088c8567d202232187f2100100248088c861fc5202232187f4048088c8567d202232187f48088c861fc400501202232159f048088c861fd202232187f148088c861fd202232187f248088c861fd202232187f14048088c8567d202232187f210010048088c861fc4005202232187f4048088c8567d202232187f012148088c861fd01202232159f248088c861fd002022321b9f10048088c861fd202232187f4048088c8567c5202232187f01001148088c861fc5202232187f48088c861fd202232187f48088c861fd202232187f14048008c86e7d202232187f21001004048088c8567d202232187f0348088c861fd202232187f148088c861fd01202232159f48088c861fd202232187f100120100, by decide +kernel⟩

private def block11_010301022 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,1,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_010301023 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,0,1,0,2,3] c ≠ 0} :=
  ⟨0x4485202232187f48088c861fc4901202232159f48088c861fd202232187f100148088c861fc05202232187f4048088c8567c9202232187f4008088c86e7c401202232187f48088c861fd01202232159f14048088c8567d202232187f2100100148088c861fc9202232187f048088c861fc5202232187f4048088c8567d202232187f48088c861fc40045202232187f48088c861fc9202232187f4040088c86e7c40105202232187f48088c861fc900120223217af10048088c861fc4005202232187f4048088c8567c80c5202232187f4048088c8567c9202232187f48088c861fc501202232159f48088c861fc8400401202232187f48088c861fc5202232187f4048088c8567d202232187f48088c861fc4005202232187f0100, by decide +kernel⟩

private theorem block11_01030102 : Covered 11 65 [0,1,0,2,0,1,0,3,0,1,0,2] :=
  fork _ _ _ (by decide)
    (cert block11_010301020.property)
    (cert block11_010301021.property)
    (cert block11_010301022.property)
    (cert block11_010301023.property)

private def block11_01030103 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,1,0,3] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private theorem block11_0103010 : Covered 11 65 [0,1,0,2,0,1,0,3,0,1,0] :=
  fork _ _ _ (by decide)
    (cert block11_01030100.property)
    (cert block11_01030101.property)
    block11_01030102
    (cert block11_01030103.property)

private def block11_0103011 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103012 : {c : ℕ // tree 11 65 8 [0,1,0,2,0,1,0,3,0,1,2] c ≠ 0} :=
  ⟨0x148888c845fc5222232117f18888c85dbc622232176f38888c85dbe22232176f8888c85dbc580220232159f8888c85dbc840040222232176f8888c85dbc580022232159f2008888c8567e22232176f10028888c85dbc622232176f2008888c8567c222232176f516008088c8567e22232176f210010048888c845fd222232117f100, by decide +kernel⟩

private def block11_0103013 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,0,1,3] c ≠ 0} :=
  ⟨0x1148888c845fc5222232117f148888c845fd222232117f28888c85dbd00222232159f10048888c845fd222232117f100248888c845fc45222232117f48888c845fca22232176f4040888c8567c401222232117f8888c85dbc401222232117f48888c845fc5222232117f48888c845fca22232176f8888c85dbc5222032187f01003100, by decide +kernel⟩

private theorem block11_010301 : Covered 11 65 [0,1,0,2,0,1,0,3,0,1] :=
  fork _ _ _ (by decide)
    block11_0103010
    (cert block11_0103011.property)
    (cert block11_0103012.property)
    (cert block11_0103013.property)

private def block11_0103020 : {c : ℕ // tree 11 65 11 [0,1,0,2,0,1,0,3,0,2,0] c ≠ 0} :=
  ⟨0x1148888c845fd222232117f8888c85dbc4481022232159f340888c861fc1222232117f8888c85dbc4009222232176f8888c85dbc4622232176f8888c85dbc8802022321b9f41008888c85dbc622232176f8888c85dbc880222232159f1002100100248888c845fd222232117f18888c85dbc622232176f8888c85dbe22232176f12008888c8567e22232176f8888c85dbc40222232176f08888c85dbcc400585222032187f48880c861fd222032187f12048880c8567d222032187f48880c861fc401222032187f48880c861fd222032187f48880c861fc488120203217af48880c861fc84004005222032187f2048880c8567c5222032187f0148880c861fd222032187f48880c861fc45222032187f3220040880c876bd222032187f10048880c861fd222032187f100248880c861fc5222032187f42800008880c87afc401222032187f10024100210010, by decide +kernel⟩

private def block11_0103021 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,0,2,1] c ≠ 0} :=
  ⟨0x5222232117f48888c845fc485222232117f48888c845fca22232176f48088c861fc401222232117f8888c85dbc4005222232117f48888c845fc4d222232117f28888c85dbe22232176f1488888861fc0401222232117f100, by decide +kernel⟩

private def block11_0103022 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103023 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,0,2,3] c ≠ 0} :=
  ⟨0x112148888c845fc5222232117f48888c845fca22232176f48088c861fc401222232117f48888c845fc401222232117f48888c845fc45222232117f48888c845fc9022232187f48088c861fc401222232117f8888c85dbc401222232117f348888c845fe22232176f112048088c8567d01202232159f48088c861fc1222232117f2100100, by decide +kernel⟩

private theorem block11_010302 : Covered 11 65 [0,1,0,2,0,1,0,3,0,2] :=
  fork _ _ _ (by decide)
    (cert block11_0103020.property)
    (cert block11_0103021.property)
    (cert block11_0103022.property)
    (cert block11_0103023.property)

private def block11_010303 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,0,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem block11_01030 : Covered 11 65 [0,1,0,2,0,1,0,3,0] :=
  fork _ _ _ (by decide)
    (cert block11_010300.property)
    block11_010301
    block11_010302
    (cert block11_010303.property)

private def block11_010310 : {c : ℕ // tree 11 65 8 [0,1,0,2,0,1,0,3,1,0] c ≠ 0} :=
  ⟨0x131c0888c845ff022232117f1c0888c845fd022232187f80888c861fc5022232187f020c0888c845fd022232187f80888c861fc7002232187fc0888c061fc84004007022232117f1c0888c845fd022232187f80888c861fc6022232187f580888c861fc403022232117f021c08884861fc7022212187f40c088848567c0843022212159f1c08884861fc141022212159f10c088848567d03022212159f1001c08884861ff022212187f40c088848567c0541022212159f21c08884861fc142022212159fc08884861fcc4005d03022212159f1c08884861fd0084004007022232117fc0888c845fc7022232117f40888c861fd022232187f140888c861fd01022232159f0140888c861fc083022232117fc0888c845fc403022232117f1c0888c845fc7022232117f4080888c8567e022232187f180888c861fc3022232117f0c0888c845ff022232117f10012010, by decide +kernel⟩

private def block11_010311 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_01031200 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_01031201 : {c : ℕ // tree 11 65 4 [0,1,0,2,0,1,0,3,1,2,0,1] c ≠ 0} :=
  ⟨0x11c0888c845ff022232117f40888c861ff022232117fc0888c845fc403022232117f1c0888c845fcc07022232117f0, by decide +kernel⟩

private def block11_01031202 : {c : ℕ // tree 11 65 2 [0,1,0,2,0,1,0,3,1,2,0,2] c ≠ 0} :=
  ⟨0x1c0888c845fc7022232117f20, by decide +kernel⟩

private def block11_01031203 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,1,2,0,3] c ≠ 0} :=
  ⟨0x444940022232159f80888c861fc6022232187f05000888c8567e022232187f4080888c8567c40046022232187f80888c861fd02022232159f080888c861fc6022232187f1080888c8567e022232187f100380888c861fd40022232159f80888c861fc542020232159f80888c861fc84004006022232187f180888c861fd02022232159f025000888c8567c42022232159f4080888c8567c40104442022232159f34080888c8567c142002232159f180888c861fe022232187f24000888c86e7e022232187f1508088848567c040140022232159f80888c861fc48040086022232187f80888c861fd02022232159f015000888c8567e022232187f180888c861fc2022232187f25000888c8567e022232187f15080880c8567c04006022232187f80888c861fd40022232159f80888c861fcc402022232187f1180888c861fd42002232159f80888c861fc042022232159f2100100, by decide +kernel⟩

private theorem block11_0103120 : Covered 11 65 [0,1,0,2,0,1,0,3,1,2,0] :=
  fork _ _ _ (by decide)
    (cert block11_01031200.property)
    (cert block11_01031201.property)
    (cert block11_01031202.property)
    (cert block11_01031203.property)

private def block11_0103121 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,1,2,1] c ≠ 0} :=
  ⟨0x47022232117fc0888c845fc7022232117f40888c861fc41022232159f1c08884861fc083022232117fc0888c845fc40087022232117f0, by decide +kernel⟩

private def block11_0103122 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103123 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,1,2,3] c ≠ 0} :=
  ⟨0x4487022232117f1c0888c845fd022232187f80888c861fc7022212187f0c0888c845fc3022232117fc0888c845fc403022232117f1c0888c845fd022232187f5140888c861fd01022232159f01c08884861fc083022232117fc0888c845ff022232117f11c0808c861ff002232187f40888c861fc3022232117f2100100, by decide +kernel⟩

private theorem block11_010312 : Covered 11 65 [0,1,0,2,0,1,0,3,1,2] :=
  fork _ _ _ (by decide)
    block11_0103120
    (cert block11_0103121.property)
    (cert block11_0103122.property)
    (cert block11_0103123.property)

private def block11_01031300 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_01031301 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,1,3,0,1] c ≠ 0} :=
  ⟨0x11c0888c845ff022232117f30c0888c845fc7022232117f1c0808c861fe022232187f40888c861fc2022232187fc0888c845fc40047022232117f6c0088c861fc7002232187f40c0088c8567c07002232187f0c0888c845fc3022232117f2100, by decide +kernel⟩

private def block11_01031302 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,1,0,3,1,3,0,2] c ≠ 0} :=
  ⟨0x1c0888c845fc7022232117f1c0888c845fd40022232159f80888c861fc7022212187f0c0888c845fc09022232187f80888c861fc7022032187f0100, by decide +kernel⟩

private def block11_01031303 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,1,3,0,3] c ≠ 0} :=
  ⟨0x111240888c861fc41022232159f140888c861fc1022232187f40888c861fd01022232159f100140888c861fd022232187f124040888c8567c05022232187f1040888c8567d022232187f100135000888c8567d022232187f040888c861fc5022232187f2040888c861fc41022232159f15040808c8567d022232187f21001004140888c861fd022232187f4040888c8567c05022232187f2140888c861fc140022232159f40888c861fd01022232159f100111040888c8567cd022232187f05040088c8567c5022232187f5000888c8567c9022232187f1000888c86e7c541022212159f010040888c861fc41022232159f12010020, by decide +kernel⟩

private theorem block11_0103130 : Covered 11 65 [0,1,0,2,0,1,0,3,1,3,0] :=
  fork _ _ _ (by decide)
    (cert block11_01031300.property)
    (cert block11_01031301.property)
    (cert block11_01031302.property)
    (cert block11_01031303.property)

private def block11_0103131 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,3,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_0103132 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,1,3,2] c ≠ 0} :=
  ⟨0x112c0888c845fc7022232117f40888c861fe022232187f1c08884861fc083022232117fc0888c845fc4007022232117f1c0888c845fc54902022232159f080888c861fc7022212187f0c0888c845fc3022232117fc0888c845ff022232117f11c0808c861ff020232187f40888c861fc3022232117f2100100, by decide +kernel⟩

private def block11_0103133 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_010313 : Covered 11 65 [0,1,0,2,0,1,0,3,1,3] :=
  fork _ _ _ (by decide)
    block11_0103130
    (cert block11_0103131.property)
    (cert block11_0103132.property)
    (cert block11_0103133.property)

private theorem block11_01031 : Covered 11 65 [0,1,0,2,0,1,0,3,1] :=
  fork _ _ _ (by decide)
    (cert block11_010310.property)
    (cert block11_010311.property)
    block11_010312
    block11_010313

private def block11_0103200 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103201 : {c : ℕ // tree 11 65 8 [0,1,0,2,0,1,0,3,2,0,1] c ≠ 0} :=
  ⟨0x47220232117fc8808c845fc5220232187f148808c861fc81220232159f048808c861fc41220232159f13040808c8567d220232187f48808c861fc40083220232117fc8808c845fc403220232117f1c8808c845fc6220232187f1088808c8567e220232187f111080808c86e7ce220232187f088808c861fe220232187f100288808c861fc42220232159f100c8808c845fcc4007220232117f0, by decide +kernel⟩

private def block11_0103202 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,2,0,2] c ≠ 0} :=
  ⟨0x11c8808c845ff220232117f148808c861fc6220232187f2048808c8567c3220232117f20c8808c845ff220232117f88808c861fc7200232187fc8808c061fc84004007220232117f20, by decide +kernel⟩

private def block11_010320300 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_010320301 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,1,0,3,2,0,3,0,1] c ≠ 0} :=
  ⟨0x1188808c861fca220232187f12088808c8567c0c0220232159f2088808c8567cc4006220232187f1088808c8567c82220232159f013008808c8567c86220232187f01088808c8567e220232187f1088808c8567c40044c2200232159f1088808c8567c82220232159f03088008c8567c6220232187f2088808c8567c8c2220230159f1002100, by decide +kernel⟩

private def block11_010320302 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,2,0,3,0,2] c ≠ 0} :=
  ⟨0x46220232187f2088808c8567e220232187f12088808c8567c06220232187f188808c861fc802202321b9f088808c861fc80e220232187f88808c861fc44822002321b9f88808c861fe220232187f088808c861fc840040046220232187f288808c861fc482220232159f02088808c8567c2220232187f188808c861fc82220232159f88808c861fc4006220232187f88808c861fe220232187f112080808c86e7ce220232187f088808c861fe220232187f100402188808c861fe220232187f22008808c85ebe220232187f88808c861fc402220232187f112088800c86e7e220232187f88808c861fc2220232187f2100100, by decide +kernel⟩

private def block11_010320303 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,3,0,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem block11_01032030 : Covered 11 65 [0,1,0,2,0,1,0,3,2,0,3,0] :=
  fork _ _ _ (by decide)
    (cert block11_010320300.property)
    (cert block11_010320301.property)
    (cert block11_010320302.property)
    (cert block11_010320303.property)

private def block11_010320310 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,2,0,3,1,0] c ≠ 0} :=
  ⟨0x44c2020232159f13080808c8567c820202321b9f1281080808c85ebc04c2020232159f062080808c86e7c4420202321b9f203080808c8567c400c8c2020232159f13080808c8567c4820202321b9f80080808c876bc820202321b9f023080808c8567c400c2020232159f2080808c86e7c4420202321b9f81080808c85ebc04c2020232159f0100188808c861fc42220232159f2088808c8567c04c0220232159f88808c861fc6220232187f02088808c8567c8c0220232159f88808c861fc4c2220212159f0100188808c861fc42220232159f3008808c8567e220232187f88808c861fc402220232187f12010, by decide +kernel⟩

private def block11_010320311 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_010320312 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,2,0,3,1,2] c ≠ 0} :=
  ⟨0x46220232187f1088808c8567cc442220232159f88808c861fe220232187f100188808c861fc6220232187fa0008808c85ebc2220232187f2088808c861fc42220232159f1001188808c861fc42220232159f1088808c8567e220232187f88808c861fc40086220232187f88808c861fc6220232187f88808c861fc842220232159f10088808c861fc4006220232187f4288808c861fe220232187f10088808c861fc42220232159f88808c861fc6220232187f0100, by decide +kernel⟩

private def block11_010320313 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,1,0,3,2,0,3,1,3] c ≠ 0} :=
  ⟨0x444842220232159f2088808c8567c04c0220232159f88808c861fc6220232187f02088808c8567e220232187f1088808c8567c40084c0220232159f1088808c8567c82220232187f188808c861fc82220232159f03008808c8567e220232187f13088008c8567e220232187f2100100, by decide +kernel⟩

private theorem block11_01032031 : Covered 11 65 [0,1,0,2,0,1,0,3,2,0,3,1] :=
  fork _ _ _ (by decide)
    (cert block11_010320310.property)
    (cert block11_010320311.property)
    (cert block11_010320312.property)
    (cert block11_010320313.property)

private def block11_01032032 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,3,2] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private def block11_01032033 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_0103203 : Covered 11 65 [0,1,0,2,0,1,0,3,2,0,3] :=
  fork _ _ _ (by decide)
    block11_01032030
    block11_01032031
    (cert block11_01032032.property)
    (cert block11_01032033.property)

private theorem block11_010320 : Covered 11 65 [0,1,0,2,0,1,0,3,2,0] :=
  fork _ _ _ (by decide)
    (cert block11_0103200.property)
    (cert block11_0103201.property)
    (cert block11_0103202.property)
    block11_0103203

private def block11_0103210 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,2,1,0] c ≠ 0} :=
  ⟨0x453220232117fc8808c845fc4f220232117fc8808c845fc400b220232117fc8808c845fc403220232117f1c8808c845fc6220232187fc8808c845ff220232117f02c8808c845fe220232187f1c88088861fc04007220232117fc8808c845fc5220232187fc0808c861fc83220232117fc8808c845fc403220232117f1c8808c845fc6220232187fc0808c861fd220232187f088808c861ff220232117f10012010, by decide +kernel⟩

private def block11_0103211 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103212 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,2,1,2] c ≠ 0} :=
  ⟨0x11c8808c845ff220232117f148808c861fc5220232187f88808c861fc3220232117f20c8808c845ff220232117f100121121088808c8567c42220232159f88808c861fc42220232159f10011088808c8567d46220232187f0388808c861fc42220232159f100c8808c845ff220232117f0c8808c845ff220232117f100, by decide +kernel⟩

private def block11_0103213 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,2,1,3] c ≠ 0} :=
  ⟨0x47220232117f13188808c861ff220232117fc8808c845fc3220232117fc8808c845fc400b220232117f1148808c861fc7020232187f88808c861fc3220232117fc8808c845fc3220232117fc8808c845fc40044841220232159f2048808c8567c05441220232159f148808c861fc0c0220232159f48808c861fc41220232159f100c8808c845fc83220232117fc8808c845ff220232117f11c8008c861ff020232187f48808c861fc3220232117f2100100, by decide +kernel⟩

private theorem block11_010321 : Covered 11 65 [0,1,0,2,0,1,0,3,2,1] :=
  fork _ _ _ (by decide)
    (cert block11_0103210.property)
    (cert block11_0103211.property)
    (cert block11_0103212.property)
    (cert block11_0103213.property)

private def block11_010322 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0103230 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,1,0,3,2,3,0] c ≠ 0} :=
  ⟨0x1141148808c861fc41220232159f48808c861fc1220232187f122048808c8567c05220232187f2048808c8567d220232187f100131048808c8567d220232187f048808c861fc5220232187f2048808c861fc41220232159f148808c861fc0403220232117fc8808c845fc47020232187f348808c861fc3220232117fc8808c845fc40083220232117f1c8808c845fc6220232187fc8808c845ff220232117f02c8808c845fe220232187f1c8800c861fc04007220232117fc8808c845fc5220232187fc0808c861fc83220232117f3100c8808c845fc7220232117f188808c861ff020232187f48808c861fc2220232187fc8808c845fc4004587200232187f20c8008c8567c0c1200232159f10c8008c8567c4f200232187fc8008c861fc400b200232187fc8008c861fc403220232117f210010, by decide +kernel⟩

private def block11_0103231 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,0,3,2,3,1] c ≠ 0} :=
  ⟨0x11c8808c845fc85220232187f188808c861fe220232187f0c8808c845fc83220232117fc8808c845fc403220232117f1c8808c845fc6220232187fc8808c845ff220232117f0c8808c845ff220232117f10011513040808c8567c43020232159f1c0808c861fc0c2020232159fc0808c861fc43020232159f100c8808c845ff220232117f0c8808c845ff220232117f100, by decide +kernel⟩

private def block11_0103232 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,3,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_0103233 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_010323 : Covered 11 65 [0,1,0,2,0,1,0,3,2,3] :=
  fork _ _ _ (by decide)
    (cert block11_0103230.property)
    (cert block11_0103231.property)
    (cert block11_0103232.property)
    (cert block11_0103233.property)

private theorem block11_01032 : Covered 11 65 [0,1,0,2,0,1,0,3,2] :=
  fork _ _ _ (by decide)
    block11_010320
    block11_010321
    (cert block11_010322.property)
    block11_010323

private def block11_01033 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_0103 : Covered 11 65 [0,1,0,2,0,1,0,3] :=
  fork _ _ _ (by decide)
    block11_01030
    block11_01031
    block11_01032
    (cert block11_01033.property)

private theorem block11_010 : Covered 11 65 [0,1,0,2,0,1,0] :=
  fork _ _ _ (by decide)
    (cert block11_0100.property)
    (cert block11_0101.property)
    (cert block11_0102.property)
    block11_0103

private def block11_011 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_012 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,2] c ≠ 0} :=
  ⟨0x44862a2330c6fa88cc397ea2330e5f8a08cc41bc402a2330e5fa88cc397c6a2330e5f8a88cc31be22233106f100a88cc397e2a2330c6f18288cc41be00a233117f8288cc41bc20a233106f18288cc41be20a2330e7f2100100118a88cc31bea2330e5fa88cc397e2a033106f8288cc41bc40084628233106fa88cc397ea2330e5f08a88cc31bc622233106fa88cc397ca2a223106f10018888cc41be022233117f8888cc41bc222233106f12010018a88cc31bea2330e5f2a88cc397e0a233106f1001a88cc397ea2330e5f8288cc41bc062a2330c6f203100, by decide +kernel⟩

private def block11_0130 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,3,0] c ≠ 0} :=
  ⟨0x462a2330c6fa88cc397c804862a033106f48a00cc45fc140a033117f8a80cc41bc62a033106f08a80cc41bcc60a033117fa80cc557c62a033106f0100118a80cc41bd02a033117f8a80cc41bc22a033106f18a80cc41bc62a023117f58880cc39fc40062a033106f40a80cc45fe2a033106f028a80cc41bc400c60a233106f10288cc45fe0a233106f018288cc41bc85202233117f040288cc45fe0a233106f8288cc41bc40044a233155f18288cc41bd208233117f040288cc45fe0a233106f08288cc41bc5202233117f40288cc45fc960a2310e7f100210010, by decide +kernel⟩

private def block11_0131 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,1,3,1] c ≠ 0} :=
  ⟨0x121a88cc397ea2330e5fa88cc397ea2330e5f10288cc45fe2233155f1a88cc397c04006a2330e5f21a88cc397ea2330e5f50888cc39fc402a2330e5f011a88cc397c6a2330e5f40a08cc45fc2a2330e5fa88cc397c06a2330e5fa88cc397d00a233117f01a88cc397ea2330e5f1a88cc397ce2233155f100a88cc397c9aa213155f140a884c45fc04004422233117f440888cc45fd422033117f50088cc45fc402a2330e5f120100, by decide +kernel⟩

private def block11_0132 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,1,3,2] c ≠ 0} :=
  ⟨0x112a88cc397ea2330e5fa88cc397e0a233106f1001a88cc397ea2330e5f1a88cc397e2a2330c6f8888cc41bc402a2330e5fa88cc397d228233106f18a08cc41bc6282330e7f2100100, by decide +kernel⟩

private def block11_0133 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_013 : Covered 11 65 [0,1,0,2,0,1,3] :=
  fork _ _ _ (by decide)
    (cert block11_0130.property)
    (cert block11_0131.property)
    (cert block11_0132.property)
    (cert block11_0133.property)

private theorem block11_01 : Covered 11 65 [0,1,0,2,0,1] :=
  fork _ _ _ (by decide)
    block11_010
    (cert block11_011.property)
    (cert block11_012.property)
    block11_013

private def block11_02 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_0300 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_03010 : {c : ℕ // tree 11 65 9 [0,1,0,2,0,3,0,1,0] c ≠ 0} :=
  ⟨0x448a233106f12288cc41bd088233117f2288cc41bc8a233106f10040288cc45fc8a233106f12288cc41bc09082233117f142088cc45fd1082233108f242088cc45fc82233176f1402088cc4e3c040104008a233106f140288cc45fc8a233106f142088cc45fcc8a233106f100621440288c44e3c500a231187f40288c461fc60100a231159f0440288c44e3c1100a231138f440288c44e3c108a231117f11402288c44e3c8a231176f22288c45dbc8a231176f2288c45dbc500822311a8f010042100100210, by decide +kernel⟩

private def block11_03011 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_03012 : {c : ℕ // tree 11 65 4 [0,1,0,2,0,3,0,1,2] c ≠ 0} :=
  ⟨0x11212288cc41bc888233117f040288cc45fc8a233106f12288cc41bc08a233106f0112288cc41bc8a233106f60280cc45fc0858822330e7f222888c45fc8a233106f1002288cc41bc8a233106f20288cc45fcc48a233106f0100, by decide +kernel⟩

private def block11_03013 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,3,0,1,3] c ≠ 0} :=
  ⟨0x111240288cc45fd80a033117f0140288cc45fc80a233117f160088cc45fd80a223117f40288cc45fc400480a233117f40288cc45fd808233117f020288cc45fc80a233117f288cc557c480a233117f20288cc45fc8400400900a233117f140288cc45fc80a233117f01120288cc45fd00a233117f60088cc45fc0a233155f160088cc45fd80a213117f2288cc557c40100a233117f1001288cc557c500a233117f60208cc45fca233155f288cc557c40100a233117f2040288cc45fc4a233155f288cc557c5802233117f602888c45fca233155f100160280cc45fc580a033117f420280cc4e3c1100a033138f60280cc45fc0880a233117f1003100, by decide +kernel⟩

private theorem block11_0301 : Covered 11 65 [0,1,0,2,0,3,0,1] :=
  fork _ _ _ (by decide)
    (cert block11_03010.property)
    (cert block11_03011.property)
    (cert block11_03012.property)
    (cert block11_03013.property)

private def block11_030200 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0302010 : {c : ℕ // tree 11 65 11 [0,1,0,2,0,3,0,2,0,1,0] c ≠ 0} :=
  ⟨0x448a033176f122280cc45fc8888033138f022280cc45fc8a033176f1202280cc4e3c088882033138f22280cc45fc40088a033117f122280cc45fc8a033176f1222080cc4e3cc88a033117f1001202280cc4e3c8a033176f288202280c8567c60008a0321b9f8002280c86e7e0008a0321b9f8002280c86e7e0008a0321b9f41800002280c87afc040060008a0321b9f8002280c86e7c04808a0321a8f010024100210, by decide +kernel⟩

private def block11_0302011 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0302012 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,3,0,2,0,1,2] c ≠ 0} :=
  ⟨0x488a033117f122280cc45fc8488a033117f2280cc5dbc488a033117f22280cc45fca0008a033159f10022280cc45fc40088a033117f0, by decide +kernel⟩

private def block11_03020130 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,3,0,2,0,1,3,0] c ≠ 0} :=
  ⟨0x44880a033138f220280cc4e3c80a033187f1220280cc4e3e8800a013159f20280cc61fc40080880a033138f1220280cc4e3c80a033187f1220280cc4e3c0880a033138f03220280cc4e3c4880a033138f220280cc4e3c80a033187f20280cc61fc4004880a033138f20280cc61fc4880a033138f220280cc4e3c88800a033159f100210010, by decide +kernel⟩

private def block11_03020131 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,3,0,2,0,1,3,1] c ≠ 0} :=
  ⟨0x12220280cc4e3c4880a033138f21220280cc4e3c0880a033138f20280cc61fc80a033187f20280cc61fc4880a033138f010011220280cc4e3c880a033138f2a220080cc4a7c80a033187f100220280cc4e3c4880a033138f220280cc4e3ca0800a033159f100220280cc4e3c80a033187f120100, by decide +kernel⟩

private def block11_03020132 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,3,0,2,0,1,3,2] c ≠ 0} :=
  ⟨0x448880a033138f20280cc61fc4880a033138f0220280cc4e3c04880a033138f220280cc4e3c48880a033138f20280cc61fc80a033187f1001220280cc4e3c80a033187f1220280cc4e3e8800a023159f0220280cc4e3c4004880a033138f220280cc4e3ca88808033129f20280cc61fc400880a033138f420280cc61fc4880a033138f0100, by decide +kernel⟩

private def block11_03020133 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,0,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_0302013 : Covered 11 65 [0,1,0,2,0,3,0,2,0,1,3] :=
  fork _ _ _ (by decide)
    (cert block11_03020130.property)
    (cert block11_03020131.property)
    (cert block11_03020132.property)
    (cert block11_03020133.property)

private theorem block11_030201 : Covered 11 65 [0,1,0,2,0,3,0,2,0,1] :=
  fork _ _ _ (by decide)
    (cert block11_0302010.property)
    (cert block11_0302011.property)
    (cert block11_0302012.property)
    block11_0302013

private def block11_030202 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,0,2] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_030203 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,0,3] c ≠ 0} :=
  ⟨0x14, by decide +kernel⟩

private theorem block11_03020 : Covered 11 65 [0,1,0,2,0,3,0,2,0] :=
  fork _ _ _ (by decide)
    (cert block11_030200.property)
    block11_030201
    (cert block11_030202.property)
    (cert block11_030203.property)

private def block11_03021 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,3,0,2,1] c ≠ 0} :=
  ⟨0x112288cc41bc48a233106f22208cc45fc088a233106f12288cc41bc08a233106f288cc557c5180a033117f2288cc557c4008a233106f1002288cc41bc488a233106f2288cc41bd00a233117f1001142088cc45fc5082233117f62008cc45fc882233117f60088cc45fc401082233117f62080cc45fc08a233106f1312022888c4e3d08a223117f422888c45fc0900a233117f10040288cc45fc8a233106f120100, by decide +kernel⟩

private def block11_03022 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_03023 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,3,0,2,3] c ≠ 0} :=
  ⟨0x448500a233117f2288cc41bc5082233117f062208cc39fc8a233106f40288cc45fc40048a233106f260280cc45fc08a233106f162088cc39fca233155f12288cc41bd08a213117f2288cc557c4008a233106f1002288cc41bcd00a233117f2288cc41bc48a233106f0100, by decide +kernel⟩

private theorem block11_0302 : Covered 11 65 [0,1,0,2,0,3,0,2] :=
  fork _ _ _ (by decide)
    block11_03020
    (cert block11_03021.property)
    (cert block11_03022.property)
    (cert block11_03023.property)

private def block11_0303 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,0,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem block11_030 : Covered 11 65 [0,1,0,2,0,3,0] :=
  fork _ _ _ (by decide)
    (cert block11_0300.property)
    block11_0301
    block11_0302
    (cert block11_0303.property)

private def block11_0310 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,3,1,0] c ≠ 0} :=
  ⟨0x11122888cc41bd082233117f0110888cc45fca2233106f12888cc41bc14a02330e7f2888cc41bd022233117f100322888cc41bc4a2233106f42888cc39fc1022233117f2888cc41bc4a2233106f01001212a884c41bd0a8213117f040a884c45fcaa213106f12a884c41bc148a2130e7f2a884c41bcaa213106f100112a884c41bd422213117f2a884c41bc0aa213106f11128884c45fc4a2213117f2128884c45ff0022213138f10032a884c41bc4014902a213117f2a884c41bc4aa213106f0100a88cc397ea2330e5f12010, by decide +kernel⟩

private def block11_0311 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0312 : {c : ℕ // tree 11 65 5 [0,1,0,2,0,3,1,2] c ≠ 0} :=
  ⟨0x112a88cc31bea2330e5f2288cc41bea2330e5fa88cc397c4006a2330e5f211a88cc397ca2233106fa88cc397c0aa2330c6fa88cc397c402a2330e5f0, by decide +kernel⟩

private def block11_0313 : {c : ℕ // tree 11 65 6 [0,1,0,2,0,3,1,3] c ≠ 0} :=
  ⟨0x1112a88cc397d40a2330e7fa88cc397ea2330e5f1001a88cc397ea2330e5f11a08cc557c422233117fa88cc397c2a2330e5fa88cc397c4006a2330e5f50a084c45fea2330e5f0a88cc397ea2330e5f10021a88cc397d040a233117f150088cc45fd40a213117f40288cc45fc40082a2330e5f1a88cc397d42a0330e7f2a88cc397c402a2330e5f100, by decide +kernel⟩

private theorem block11_031 : Covered 11 65 [0,1,0,2,0,3,1] :=
  fork _ _ _ (by decide)
    (cert block11_0310.property)
    (cert block11_0311.property)
    (cert block11_0312.property)
    (cert block11_0313.property)

private def block11_0320 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,3,2,0] c ≠ 0} :=
  ⟨0x4c4a8233106f20a08cc45fca8233106f12a08cc41bc04888233117f2a08cc41bc80a8233106f2a08cc41bc40044828233117f2a08cc41bca8233106f02a08cc41bc448a0233117f2a08cc41bca8233106f022a088c45fca8233106f10020130208cc45fc4428233117f20a08cc45fc08428233117f130808cc45fc828233117f10a08cc45fc4004c08233117f10a08cc45fc80c08233117f130808cc45fcc28033117f2a08cc557c400428233117f10012a08cc41bca8233106f22208cc45fc04828233117f2122808cc45fc0a8233106f2a08cc41bcc400448a0233117f2a08cc41bca8233106f022208cc45fc44a0233117f32a08c839fc8828233117f100210010, by decide +kernel⟩

private def block11_0321 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,3,2,1] c ≠ 0} :=
  ⟨0x4448428233117f30208cc45fc828233117f10a08cc45fc4004cc282330e7f20a08cc45fc428233117f10022a08cc41bc4ca02330e7f22a084c45fca8233106f100122208cc45fca8233106f202a08cc41bc4a8233106f32a00cc39fc8a8233106f10020a08cc45fca8233106f12a08cc41bc04004a8233106f10a08cc45fca8233106f12a08cc41bc04488233117f2a08cc41bc80a8233106f2a08cc41bc40048a8233106f2a08cc41bc428233117f2a08cc41bc4a8233106f01001132008cc45fc508a0233117f030808cc45fc4a0233117f1332008cc45fc48a0233117f328084c45fc0c20233117f100232008cc45fc48a0233117f32800cc45fc0c20233117f12808cc45fc4ca0231117f010012a08cc41bca8233106f22208cc45fc04828233117f2a08cc41bc4c0584a8223117f22a088c45fc08428233117f100120a08cc45fca8233106f2a08cc41bc0a8233106f120100, by decide +kernel⟩

private def block11_0322 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_0323 : {c : ℕ // tree 11 65 7 [0,1,0,2,0,3,2,3] c ≠ 0} :=
  ⟨0x112130208cc45fc4a8233106f2a08cc41bc08c882330e7f22a00cc45fca8233106f10012a08cc41bcc488233117f2a08cc41bca8233106f100110a08cc45fc844a0233117f2a08cc41bca8233106f1002a08cc41bca8233106f10a08cc45fc400448a0233117f2a08cc41bca8233106f022208cc45fc44a0233117f32a084c39fc8428233117f10020a08cc45fca8233106f12010014112208cc45fc888233117f030208cc45fc488233117f132008cc45fc88233176f132008cc45fcc88213117f030208cc45fc400804a8233106f2a08cc41bcc04828233117f2a08cc41bc48a82330e7f0122a00cc45fca8233106f2a08cc41bc08828233117fa08cc557c4a8233106f0100120a08cc45fca8233106f2a08cc41bc0a8233106f132808cc39fc8a82330e7f2100100, by decide +kernel⟩

private theorem block11_032 : Covered 11 65 [0,1,0,2,0,3,2] :=
  fork _ _ _ (by decide)
    (cert block11_0320.property)
    (cert block11_0321.property)
    (cert block11_0322.property)
    (cert block11_0323.property)

private def block11_033 : {c : ℕ // tree 11 65 1 [0,1,0,2,0,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_03 : Covered 11 65 [0,1,0,2,0,3] :=
  fork _ _ _ (by decide)
    block11_030
    block11_031
    block11_032
    (cert block11_033.property)

private theorem block11_0 : Covered 11 65 [0,1,0,2,0] :=
  fork _ _ _ (by decide)
    (cert block11_00.property)
    block11_01
    (cert block11_02.property)
    block11_03

private def block11_100 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_1010 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,0,1,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_1011 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_1012 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,0,1,2] c ≠ 0} :=
  ⟨0x1121c88c8c31be22323106f0488c8c41be22323106f1c80c8c41bf22303106fc08c8c41bc40122323106fc88c8c31bd22323106f10011c88c8c31bf02323106f488c8c41bf22123106f488c8c41bc40087223230c6f01888c8c41bc6220323117f888c8c41bc222323106f888c8c41bc622323106f888c8c41be202323117f1002888c8c41be022323117f1001888c8c41be22323106f88c8c557c6202323117f08088c8c45fc046222223117f288888c5dbc6222223117f0888888c45fe222223117f8808888c4e3c402222223117f11888888c45fe0222223138f888888c45fc2222223117f888888c45fc40080622323106f888c8c41be22323106f888c8c41be022323117f10031888c8c41be2223230e7f2100100, by decide +kernel⟩

private def block11_1013 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,0,1,3] c ≠ 0} :=
  ⟨0x444b02323106f488c8c41bc0522323106f888c8c41bc720323106f0488c8c41bf223230c6f888c8c41bc400b223230c6f1c88c8c31bd22323106fc8888c41be22323106f1001c88c8c31bf223230c6fc08c8c41bc400522323106f18480c8c45fe022323117f0488c8c41bd22323106f1488c8c41bd22323106f8408c8c45fc40080522323106f488c8c41be2323155f18408c8c45fc122323106f011848848c45fca122123117f1848848c45fc2122123117f0848848c45fc4a122123117f848848c45fd2022123138f10011848848c45fd0122123138f48848c5dbc2122123117f848848c45fc40122323106f28088c8c45fc400d22323106f1488c8c41bd22323106f488c8c41be022323117f1001488c8c41be1223230e7f2100100, by decide +kernel⟩

private theorem block11_101 : Covered 11 65 [0,1,0,2,1,0,1] :=
  fork _ _ _ (by decide)
    (cert block11_1010.property)
    (cert block11_1011.property)
    (cert block11_1012.property)
    (cert block11_1013.property)

private def block11_102 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,0,2] c ≠ 0} :=
  ⟨0x13, by decide +kernel⟩

private def block11_103 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,0,3] c ≠ 0} :=
  ⟨0x444924323106f890c8c41bc704323106fc90c0c41bf20323106f100490c8c41bf243230c6fc80c8c41bc4004624323106fc10c8c41bd24323106fc9048c41bf20323106f100c90c8c31bc4a24323106fc9088c41bf20323106f1001c90c8c31bc04e24323106f890c8c41bc4a04323117f890c8c41be24323106f1002890c8c41be24323106f100c90c8c31bc7243230c6f20490c8c41be24323106f1c80c8c41bf24322106f21001001898c8c31bc9263230c6f0498c8c31bc663230e5f898c8c31bc04d06323106f11c18c0c41bf06303106f2418c0c45fc0a06303117f1c18c0c41bc206323106f2c08c8c41bc40106323106f818c8c41bc4804009263230c6f198c8c397e63230e5f149848c41bc263230e5f2488c8c41bc40263230e5f98c8c397c44920323117f488c8c41bd01263230c6f2100100, by decide +kernel⟩

private theorem block11_10 : Covered 11 65 [0,1,0,2,1,0] :=
  fork _ _ _ (by decide)
    (cert block11_100.property)
    block11_101
    (cert block11_102.property)
    (cert block11_103.property)

private def block11_11 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_1200 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_12010 : {c : ℕ // tree 11 65 8 [0,1,0,2,1,2,0,1,0] c ≠ 0} :=
  ⟨0x11888c8c41bc6220323117f8088c8c45fc222323106f888c8c41bc62323155f8808c8c45fc0622323106f0888c8c41bc06022323117f8808c8c45fe22323106f011128088c8861fe2022322138f18088c8861fc22022322138f0188088c884e3e2022322138f08888c8845fe222322117f8888c8845fe0222322138f100618888c8845fc222323106f0210, by decide +kernel⟩

private def block11_12011 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,0,1,1] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_12012 : {c : ℕ // tree 11 65 5 [0,1,0,2,1,2,0,1,2] c ≠ 0} :=
  ⟨0x4486220323117f8088c8c45fc222323106f3188c8c557e202323117f01888c8c41bc222323106f0118088c8c45fe22323106f888c8c41bc08622323106f030, by decide +kernel⟩

private def block11_12013 : {c : ℕ // tree 11 65 6 [0,1,0,2,1,2,0,1,3] c ≠ 0} :=
  ⟨0x444a202323117f888c8c41bc044e22323106f888c8c41bc222323106f128880c8c45fc0622323106f018088c8c45fe022323117f28088c8c45fe2323155f1008088c8c45fc62323155f88088c8c423c62323155f0208088c8c45fc400a22323106f1888c8c41be202323117f01888c8c41be222303117f888c8c41bc400622323106f1888c8c41be022323117f0888c8c41bc8222323106f1888c8c41bd0222123138f12888848c45fc062323155f0888c8c41bc222323106f100, by decide +kernel⟩

private theorem block11_1201 : Covered 11 65 [0,1,0,2,1,2,0,1] :=
  fork _ _ _ (by decide)
    (cert block11_12010.property)
    (cert block11_12011.property)
    (cert block11_12012.property)
    (cert block11_12013.property)

private def block11_12020 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,0,2,0] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_12021 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,2,0,2,1] c ≠ 0} :=
  ⟨0x444a026223117f9888c557e8026023138f809888c45fc4004e6223155f129888c557ca024223138f9888c557c4006026223117f0809888c45fc0a26223106f19888c557e206223117f0189888c41bc226223106f89888c41bc5226023176f19888c557c226223106f089888c41bc40104626223106f1889088c45fe026223117f089888c41be26223106f0189888c41be206223117f89888c41bc04e222223117f089888c41be26223106f19888c557e222223117f0120100, by decide +kernel⟩

private def block11_12022 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_12023 : {c : ℕ // tree 11 65 6 [0,1,0,2,1,2,0,2,3] c ≠ 0} :=
  ⟨0x11211809888c45fe26223106f89888c41bc226223106f12889088c45fc0626223106f089888c41be026223117f888888c45fc4006026223117f289888c41bc06206223117f3881888c45fe0206223138f881888c45fc4006206223117f881888c45fc0626223106f889880c45fe26223106f100189888c41bc626223106f9888c557e6223155f89888c41bc40226223106f203189888c41be6223155f12a089808c423c0626223106f089888c41bc226223106f89888c41bc66223155f9888c557e0222223138f89888c41bc400626223106f0100, by decide +kernel⟩

private theorem block11_1202 : Covered 11 65 [0,1,0,2,1,2,0,2] :=
  fork _ _ _ (by decide)
    (cert block11_12020.property)
    (cert block11_12021.property)
    (cert block11_12022.property)
    (cert block11_12023.property)

private def block11_1203 : {c : ℕ // tree 11 65 6 [0,1,0,2,1,2,0,3] c ≠ 0} :=
  ⟨0x444a06323106f98c8c397c0663230e5f890c8c41bc663230e5f0398c8c397e63230e5f18c8c557c62323155f8088c8c45fc0663230e5f010098c8c397e63230e5f198c8c397d2206223117f8808c8c45fc4006263230c6f02898c8c31be63230e5f888c8c41bc663230e5f0100, by decide +kernel⟩

private theorem block11_120 : Covered 11 65 [0,1,0,2,1,2,0] :=
  fork _ _ _ (by decide)
    (cert block11_1200.property)
    block11_1201
    block11_1202
    (cert block11_1203.property)

private def block11_121 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,1] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private def block11_122 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_1230 : {c : ℕ // tree 11 65 5 [0,1,0,2,1,2,3,0] c ≠ 0} :=
  ⟨0x1198c8c397c6263230c6f98c8c397c263230e5f818c8c41bc663230e5f020198c8c397e06323106f30198c8c397e26123106f198c8c397c2263230c6f098c8c397c4422323117f1808c8c45fd00663230e5f98c8c397c06263230c6f010, by decide +kernel⟩

private def block11_1231 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,2,3,1] c ≠ 0} :=
  ⟨0x11121018c8c45fc4406323117f18c8c557c80406323117f1018c8c45fc4004406323117f1810c8c45fc4a06323106f01818c8c41bc206323106f818c8c41bc602323117f1002118c8c557c606323106f818c8c41bc206323106f20818c8c41bc46323155f181848c45fc486323155f01818c8c41bc206323106f0818c8c41bc602323117f118c8c557e06323106f01818c8c41bc0400c44406323117f818c8c41be06323106f021818c8c41bc046323155f1818c8c41be06323106f0818c8c41be06323106f0818c8c41bc46323155f181888c45fc486323155f01818c8c41bc08206323106f1808c8c45fc46323155f301818c8c41bc040044406323117f11810c8c45fe06323106f0818c8c41be06323106f011018c8c45fe06323106f818c8c41bc04406323117f61240818c0c4e3c606303117f1818c0c45fc400606323106f0818c8c41bc8602323117f10011018c8c45fe06323106f818c8c41bc0602323117f1818c8c41be06323106f0120100, by decide +kernel⟩

private def block11_1232 : {c : ℕ // tree 11 65 11 [0,1,0,2,1,2,3,2] c ≠ 0} :=
  ⟨0x12198c8c397d04864323155f90c8c557c48440043231a8f90c8c557c24323155f90c8c557c064323155f90c8c557c064323155f90c8c557c64323155f10090c8c4e3c4a4323155f0190c8c557c24323155f090c8c557c400a4323155f190c8c557c4024323138f1290c8c557c064323155f090c8c557c04024323138f1001090c8c45fc64323155f1109088c61fe4323155f90c8c557c0490064323155f0201090c8c45fc44420323138f90c8c557e4323155f0190c8c557cc04424323117f0100198c8c397c263230e5f98c8c397c663230e5f109888c45fc4a63230e5f0198c8c397c08263230e5f1088c8c45fc663230e5f98c8c397c0663230e5f0100, by decide +kernel⟩

private def block11_1233 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_123 : Covered 11 65 [0,1,0,2,1,2,3] :=
  fork _ _ _ (by decide)
    (cert block11_1230.property)
    (cert block11_1231.property)
    (cert block11_1232.property)
    (cert block11_1233.property)

private theorem block11_12 : Covered 11 65 [0,1,0,2,1,2] :=
  fork _ _ _ (by decide)
    block11_120
    (cert block11_121.property)
    (cert block11_122.property)
    block11_123

private def block11_130 : {c : ℕ // tree 11 65 6 [0,1,0,2,1,3,0] c ≠ 0} :=
  ⟨0x444906323106f98c8c397c0524323106f98c8c397c663230e5f0498c8c31bc0663230e5f24241848c45fd06323106f10098c8c397c5263230c6f02012159848c31bd661230c6f051848c41bc66123106f159848c31bc0466123106f19848c41bc80d8621230e7f19848c41bc466123106f010014119848c41bd046123117f19848c41bc049661230c6f011249048c45fd26123106f49848c41bc1661230c6f58848c41bc4005661230c6f51848c41bd26123106f0258848c41bc66123106f159848c31bc040044942323106f188c8c41bc05623230c6f488c8c41bc0862323106f1588c8c31bc0c0663230c6f198c8c397d263230c6f01498c8c31bc46323106f1598c8431bd22323106f0210010, by decide +kernel⟩

private def block11_131 : {c : ℕ // tree 11 65 6 [0,1,0,2,1,3,1] c ≠ 0} :=
  ⟨0x484854443230e7f118c8c41bc5006323117f04018c8c45fc46323106f4108c8c45fc40046323106f315010c8c45fc446303117f118c8c41bc400446323106f5018c0c45fc8046323106f11118c8c39fc46323106f05108c8c39fc46323106f1118c8c41bc04005463230c6f211510c8c41bd06323106f418c8c41bc1463230c6f508c8c41bc4005463230c6f418c8c41bd06323106f0118c8c41bc546223106f118c8c41bc506323106f020508c8c41bc46323106f1518c8c31bc04004449006323117f418c8c41bc055043230e7f1018c8c45fc506323106f0418c8c41bd06323106f4408c8c45fc40106323106f4018c8c45fc506323106f418c8c41bc04c09006323117f11418c8c39fd06323106f05408c8c39fd06323106f1418c8c41bc04005463230c6f118c8c41bd06323106f0154118c0c45fc4946303106f011418c0c45fcd46303106f100418c8c41bc942323106f1001518c8c31bd42323106f518c8c31bc046323106f1518c8c31bd463230c6f0120100, by decide +kernel⟩

private def block11_132 : {c : ℕ // tree 11 65 7 [0,1,0,2,1,3,2] c ≠ 0} :=
  ⟨0x1121411110c8c45fc46323106f022018c8c45fc846123117f118c8c41bc40263230e5f198c8c397c663230c6f98c8c397c40263230e5f198c8c31bc62323106f98c8c397c663230e5f0100131190c8c41bc4444323117f2190c8c41bc064323106f1190c8c41bc0424323117f190c8c41bc64323106f10012490c8c41bd643230c6f580c8c41bc40044c04323117f1490c8c41bd24323106f03410c8c39fd24323106f1490c8c41bc124323106f01190c8c41bd44323106f490c8c41bc05643230c6f590c8c31bc160323106f190c8c41bc480400663230e5f1498c8c31bcc1463230c6f98c8c397c0663230c6f159888c31bc81623230c6f98c8c397c5263230c6f0100, by decide +kernel⟩

private def block11_133 : {c : ℕ // tree 11 65 1 [0,1,0,2,1,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_13 : Covered 11 65 [0,1,0,2,1,3] :=
  fork _ _ _ (by decide)
    (cert block11_130.property)
    (cert block11_131.property)
    (cert block11_132.property)
    (cert block11_133.property)

private theorem block11_1 : Covered 11 65 [0,1,0,2,1] :=
  fork _ _ _ (by decide)
    block11_10
    (cert block11_11.property)
    block11_12
    block11_13

private def block11_2 : {c : ℕ // tree 11 65 1 [0,1,0,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_300 : {c : ℕ // tree 11 65 1 [0,1,0,2,3,0,0] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_301 : {c : ℕ // tree 11 65 5 [0,1,0,2,3,0,1] c ≠ 0} :=
  ⟨0x44e3330a5f38ccc297d823330c6f6184cc31bc463330e5f18ccc397c0c400e3330a5f1130ccc397ce3130e5f28ccc397c14506331106f38cc4397c4e3310e5f0428cc441bc8e3310e5f1002100, by decide +kernel⟩

private def block11_302 : {c : ℕ // tree 11 65 7 [0,1,0,2,3,0,2] c ≠ 0} :=
  ⟨0x4c45861330c6f14184cc41bd82133106f2184cc41bd06133106f10022184cc41bc582133106fa40844c45fd06133106f1006184cc31bc0e1330e5f122384cc31bc058a1330c6f1203848c45fd0e123106f43848c41bc04d0a133106f2384cc397c400e1330e5f1001122284cc41bca133155f120284cc45fc08a133106f22204cc45fc8a133106f100122084cc45fc8a133106f120284cc45fc08a133106f012284cc41bca8821330e7f02284cc41bc48a133106fa02844c45fc8a133106f10022284cc41bc8a133106f2284cc41bc680a131117f010021384cc397ce1330e5f2184cc41bc0e1330e5f1384cc397c8e1330c6f1384cc397ce1330e5f02100100, by decide +kernel⟩

private def block11_303 : {c : ℕ // tree 11 65 6 [0,1,0,2,3,0,3] c ≠ 0} :=
  ⟨0x1112600ccc41bc88333106f1420ccc41bd88313106f420ccc41bc401883330c6f01608ccc31bca3330e5f1428ccc31bc0a3330e5f228ccc31bca3330e5f1001228ccc31bc9823330c6f028ccc397c50a3330c6f228ccc31bc050a3330c6f12028c4c45fd0a313106f428c4c41bc0502333106f28ccc397c0a3330e5f10020, by decide +kernel⟩

private theorem block11_30 : Covered 11 65 [0,1,0,2,3,0] :=
  fork _ _ _ (by decide)
    (cert block11_300.property)
    (cert block11_301.property)
    (cert block11_302.property)
    (cert block11_303.property)

private def block11_31 : {c : ℕ // tree 11 65 6 [0,1,0,2,3,1] c ≠ 0} :=
  ⟨0x4449443330c6f18ccc397c0463330e5f18ccc397c463330e5f118ccc31bc63330e5f100508ccc31bc463330c6f18ccc397c40084463330c6f508ccc31bc81461330c6f118ccc397d063330c6f018ccc397c63330e5f1418ccc31bc0400e3330a5f1130ccc397c63330e5f384cc397c084e3330a5f0130ccc397ca3330e5f384cc397c0e2330e5f118ccc397c80e3330a5f1001130ccc397c463330e5f28ccc397c1423330c6f28ccc397c4c0e3330a5f041518c4c31bce3130e5f138c4c397cce3130e5f100528c4c31bc8e3130e5f100130ccc397c63330e5f384cc397c0e3330a5f120100, by decide +kernel⟩

private def block11_320 : {c : ℕ // tree 11 65 8 [0,1,0,2,3,2,0] c ≠ 0} :=
  ⟨0x44c83330c6f1300ccc41bc48333106f1320ccc31bc0c04c0333106f2320ccc31bc0c83330c6f1320ccc31bc48333106f21208cc45fc448333106f20120ccc41bc400488333106f320ccc31bc4c0333106f220ccc41bc048333106f1002320ccc31bc4c83330c6f220ccc41bc0c0333106f120ccc41bc4c83330c6f0100141308cc557c48c233106f22108cc45fc088c233106f020308cc45fc480c233117f2120308cc45fe800c223138f308cc557c40080c233117f012308cc41bc48c213176f4308cc557c048c233106f2308cc41bc08c233106f1001308cc557c48c233106f22208cc45fc08c233106f20312308cc41bc8c233106f02308cc41bc80c233117f12308cc41bc04004484333106f30ccc397cc3330e5f030ccc397c48c3330c6f0201310ccc31bcc3330e5f230ccc31bc0c3330e5f1130ccc31bc48333106f1308cc41bc4c3330e5f2031001320ccc31bccc3320c6f1110ccc41bc88333106f0210010, by decide +kernel⟩

private def block11_321 : {c : ℕ // tree 11 65 6 [0,1,0,2,3,2,1] c ≠ 0} :=
  ⟨0x44c43330c6f13300ccc41bcc4233106f1210ccc41bc8044333106f1002310ccc31bc444333106f310ccc31bc04c0333106f310ccc31bc484333106f300ccc41bc044333106f1001300ccc41bc44333106f2013104cc41bc44333106f210ccc41bc0484333106f1010ccc45fc484333106f0310ccc31bc0c4133106f110ccc41bc4c43330c6f010030ccc397c48448333106f30ccc397cc3330e5f011308cc41bcc3330e5f30ccc397c04c3330e5f2030ccc397c40044c83330c6f30ccc397cc3330e5f015130c8c41bc8c323106f01210ccc41bcc3330e5f130220ccc41bc8c3330e5f100310ccc31bcc3330e5f120100, by decide +kernel⟩

private def block11_322 : {c : ℕ // tree 11 65 1 [0,1,0,2,3,2,2] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private def block11_323 : {c : ℕ // tree 11 65 1 [0,1,0,2,3,2,3] c ≠ 0} :=
  ⟨0x12, by decide +kernel⟩

private theorem block11_32 : Covered 11 65 [0,1,0,2,3,2] :=
  fork _ _ _ (by decide)
    (cert block11_320.property)
    (cert block11_321.property)
    (cert block11_322.property)
    (cert block11_323.property)

private def block11_33 : {c : ℕ // tree 11 65 1 [0,1,0,2,3,3] c ≠ 0} :=
  ⟨0x11, by decide +kernel⟩

private theorem block11_3 : Covered 11 65 [0,1,0,2,3] :=
  fork _ _ _ (by decide)
    block11_30
    (cert block11_31.property)
    block11_32
    (cert block11_33.property)

private theorem block11_root : Covered 11 65 [0,1,0,2] :=
  fork _ _ _ (by decide)
    block11_0
    block11_1
    (cert block11_2.property)
    block11_3

/-- A legal choice in a smaller window is still available in a larger one. -/
lemma widen {b B : ℕ} {x : Word} (le : b ≤ B) (h : goal b x) : goal B x := by
  obtain ⟨S, hS, good⟩ := h
  exact ⟨S, hS, fun r hr => ⟨lt_of_lt_of_le (good r hr).1 le, (good r hr).2⟩⟩

theorem early (j : ℕ) (x : Word) (hj : 3 ≤ j) (hu : j < 23) (len : x.length = 3*j-1)
    (hx : SquareFree x) (he : x[0]? = x[2]?) : goal (j+1) x := by
  apply normalize x (by omega) hx he
  intro y hy hsf hp
  by_cases up4 : j ≤ 3
  · exact widen (show 4 ≤ j+1 by omega) ((cert block4_root.property) y (by omega) (by omega) hsf hp)
  by_cases up5 : j ≤ 4
  · exact widen (show 5 ≤ j+1 by omega) ((cert block5_root.property) y (by omega) (by omega) hsf hp)
  by_cases up6 : j ≤ 5
  · exact widen (show 6 ≤ j+1 by omega) ((cert block6_root.property) y (by omega) (by omega) hsf hp)
  by_cases up7 : j ≤ 9
  · exact widen (show 7 ≤ j+1 by omega) (block7_root y (by omega) (by omega) hsf hp)
  exact widen (show 11 ≤ j+1 by omega) (block11_root y (by omega) (by omega) hsf hp)

end AbaPrefix

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro j x hj hu len hx he
  obtain ⟨S, hS, ok⟩ := AbaPrefix.early j x hj hu len hx he
  exact ⟨S, hS, fun r hr => ⟨Nat.le_of_lt_succ (ok r hr).1, (ok r hr).2⟩⟩
