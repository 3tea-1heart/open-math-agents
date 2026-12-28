import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the question of Grytczuk, Kordulewski and Niewiadomski.
-- Statement by @nlhoahiep. Uses the shift comparisons of @yaosio and
-- the prefix reductions of @winsid96, who proposed the bound in #387509.

/- The proof verifies a finite search tree with small certificates. At a cut we
   retain early insertions which are legal now. Any later losses have distinct
   periods. The excess over the last allowed gap at least doubles after each
   loss. A test on the visible bits excludes the earliest necessary loss.
   Each branch is checked by the Lean kernel. -/

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size)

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

end Early

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size initial)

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

end Early

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (size)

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

end Early

namespace Early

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
theorem normalize
    (h : ∀ (B : ℕ) (x : Word), 2 ≤ B → B < 256 → x.length = 3*B → SquareFree x →
      x.take 3 = [0,1,2] → goal B x)
    (B : ℕ) (x : Word) (hb : 2 ≤ B) (hf : B < 256) (hl : x.length = 3*B)
    (hx : SquareFree x) (hne : x[0]? ≠ x[2]?) : goal B x := by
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
  exact h B _ hb hf (by rw [List.length_map, hl]) (renameFree e hx) (by simp [ha, hb', hc])

open OMA.R_extremal_square_free_four_letters_R2 (sf_iff exI samePeriod separated)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size initial)

/-- Pick four early pairs based only on the fourth letter. -/
private def fourPairs (a : Fin 4) : Finset Pair :=
  {(0, 1), (0, 3), (if a = 0 then (1, 2) else (0, 2)),
    (if a = 3 then (1, 2) else (1, 3))}

/-- Each possible square of period at most three starting at or before the gap
has a visible mismatch in the first five letters of the inserted word. -/
private theorem fourTest : ∀ a : Fin 4, (fourPairs a).card = 4 ∧
    ∀ r ∈ fourPairs a, r.1 ≤ 1 ∧ ∀ i ∈ Finset.range (r.1+1), ∀ p ∈ Finset.Icc 1 3,
      ∃ j ∈ Finset.Ico i (i+p), j+p ≤ 4 ∧
        (addAt [0,1,2,a] r)[j]? ≠ (addAt [0,1,2,a] r)[j+p]? := by
  decide +kernel

private theorem longLoss {x : Word} {a : Fin 4} {r : Pair}
    (hx : SquareFree x) (ha : x.take 4 = [0,1,2,a]) (hr : r ∈ fourPairs a)
    (bad : ¬SquareFree (addAt x r)) : ∃ i p, 4 ≤ p ∧ hit (addAt x r) i p := by
  have hn : 4 ≤ x.length := by
    have h := List.length_take_le' 4 x
    rw [ha] at h
    exact h
  obtain ⟨hg, test⟩ := (fourTest a).2 r hr
  by_contra no
  apply bad
  apply (sf_iff _).mpr
  intro i p hp hi e
  have hl := hi
  unfold addAt at hl
  rw [size _ _ _ (by omega)] at hl
  have hgi := (through (g := r.1) (c := r.2) hx (by omega) i p hp hl e).1
  by_cases h : p ≤ 3
  · obtain ⟨j, hj, hjp, ne⟩ := test i (Finset.mem_range.mpr (by omega)) p
      (Finset.mem_Icc.mpr ⟨hp, h⟩)
    obtain ⟨lo, up⟩ := Finset.mem_Ico.mp hj
    apply ne
    rw [← ha]
    unfold addAt
    rw [initial _ _ _ _ hn (by omega) _ (by omega), initial _ _ _ _ hn (by omega) _ hjp]
    exact e j lo up
  · apply no
    refine ⟨i, p, by omega, hp, hi, ?_⟩
    intro t ht
    rw [show i+p+t = i+t+p by omega]
    exact e _ (by omega) (by omega)

/-- By separation, the periods from four to six can account for only one loss. -/
private theorem singleLoss {x : Word} {a : Fin 4} {r s : Pair}
    (hx : SquareFree x) (ha : x.take 4 = [0,1,2,a]) (hn : x.length ≤ 12)
    (hr : r ∈ fourPairs a) (hs : s ∈ fourPairs a)
    (br : ¬SquareFree (addAt x r)) (bs : ¬SquareFree (addAt x s)) : r = s := by
  have hl : 4 ≤ x.length := by
    have h := List.length_take_le' 4 x
    rw [ha] at h
    exact h
  have sf := (sf_iff x).mp hx
  have gr := ((fourTest a).2 r hr).1
  have gs := ((fourTest a).2 s hs).1
  obtain ⟨i, p, hp, _, hi, er⟩ := longLoss hx ha hr br
  obtain ⟨j, q, hq, _, hj, es⟩ := longLoss hx ha hs bs
  unfold addAt at hi hj
  rw [size _ _ _ (by omega)] at hi hj
  obtain ⟨ir, lr, rr, cr⟩ := exI x sf _ _ (by omega) i p (by omega) hi er
  obtain ⟨js, ls, rs, cs⟩ := exI x sf _ _ (by omega) j q (by omega) hj es
  rcases lt_trichotomy p q with lt | eq | gt
  · have := separated x sf 1 _ _ i j p q (by omega) lt gr gs ir js hi hj rr rs
    omega
  · subst q
    have h₁ := samePeriod x sf 1 _ _ i j p (by omega) gr gs ir js hi hj rr ls rs
    have h₂ := samePeriod x sf 1 _ _ j i p (by omega) gs gr js ir hj hi rs lr rr
    have eg : r.1 = s.1 := by omega
    rw [eg, ← cs] at cr
    exact Prod.ext eg (Option.some.inj cr)
  · have := separated x sf 1 _ _ j i q p (by omega) gt gs gr js ir hj hi rs rr
    omega

/-- For the three smallest bounds, only the first two gaps are needed. -/
theorem tiny (B : ℕ) (x : Word) (hb : 2 ≤ B) (hf : B ≤ 4) (hl : x.length = 3*B)
    (hx : SquareFree x) (h0 : x.take 3 = [0,1,2]) : goal B x := by
  let a := x[3]'(by omega)
  have ha : x.take 4 = [0,1,2,a] := by
    rw [List.take_succ_eq_append_getElem (show 3 < x.length by omega), h0]
    rfl
  obtain ⟨card, good⟩ := fourTest a
  by_cases h : ∃ r ∈ fourPairs a, ¬SquareFree (addAt x r)
  · obtain ⟨r, hr, bad⟩ := h
    refine ⟨(fourPairs a).erase r, by rw [Finset.card_erase_of_mem hr, card], ?_⟩
    intro s hs
    obtain ⟨ne, hs⟩ := Finset.mem_erase.mp hs
    refine ⟨lt_of_le_of_lt (good s hs).1 hb, ?_⟩
    exact by_contra fun bs => ne (singleLoss hx ha (by omega) hs hr bs bad)
  · refine ⟨fourPairs a, by omega, ?_⟩
    intro r hr
    refine ⟨lt_of_le_of_lt (good r hr).1 hb, ?_⟩
    exact by_contra fun br => h ⟨r, hr, br⟩

end Early

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size)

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

end Early

namespace Early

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

end Early

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size)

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
      if 3*b ≤ w.length then 0 else
      let d := tree b n k (w ++ [0]) (c >>> 4)
      let e := tree b n k (w ++ [1]) d
      let f := tree b n k (w ++ [2]) e
      tree b n k (w ++ [3]) f
    else if blocked w (c%16) then c >>> 4 else 0

def Covered (b n : ℕ) (w : Word) : Prop :=
  ∀ (B : ℕ) (x : Word), b ≤ B → x.length = 3*B → x.length ≤ n → SquareFree x →
    x.take w.length = w → goal B x

end Early
namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (through size)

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
  intro B x hb hl hn hx hw
  have ht : w.length ≤ x.length := by
    have eq := congrArg List.length hw
    rw [List.length_take] at eq
    omega
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha, hab, hat, hr, hd⟩ := of_decide_eq_true hs
  apply finishLoss (u := u) hx hn ha (le_trans hab hb) (by omega) (chosen a mask).toFinset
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

end Early

namespace Early
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff)

/-- Every admissible extension has a next letter, so the four children suffice. -/
theorem fork (b n : ℕ) (w : Word) (ht : w.length < 3*b)
    (s0 : Covered b n (w ++ [0])) (s1 : Covered b n (w ++ [1]))
    (s2 : Covered b n (w ++ [2])) (s3 : Covered b n (w ++ [3])) : Covered b n w := by
  have child : ∀ d : Fin 4, Covered b n (w ++ [d]) := by
    intro d
    fin_cases d
    · exact s0
    · exact s1
    · exact s2
    · exact s3
  intro B x hb hlen hcap hx hw
  have room : w.length < x.length := by omega
  apply child x[w.length] B x hb hlen hcap hx
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem room, hw]

/-- A word ending in a square has no square-free extension. -/
lemma blockedCovered (b n : ℕ) (w : Word) (p : ℕ) (h : blocked w p = true) :
    Covered b n w := by
  intro B x _ _ _ hx hw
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

end Early

namespace Early
open OMA.S_extremal_square_free_four_letters (SquareFree)

private theorem cert {b n k : ℕ} {w : Word} {c : ℕ} (h : tree b n k w c ≠ 0) :
    Covered b n w := walk testSound b n k w c h

/- A node reads a four-bit tag from the low end. A zero tag requires all
   four child certificates. A tag from 1 to 14 gives a repeated terminal
   block length. Tag 15 specifies a cut, followed by the window width in
   four bits, the endpoint in six bits and one bit per gap and letter.
   A high sentinel bit keeps the remainder nonzero. -/

private def leaf0 : {c : ℕ // tree 15 765 1 [0,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf1 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf2 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf3 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf4 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,2,0,1] c ≠ 0} := ⟨0x444a232232907f88c88ca41fc06232232907f88c88ca41fe232232907f48c88ca51bc632232946fa08c80ca4a3c8400400a232232907f188c88ca41fe32232946f188c88ca41fea2122328f8f088c88ca41fc4004a032232928f1880c88ca4a3e8032232928f0280c88ca4a3ea0322328f8f1a80c88ca3e3ea0322328f8f80c88ca59fc4008068032232928f880c88ca4a3ca032232928f01280c88ca4a3ea0322328f8f1a80c88ca3e3ea0322328f8f80c88ca59fc400a032232928f2880c88ca4a3c400ca032232928f180c88ca59fc86032232967f280c88ca4a3e032232967f100280c88ca4a3c046032232967f180c88ca59fe08032232949f0280c88ca4a3e032232967f080c88ca59fc6032232967f80c88ca59fc602032232949f080c88ca59fca0a030232949f100210010012188c88ca41fe32232946f8c88ca51be0232232928f10088c88ca41fe232232907f8c88ca51bc6232232907fa80c88ca3e3c2232232907f8c88ca51bc632232946f88c08ca59fc84004004632232946f18c88ca51be82322328f8f088c88ca41fe232232907f02188c88ca41fe32232946f188c88ca41fea2222328f8f088c88ca41fc400632232946f8c88ca51be32232946f18c88ca51be212232967f8c88ca51bc402232232907f088c88ca41fc632232946f8c88ca51bc632232946f88888ca59fe32232946f100203100140, by decide +kernel⟩
private def leaf5 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,0,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf6 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,0,3,0] c ≠ 0} := ⟨0x48632232946f88c88ca41fe232232907f0188c88ca41fe232232907f18c88ca51bca222232928f8c88ca51bc40108a032232928f80c88ca59fc44a032232928f80c88ca59fe032232967f080c88ca59fc8400400632232946f18c88ca51bc8232232928f088c88ca41fe32232946f280c88ca4a3cc402232232907f118c88ca51be232232907f88c88ca41fc232232946f188c88ca41fca230232928f0210010, by decide +kernel⟩
private def leaf7 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,2,0,3,1] c ≠ 0} := ⟨0x46232232907f188c88ca41fe32232946f8c88ca51be232232907f100288c88ca41fe32232946f188c88ca41fea0322328f8f088c88ca41fc400632232946f88c88ca41fe232232907f0188c88ca41fe232232907f88c88ca41fe232232907f8c88ca51bc632232946f88c884a59fc8400400444a212232967f88488ca59fe2212232928f88488ca59fc40062212232928f13808488ca623c8a0212232949f808488ca623c402212232967f888488ca4a3c400ca212232967f1888488ca4a3ca2012232949f288488ca59fc4022212232928f1001a08488ca4a3e212232967f288488ca4a3c04a212232928fa88488ca3e3c62212232928f388488ca59fc4014a2212232928f1001a08488ca4a3e212232967f288488ca4a3ea2122328f8fa88488ca3e3c400a212232928f1888488ca4a3ea2122328f8f0120100, by decide +kernel⟩
private def leaf8 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,0,3,2] c ≠ 0} := ⟨0x11218c88ca51bc88232232928f08c88ca51bc632232946fa08c88ca3e3c0632232946fa08488ca4a3e32232946f10018c88ca51be32232946f8c88ca51bc632232946f208c88ca4a3e32232946f100208c88ca51bc60232232928fa00c88ca4a3c08232232928f8c88ca51bc632232946fa08c88ca3e3c84004004632232946f13a08c88ca3e3c0a32232946f1808c88ca4a3c232232946fa00c88ca4a3e0232232928f10018c88ca51be32232946f208c88ca4a3c0488232232928fa08c88ca3e3e82322328f8f8c88ca51bc632232946fa08c88ca3e3c84004004632232946f808c88ca4a3ca0232232928f8c88ca51bc40232232946f1808c88ca4a3e8222232928f0208c88ca4a3e32232946f120100318c88ca51be32232946f208c88ca4a3c0632232946f8c88ca51bc632232946fa08c88ca3e3e32232946f1002018c88ca51be32232946f8c88ca51be82322328f8f8c88ca51bc40232232946f18c88ca51be32232946f18c88ca51be8232032928f02100100, by decide +kernel⟩
private def leaf9 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf10 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf11 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf12 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf13 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,0,2,1,0,1,2] c ≠ 0} := ⟨0x112188888ca59fe222232967f188888ca59fe222232967f808888ca623c4022222232928f01888888ca4a3ca2222232928f0888888ca4a3c62222232928f888888ca4a3e222232967f1001888888ca4a3e222232967f88888ca59fc702222232919f02088888ca59fc6222232967f88888ca59fc62022232988f088888ca59fc22222232928f88888ca59fc62222232928f88888ca59fc62220232988f88888ca59fc0840040046222232967f1388888ca59fc60222232988f0888888ca4a3c0a222232967f188888ca59fe2222232928f88888ca59fc4022222232928f0211888888ca4a3e222232967f88888ca59fc702222232919f0888888ca4a3c2222232967f4100188888ca59fc6222232967f88888ca59fc60222232988f088888ca59fc2222232967f88888ca59fc6222232967f88888ca59fc62202232988f88888ca59fc2222232967f100888888ca4a3c062222232928f88888ca59fe2222232928f0188888ca59fc8062222232928f88888ca59fe222232967f88888ca59fc62022232988f88888ca59fc2222232967f10031188888ca59fc60222232988f88888ca59fc2222232967f88888ca59fc062222232188f18088888c86a7ca20222223216af08088888c86a7c6022222321a9f0888888c8623c0622222232188f02100100, by decide +kernel⟩
private def leaf14 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,2,1,0,1,3] c ≠ 0} := ⟨0x111288888ca59fe222232967f188888ca59fe2222232928f88888ca59fc4022222232928f011388888ca59fe2222232928f0888888ca4a3c62222232928f88888ca59fd60222232988f1201001888888ca4a3e222232967f88888ca59fc702222232919f0888888ca4a3c2222232967f888888ca4a3e222232967f1888888ca4a3e222232967f1888880ca623e222232967f0210010021888888ca4a3e222232967f888888ca4a3c06222232967f888888ca4a3c0462222232928f88888ca59fe222232967f130888888ca4a3c2222232967f188888ca59fe222232967f1888088ca623c2222232967f0488888ca59fc4804006222232967f188888ca59fe222232967f1808888ca623c2222232967f088888ca59fe222232967f188888ca59fe2222232928f88888ca59fc4008062222232928f88888ca59fe2222232928f011880888ca623c522022232949f880888ca623c0a2022232988f1880888ca623e2022232988f4080888ca6a7c4022022232988f04880888ca527c4a2022232988f880888ca623e2022232988f880888ca623c522022232949f010014880888ca527d22022232949f13880888ca623c22022232988f100888888ca4a3c0e2222232928f1888888ca4a3e222232967f188888ca59fe222232967f14888808ca527c2222232967f02100100, by decide +kernel⟩
private def leaf15 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,2] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf16 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,0,3,0] c ≠ 0} := ⟨0x48486222232967f88888ca59fc60222232988f088888ca59fc2222232967f88888ca59fc6222232967f888888ca4a3e222232967f100888888ca4a3c0462222232928f88888ca59fe2222232928f0888888ca4a3c5522022232949f13880888ca623c122022232949f880888ca623c48040062222232928f88888ca59fe222232967f14088888ca527c22222232928f02888888ca4a3c4006222232967f188888ca59fe222232967f1808888ca623c22222232928f0288888ca59fc6222232967f888888ca4a3e222232967f100888888ca4a3e222232967f14880888ca527e222232967f031001888888ca4a3e222232967f888888ca4a3c06222232967f888888ca4a3c046222232967f14808888ca527e222232967f088888ca59fe222232967f14088888ca527c102222232967f188888ca59fe222232967f1888808ca623c2222232967f0210010, by decide +kernel⟩
private def leaf17 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,0,2,1,0,3,1] c ≠ 0} := ⟨0x444a222232967f888888ca4a3c06222232967f88888ca59fc520222232949f88888ca59fe222232967f100888888ca4a3c0862222232928f488888ca59fc502222232949f02088888ca59fc6222232967f88888ca59fc62022232988f088888ca59fc22222232928f10012188888ca59fe222232967f1808888ca623c2222232967f088888ca59fcc6222232967f888888ca4a3e222232967f100888888ca4a3c0462222232928f88888ca59fe2222232928f021888888ca4a3c062222232928f88888ca59fd06222232967f888888ca4a3e222232967f100888888ca4a3c2222232967f888888ca4a3e222232967f1888888ca4a3e222232967f18888884a623e222232967f0210010013121c008888ca527e222232967f088888ca59fe222232967f8088888ca527e222232967f10011c088088ca527c702202232949f8088088ca6a7f02202232949fc088088ca527c40302202232949f124088088ca5abd022022329a9f20c088088ca527f02202232949f1001c088088ca527f02202232949f4088088ca6a7f02202232949fc088088ca527c400484a0220223296af8088088ca6a7ca022022329a9f8088088ca6a7c40302202232949fc088088ca527c40058f02202232949f10018088888ca527e222232967f88888ca59fc0a222232967f100188888ca59fc700222232949f88888ca59fc2222232967f88888ca59fe222232967f1c088888ca467e222232967f088888ca59fc402222232967f188888ca59fe222232967f88888ca59ff02222232919f100120100, by decide +kernel⟩
private def leaf18 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,1,0,3,2,0] c ≠ 0} := ⟨0x44c60222232988f2808888ca623e20222232949f808888ca623c40060222232988f8808888ca527e0222232988f01808888ca623e20222232949f0118008888ca6a7ce0222232988f08808888ca527c60222232988f808888ca623c4a2020223296af0808888ca623c20222232988f10021808888ca623e20222232949f808888ca623c060222232988f808888ca623c6200222329a9f0808888ca623c060222232988f8808888ca527e0222232988f8808888ca527cc4020222232988f18808888ca527c04004860222232988f808888ca623c120222232949f808888ca623c700222232949f04808888ca527e20222232949fc808888ca467c400460222232988fc008888ca527d20222232949f04808888ca527c4a20222232949f014808888ca527e20222232949f808888ca623c40080520222232949f1808888ca623e20222232949f02808888ca623c700222232949f04808888ca527f20222232919f1c808888ca467e0222232988f0c808888ca467c40060222232988fc008888ca527d20222232949f014808888ca527c860222232988f01808888ca623f20222232919f808888ca623c220222232949f310011808888ca623f00222232949f4808888ca527c060222232988fc808888ca467e0222232988f01808888ca623e0222232988f1c808880ca527c20222232988f0210010, by decide +kernel⟩
private def leaf19 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,1,0,3,2,1] c ≠ 0} := ⟨0x444b00222232949f4808888ca527c04c60222232988fc808888ca467e0222232988f08808888ca527f20222232919f10024808888ca527c60222232988f8808888ca527c04700222232949fc808888ca467e0222232988f08808888ca527e0222232988f1001808888ca623e0222232988f808888ca623c5002222329a9f4808888ca527e0222232988f100204808888ca527c720022232949f808888ca623c120222232949f808888ca623c720222232919f0100121808888ca623e0222232988f04808888ca527e0222232988f1c008888ca527c120222232949f8808888ca527f20222232919f100121808888ca623e0222232988f808888ca623c6002222329a9f8808888ca527e0222232988f10028808888ca527e0222232988f1004808888ca527c60222232988f204808888ca527e0222232988f1c808888ca467c04005060222232988fc008888ca527d20222232949f014808888ca527e0222232988f1301808888ca623f20222232919f808888ca623c0a0222232988f1001808888ca623f00222232949f4808888ca527c120222232949f1808888ca623e20222232949f0120100, by decide +kernel⟩
private def leaf20 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf21 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,0,3,2,3] c ≠ 0} := ⟨0x448520222232949f1808888ca623e20222232949f024808888ca527e20222232949fc808888ca467c40060222232988f34808888ca527c0520222232949f21808888ca623c060222232988fc808888ca467e0222232988f08808888ca527f20222232919f1001151c008888ca527e002222329a9f0c008888ca527cb00222232949fc008888ca527c40120222232949f1c808088ca527e0222232988f04808888ca527e0222232988f120100141808888ca623e0222232988f04808888ca527e0222232988f1c008888ca527c08060222232988fc008888ca527cc0520222232949f808888ca623c720022232949f01808888ca623f20222232919f808888ca623c0a0222232988f1001808888ca623f00222232949f4808888ca527c120222232949f1808888ca623e20222232949f014808888ca527f20222232919f1c808888ca467e0222232988f02100100, by decide +kernel⟩
private def leaf22 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf23 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf24 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf25 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf26 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,0,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf27 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,0,2] c ≠ 0} := ⟨0x16, by decide +kernel⟩
private def leaf28 : {c : ℕ // tree 15 765 4 [0,1,2,0,1,0,2,1,2,0,1,0,3,0] c ≠ 0} := ⟨0x1218888888a623e22222222949f8888888a623c062222222988f88808888a6a7c62222222988f08888888a623c062222222988f88888888a527e22222222949f08888888a623c622222222949f010, by decide +kernel⟩
private def leaf29 : {c : ℕ // tree 15 765 5 [0,1,2,0,1,0,2,1,2,0,1,0,3,1] c ≠ 0} := ⟨0x462222222988f188888888a527e2222222988f0288888888a527c062222222988f88888888a527e2222222988f018888888a623e2222222988f8888888a623e2222222988f8888888a623c620222222296af01001388888888a527c62222222988f888880888a5abc62222222988f08888888a623c22222222988f100, by decide +kernel⟩
private def leaf30 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,2,1,2,0,1,0,3,2] c ≠ 0} := ⟨0x4486202222229a9f188088888a6a7e0202222229caf0288088888a6a7c2202222229a9f188088888a6a7e202222229a9f88088888a6a7e202222229a9f88088888a6a7c7220022222295bf0100188088888a6a7e22022222296af88088888a6a7c400506202222229a9f808088888a72bc222022222296af20188088888a6a7e22022222296af301888088888a5abe202222229a9f01888088888a5abe202222229a9f88088888a6a7c2202222229a9f188088888a6a7e22022222296af21001001188088888a6a7c4e202222229a9f88088888a6a7e202222229a9f88088888a6a7c7202022222295bf0100288088888a6a7c6202222229a9f880088888a72bc06202222229a9f088088888a6a7e22022222296af88088888a6a7c400486202222229a9f808088888a72bc222022222296af88088888a6a7c04a202222229a9f0114888088888a5abe202222229a9f0188088888a6a7e22022222296af88088888a6a7c0622022222296af88088888a6a7c0622022222296af88088888a6a7e202222229a9f088088888a6a7c4804004c622022222296af288088888a6a7c2202222229a9f188088888a6a7e2002222229caf01888088888a5abc0a22022222296af88088888a6a7c400486202222229a9f808088888a72bc222022222296af88088888a6a7c04622022222296af88088888a6a7e202222229a9f088088888a6a7c6202222229a9f020188088888a6a7c6202222229a9f808088888a72bc222022222296af88088888a6a7e22022222296af88088888a6a7c402202222229a9f151808088888a72bd202022222298bfc008088888a62fc060202222229cafc808088888a56fc4b202022222295bf01808088888a72bc20202222229caf02100100, by decide +kernel⟩
private def leaf31 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf32 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf33 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,0,2,1,2,0,1,2] c ≠ 0} := ⟨0x112118888888a623e22222222949f8888888a623c22222222988f1288088888a6a7c062222222988f018888888a623c622222222949f3088888888a527e2222222988f088888888a527e2222222988f8888888a623c622222222949f010018888888a623c622222222949f8888888a623c0a22222222949f0318888888a623e2222222988f8888888a623c620222222296af80888888a6a7e022222229a9f880888888a5abe022222229a9f10080888888a6a7c620222222296af0100118888888a623c622222222949f8888888a623c222222222949f8888888a623c222222222949f8888888a623c40062222222988f188888888a527e2222222988f08888888a623e022222229a9f188888888a527c08062222222988f88888888a527cc062222222988f88808888a6a7c62222222988f08888888a623c062222222988f88888888a527e22222222949f08888888a623c622222222949f88888888a527c62222222988f88888088a6a7c62222222988f08888888a623c08400400444a22222222949f8888888a623c04e202222229a9f18888888a623c22222222988f8888888a623e2222222988f8888888a623c602222222296af010028888888a623c62222222988f8888888a623e2222222988f880888888a5abc400622222222949f018888888a623c622222222949f8888888a623c222222222949f2088888888a527e22222222949f1002118888888a623c622222222949f8888888a623c22222222988f80888888a6a7c622222222949f088888888a527c062222222988f88888888a527e2222222988f018888888a623e2222222988f018888888a623e22222222949f88888888a527c22222222988f12010030, by decide +kernel⟩
private def leaf34 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf35 : {c : ℕ // tree 15 765 5 [0,1,2,0,1,0,2,1,2,0,1,3,0,1] c ≠ 0} := ⟨0x4c62222222988f88888888a527e2222222988f018888888a623e22222222949f0118888888a623c622222222949f8888888a623c222222222949f8888888a623c222222222949f18888888a623c2222202229caf18888888a623c22222222988f02100, by decide +kernel⟩
private def leaf36 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,1,2,0,1,3,0,2] c ≠ 0} := ⟨0x11211888808888a5abe220222229a9f88808888a6a7c2220222229a9f12888008888a72bc06220222229a9f088808888a6a7e220222229a9f188808888a6a7e220222229a9fc008808888a62fc2220222229a9f188808888a6a7c04006220222229a9f188808888a6a7e0220222229caf0288808888a6a7c2220222229a9f188808888a6a7e220222229a9f88808888a6a7e2020222229caf88808888a6a7c6220222229a9f0100188808888a6a7e22202222296af88808888a6a7c4006220222229a9f1888808888a5abe0220222229caf0888808888a5abc80c622202222296af88808888a6a7e220222229a9f088808888a6a7c622202222296af01001188808888a6a7c622202222296af88808888a6a7e220222229a9f808808888a72be220222229a9f188808888a6a7c0400a220222229a9f188808888a6a7e2020222229caf0188808888a6a7c2220222229a9f012188808888a6a7e0220222229caf0888808888a5abe220222229a9f01288808888a6a7c046220222229a9f1888808888a5abe0220222229caf0888808888a5abe220222229a9f0188808888a6a7e22202222296af88808888a6a7c04e220222229a9f01888808888a5abe220222229a9f88808888a6a7c2220222229a9f120100188808888a6a7c622202222296af388808888a6a7e0220222229caf1001888808888a5abca220222229a9f088808888a6a7c6220222229a9f880808888a72bc0622202222296af088808888a6a7c086220222229a9f188808888a6a7e0220222229caf0888808888a5abd42220222229a9f11888808888a5abe220222229a9f88808888a6a7c222202222296af2100100, by decide +kernel⟩
private def leaf37 : {c : ℕ // tree 15 765 5 [0,1,2,0,1,0,2,1,2,0,1,3,0,3] c ≠ 0} := ⟨0x111288888888a527e2222222988f018888888a623e202222229a9f18888888a623c22222222988f018888888a623ca2222222988f08888888a623c62222222988f8888888a623e2222222988f880888888a5abc400622222222949f020, by decide +kernel⟩
private def leaf38 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,0,2,1,2,0,1,3,1] c ≠ 0} := ⟨0x4848622222222949f8888888a623c22222222988f318888888a623c222222222949f0118888888a623e22222222949f8888888a623c0862222222988f018888888a623c622222222949f8888888a623c222222222949f8888888a623c222222222949f580888888a6a7c4620222222296af80888888a6a7e022222229a9f080888888a6a7c620222222296af888888a89fc49220222222295bf0180888888a6a7c2022222229a9f02100100118888888a623c622222222949f8888888a623c22222222988f80888888a6a7c4c222222222949f018888888a623e22222222949f8888888a623c062222222988f88880888a6a7c62222222988f08888888a623c062222222988f488888888a527c22222222988f120100, by decide +kernel⟩
private def leaf39 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,0,2,1,2,0,1,3,2] c ≠ 0} := ⟨0x44862222222988f28888888a623c22222222988f18888888a623e2222222988f8888888a623e20222222296af100188888888a527c062222222988f188888888a527e2222222988f088888888a527c8222222222949f88888888a527c40044ca022222229a9f18888888a623c222222222949f018888888a623e22222222949f8888888a623c04a2222222988f8888888a623da202222229a9f1888088888a5abc0400462222222988f188888888a527e2222222988f088888888a527e2222222988f088888888a527e2222222988f10018888888a623c62222222988f8888888a623c4a0202222229caf018888888a623c0c22222222988f8888888a623c62222222988f8888888a623e2222222988f800888888a72be222222a27f18888888a623c040062222222988f808888888a5abe2222222988f10028888888a623c602222222296af8888888a623c22222222988f10018888888a623e2222222988f8888888a623c62222222988f800888888a72bc062222222988f08888888a623c062222222988f2048888888a623c4602222222296af8888888a623e2222222988f018888888a623e02222222296af8888888a623c062222222988f1808888808a72be0222220229cafc808888808a56fc04a0222220229caf018888888a623c22222222988f02100100, by decide +kernel⟩
private def leaf40 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,0,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf41 : {c : ℕ // tree 15 765 4 [0,1,2,0,1,0,2,1,2,0,2] c ≠ 0} := ⟨0x1121908888ca4a3e2222232928f0188888ca4a3c6222232928f1888888ca4a3c06222232928f980888ca4a3e2222232928f10011908888ca4a3c6222232928f888888ca4a3c1046222232928f88888ca59fe2222232928f10020, by decide +kernel⟩
private def leaf42 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,2,0,3] c ≠ 0} := ⟨0x44486222232928f888888ca4a3c046222232928f908888ca4a3c62222232928f0388888ca59fe2222232928f1001908888ca4a3ca2222232928f0188888ca4a3c6222232967f488888ca59fc6222232928f88888ca59fc46222232928f01001188888ca4a3e6202232928f888888ca4a3c40086222232928f1980888ca4a3e2222232928f0188888ca4a3e2222232928f1988888ca3e3e62222328f8f2100100, by decide +kernel⟩
private def leaf43 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf44 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf45 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,2,3,0] c ≠ 0} := ⟨0x11188888ca4a3c64222232928f888888ca4a3c06222232928f188888ca4a3c662222328f8f988888ca3e3e222232967f100201908888ca4a3c6222232928f301188888ca4a3e6022232928f1888888ca4a3c06222232928f2888888ca4a3c40064222232928f188888ca4a3e62222328f8f988888ca3e3cc40062222232928f88888ca59fd006222232967f888888ca4a3c04662222328f8f188888ca4a3e62222328f8f01988808ca4a3e06220232949f988808ca4a3c066220232928f988808ca4a3ca22220232949f100210010, by decide +kernel⟩
private def leaf46 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,2,3,1] c ≠ 0} := ⟨0x446222232928f188888ca59fc4222232988f1288888ca59fc06222232967f0188888ca4a3e222232967f88888ca59fe222232967f1188888ca4a3c040086222232928f88888ca59fc6222232967f180888ca623c6222232967f088888ca59fc06222232928f88888ca59fc46222232928f010031188888ca4a3c846222232928f88888ca59fe222232967f100188888ca4a3e222232967f188888ca4a3e222232967f1188888ca4a3e06222232919f21001001188888ca59fc6222232967f108888ca623c6222232967f088888ca59fc06222232928f2188888ca4a3e222232967f88888ca59fc46222232928f0100188888ca4a3c6222232967f6128188088ca527c06222232967f0188888ca4a3ca222232967f100188888ca4a3e222232967f188888ca59fc6222232928f0120100, by decide +kernel⟩
private def leaf47 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,2,3,2] c ≠ 0} := ⟨0x1211908888ca4a3c6222232928f888888ca4a3c104a4222232928f908888ca4a3e4222232928f808888ca623c64222232928f01001188888ca4a3e222232967f888888ca4a3c40064222232928f188888ca4a3e2222232928f0188888ca4a3c6222232967f20188888ca4a3e222232967f1988888ca3e3e62222328f8f2100100, by decide +kernel⟩
private def leaf48 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf49 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf50 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,0,1] c ≠ 0} := ⟨0x111288888ca59fe2222232928f011388888ca59fd20222232949f088888ca59fc6222232967f0888888ca4a3c0a2222232928f1888888ca4a3c0c064222232928f188888ca4a3e2222232928f01188888ca4a3c862222232928f0188888ca4a3e222232967f888888ca4a3cc662222328f8f010011908888ca4a3c6222232928f888888ca4a3c06222232928f1988808ca4a3e2222232928f02100, by decide +kernel⟩
private def leaf51 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,0,2] c ≠ 0} := ⟨0x11211980888ca4a3e6022232928f4900888ca527c26022232928f1980888ca4a3c26022232928f980888ca4a3d62022232919f980888ca4a3c66022232928f01001180888ca623c544022232949f4180888ca527c0906022232949f1180888ca527d42022232949f100980888ca4a3c66022232928f980888ca4a3d62022232919f980888ca4a3c48040066022232928f180888ca623e6022232928f1980888ca4a3c080c66022232928f980888ca4a3e2022232988f0980888ca4a3c66022232928f0100141980888ca4a3c6022232988f980888ca4a3c66022232928f0980888ca4a3c04a6022232928f980888ca4a3d62022232919f980888ca4a3c66022232928f010011980888ca4a3c6022232988f980888ca4a3c66022232928f0980888ca4a3c26022232928f1980888ca4a3e6022232928f880888ca623c26022232928f1201001980888ca4a3c564022232919f980888ca4a3c66022232928f0980888ca4a3c066022232928f24180888ca527c26022232928f1980888ca4a3c0a6022232928f5880888ca467e6022232928f1980888ca4a3c04008462022232949f15800888ca527d22022232949f02880888ca623c522022232949f04880888ca527c62022232949f5880888ca467c4026022232928f1980888ca4a3e6022232928f2100100, by decide +kernel⟩
private def leaf52 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,0,3] c ≠ 0} := ⟨0x1112188888ca4a3e2222232928f011908888ca4a3ca4222232928f1908888ca4a3c24222232928f0988888ca3e3c62222232928f0188888ca4a3e222232967f888888ca4a3c40064222232928f24188888ca4a3e222232967f88888ca59fc46222232928f0100188888ca4a3c6222232967f888888ca4a3c046222232928f988088ca4a3e2222232928f10020, by decide +kernel⟩
private def leaf53 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,1,3,1,0] c ≠ 0} := ⟨0x11188888ca4a3c444222232988f108888ca623d04222232949f088888ca59fc6222232967f0188888ca4a3e222232967f88888ca59fe222232967f1188888ca4a3c04006222232928f188888ca4a3c4c0a222232967f1180888ca623e222232967f188888ca59fc2222232967f0188888ca59fe222232967f188888ca4a3c2222232967f1188888ca4a3c04004844222232988f88888ca59fc6222232967f088888ca59fc06222232928f188888ca4a3c6222232928f88888ca59fe222232967f1188888ca4a3c040054446202232949f188088ca623c6202232988f1188088ca527c46202232949f100124188088ca527c46202232949f5088088ca527c400446202232988f14188088ca527c6202232988f0188088ca623d06202232949f035088088ca527c6202232988f120100188888ca4a3c86222232967f88888ca59fd02222232949f088888ca59fc46222232928f0100188888ca59fc44222232988f88888ca59fc6222232967f0188888ca4a3c0a222232967f140188888ca4a3e222232967f15180888ca467e222232967f0388888ca59fc46222232928f0100188888ca4a3c6222232967f188888ca4a3e222232967f5088888ca467cc46222232928f010012010, by decide +kernel⟩
private def leaf54 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf55 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,1,2] c ≠ 0} := ⟨0x44846222232967f108888ca623e222232967f088888ca59fc6222232967f0188888ca4a3e222232967f88888ca59fe222232967f1188888ca4a3c04006222232928f31188888ca4a3c6222232928f88888ca59fc4006222232928f88888ca59fc46022232988f88888ca59fc6222232967f088888ca59fc06222232967f88888ca59fc6222232928f088888ca59fc46222232928f1188888ca467c840040046222232967f1388888ca59fc6222232967f0188888ca4a3c106222232928f188888ca4a3e222232967f88888ca59fc46222232928f010021188888ca4a3e222232967f188888ca59fe222232967f188888ca4a3c2222232967f120100188888ca59fc44222232988f88888ca59fc6222232967f088888ca59fc2222232967f88888ca59fc6222232967f1188888ca467e222232967f1002188888ca4a3e222232967f88888ca59fc46222232928f0100188888ca4a3c6222232967f201188888ca4a3e222232967f88888ca59fc46222232919f88888ca59fc402222232967f111188888ca467e222232967f88888ca59fc2222232967f11888884a623e222232967f02100100, by decide +kernel⟩
private def leaf56 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf57 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,2,0] c ≠ 0} := ⟨0x11188888ca4a3c64222232928f30188888ca4a3e62222328f8f1988888ca3e3e62222328f8f88888ca59fc400a6022232928f888888ca4a3c40064222232928f188888ca4a3e2222232928f01188888ca4a3e62222328f8f1888888ca4a3c0806222232967f15808888ca467e222232967f188888ca59fc100a222232967f1888888ca4a3c22222232928f88888ca59fc562022232919f88888ca59fc22222232928f100188888ca4a3c6222232967f888888ca4a3c04662222328f8f188888ca4a3e62222328f8f01988880ca4a3d46222032919f988880ca4a3c066222032928f988880ca4a3c962222032919f100210010, by decide +kernel⟩
private def leaf58 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,2,1] c ≠ 0} := ⟨0x131908888ca4a3c44222232988f2908888ca4a3c24222232928f1908888ca4a3c24222232928f908888ca4a3c60222232949f908888ca4a3c64222232928f0100121908888ca4a3c4222232988f908888ca4a3c64222232928f0908888ca4a3c24222232928f1808888ca623e4222232928f908888ca4a3c24222232928f1908888ca4a3c64222232919f210010011908888ca4a3c44222232988f2908888ca4a3c24222232928f1908888ca4a3c0a4222232928f4808888ca527e4222232928f1908888ca4a3c040064222232928f108888ca623e4222232928f1908888ca4a3c24222232928f01908888ca4a3e4222232928f25808888ca467e4222232928f1908888ca4a3c040064222232928f1808888ca623e4222232928f02908888ca4a3c64222232928f0908888ca4a3c24222232928f120100, by decide +kernel⟩
private def leaf59 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf60 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,2,1,3,2,3] c ≠ 0} := ⟨0x112141108888ca623e222232967f188888ca59fc06222232928f02188888ca4a3c6222232928f88888ca59fe222232967f1188888ca4a3c04006222232928f188888ca59fe2222232928f01188888ca4a3e6202232928f888888ca4a3c40064222232928f188888ca4a3c806222232928f1980888ca4a3e2222232928f01888888ca4a3e222232967f988888ca3e3c262222328f8f1988888ca3e3e62222328f8f2100100, by decide +kernel⟩
private def leaf61 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf62 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf63 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf64 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,0,1] c ≠ 0} := ⟨0x11128c88ca51bc8232232928f0188c88ca41fe232232907f088c88ca41fe232232907f180c88ca4a3c6232232907f8c88ca51bc0c400632232946f88c88ca41fe232232907f0188c88ca41fe232232907f88c88ca41fe232232907f318c88ca51be232230967f210010011308c08ca4a3c46230232928f288c08ca4a3c06230232928f388c08ca3e3c4ce2302328f8f88c08ca59fc4008e030232928f188c08ca59fe230232967f4088c08ca527c2230232967f14010051188c08ca4a3ce2302328f8f1288c08ca4a3ce230232967f100288c08ca4a3c86230232928f1002100, by decide +kernel⟩
private def leaf65 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,0,2] c ≠ 0} := ⟨0x4c444a032232967f80c88ca59fc84032232949f80c88ca59fc40046032232928f1180c88ca4a3e032232967f80c88ca59fc2032232967f180c88ca4a3c40086032232928f11180c88ca4a3e032232967f80c88ca59fc06032232928f80c88ca59fc40046032232928f180c88ca4a3c806032232928f180c88ca4a3c4004c032232928f180c88ca4a3ca032232928f012280c88ca4a3ce0322328f8f80c88ca59fe032232967f1380c88ca3e3c040044c032232928f180c88ca4a3ca032232928f0380888ca4a3c4ca032232928f0180c88ca4a3ce0322328f8f12010011280c88ca59fe032232967f2200c88ca527e032232967f100180c88ca59fe032232967f1280c88ca4a3c0a032232928f01280c88ca4a3ca032232967f0280c88ca4a3c4a032232928f2280488ca527c6032232967f80c88ca59fc2032232967f1002280c88ca4a3e032232967f80c88ca59fc4a032232928f010021300c88ca4a3c6032232928f280c88ca4a3e032232967f380c88ca3e3c400e0322328f8f1180c88ca4a3ca032232928f011380c88ca3e3ce0322328f8f80c88ca59fc0e0322328f8f2100100, by decide +kernel⟩
private def leaf66 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,0,3] c ≠ 0} := ⟨0x11128c88ca51be32232946f1208c88ca4a3c10632232946f8c88ca51bcc0632232946f8c88ca51bc232232946f8c88ca51bc48232232928f0100188c88ca41fe232232907f018c88ca51bc632232946f88c88ca41fc0a232232907f088c88ca41fc6232232907f288488ca4a3c6232232907f8c88ca51bc2232232907f10020, by decide +kernel⟩
private def leaf67 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,1,0] c ≠ 0} := ⟨0x11128c88ca51bc8232232928f0188c88ca41fe232232907f088c88ca41fe232232907f1302380c88ca3e3c6232232907f8c88ca51bc2232232907f10041112108488ca623e212232967f0188488ca59fc6212232928f088488ca59fc46212232928f88488ca59fc806212232928f188488ca4a3c400e2122328f8f12288488ca4a3c04a212232928f3188488ca4a3c40044948212232919f88488ca59fc06212232967f88488ca59fc2212232967f288488ca4a3c086212232928f88488ca59fc4a212232928f010018c88ca51bc632232946f88c88ca41fc2232232907f8c88ca51bce0322328f8f88c88ca41fc402232232907f12010, by decide +kernel⟩
private def leaf68 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf69 : {c : ℕ // tree 15 765 5 [0,1,2,0,1,0,2,3,1,2] c ≠ 0} := ⟨0x112188c88ca41fe232232907f0388c88ca41fce0322328f8f188c88ca41fe32232946f088c88ca41fe32232946f1288c88ca3e3c04004632232946f18c88ca51be232232907f088c88ca41fe232232907f02188c88ca41fce2222328f8f188c88ca41fe32232946f088c88ca41fc400632232946f8c88ca51be32232946f1288c88ca3e3c2232232907f088c88ca41fc632232946f8c88ca51bc4a2322328f8f02018c88ca51be32232946f288c88ca3e3c232232946f18c88ca51bce2322128f8f2100100, by decide +kernel⟩
private def leaf70 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,1,3] c ≠ 0} := ⟨0x111248c88ca51bc632232946f108c88ca4a3e32232946f10088c88ca41fc06232232907f88c88ca41fe232232907f88c88ca41fe32232946f18c88ca51bc62322328f8f2100100218c88ca51be232232907f2012180c88ca59fe032232967f0180c88ca4a3c46032232928f80c88ca59fc80c6032232928f100188c88ca41fe32232946f088c88ca41fe232232907f18c88ca51bc6230232928f18c88ca51be32232946f02100100, by decide +kernel⟩
private def leaf71 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,2,0] c ≠ 0} := ⟨0x444a32232946f208c88ca4a3c0632232946f8c88ca51bc48232232928f03018c88ca51bc88232232928f08c88ca51bc632232946f208c88ca4a3c0632232946f1208488ca623c48212232949f2208488ca527c0632232946f8c88ca51bc232232946f10021218c88ca51bc8032232988f08c88ca51be32232946f018c88ca51be32232946f1208c88ca4a3c232232946f018c88ca51be32232946f208c88ca4a3c232232946f18c88ca51bcc8230232919f18c88ca51be32232946f02100100148c88ca51be32232946f1208c88ca4a3c232232946f300c88ca4a3c4232232928f100118c88ca51be32232946f208c88ca4a3c232232946f12208c88ca4a3c0632232946f308888ca4a3e32232946f1002018c88ca51bc632232946f8c88ca51be32232946f410028c88ca51bc48232232928f08c88ca51bcc032232928f108c88ca4a3c400632232946f8c88ca51bc8232232928f018c88ca51bc848232232928f0208c88ca4a3cc2322328f8f3100118c88ca51bc4232232928f208c88ca4a3c18444232032988f108c80ca623c84232032949f0308c80ca4a3c4c232032928f01208c80ca623c48232032949f2208c80ca527c08c232032928f100210010, by decide +kernel⟩
private def leaf72 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,2,3,2,1] c ≠ 0} := ⟨0x11128c88ca51be32232946f108c88ca4a3e32232946f100138c88ca51be32232946f8c88ca51be32232946f18c88ca51bc84232232919f210010028c88ca51bc632232946f8c88ca51be32232946f108c88ca4a3c400632232946f1108488ca623e32232946f8c88ca51bc0632232946f8c88ca51bc232232946f10018c88ca51bc4232232928f20121100c88ca623c84032232949f08c88ca51be32232946f01108c88ca4a3e32232946f0108c88ca4a3e32232946f18c88ca51bcc4230232919f18c88ca51be32232946f0210010018c88ca51be32232946f8c88ca51bc48232232928f08c88ca51bcc032232928f8c88ca51be32232946f1308c88ca3e3c040048632232946f8c88ca51be32232946f1308c88ca3e3c08232232928f08c88ca51bc632232946f8c88ca51bc4c2322328f8f02018c88ca51be32232946f308c88ca3e3c232232946f18c88ca51bcc2322328f8f2100100118c88ca51be32232946f8c88ca51bc4cc2322328f8f8c88ca51bc4008c032232928f108c88ca4a3c4005444222232988f2308888ca4a3c0c222232928f1308888ca4a3c048222232988f308888ca4a3c80c222232928f308888ca4a3c400632232946f8c88ca51bc4c232232946f018c88ca51be32232946f8c88ca51bcc2322328f8f8c88ca51bc40232232946f18c88ca51bc8232232928f0120100, by decide +kernel⟩
private def leaf73 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf74 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf75 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf76 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf77 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf78 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,0,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf79 : {c : ℕ // tree 15 765 13 [0,1,2,0,1,0,3,0,1,0,2,0] c ≠ 0} := ⟨0x11440c09ca4a3c5030272967f40c09ca59fc11030272928f440c09ca4a3c09030272967f440c09ca4a3c5030272967f40c09ca59fc04449010302329a9f4040c08ca6a7d010302329a9f84040c08ca5abc4005010302329a9f4040c08ca6a7c5010302329a9f80040c08ca72bd010302329a9f1004040c08ca6a7e10103023296af4040c08ca6a7c401010302329a9f4040c08ca6a7c5010302329a9f2180040c08ca72bc1010302329a9f01384040c08ca5abd010302329a9f100214040c08ca6a7d010302329a9f4040c08ca6a7ce10103023296af10014040c08ca6a7d010302329a9f1140c08ca89fe0010302329caf2540c08ca89fd030232a27f140c08ca89fe020010302329acf210010080040c08ca72be0010302329caf1004040c08ca6a7c1010302329a9f1004210010, by decide +kernel⟩
private def leaf80 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,3,0,1,0,2,1] c ≠ 0} := ⟨0x11440c09ca4a3c5030272967f40c09ca59fd030272967f40c09ca59fd030272967f1440c09ca4a3d030272967f2100100440c09ca4a3d1030272928f0140c09ca59fd030272967f40c09ca59fd030272967f400c09ca623c400491030272928f440c09ca4a3d030272967f40c09ca59fc51030272928fc09ca797c5030272967f40c09ca59fc0840040045030272967f440c09ca4a3c9030272967f440809ca623c400d1030272928f100, by decide +kernel⟩
private def leaf81 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf82 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,3,0,1,0,2,3,0] c ≠ 0} := ⟨0x450030272988f1400c09ca623d0030272988f400c09ca623f02729e5fc09ca797c710003027293af0100400c09ca623d0030272988f1400c09ca623d10030272949f014400c09ca527c080c50030272988f400c09ca623c4910030272949f014400c09ca527d0030272988f400c09ca623c40110030272949f2400c09ca623d0030272988f14400c09ca527f02729e5f1400c09ca623d0030272988f021001001400c09ca623c50030272988f4400c09ca527c10030272988f400c09ca623c10030272988f1400c09ca623d0030272988f400c09ca623f02729e5f31c4000c09ca4ebc0400510030272949f5210010, by decide +kernel⟩
private def leaf83 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,3,0,1,0,2,3,1] c ≠ 0} := ⟨0x11400c09ca623c50030272988f400c09ca623d0030272988fc09ca797f02729e5f1c4000c09ca4ebc0400910030272949f400c09ca623c50030272988f4400c09ca527c10030272988f100121400c09ca623d10030272949f03400c09ca623c050030272988f214400c09ca527d0030272988f400c09ca623c40110030272949f400c09ca623c702729e5f400c09ca623c701003027293af020400c09ca623d0030272988f14400c09ca527e10003027296af210010011400c09ca623c50030272988f4400c09ca527c110030272949f2400c09ca623d100102729a9f10041400c09ca623d0030272988f14400c09ca527cf02729e5f100400c09ca623cb02729e5fc09ca797c710003027293af0100400c09ca623d0030272988f1400c09ca623d10030272949f0120100, by decide +kernel⟩
private def leaf84 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,3,0,1,0,2,3,2] c ≠ 0} := ⟨0x48450030272988f134400c09ca527c10030272988f400c09ca623c10030272988f12400c09ca623d0030272988fc09ca797f02729e5f1c4000c09ca4ebc0400510030272949f400c09ca623c50030272988f4400c09ca527c10030272988f1001400c09ca623c50030272988f304400c09ca527d0030272988f0400c09ca623c50030272988f400c09ca623c510030272949f400c09ca623f02729e5f10020400c09ca623d0030272988f1400c09ca623d10030272949f014400c09ca527f02729e5f1c0000c09ca5abd000302729a9f02100100, by decide +kernel⟩
private def leaf85 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf86 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,0,3] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf87 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf88 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,3,0,1,2] c ≠ 0} := ⟨0x11c89ca497d032272907fc89ca497f2272925fc89ca497d058030272928fc89ca497c840040072272925f211c89ca497f2272925f640889ca3e3c32272925fc89ca497c40072272925fc89ca497f2272925f140489ca59ff2272925fc89ca497c4032272925f0c89ca497c72272925fc89ca497c5022272967fc89ca497f2272925f10020c89ca497cc5c48032270988f4200c89c2527c8032270988f01240c89c24a3c9032270928f02100100, by decide +kernel⟩
private def leaf89 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,3,0,1,3] c ≠ 0} := ⟨0x11c89ca497c5032272907fc89ca497f2272925fc89ca497f2272925f140c81ca59ff2272925f21001002c89ca497c72272925f40c89ca41fc0472272925fc89ca497d90122728f8f0c89ca497f2272925f10040c89ca41ff2272925f140c89ca41ff2272925f03100, by decide +kernel⟩
private def leaf90 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,3,0,2] c ≠ 0} := ⟨0x44872272925fc89ca497c58022272928fc89ca497f2272925f100c89ca497f2272925fc89ca497f2272925f1600c89ca3e3f2272925f2100100c89ca497f2272925f1c89ca497f2272925fc89ca497f2272925fc89ca497c580322728f8fc89ca497c8400400472272925fc89ca497d8012272928f0c89ca497f2272925f1001c89ca497f2272925fc89ca497c580322728f8fc89ca497f2272925f100203c89ca497f2272925f11c89ca497f2272925f600c09ca4a3c32272925f210010011c89ca497c72272925f40c89ca41fc1032272907f40c89ca41fc072272925fc89ca497f2272925fc89ca497d032272907f1001240c89ca41fd032272907fc89ca497f2272925f140c898a59ff2272925f210010011600889ca4a3c5022272967f240889ca4a3c1022272967f240889ca4a3c4d1022272928f40889ca59fc400951022272928f100c89ca497c4d032272907f0c89ca497c40072272925fc89ca497f2272925f1240489ca4a3f2272925fc89ca497c401032272907f02c89ca497f2272925f11240c88ca4a3d032232967f40c88ca59fc4d032232967f40c88ca59fc401832272925f2100100, by decide +kernel⟩
private def leaf91 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,0,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf92 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,3,1,0] c ≠ 0} := ⟨0x131218489ca51be12272946f1508489ca3e3e12272946f8489ca51bc40212272946f8489ca51bd0212272928f10018489ca51bc90212272928f08489ca51bc612272946f408489ca4a3c0612272946f018489ca51bd4012272928f2031108489ca4a3e12272946f0508489ca3e3e12272946f1508489ca3e3e12272946f2100100148489ca41fc612272946f8489ca51bd212272907f01248489ca41fc04612272946f48089ca59fd212272907f0348489ca41fc401212272907f248489ca41fe12272946f1548488ca3e3e12272946f21001001128489ca51bd212272907f0148489ca41fd212272907f048489ca41fc612272946f40489ca59fc81212272907f48489ca41fc400612272946f8489ca51bd212272907f0148489ca41fd212272907f48489ca41fd212272907f3148489c859fe12272946f210010012010, by decide +kernel⟩
private def leaf93 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf94 : {c : ℕ // tree 15 765 8 [0,1,2,0,1,0,3,1,2] c ≠ 0} := ⟨0x4485212272907f48489ca41fc0612272946f18489ca51bd0212272928f02500489ca4a3e12272946f408489ca4a3c400c4612272946f8489ca51bd0212272928f08489ca51bc44212272928f408489ca4a3c142122728f8f8489ca51bc480400612272946f8489ca51bc5012272928f18489ca51bc080612272946f8489ca51bcc05212272907f48489ca41fc1212272907f48489ca41fc552102728f8f8489ca51bc8400400444a12272946f48489ca41fc05212272907f48489ca41fc1212272907f18489ca51bd012272967f2048489ca41fd212272907f1002118489ca51bc5202272928f513148089ca4a3d202272967f10048489ca41fc0612272946f8489ca51bd212272907f0148489ca41fd212272907f048489ca41fc40044a12272946f48489ca41fc05212272907f48489ca41fc1212272907f248489ca41fd212272907f10018489ca51be12272946f48489ca41fc05212272907f48489ca41fc552022728f8f8489ca51be12272946f1002015084894a4a3c45212252928f4484894a4a3c085212252928f14484894a4a3c15012252928f1484894a4a3d1212252928f100121484894a59fd212252967f0484894a59fcc5212252967f4084894a623c05212252967f04484894a4a3c051212252928f214484894a4a3c0c0594212252928f11484894a4a3d1212252928f02100100, by decide +kernel⟩
private def leaf95 : {c : ℕ // tree 15 765 6 [0,1,2,0,1,0,3,1,3] c ≠ 0} := ⟨0x1112142408489ca4a3c1212272907f18489ca51bc0612272946f40489ca59fc81212272907f48489ca41fc4005212272907f18489ca51be12272946f48489ca41fc049212272907f0118489ca51bd202272967f48489ca41fc1212272907f48489ca41fc401212272907f18489ca51be12272946f48489ca41fc05212272907f2048489ca41fe12272946f1548481ca3e3e12272946f21001002112500489ca4a3d1012272928f0140489ca59fc5012272928f1440489ca4a3c1012272967f140489ca4a3d1012272928f1004500489ca4a3c45012272928f440489ca4a3c05012272967f140489ca4a3d1012272928f1002018489ca51be12272946f48489ca41fc05212272907f48489ca41fc552022728f8f8489ca51be12272946f10048489ca41fc05212272907f8489ca51bcc0612272946f8489ca51bd212272907f0148489ca41fd212272907f0118489ca51bd210272967f48489ca41fc212272946f148489ca41fd212272907f02100100, by decide +kernel⟩
private def leaf96 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,0,3,2] c ≠ 0} := ⟨0x44a322728e6f8c89ca39bc4612272946f8c89ca39bf2272925f08c89ca39bf2272925f1001c89ca497e322728e6f208c89ca39bf2272925f8c89ca39bc4630272946f108c09ca4a3c8230272928f0c89ca497c840040046322728e6f8c89ca39bd032272907f8c89ca39be322728e6f1008c89ca39bc4a322728e6f8c89ca39bd2322728d7f10011448889ca41fd222272907f138889ca51be22272946f10028889ca51bd222272907f1008c89ca39be322728e6f10013c89ca497e322728e6f148489ca41fc0a322728e6f8c89ca39bc402322728e6f1c89ca497e322728e6f148889ca41fc0806322728e6f8c89ca39bd032272907f08c89ca39bc54632072946f8c81ca51bc8232072928f0148c81ca41fd232072907f02100100, by decide +kernel⟩
private def leaf97 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf98 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf99 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,2] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf100 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,3,0] c ≠ 0} := ⟨0x11ca9ca317c52a72925f1404a9ca41fd2a72925f4a9ca497d812a728d7f10024204a9ca41fd812a728d7f4a9ca497c52a72925f0100ca9ca317c72a728c5f020ca9ca317c462a728e6fca9ca317c72a728c5f0ca9ca317c872a328e6fca9ca317c72a728c5f010031c29ca39bc4470a728e6f1c29ca39bd860a728d7f0211c29ca39bc70a728e6f1c09ca51bf0a72925f1201001c29ca497c50a72946fc29ca497c70a72925f0c29ca497c30a72925f11829ca51bf0a72925f1c29ca497c0818c44830a70967f420c29c24a3c830a70967f021c29c241fc8400400470a72925f140c29ca41ff0a72925fc29ca497d030a72907fc29ca497c70a72925f01001c29ca497cb0a72925fc29ca497d1010a72928f100c29ca497c70a72925fc29ca497f0a72925f40c29ca41ff0a72925f1c29ca497c04005030a72907f02c29ca497c5030a72907fc29ca497c30a72925f1001c29ca39bc5060a72907f1c29ca39bc470a728e6f01c29ca39bc870a32946fc29ca497c70a72925f0100210010, by decide +kernel⟩
private def leaf101 : {c : ℕ // tree 15 765 12 [0,1,2,0,1,3,1,0] c ≠ 0} := ⟨0x44492a72925f404a9ca41fc05402a72907f104a9ca41fc52a72925f4a9ca497c412a72907f4a9ca497c4804012a72925f104a9ca41fd412a728d7f4a9ca497c52a72925f01001104a9ca41fc9012a72907f0504a9ca35fc4412a72907f4a9ca497d412a728d7f504a9ca35fd2a72925f14a9ca497c04004c092a72925f1504a9ca35fd2a72925f14a9ca497c1012a72907f014a9ca497d410a72907f4a9ca497c0412a72907f1404a9ca41fc040052a728e6f1114a9ca39bd442a728d7f14a9ca39bc052a728e6f114a9ca39bc052a72925f4a9ca497c52a728e6f02514a8ca35fd2a72925f114a9ca39bc04005052272907f11321489ca51bc452272946f1489ca51bc5ca000422729a9f1408001089ca6a7c052272946f1201001489ca51bc052272946f121489ca51bc52272946f11489ca51bc852272946f1c001489ca467c052272946f01489ca51bc452272946f0100111489ca51bc52272946f1489ca51bc700012272949f01489ca51bc052272946f1489ca51bc401052272907f41489ca41fc51052072967f1489ca51bc052272946f141489ca41fc04010452272946f1489ca51bc52272946f140489ca59fc08052272946f141489ca41fc52272946f11489ca51bc1052272907f0341489ca41fc5052272907f010014a9ca39bc452a728e6f4a9ca497c52a728e6f14a9c851bcc52a72925f010012010, by decide +kernel⟩
private def leaf102 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf103 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,3,1,2] c ≠ 0} := ⟨0x1114a9ca39bc52a728e6f14a9ca497d2a72925f2014a9ca39bd450a728d7f14a9ca39bc452a728e6f01001114a9ca39bc904442a72907f110a9ca41fc442a72907f10a9ca51bc48040052a728e6f02114a9ca497d2a72925f14a9ca39bc052a728e6f111489ca41fc52272946f11489ca41fc52272946f101489ca4a3c40052a728e6f120100114a9ca39bd2a72925f104a9ca41fc452a728e6f014a9ca39bc052a728e6f1510a9ca35fc52a728e6f114a9ca39bc0815052a52907f1414a94a41fc85052a52907f0301504a94a41fc452a52907f2100100, by decide +kernel⟩
private def leaf104 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf105 : {c : ℕ // tree 15 765 7 [0,1,2,0,1,3,2,0] c ≠ 0} := ⟨0x4448432872907f20ca1ca41fc04c22872907f10ca1ca41fc4832872907f0301314a1ca35fc8852872907f01ca1ca39bc4728728e6f021ca1ca39bcc708728d7f1ca1ca39bc4728728e6f01001ca1ca39bc44862872907f218a1ca51bc462872946fa018a1ca3e3c04862872907f0218a1ca41fc0728728e6f11ca1ca39bc0810728728e6f11ca1ca497cc328728d7fca1ca497c72872925f020ca1ca41fc0728728e6f210010, by decide +kernel⟩
private def leaf106 : {c : ℕ // tree 15 765 9 [0,1,2,0,1,3,2,1] c ≠ 0} := ⟨0x44c8462872907f1118a1ca41fc462872907f18a1ca51bc462872946f1118a14a59fc62872946f018a1ca51bc62872946f018a1ca51bc4462872907f01001308a1ca41fc862872907f318a1ca35fc462872907f1201001308a1ca41fcc628728d7f118a1ca41fc4c628728d7f020218a1ca41fc462872946f18a1ca51bc48862872907f01218a1ca41fc0862872907f0131821ca41fcc628728d7f30118a1ca41fc4c628728d7f218a1ca41fc84004004728728e6f1ca1ca39bc728728e6f1ca1ca39bc4728728d7f100121ca1ca497c4728728d7f1ca1ca39bc32872925f111ca1ca35ff2872925f1ca1ca497c08058472862907f11ca18a41fc72862946f11ca18a41fc4032872925f1ca1ca497f2872925f210010011ca1ca497c4432872907fca1ca497c0c528728d7f1ca1ca39bc4728728e6f01ca1ca39bc0728728e6f1218a1ca41fc728728e6f1301ca1ca39bc84728728d7f100131c81ca35fc472072907f21c81ca41fc0728728e6f120100, by decide +kernel⟩
private def leaf107 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf108 : {c : ℕ // tree 15 765 5 [0,1,2,0,1,3,2,3] c ≠ 0} := ⟨0x448504452872907f214a1ca41fc08728728e6f01ca1ca39bc4728728e6f1ca1ca39bc728728e6f11ca1ca35fc400472872925f1ca1ca39bc728728e6f01ca1ca39bcc720728d7f1ca1ca39bc48040072872925f11ca1ca39bf2872925f0314a1ca35fc728728e6f11ca1ca39bc080728728e6f1218a1ca41fc728728e6f11ca1ca39bc0728728e6f0131c21ca35fc470872907f21c21ca41fc0728728e6f130ca1ca35fc728728e6f2100100, by decide +kernel⟩
private def leaf109 : {c : ℕ // tree 15 765 1 [0,1,2,0,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf110 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf111 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf112 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf113 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf114 : {c : ℕ // tree 15 765 11 [0,1,2,0,2,1,0,1,2] c ≠ 0} := ⟨0x1121c8088ce41fe222233907f048888ce41fe222233907f1c0888ce41fc1222233907fc8888ce35fc7220233907f8888ce51bc1222233907f1001188888ce41ff022233907f48888ce41fc085222233907f88888ce41fd04006222233907f1188088ce59fca202233967f1888088ce4a3c22202233928f0888088ce4a3c6202233967f088888ce41fc2222233907f88888ce41fc622233946f8888ce51be2022233928f100288888ce41fe22233946f100121888888cc4a3e2222233128f01128880888cc527e2022233188f018880888cc527e2022233188f880888cc623c622022233149f20880888cc623c400862022233188f8880888cc527c8222022233149f880888cc623e200222331a9f1880888cc623c040062022233188f38880888cc527c0462022233188f8880888cc527e22022233149f0218880888cc527c062022233188f18880888cc527e2022233188f08880888cc527e2022233188f05128080888cc5abe020222331a9f18080888cc6a7e020222331a9fa8080888cc4ebc400822022233188f10011880888cc623c622022233149f880888cc623c22022233188f8080888cc6a7c4c222022233149f01880888cc623d22022233188f018880888cc527e2022233188f01880888cc623e22022233149f8880888cc527c22022233188f1201001888888cc4a3e222233167f88888cc59fc62222233128f020888888cc4a3e2222233128f88888cc59fc6222233167f8808888cc527c06222233167f01001620188888ce41fe222233907f8888ce51be222233907f8888ce51bc400c6222233907f0100, by decide +kernel⟩
private def leaf115 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,1,0,1,3] c ≠ 0} := ⟨0x1112c0888ce41fd222233907f0148888ce41fe222233907f1c8088ce41fc1222233907fc8888ce35fc7222033907f2088888ce41fc4009222233907f1c8888ce35ff2222338d7fc8888ce35fe22233946f100148888ce41fe222233907fc0888ce41fc4005222233907f18888ce51be22233946f1848088ce4a3c222233946f48888ce41fe22233946f10048888ce41fd222233907f18888ce51be22233946f840888ce4a3c400805222233907f8888ce51be22233946f1840888ce4a3c1222233907f0148888ce41fe22233946f12808888ce4a3c0622233946f8888ce51be1220233928f10048888ce41fca22233946f100348888ce41fc622233946f48888ce41fd222233907f8888ce51bc4005222233907f0100, by decide +kernel⟩
private def leaf116 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,0,2,0] c ≠ 0} := ⟨0x444a222233907f8888ce51bc8222233928f8888ce51bc4006222233907f88888ce41fc4a202233928f288088ce4a3ca202233928f88088ce59fc480402222233907f0188888ce41fca22233946fa08888ce3e3e22233946f10088888ce41fc6222233907f88888ce41fc622233946f80888ce59fc222233946f100288888ce41fc622233946f8888ce51bc6a2202338f8f08888ce51bc2222233907f1002188888ce41fca222233907f18888ce51bea0222338f8f8888ce51bc402222233907f88888ce41fc6222233907f8888ce51bc222233946f100188888ce41fe222233907f8888ce51be22233946f188888ce41fe22233946f08888ce51bc4006222233907f88888ce41fe222233907f18888ce51be22233946f188888ca59fc080c40046222233907f88888ce41fca82222338f8f8888ce51bc402222233907f210010, by decide +kernel⟩
private def leaf117 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,2,1] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf118 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf119 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,0,2,3,0] c ≠ 0} := ⟨0x46222233907f18888ce51be22233946f1a88088ce3e3c2222233907f088888ce41fe222233907f18888ce51bea0222338f8f8888ce51bc40080c4622233946f808888ce4a3e22233946f08888ce51bc4a82222338f8f011208808ce623c68220233928fa08808ce4a3c28220233928fa08808ce4a3c28220233928fa08808ce4a3c60220233949f1a08808ce4a3e8220233928f01201001208888ce4a3e0222233928f8888ce51bc0a22233946f100188888ce41fe222233907f8888ce51be82222338f8f310088888ce41fc6222233907f010, by decide +kernel⟩
private def leaf120 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,1,0,2,3,1] c ≠ 0} := ⟨0x44492022233967f180888ce59fc28022233928f01280888ce4a3e2022233928f1a80088ce4a3c0a022233928fa80888ce3e3e2022233928f10021280888ce4a3e2022233928f20121a00888ce4a3e8022233928f0a00888ce4a3e8022233928f01a80888ce3e3e022233967f1a80888ce3e3c2022233967f0280888ce4a3e2022233928f180888ce59fc04004862022233928f880888ce4a3c0c6022233967f1880888ce4a3e022233967f080888ce59fc806022233967f800888ce623cc062022233928f80888ce59fc6022233967f1880888ce467e022233967f10080888ce59fc22022233928f10011280888ce4a3e2022233928fa00888ce4a3c084a022233928fa80888ce3e3e2022233928f100180888ce59fc6a0222338f8f80888ce59fc22022233928fa00888ce4a3c0a022233928f1a80888ce3e3e022233967f1a80888ce3e3c080a022233928f880888ce4a3c6022233967f010011280888ce4a3c6a0222338f8f80888ce59fc6a0222338f8f0a80888ce3e3c0a022233928f880888ce4a3c4c0a8022233928f880888ce4a3c401046022233967f80888ce59fea0222338f8f0880888ce4a3c6022233967f0280888ce4a3ca2022233928f1001280888ce4a3e2022233928fa00888ce4a3c06022233967f80888ce59fe2022233928f01880888ce4a3ea0222338f8f0120100, by decide +kernel⟩
private def leaf121 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,1,0,2,3,2] c ≠ 0} := ⟨0x121188888ce41fe222233907f8888ce51bc8222233928f8888ce51bc402222233907f188888ce41fd44a202233928f88088ce59fc4c2202233967f08888ce51bc4006222233907f88888ce41fc88222233928f8888ce51bc402222233907f18888ce51be22233946f18888ce51be222033967f8888ce51bc40082222233907f100, by decide +kernel⟩
private def leaf122 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf123 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,0,3,0] c ≠ 0} := ⟨0x48485222233907f8888ce51bd222233907f8888ce51bc401222233907f48888ce41fc49022233928f8888ce51be22233946f10048888ce41fc05222233907f48888ce41fc4982222338f8f48888ce41fe22233946f10015248808ce4a3c4d8220233928f0448808ce4a3c9220233928f120100148888ce41fd222233907f248888ce51bc4009222233907f100148888ce41fc5222233907f8888ce51bd222233907f8888ce51bc4009222233907f1440888ce4a3e22233946f8888ce51bc401222233907f048888ce41fc5222233907f148888ce41fd222233907f8888ce51bc1222233907f18888ce51be22233946f148888c659fc08222233946f100148888ce41fd222233907f18888ce51be22233946f0210010, by decide +kernel⟩
private def leaf124 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,1,0,3,1] c ≠ 0} := ⟨0x45222233907f1c8088ce41fe222233907fc8888ce35fe22233946f100248888ce41ff2222338d7f1c8888ce35fe22233946f0c8888ce35fc4006222233907fc0888ce41fd222233907fc8888ce35fe22233946f100148888ce41fc872222338d7f018888ce51bc522222338f8f8888ce51bc2222233907f288888ce41fe22233946f100c8888ce35fc532222138f8f2c88884e3e3c7222213907f020c8888ce35fc4004c7022233907fc0888ce41fc9022233928fc0888ce41ff022233907f10011c0888ce41ff022233907f640888ce3e3c3022233907f12680888ce3e3c07022233907f01c0888ce41fd2022233928fc0888ce41fc0b022233907f1001c0888ce41ff022233907f440888ce4a3f022233907fc0888ce41fc403022233907f1c0888ce41fda0222338f8fc0888ce41ff022233907f100120100, by decide +kernel⟩
private def leaf125 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,1,0,3,2] c ≠ 0} := ⟨0x11248888ce41fe222233907f1c0888ce41fc1222233907fc8888ce35fc72222338d7f8888ce51bc32222338d7f10011c8088ce41fc4d2202233928fc8088ce41ff202233907f1002c8088ce41fc5b0022338f8fc8088ce41ff202233907f1001248088ce4a3d1202233928f20c8088ce41ff202233907f1001c8088ce41ff202233907f648088ce3e3f202233907fc8088ce41fc400486202233967f488088ce4a3d8202233928f0c8088ce41fc532022338f8f20c8088ce41fc40053202233907f1c8088ce41fda2022338f8f2c8088ce41fc403202233907f1001388888ce41fe222233907f1680888ce3e3e22233946f8888ce51bc400a222233907f8888ce51bc40072222338d7fc8888ce35fd222233907f01c8888ce35ff2222338d7f1c8880ce41fc081222233907f88888ce41fc72222338d7f0100, by decide +kernel⟩
private def leaf126 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf127 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf128 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf129 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,2,0,1] c ≠ 0} := ⟨0x11188a88e41fc6602a23907f188a88e41fc622a23907f188a88e51bc622823967f188a88e51bc08222a23946f1002908a88e41fc6222a23907f0188a88e41fe622a238d7f1988a88e35fe22a23946f0988a88e35fc4004622a23907f908a88e41fe622a238d7f988a88e35fc6622a238d7f88a88e51bc222a23946f1001188a88e41fc86622a238d7f988a88e35fc6622a238d7f88a88e51bc222a23946f1003011988a88e35fc6622a238d7f188a88e41fc2422a23907f888a88e41fc04622a23907f988a88e35fe622a238d7f01988a88e35fe622223907f1988a88e35fc2222a23907f02100, by decide +kernel⟩
private def leaf130 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,0,2] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf131 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,1,2,0,3] c ≠ 0} := ⟨0x1112980a88e41fe602a23907f1980a88e41fe2402a23928f01980a88e41fc2602a23907f980a88e41fc6602a23907f880a88e59fc2602a23907f10011980a88e41fc4e0602a23928f0980a88e41fe602a23907f0980a88e41fc6602a23907f980a88e41fc6602a23907f880a88e59fc2602a23907f10031180a88e59fc602a23967f180a88e59fc4602a23967f28100a88e527c060602a23928f0180a88e59fe0602a23928f180a88e59fc40044602a23967f8180a88e4a3c602a23967f0180a88e59fc49ca0602823949f8180a08e623c4004602a23967f180a88e59fc4ca0202a23949f0180a88e59fc4008060602a23928f8180a88e4a3c602a23967f8180a88e4a3c602a23967f1001180a88e59fe0602a23928f180a88e59fe0602a23928f180a88e59fc40060602a23928f8180a88e4a3c044602a23967f8180a88e4a3c602a23967f08180a88e4a3c60602a23928f28080a88e527c8602a23967f10021001001188a88e41fca222a23907f0188a88e41fc6622a238d7f4908a88e41fc6422a23907f908a80e59fc6422a23907f020908a88e41fc4004622a23907f988a88e35fc6622a238d7f88a88e51bc2622a238d7f10021188a88e41fe622a238d7f988a88e35fc06622a238d7f988288e41fc6622a238d7f0888a88e41fc0622a23907f988a88e35fc6222a23907f0100, by decide +kernel⟩
private def leaf132 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf133 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf134 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,1,2,3,0] c ≠ 0} := ⟨0x44622a23907f1980a88e41fe222a23907f0188a88e41fe422a23907f1888a88e41fc0804846220a23928f1888288e59fe220a23967f61880288e467c04a220a23967f01888288e59fc6220a23928f888288e59fc40046220a23928f1888288e4a3e220a23967f01888288e4a3c6220a23928f100112888288e59fd84220a23919f011888288e4a3c6220a23928f02888288e59fc048506020a23949f21808288e527c0d82020a23949f1808288e623c6020a23988f10011888288e4a3c46220a23928f888288e59fe220a23967f01888288e4a3e220a23967f100111888288e4a3c6220a23928f888288e59fc06220a23928f1888288e4a3c400c0444620a23928f1988288e41fe620a23907f0988288e41fe620a23907f0988288e41fc6620a23907f1888288e4a3c4e620a23907f0988288e41fc40044620a23928f1988288e41fe620a23907f0988288e41fe620a23907f02988288e41fc4004622a23907f908a88e41fe222a23907f0188a88e41fc6622a238d7f988a88e35fe222a23907f1988a88e35fc8222a23946f1001188a88e41fe222a23907f1988a88e35fe22a23946f0210010, by decide +kernel⟩
private def leaf135 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,1,2,3,1] c ≠ 0} := ⟨0x444904422a23928f1108a88e59fc4422a23928f108a88e59fc40044422a23928f108a88e59fc804422a23967f1008a88e623cc044422a23928f108a88e59fc04422a23928f1001908a88e41fc6402a23928f12908a88e41fc06422a23907f0908a88e41fc6022a23928f11908a88e3e3c82422a23907f10021108a88e59fc6422a23907f908a88e41fc2422a23907f201908a88e41fc6022a23928f908a88e41fc06422a23907f1908288e4a3c4a422a23907f01908a88e41fc2422a23907f0908a88e41fc400c44422a23967f1908a88e41fe422a23907f0908a88e41fe422a23907f021908a88e41fc6022a23928f11908a88e3e3e422a23907f0908a88e41fc4004422a23967f1908a88e41fe402a23967f12908a88e41fc06422a23907f0908a88e41fc2422a23907f908a88e41fc06422a23907f1808a88e4a3e422a23907f011908a88e3e3e422a03967f1908a88e41fc6422a238f8f908a88e41fc40082422a23907f10011121108a88e4a3e422a23907f01908a88e41fc6402a23928f1908a88e41fc2422a23907f0908a88e41fc86022a23928f1908a88e41fe422a23907f0908a88e41fc4004846022a23928f808a88e59fc6022a23928f808a88e59fc4006022a23928f1808a88e4a3c50046022a23928f808a88e59fc806022a23928f1808a88e4a3c400444422a23928f908a88e41fe422a23907f01908888e4a3c4a422a23907f01908a88e41fce422a23907f100908a88e41fca422a23907f1001108a88e59fc6422a23907f908a88e41fc2422a23907f908a88e41fc2422a23907f120100, by decide +kernel⟩
private def leaf136 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,2,3,2,0] c ≠ 0} := ⟨0x11188a88e41fc622a23946f180a88e59fc4a22a23946f0188a88e51bc0c0622a23907f1108a88e59fe22a23946f88a88e51bc0622a23946f188a88e41fc04622a23907f02188a88e51bc622a23907f88a88e51bc04622a23907f88a88e51bc222a23946f1001211088a88e4a3d0222a23946f1108a88e4a3c622a23946f0188a88e41fc04622a23907f612120188a08e527c622823967f188a08e59fc04622823928f188a08e59fc400622a23946f1088a88e4a3e22a23946f10020188a88e41fc622a23907f1188a88e41fc4222a23928f1188a88e41fe22a23946f0210010, by decide +kernel⟩
private def leaf137 : {c : ℕ // tree 15 765 9 [0,1,2,0,2,1,2,3,2,1] c ≠ 0} := ⟨0x11188a88e41fc84422a23928f188a88e51bc622a23907f01188a88e41fc0622a23907f1088a88e4a3c4622a23907f88a88e51bc222a23946f1004121180a88e59fc602a23967f110100a88e6a7c602a23967f180a88e59fc04602a23967f180a88e59fc04602a23967f10180a88e527c4602a23967f180a88e59fc0602a23967f1002110080a88e6a7c602a23967f180a88e59fc04602a23967f10180a88e527c48602a23967f01180a88e59fc0602a23967f0180a88e59fc4004844202a23988f180a88e59fc0602a23967f11180a88e467c4602a23967f0180a88e59fc04602a23967f180a88e59fc4602a23967f11180a88e467c4c602a23967f0180a88e59fc400804602a23928f1180a88e4a3c4602a23967f1180a88e4a3c84004004622a23907f188a88e51be22a23946f31008a88e467c622a23946f88a88e51bc0622a23946f088a88e51bc0622a23946f188888e59fc4a22a23946f013088a88e51bc0622a23907f100, by decide +kernel⟩
private def leaf138 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf139 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf140 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf141 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,1,3,0] c ≠ 0} := ⟨0x1188a8ce39bc5202a33907f88a8ce39bc622a338e6f088a8ce39bc0622a338e6f2408a8ce41fc222a338e6f188a8ce39bc080622a338e6f8a8ce497e22a338e6f188a8ce39bc222a338e6f01418828ce41fc49220a33907f58828ce35fe20a33946f100148828ce41fc620a33907f138828ce51bc1620a338d7f10088a8ce39bc0622a338e6f288a8ce39bc622a338e6f03088a8ce39bc622a338e6f88a8ce39be2a33925f188a8c651bc822a33925f100188a8ce39be2a33925f158888ce35fe2a33925f0210010, by decide +kernel⟩
private def leaf142 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,1,3,1] c ≠ 0} := ⟨0x1212118a8ce497d4402a338f8f8a8ce497c22a33925f18a8ce497c22a33925f108a8ce41fe2a33925f1008a8ce497cc62a33925f108a8ce41fe2a33925f1001108a8ce41fe2a33925f208a8ce497c4420a33967f8a8ce497c62a33925f08a8ce497c22a33925f10011108a8ce41fd1022a33907f021408a8ce41fe2a33925f1508a8ce35fe2a33925f08a8ce497c40062a33925f1508a8ce35fe2a33925f08a8ce497d022a33907f08a8ce497c594422a138f8f12508a84e41fc055022a138f8f508a84e41fd422a13907f100208a8ce497c422a33907f1408a8ce41fc0400462a33925f118a8ce497d5002a338f8f8a8ce497c22a33925f18a8ce497c1022a33907f08a8ce497e2a33925f18a8ce497d022a33907f013028a8ce497c55020a338f8f8a8ce497c62a33925f08a8ce497c22a33925f1001108a8ce41fe2a33925f408a8ce41fc05422233907f108a8ce41fc5022a33907f0408a8ce41fca2a33925f1001108a8ce41fe2a33925f408a8ce41fc0422a33907f1508a8ce35fd022a33907f508a8ce35fe2a33925f100120100, by decide +kernel⟩
private def leaf143 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,1,3,2] c ≠ 0} := ⟨0x4484422a33907f28a8ce497c422a33907f8a8ce497c40222a338e6f188a8ce39bc222a338e6f8a8ce497c4620a33907f8a8ce497c62a33925f08a8ce497c222a338e6f100131180a8ce41fc44402a33928f280a8ce51bc0602a33907f1180a8ce41fc0602a33946f180a8ce41fc80602a33907f11180a8ce3e3e02a33946f180a8ce51bc202a33946f080a8ce51bc40049202a33907f180a8ce51bd602a338d7f80a8ce51bc05602a338d7f20580a8ce35fc4004449202a33907f80a8ce51bc0602a33946f480a8ce41fc04d002a338f8f280a8ce51bc1202a33907f1480a8ce41fc1202a33907f0180a8ce51bd602a338d7f580a8ce35fc05602233907f580a8ce35fc4c1202a33907f0580a8ce35fc602a33907f12010018a8ce497c5202a33907f308a8ce497e22a338e6f188a8ce39bc222a338e6f01188a0ce41fd422833907f488a0ce41fc054622833907f1488a0ce41fc08222a338e6f100, by decide +kernel⟩
private def leaf144 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf145 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf146 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf147 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,0,1,0] c ≠ 0} := ⟨0x44490a0a33907f2828ce51bca0a33946fc42028ce3e3c40050a0a33907f42828ce41fd0a0a33907f42828ce41fca0a33946f12828ce51bc040050a0a33907f22828ce51bca0a33946f40828ce59fc400a0a33946f142828ce41fd0a0a33907f42828ce41fca0a33946f100142828ce41fc08a0a33946f142828ce41fca0a33946f042828ce41fc4004850a0a33907f2828ce51bd0a0a33907f2828ce51bc4010a0a33907f1842808ce4a3d10a0233928f2031842808ce4a3f00a0233928f051001142828ce41fd0a0a33907f2828ce51bca0a33946f40828ce59fc400a0a33946f1242828ce41fd0a0a33907f2828ce51bc40050a0a33907f042828ce41fc90a0a33907f42828ce41fc4a0a33946f42100100210, by decide +kernel⟩
private def leaf148 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf149 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,0,1,2] c ≠ 0} := ⟨0x112142828ce41fc8a0a33907f060828ce41fc8a0a33907f142828ce41fc18a0a338d7f22828ce41fd0400448a0a33907f42828ce41fd820a33907f02162828ce35fd8a0233907f162828ce35fca0a33946f042828ce41fc4005880a33907f162828ce35fc8a0a33907f042828ce41fd8a0a338d7f0611860828c64a3d1820a31928f60828c659fc18a0a31907f162828c641fd8a0a31907fc42828c63e3c4008048a0a33907f22828ce41fca0a33946f2828ce51bf0820a338f8f1003122828ce41fc8a0a33907f2100100, by decide +kernel⟩
private def leaf150 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,0,1,3] c ≠ 0} := ⟨0x111242828ce41fd880a33907f0160828ce41fc8a0a33907f142828ce41fc18a0a338d7f62820ce41fc58a0a338d7f2022828ce41fc8a0a33907f12828ce51bc8a0a33907f2100100262828ce35fc50a0a33907f62828ce35fd8a0a338d7f22828ce41fc40058a0a338d7f62828ce35fc58a0a338d7f2828ce51bc10a0a33907f10011260828ce41ff1800a338f8f0160828ce41fd820a33907f60828ce41ff0820a338f8f10060828ce41fd820a33907f160828ce41fd820a33907f40828ce59fc40080485820a33907fc20828ce3e3c1820a33907f60828ce41fc71020a338f8f060828ce41fc05820a33907f60828ce41fc5820a33907f60828ce41fd020a33967f10060828ce41fc90820a33928f60828ce41fc5820a33907f01003100, by decide +kernel⟩
private def leaf151 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,0,2,0] c ≠ 0} := ⟨0x44488a0a33907f222028ce4a3c8880a33928f222028ce4a3c880a33967f1222028ce4a3c040048a0a33907f22828ce41fc4a0a33946f202828ce4a3ca0a33946f10022828ce41fc048a0a33907f22828ce51be8820a338f8f2828ce51bc4008a0a33907f122828ce41fc8a0a33907f122828ce41fca0a33946f022828ce41fc40088a0a33907f22828ce41fc8a0a33907f12828ce51be80a0a338f8f21001002122828ce41fc88a0a33907f12828ce51be80a0a338f8f2828ce51bc4008a0a33907f2828ce51bc48a0a33907f20828ce59fc08a0a33907f10022828ce41fc48a0a33907f212828ce51bc8a0a33907f12828ce51bca0a33946f02828ce51bc4008a0a33907f12828ce51bca0a33946f22828ca59fc048a0a33907f203100122828ce41fc4a0a33946f2828ce51be88a02338f8f0122828ce41fca0a33946f0210010, by decide +kernel⟩
private def leaf152 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,0,2,1] c ≠ 0} := ⟨0x111260828ce41fd820a33907fa60028ce3e3d820a33907f1001360828ce41fc5820a33907f240828ce4a3d820a33907f10060828ce41fc9820a338f8f1820828ce4a3c81820a33907f100260828ce41fc5820a33907f60828ce41fe8820a338f8f60828ce41fc4005820a33907f60828ce41fc5020a33967f60828ce41fc1820a33907f10060828ce41fd820a33907f1460828ce41fc9820a33907f10060828ce41fd820a33907f160828ce41fe9020a338f8f2100100122828ce41fd0a0a33907f62828ce35fc0498a0a338d7f121628288e41fe18a0a238f8f08628288e3e3d8a0a23907f0112828ce51bca0a33946f822828ce3e3c104a0a33946f02042828ce41fc400458a0a338d7f162828ce35fc8a0a33907f042828ce41fd8a0a338d7f01212828ce51bca0a33946f042828ce41fc90a0233928fa42808ce3e3e10a0233928f1001342828ce41fc90a0a33907f10060828ce41fc8a0a33907f120100, by decide +kernel⟩
private def leaf153 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf154 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,2,3] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf155 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,3,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf156 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,0,3,1] c ≠ 0} := ⟨0x45880a33907f142828ce41fc8a0a33907f62828ce35fd8a0a338d7f100260828ce41fc8a0a33907f42828ce41fc40048a0a33907f42828ce41fd8a0a338d7f0160828ce41fc850a0a33907f62828ce35fd8a0a338d7f100162828ce35fc8a0a33907f2828ce51bc0498a0a138f8f628284e41fd8a0a13907f12628284e3e3c18a0a13907f0162828ce35fc810a0a33907f10011122828ce51bc9080a33928f0142828ce41fca0a33946f42828ce41fca0a33946f100342828ce41fc0484a0a33946f2828ce51bc10a0a33907f242808ce4a3ca0a33946f2828ce51bc40044a0a33946f2828ce51bc9020a33928f042828ce41fc50a0a33907f0142828ce41fca0a33946f2828ce51bc090a0a33907f100142828ce41fd0a0a33907f240828ce4a3ca0a33946f2828ce51bc400a0a33946f142828ce41fc80a0a33928f42828ce41fca0a33946f100120100, by decide +kernel⟩
private def leaf157 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,3,0,3,2] c ≠ 0} := ⟨0x4485880a33907f2260028ce4a3d880a33907f62028ce41fc401880a33907f162028ce41fc8880a33928f62028ce41fd880a33907f10011242028ce4a3c5080a33967f2242028ce4a3c1080a33967f13042028ce59fc1880a33907f62028ce41fc4011880a33907f162028ce41fc8880a33928f262028ce41fc401880a33907f62028ce41fc49080a33928f62028ce41fc8400400448a0a33907f42828ce41fd820a33907f062828ce35fc488a0a33907f62828ce35fd8a0a338d7f100142828ce41fd8a0a338d7f162828ce35fca0a33946f042828ce41fc4004c8a0a33907f22828ce41fc4a0a33946f22828ce41fca0a33946f10022828ce41fc048a0a33907f22828ce41fca0a33946f12828ce51bc1888a0833928f122820ce59fc8a0833967f2022820ce527c08a0833967f1222820ce4a3c040044a0a33946f2828ce51bc8820a33928f022828ce41fc4a0a33946f22828ce41fca0a33946f10020122828ce41fc8a0a33907f220828ce4a3ca0a33946f2828ce51bc4008a0a33907f11202828ce4a3ca0a33946f2828ce51bc08a0a33907f2100100, by decide +kernel⟩
private def leaf158 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf159 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,1,0] c ≠ 0} := ⟨0x4449482a338d7f28a8ce39bc04a2a338e6f28a8ce39bc04a2a338e6f228a8ce39bc0a2a338e6f130252828ce35fc62a33925f8a8ce497c0a2a338e6f10012112888ce41fd0a2233907f0452888ce35fcc44a2233907f2888ce51bc10a2233907f1001128a8ce39be2a33925f28a8ce39bc0a2a338e6f128a8ce39bc0a2a338e6f0128a8ce39bc8a2a338e6f1408a8ce41fc0a2a338e6f028a8ce39bc4a2a338e6f28a8ce39bca2a33146f18a8ce497c822a33925f10012010, by decide +kernel⟩
private def leaf160 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf161 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,1,2] c ≠ 0} := ⟨0x4484a2a338e6f28a8ce39bc0ca2a338e6f52828ce35fc62a33925f8a8ce497c0a2a338e6f1001128a8ce39bc8422a33907f18a8ce497c422a33907f8a8ce497c400a2a338e6f02128a8ce39bc44a2233907f12888ce41fca2233946f12888ce41fca2233946f10018a8ce497e2a33925f028a8ce39bc4005482a338d7f18a8ce497ca2a338e6f028a8ce39bca2a338e6f051508a84e41fc4a2a13907f1428a84e41fc0804a2a338e6f8a8ce497ca2a338e6f028a8ce39bc4a2a338e6f0100, by decide +kernel⟩
private def leaf162 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,3,1,3] c ≠ 0} := ⟨0x11124500a8ce41fc44402a33928f21500a8ce41fc1402a33907f01500a8ce41fd402a33907f1400a8ce4a3d402a33907f120100508a8ce35fd422a338d7f18a8ce497e2a33925f08a8ce497c40044e2a33925f8a8ce497c422a33907f8a8ce497c400422a33907f12108a8ce41fc4422a338f8f18a8ce497c822a33925f1001108a8ce41fc62a33925f510888ce3e3e2a33925f018a8ce497e2a33925f08a8ce497c4005422a338d7f18a8ce497cc22a33925f408a8ce41fc048544228338f8f508a0ce41fc1422833907f508a0ce41fd422833907f5408a0ce3e3c40062a33925f208a8ce497c422a33907f1408a8ce41fc040085402a33907f18a8ce497d022a33907f08a8ce497c422a33907f1408a8ce41fc0804422a33907f50828ce41fd022a33907f018a8ce497c422a33907f1408a8ce41fc1422a338d7f28a8ce497c4005022a33907f18a8ce497d022a33907f08a8ce497cc1022a33907f18a8ce497c85022a33907f0408a8ce41fc62a33925f408a8c659fe2a33925f018a8ce497c822a33925f1001408a8ce41fc62a33925f540888ce3e3e2a33925f018a8ce497e2a33925f02100100, by decide +kernel⟩
private def leaf163 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf164 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,3,2,0,1] c ≠ 0} := ⟨0x11320a8ce35fc4482a33907f300a8ce41fc4c02833967f300a8ce41fcc02a33907f01300a8ce41fc8104008482a33907f1220a8ce41fc0c82a338d7f320a8ce35fc4c82a338d7f20a8ce51bc0482a33907f1001320a8ce35fc482a33907f20a8ce51bcc82a338d7f1320a8ce35fc82a33946f0320a8ce35fc4004c02a33907f2120a8ce51bcc82a338d7f1320a8ce35fc82a33946f0320a8ce35fc400482a33907f172120a8ca4a3c482a32967f1120a8ca59fc0482a32967f3182020a8ca527c8082a32988f0120a8ca59fc40044402a33967f20a8ce51bc82a33946f020a8ce51bc482a33946f020310011320a8ce35fc482a33907f220a8ce41fc04c82233907f320a8ce35fcc82a338d7f01320a8ce35fc482a33907f1320a8ce35fc0882a33907f02100, by decide +kernel⟩
private def leaf165 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf166 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf167 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,2,0,2,1,0,1] c ≠ 0} := ⟨0x44882833967f1220a0ce59fc882833967fa0200a0ce527c882833967f1002220a0ce59fc4882833967fa0020a0ce527c04882833967f0220a0ce59fc80882833949f1220a0ce59fc882833967f0220a0ce59fc4004882833967f220a0ce59fe00882833949f1220a0ce59fc0882833967fa0220a0ce467c882833967f10011220a0ce59fc4882833967f80220a0ce527c0882833967f220a0ce59fc084882833967f80220a0ce527d0400882833967f121220a0ce59fe80882833919f0a0220a0ce467c882833967f01a0220a0ce467c882833967f1a0020a0ce527c080882833967f100120, by decide +kernel⟩
private def leaf168 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,2,0,2,1,0,2] c ≠ 0} := ⟨0x4484882833967f1a022080ce527c4808820339a9f30a022080ce527e80882033949f0a022080ce527e80882033949fa022080ce527c6008820339a9fa022080ce527c0680882033949f0100120220a0ce527c8882833967f0220a0ce59fc4882833967fa0020a0ce527c04882833967f0220a0ce59fcc4882833967f220a0ce59fc0882833967f100131220a0ce59fc882833967f80220a0ce527c4882833967f0220a0ce59fc08480882833949f220a0ce59fc882833967f0220a0ce59fc4882833967fa0020a0ce527c04882833967f0100, by decide +kernel⟩
private def leaf169 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,3,2,0,2,1,0,3] c ≠ 0} := ⟨0x1112220a0ce59fe00882833949f1220a0ce59fc0882833967f01120220a0ce527c882833967f220a0ce59fc0882833967f12220a0ce59fc882833967f1220a0ce59fc882833967f120020a0ce6a7c080882833967f1001220a0ce59fc0882833967f01220a0ce59fc4882833967fa0200a0ce527c08882833967f0220a0ce59fc4882833967f220a0ce59fe80082833949f220a0ce59fc4004c80882833949f1220a0ce59fc882833967f0220a0ce59fc4008484882833967fa0220a0ce467c200882833949f220a0ce59fc0480882833949f220a0ce59fc4882833967f0220a0ce59fc0480882833949f220a0ce59fc882833967f0220a0ce59fc4882833967fa0020a0ce527c04882833967f0100, by decide +kernel⟩
private def leaf170 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf171 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf172 : {c : ℕ // tree 15 765 4 [0,1,2,0,2,3,2,0,2,1,2,0,1] c ≠ 0} := ⟨0x48882833928f220a0ce59fc4882833967f301220a0ce59fc8882833928f1220a0ce59fc882833967f02100, by decide +kernel⟩
private def leaf173 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,0,2,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf174 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,0,2,1] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf175 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf176 : {c : ℕ // tree 15 765 2 [0,1,2,0,2,3,2,0,2,1,2,0,2,3,0] c ≠ 0} := ⟨0x48082833988f82020a0ce527e08082833949f10, by decide +kernel⟩
private def leaf177 : {c : ℕ // tree 15 765 4 [0,1,2,0,2,3,2,0,2,1,2,0,2,3,1] c ≠ 0} := ⟨0x112020a0ce623c48082833988f82020a0ce527c088082833988f02020a0ce623c48082833988f2020a0ce623c6000828339a9f2020a0ce623c08082833988f100, by decide +kernel⟩
private def leaf178 : {c : ℕ // tree 15 765 10 [0,1,2,0,2,3,2,0,2,1,2,0,2,3,2] c ≠ 0} := ⟨0x121182020a08e6a7c4e080828239a9f82020a08e6a7c6020808282398bf2082020a08e6a7c402080828239a9f82020a08e6a7c2080828239a9f1282020a08e6a7d8448082823a48f18002020a08e7afc8082823a48f280002020a08e737c8082823a48f1008002020a08e7afc8082823a48f08002020a08e7afc600080828239ebf02082020a08e6a7c40046080828239a9f182020a08e6a7e00080828239ebf14082020a08e6a7c2080828239a9f82020a08e6a7c048546202000828239acf80020a08e9a7e02000828239ebf080080020a08e833c6202000828239acf208080020a08e7afc400600200082823a0cf28080020a08e7afc202000828239ebf18080020a08e7afc202000828239ebf0118080020a08e7afc602000828239ebf8080020a08e7afe00082823a69f188080020a08e6b3c8200082823a69f1008080020a08e7afe02000828239ebf08080020a08e7afc4c0602000828239ebf188080020a08e6b3e00200082823a0cf08080020a08e7afe02000828239ebf02180080020a08e833e02000828239ebf8080020a08e7afc202000828239ebf18080020a08e7afc0402080828239a9f100112180002020a08e833c88082823a48f08002020a08e7afc600080828239ebf08002020a08e7afc0448082823a48f132020a08e923c8082823a48f18002020a08e7afc808082823a48f1008002020a08e7afe00080828239ebf08002020a08e7afc600080828239ebf8002020a08e7afc6200080828239acf2020a08e923c200080828239ebf1003082020a08e6a7e080828239a9f0882020a08e6a7e080828239a9f182020a08e6a7e080828239a9f182020a08e6a7e02000828239ebf182020a08e6a7c2080828239a9f02100100, by decide +kernel⟩
private def leaf179 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf180 : {c : ℕ // tree 15 765 3 [0,1,2,0,2,3,2,0,2,1,2,0,3] c ≠ 0} := ⟨0x44882833967f2220a0ce4a3c8882833928f1220a0ce59fc08882833928f0, by decide +kernel⟩
private def leaf181 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf182 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf183 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,2,0,2,1,2,3] c ≠ 0} := ⟨0x44848882833928f2220a0ce4a3c4882833967f0220a0ce59fc08882833928f31220a0ce59fc882833967f82020a0ce527c882833967f1001220a0ce59fc8882833928f1220a0ce59fc882833967f0220a0ce59fc4008882833928f121220a0ce59fe08882833919f02220a0ce4a3cc048882833928f220a0ce59fc08882833928f2220a0ce4a3c4882833967f0100, by decide +kernel⟩
private def leaf184 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,2,0,2,1,3,0] c ≠ 0} := ⟨0x444a08802833949f2200a0ce623c048802833988f82200a0ce527c680802833949f02200a0ce623c8802833988f82200a0ce527c400488802833949f22200a0ce623c08802833988f182200a0ce527e88002833949f012200a0ce623e80802833949f82200a0ce527c400804848802833988f2200a0ce623c688802833919f02200a0ce623e88800833949f2200a0ce623c4008802833988f2200a0ce623c48802833988fa2200a0ce467c0680802833949f02200a0ce623ce08802833949f100142200a0ce623c4a88002833949f012200a0ce623e80802833949f82200a0ce527c400488802833949f82200a0ce527c8802833988f022200a0ce623e08802833949f1a0200a0ce527c040048802833988f12200a0ce623c8802833988f1a2200a0ce467c08802833988f0282200a0ce527c680802833949f030122200a0ce527e08802833949fa2200a0ce467c048802833988f21a0200a0ce527c08802833988fa2000a0ce527e08802833949f1001122200a0ce527e08802833949f2200a0ce623c088802833949f1a0200a0ce527c8802833988f1a2200a0ce467c08802833988f0210010, by decide +kernel⟩
private def leaf185 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,2,0,2,1,3,1] c ≠ 0} := ⟨0x484848802833988f2200a0ce623c688802833919f02200a0ce623c08802833988f31a0200a0ce527c08802833988fa2200a0ce467e08802833949f100112200a0ce623c4c8802833988f182200a0ce527c08802833988f042200a0ce623c0848802833988fa0200a0ce527e08802833949f100122200a0ce527e08802833949f2200a0ce623c048488802833949fa2200a0ce467c288802833919f2200a0ce623c0688002833949f82000a0ce6a7c688002833949f0202200a0ce623e08802833949f1a0200a0ce527c0400448802833988f12200a0ce623c8802833988f1a2200a0ce467c08802833988f02200a0ce623e08802833949f1302a2200a0ce467e08802833949f10012122200a0ce527e88802833919f082200a0ce527c8802833988f011a0200a0ce527c4808028339a9fa0200a0ce527c1680802833949f082200a0ce527c680802833949f02200a0ce623ca08802833949f100122200a0ce527e08802833949f2200a0ce623c08802833988f182200a0ce527e88002833949f0120100, by decide +kernel⟩
private def leaf186 : {c : ℕ // tree 15 765 9 [0,1,2,0,2,3,2,0,2,1,3,2] c ≠ 0} := ⟨0x448488802833949f22200a0ce623c08802833988f182200a0ce527e88002833949f012200a0ce623e80802833949f82200a0ce527c400488802833949f82200a0ce527c8088802833949f182200a0ce527c8802833988f02200a0ce623e08802833949f1a0200a0ce527c04004c488802833949f2200a0ce623cc48802833988f22200a0ce527c0488802833949f022200a0ce527c0488802833988f22200a0ce527c4880028339a9f2200a0ce623c48802833988f0202200a0ce623c8802833988f122200a0ce527c04004488802833949f2200a0ce623c8802833988f12200a0ce623c88802833949f0122200a0ce527c08802833988f022200a0ce527c4808028339a9f20200a0ce6a7c48808028339a9f20200a0ce6a7c5408000283398bf2020200a0ce6a7c4004c08802833988f02200a0ce623c8802833988f12200a0ce623c88802833949f012010012200a0ce623c48802833988f2200a0ce623c488802833949f0302200a0ce623e08802833949f1a0200a0ce527c0a88802833919f82200a0ce527c400488802833949f82200a0ce527c8802833988f01520122200a0ce527e08802833949f2200a0ce623c08802833988f182200a0ce527e88002833949f012200a0ce623e80802833949f2100100, by decide +kernel⟩
private def leaf187 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf188 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf189 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,0,2,3] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf190 : {c : ℕ // tree 15 765 7 [0,1,2,0,2,3,2,0,3] c ≠ 0} := ⟨0x1112120a8ce41fc882a33907f01300a8ce41fc482a33907f1220a8ce41fc0c04c02a33907f2220a8ce41fc0c82a338d7f1120a8ce41fc82a33946f1120a84e59fc82a33946f20a8ce51bc04482a33907f20120a8ce41fc4004c82a338d7f320a8ce35fc4c82a338d7f20a8ce51bc0482a33907f1002132028ce41fcc82a338d7f320a8ce35fc04c82a338d7f120a8ce41fc4c82a338d7f0220a8ce41fc0c02a33907f120a8ce41fc4882a33907f0100, by decide +kernel⟩
private def leaf191 : {c : ℕ // tree 15 765 6 [0,1,2,0,2,3,2,1,0] c ≠ 0} := ⟨0x11320a8ce35fc4482a33907f220a8ce41fc0c02a33907f120a8ce41fc4882a33907f02320a8ce35fc4882a33907f20a8ce51bc0482a33907f100132088ce41fcc82233907f32088ce41fc44482233928f32088ce41fc04c82233907f032088ce41fcc44882233928f32088ce41fc0c82233907f1001120a8ce51bc44802a33928f220a8ce41fc0882a33907f220a8ce41fc0882a33907f12220a8ce41fc04c0c82a338d7f2120a8ce41fc4004c02a33907f120a8ce41fc882a33907f0320a8ce35fc4482a33907f20a8ce51bcc82a338d7f1220a8ce41fc80c82a338d7f10012010, by decide +kernel⟩
private def leaf192 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf193 : {c : ℕ // tree 15 765 10 [0,1,2,0,2,3,2,1,2] c ≠ 0} := ⟨0x4485082a33946f120a8ce41fc44082a33928f20120a8ce41fc400482a33946f1100a8ce59fc482a33907f02120a8ce41fc0482a33907f120a8ce51bc482a33907f11020a8ce4a3c82a33946f0120a8ce41fc400482a33907f112028ce59fc82a33946f301120a8ce51bc644002a33919f20a8ce51bc082a33946f20a8ce51bc082a33946f120a8ce51bc082a33946f0120a8ce41fc400484482a33907f120a8ce41fc8482a33907f11020a8ce4a3c82a33946f0120a8ce41fc400584482a23928f1120a88e4a3c4482a23967f1120a88e4a3c482a23967f1001120a88e4a3cc444082a23988f181020a88e527c4082a23988f01020a88e623c4082a23988f01020a88e623c604082a23949f01020a88e623c84082a23988f80020a88e6a7c44082a23988f01001120a88e4a3c482a23967f1120a88e59fc0400444402a33928f20a8ce51bc82a33946f020a8ce51bc49004482a33907f020120a8ce51bc4402a33967f120a8ce41fc0482a33907f120a8ce41fc0482a33907f120a8ce51bc482a33907f1120a8ce41fc82a33946f120a8ce51bc082a33946f02100100, by decide +kernel⟩
private def leaf194 : {c : ℕ // tree 15 765 8 [0,1,2,0,2,3,2,1,3] c ≠ 0} := ⟨0x4448c02a33907f300a8ce41fc44402a33928f300a8ce41fc04c02a33907f0300a8ce41fcc02a33907f11200a8ce4a3cc02a33907f0300a8ce41fc4004cc02a33907f1300a0ce59fcc02a33907f300a8ce41fc044802a33928f300a8ce41fc4c02a33907f020300a8ce41fcc02a33907f1100a8ce59fc84c02a33907f0300a8ce41fc04c02a33907f01002300a8ce41fc444402a33928f4100a8ce59fc4402a33928f100a8ce59fc400844402a33928f111100a8ce467c402a33967f1100a8ce4a3c044002a33988f100a8ce59fc4c0402a33967f0100a8ce59fc400c02a33907f1300a8ce3e3c44802a33928f20300a8ce41fc4004c02a33907f121130088ce4a3cc02a33907f0300a8ce41fcc02a33907f011200a8ce4a3cc02a33907f1300a8ce41fc0c02a33907f0300a8ce41fcc02a33907f11100a8ce4a3cc02a33907f01201001300a8ce41fcc02a33907f300a8ce41fc44402a33928f300a8ce41fc04c02a33907f020121130028ce4a3cc02a33907f0300a8ce41fc4402a33928f1300a8ce41fc0c02a33907f3300a8ce41fc400444802a33928f1200a8ce4a3d004802a33928f12200a8ce59fc4802a33928f200a8ce59fc40044802a33928f1200a8ce4a3c802a33967f1200a8ce4a3c480400c02a33907f2300a8ce41fc400c02a33907f300a8ce41fc44402a33928f21300a8ce41fc0c02a33907f01300a8ce41fcc02a33907f11200a8ce4a3cc02a33907f02100100, by decide +kernel⟩
private def leaf195 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf196 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf197 : {c : ℕ // tree 15 765 1 [0,1,2,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf198 : {c : ℕ // tree 15 765 11 [0,1,2,0,3,0] c ≠ 0} := ⟨0x121214229ce39bd88a738b6f2229ce39bd88a738b6f1006029ce39bc8a73925f16229ce2dbd88a738b6f229ce497d88a738b6f10016229ce2dbd08a738e6f6229ce2dbc40188a738b6f36229ce2dbd88a738b6f14229ce39bc0400458a738c5f629ce317d90a738b6f0629ce317c498a63925f629ce317d8a738c5f10016609ce2dbd8a738c5f629ce317c400498a338e6f2628ce39bc98a338e6f11628ce497cc98a33925f1628ce497ca0018233949f2628ce497c4018a33925f1001628ce497d8a33925f628ce497e8018a338f8f628ce497c40058a33925f628ce497c058a33925f628ce497d8a33925fa00628ce3e3d8a33925f100628ce497c48040100890a738e6f629ce317c58a738c5f010016029ce39bc510a738e6f6421ce39bd90a738b6f2429ce39bc400990a738b6f16429ce2dbd90a738b6f6429ce2dbd0a73925f10016429ce2dbd90a738b6f4429ce39bc40190a738b6f6429ce2dbc590a738b6f2429ce39bc0c40058a738c5f629ce317d88a738b6f01629ce317c858273925f629ce317d8a738c5f10056229c639bc598a718b6f20142429c641fc490a71946f2429c651bc5090a71907f042429c641fc1090a71907f42429c641fc0c498a718e6f2629c639bc8400400458a738c5f629ce317d182738e6f04229ce39bc58a738c5f628ce497c98a738c5f100210010, by decide +kernel⟩
private def leaf199 : {c : ℕ // tree 15 765 7 [0,1,2,0,3,1] c ≠ 0} := ⟨0x111250a9ce2dbd2a738c5f014a9ce317d528738b6f4a9ce317d2a738c5f100214a9ce317d50a738b6f2050a9ce2dbc52a738c5f4a9ce317c12a738c5f10016a94e317d42a538e6f3152a94e2dbd4aa538b6f42a94e39bc40158a538b6f6a94e317daa538c5f100116a94e317c52a538e6f6a94e317c08445a2538e6f16894e39bc85a2538e6f906894e35fc401aa538c5f6a94e317c40114aa538b6f16a94e317c8152a538b6f6a94e317c5aa538c5f010011689ce317cc9a2738c5f689ce317c400aa738c5f16a9ce257daa73895f04a9ce317daa73895f120100, by decide +kernel⟩
private def leaf200 : {c : ℕ // tree 15 765 8 [0,1,2,0,3,2] c ≠ 0} := ⟨0x4484c2a738b6f22a9ce317c0aa738c5f12a9ce317c4aa738b6fa9ce413ea73904f10013289ce2dbcaa738c5f2a9ce317c4004c8a738b6f1229ce39bc80aa738c5f30a9ce2dbcaa738c5f12a9ce317c0400452a738c5f1324a9ce2dbc1aa73895f6a9ce257c04aa738c5f6a9ce257daa73895f0126a9ce257c05a2738c5f6a9ce257daa73895f1003122a1ce39bc8a8738e6f22a1ce39bc48a8738e6fa02a1ce35fc048a8738e6f012a1ce497c4a873925f2221ce51bc0a873925f2022a1ce39bc8a8738e6f10016a1ce317c804d28738b6f14a1ce39bcd28738b6f24a1ce39bcd28738b6f1006a1ce317c5a8738c5f166a1ca497c9a872925f6a1ca497c401a8738c5f310013681ce2dbda8738c5f2100100, by decide +kernel⟩
private def leaf201 : {c : ℕ // tree 15 765 1 [0,1,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf202 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf203 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf204 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf205 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf206 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,2,0,1] c ≠ 0} := ⟨0x1112c8898c51bf22263146f1c8898c51bf22263146fc8898c51be0122263188f100180c8898c4a3c322263146fc8898c51bf22263146f80c8898c4a3c722263146f010011380c8898c4a3f22263146fc8898c51bf22263146f80c8898c4a3c722263146f0100c8898c51bc4b22263146fc8898c51bd20222263149fc8898c51bc722263146f010011c8898c51be0322263128fc8898c51bc20322263128fc8898c51bc60322063188f80c8818c623f20322063119f01880c8818c527e0322063188f01201001c8898c51be0322263128fc8898c51bc322263146f180c8898c4a3c8322263146f10028c8898c41fc6322263107fc8898c51bf22263146f8848898c4a3c4006322263107f8c8898c41ff22263146fc8898c51bc722263146f88c8098c4a3c0480400722263146f18c8898c41ff22263146f08c8898c41fc82322263107f3c8898c51bc6322263107f8c0898c59fc06322263107f01003118c8898c41fc6322263107fc8898c51bc2322263107fc8898c51bc6322263107f848898c59fc06322263107f08c8898c41fc0486322263107fc8898c51bc2322263107f8c8898c41fc06322263107fc8898c51bc4a222263167f018c8898c41fcf22263146f8c8888c59fc480402322263107f02100, by decide +kernel⟩
private def leaf207 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,0,2] c ≠ 0} := ⟨0x4486322263107fc8898c51bc4a222263167f018c8898c41fc2322263107f4180c8898c4a3c8322263146f1001c8898c51bc6322263107fc8898c51bc0a322263107f08c8898c41fc6322263107fc8898c51be2122263128fc8898c51bc4006322263107f8c8898c41ff22263146fc8898c51bc722263146f8c8098c59fc0480400722263146f18c8898c41ff22263146f08c8898c41fc82322263107f8c8898c41ff22263146f18c8898c41fe302263167f018c8898c41fc040046322263107f18c8898c41ff22263146f02c8898c51bc6322263107f848898c59fc06322263107f08c8898c41fe322263107fc8898c51be2302263128f1c8898c51bc04004862222263128f888898c59fe222263167f18088898c623c82222263167f10018888898c4a3ca222263167f888898c59fe2222263128f100318888898c4a3e222263167f8808898c623e222263167f10018888898c4a3e222263167f8888898c4a3e22222263119f12010018888898c4a3e2222263128f20888898c59fe2222263128f100121888898c59fc6222263167f38088898c623e222263167f1008888898c4a3ca222263167f8888898c4a3c401062222263128f8888898c4a3e222263167f888898c59fe2222263128f1008888898c4a3c62222263128f010011c8898c51bc6322263107fc8898c51bc322263146f8848898c4a3c6322263107f08c8898c41fc2322263107f13c8898c51bc0722263146f8c8898c41fe322263107f0188c8888c4a3e2322223128f8c8888c59fc062322223128f6012010020, by decide +kernel⟩
private def leaf208 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,0,3,0] c ≠ 0} := ⟨0x48486322263107fc8898c51bc2322263107f8c8898c41fc06322263107fc8898c51bc4a222263167f018c8898c41fc2322263107f01c8898c51bc6322263107fc8898c51bc2322263107f8c8898c41fc2322263107f18c8898c41fd6302263167f18c0898c59fc82302263149f18c0898c59fc0806302263167f18c0898c59fd02302263149f08c0898c59fe302263167f0318c0898c59fc04006322263107f010, by decide +kernel⟩
private def leaf209 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,0,3,1] c ≠ 0} := ⟨0x118c8898c41fc6322263107fc8898c51bc0a322263107f8c8898c41ff22263146f88c0898c4a3c722263146f01001218848898c4a3c6122263167f8048898c623e122263167f0848898c59fe122263167f10018848898c4a3ca122263167f848898c59fe2122263128f10031848898c59fe2122263128f8848898c4a3ca2122263119f1201001848898c59fc6122263167f60048898c527c2122263167f208848898c4a3e2122263128f10011848898c59fc62122263128f68048898c467e122263167f848898c59fc4022122263128f848898c59fe122263167f848898c59fca2122263119f1848898c59fc04008462122263128f848898c59fe122263167f0848898c59fc6122263167f28848898c467c4c2122263167f0128848898c467e122263167f848898c59fc062122243188f8848890c623da2122243119f0148848890c527e2122243188f0120100418848898c4a3e122263167f848898c59fc062122263128f2018848898c4a3e122263167f848898c59fe122263167f8848898c4a3c4022122263128f18848898c4a3c04004722263146f18c8898c41ff22263146f038c8898c41fc2322263107f1c8898c51be2222263128f18c8898c41fc322263146f01c8898c51be322263107f8c8898c41fc322263146f18c8898c41fe320263167f0120100, by decide +kernel⟩
private def leaf210 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,2,0,3,2] c ≠ 0} := ⟨0x1128c8898c41ff22263146f18c8898c41fe122263167f018c8898c41fc2322263107f011c8898c51bc4f22263146f08c8898c41fe322263107f08c8898c41fc48562222263128f888898c59fc322263146fc8898c51bc4006322263107f8c8898c41ff22263146fc8898c51bc722263146f8c8818c59fc0480400c722263146f80c8898c4a3f22263146f01c8898c51bf22263146f1268088898c467f22263146fc8898c51bc40060322263128f0201c8898c51be0322263128fc8898c51bf22263146f80c8898c4a3c40322263146f180c8898c4a3f22263146f011c8898c51be0322263128fc8898c51bc20322263128f2100100, by decide +kernel⟩
private def leaf211 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf212 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,1] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf213 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf214 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf215 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,2,3,0,1] c ≠ 0} := ⟨0x111210c8898c4a3f22263146f018c8898c41ff22263146f021848898c4a3c6322263107fc8898c51bc06322263107f08c8898c41fe322263107f3100411128c0898c59fd84302263119f0118c0898c4a3e302263167f018c0898c4a3e302263167f021118c0898c4a3e302263167f1840898c623c6302263167f8c0898c59fc06302263167f08c0898c59fc2302263167f18c0898c59fc6202263188f128c0898c59fc04c2302263167f0110c0898c623c6302263167f8c0898c59fc2302263167f8c0898c59fc2050610230226116af408c089846a7d023022611a9f018c08984623c6302261188f1001201001128c0898c59fd80302263149f018c0898c59fc82302263149f18c0898c59fc2302263167f01208c0898c527ca302263167f060840898c527c6302263167f8c0898c59fc06302263167f8c0898c59fd02302263149f1008c0898c59fc06302263128f118c0898c4a3c806302263128f3118c0898c59fc6302263128f8c0898c59fc06302263128f210010011c8898c51bc6322263107fc8898c51bc322263146f1848898c4a3c6322263107f08c8898c41fc2322263107f1c8898c51bc6222263128f18c8898c41fc322263146f02100, by decide +kernel⟩
private def leaf216 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,0,2] c ≠ 0} := ⟨0x11218c8898c41ff22263146f08c8898c41fc6122263128f18c8898c41ff22263146f018c8898c41fc0c04722263146f18c8898c41ff22263146f08c8898c41fe322263107f0121888898c59fe222263167f01888898c4a3e222263167f51888898c4a3c4004b22263146f018c8898c41fe322263107fc8898c51be322223167f1c8898c51bf22263146f01201001c8898c51bc6322263107fc8898c51bc2322263107f8c8898c41fc0a322263107f100, by decide +kernel⟩
private def leaf217 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,0,3] c ≠ 0} := ⟨0x11128c8898c41fd322263146fc8898c51bd80302263149f1c8898c51bf22263146f01c8898c51bc04006322263107f1c8898c51bf22263146f888898c59fc04b22263146f018c8898c41fc2322263107f01c8898c51bc6322263107fc8898c51bc0a322263107f0121848898c59fc82122263149f1848898c59fc2122263167f0120848898c527ca122263167f031848898c59fe122263167f848898c59fd82122263119f1201005848898c59fe122263167f20848898c527c6122263167f010018c8898c41ff22263146f018c8898c41fe322263107fc8898c51bc722263146fc8898c51be320263167f01c8898c51bf22263146f012010020, by decide +kernel⟩
private def leaf218 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf219 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,1,0,1] c ≠ 0} := ⟨0x44484320263188f410c8098c527c44320263188f410c8098c527c0504320263149f0110c8098c623c4320263188f10c8098c623c5003202631a9f02010c8098c623d04320263149f100118c8098c4a3e320263167f0218c8098c59fc6120263188f8c8098c59fc046320263128f8c8098c59fc046320263167f408c8098c527e320263167f018c8098c4a3d040046320263128f8c8098c59fc6320263128f18c8098c59fc0806320263128f3418c0098c527c6320263167f8c8098c59fc06320263167f01005118c8098c4a3c846320263167f8c8098c59fc6320263128f18c8098c59fc2320263167f018c8098c4a3c6320263128f1001128c8098c59fe320263167f1400c8098c6a7c2320263167f018c8098c59fe320263167f08c8098c59fd02320263149f18c8098c59fe320263167f018c8098c59fc2320263167f018c8098c4a3c6320263128f100120, by decide +kernel⟩
private def leaf220 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,0,2] c ≠ 0} := ⟨0x112118c8098c4a3e320263167f018c8098c4a3c6320263167f38c8098c59fc046320263128f8c8098c59fc050046320263128f8c8098c59fc6320263128f18c8098c59fc0806320263128f18c8098c4a3c400444944320263119f8c8098c59fc046320263128f8c8098c59fc06320263128f8c8098c59fe320263167f18c8098c4a3c4004846220263188f41888098c527c146220263119f11888098c527c506220263149f050888098c527c6220263188f41888098c527c4004a320263167f01118c8098c4a3e320263167f18c8098c4a3c6320263167f08c8098c59fc0c6320263128f18c8088c623c6320263167f8c8098c59fc048040044944320263119f8c8098c59fc046320263128f8c8098c59fc06320263128f18c8098c4a3c6320263167f028c8098c59fc6320263128f100218c8098c4a3c6320263128f118c8098c59fd42320263119f8c8098c59fc06320263128f2100100, by decide +kernel⟩
private def leaf221 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,1,0,3] c ≠ 0} := ⟨0x111218c8098c4a3c6320263128f15110c8098c527d04320263149f1008c8098c59fe320263167f18c8098c4a3c40046320263128f18c8098c59fd46220263119f8c8098c59fc04a320263167f0114108c8098c527e320263167f018c8098c4a3c6320263128f100138c8098c59fc6320263128f18c8098c59fc2320263167f018c8098c4a3c6320263128f100112500c8098c527e320263167f018c8098c59fc42320263149f18c8098c59fe320263167f408c8098c527c402320263167f028c8098c59fe320263167f8c8098c59fd42320263119f18c8098c59fe320263167f018c8098c59fc040048542120263149f50848098c527c4421202631a9f50848098c527d42120263149f10050848098c527d42120263149f40848098c6a7c40142120263149f31650848098c527d42120263149f50848098c527c48040142120263149f50848098c527c542120263149f50848098c527c4421202631a9f050848098c527c142120263149f50848098c527c5021202631a9f010011108c8098c527e320263167f408c8098c527c08442320263149f108c8098c527d42320263119f508c8098c467c480402320263167f0130218c8098c4a3c46320263128f8c8098c59fc06320263128f18c8098c59fd46300263119f8c8098c59fc046320263128f8c8098c59fc046320263167f408c8098c527d006320263128f2100100, by decide +kernel⟩
private def leaf222 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf223 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf224 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,1,2,0,1] c ≠ 0} := ⟨0x111251048098c527d06120263149f0151848098c467c46120263149f141848098c527c142120263149f1848098c623c6120263188f10021848098c623c446120263149f41848098c527c0542120263149f11848098c527d06120263149f100111848098c527d42120263149f201848098c623c446120263149f41848098c527c0d46120263119f11848098c623d06120263149f0141848098c527c04004846120263188f101848098c5abc486120263188f011848098c623c106120263149f041848098c527d8506120263149f011848098c623d021202631a9f201848098c623d06120263149f1001141848098c527c46120263188f1848098c623c06120263188f41848098c527c08446120263188f40848098c6a7c6120263188f01848098c623c46120263188f901848098c4ebc4c06120263188f041848098c527c46120263188f4184809886a7c6120263188f01441848098c527c0480400c04544120263149f111848098c527d06120263149f051848098c467c6120263188f11848098c623d42120263149f0141848098c527c086120263188f41848098c527c400446120263149f1848098c623d06120263149f0151848098c467d46120263119f1211848098c527c0506120263149f050848098c527c86120263188f1002100, by decide +kernel⟩
private def leaf225 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,0,2] c ≠ 0} := ⟨0x112151848098c467c46120263149f141848098c527c142120263149f1848098c623c6120263188f100111848098c527c906120263149f01848098c623c446120263149f50150848098c527c46120263149f41848098c527c400446120263149f50848098c527c80c446120263149f41848098c527c146120263119f51848098c467c46120263188f41848098c527c0506120263149f01001151048098c527c446120263149f41848098c527c0846120263149f141848098c527c142120263149f1848098c623d06120263149f100111848098c527d46020263149f41848098c527c04846120263188f10848098c6a7c6120263188f041848098c623c4004446120263149f50848098c527d06120263149f01848098c623c4d06120263149f051848098c467d46120263119f11848098c623d06120263149f012010020, by decide +kernel⟩
private def leaf226 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,0,3,0] c ≠ 0} := ⟨0x1212150848098c527e44212026313af150848098c527c142120263149f050848098c527d42120263149f350848098c527e50212026313af150848098c527c0400542120263149f50848098c527c48421202631a9f50848098c527d42120263149f100150848098c527d42120263149f50848098c527e50212026313af12010050848098c527c942120263149f50848098c527c542120263149f40848098c6a7c0542120263149f0100150848098c527c542120263149f910848098c4ebc542120263149f050848098c527c142120263149f50848098c527d42120263149f3100150848098c527d421002631a9f50848098c527c0542120263149f2150848098c527c0450212026316af40848098c6a7d41021202631a9f1900848098c5abc81021202631a9f100150848098c527d42120263149f150848098c527e44212026313af150848098c527c142120263149f0210010, by decide +kernel⟩
private def leaf227 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,0,3,1] c ≠ 0} := ⟨0x111250048098c6a7d42120263149f0150848098c527d42120263149f1210848098c6a7c0542120263149f050848098c527d42120263149f40848098c6a7c400942120263149f50848098c527c542120263149f910848098c4ebc542120263149f050848098c527c142120263149f50848098c527c542120263149f40848098c6a7c0542120263149f010012150848098c527e44212026313af150848098c527c142120263149f050848098c527d42120263149f50848098c527d42120263149f940848098c4ebc542120263149f0100150848098c527c8542120263149f50848098c527d42120263149f940848098c4ebc480401004542120263149f150848098c527e44212026313af150848098c527c142120263149f03250848098c527d42120263149f940848098c4ebc542120263149f010050848098c527c542120263149f50848098c527c48421202631a9f0150848098c527c142120263149f240848098c6a7c40142120263149f50848098c527c542120263149f2150848098c527c1021202631a9f0120100, by decide +kernel⟩
private def leaf228 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,0,3,2] c ≠ 0} := ⟨0x44942120263149f50848098c527c542120263149f2150848098c527c19401202631a9f940048098c5abc400542120263149f50848098c527d42120263149f940848098c4ebc48040142120263149f50848098c527c542120263149f910848098c4ebc542120263149f050848098c527c142120263149f50848098c527c542120263149f40848098c6a7c0542120263149f01001150848098c527c4d42120263149f050848098c527d42120263149f50848098c527d42120263149f940848098c4ebc542120263149f0100150848098c527d420202631a9f50848098c527c04854421202631a9f810848098c5abc0421202631a9f10848098c6a7e40212026316af110848098c6a7c0400542120263149f50848098c527c542120263149f910848098c4ebc4c142120263149f050848098c527d42120263149f150848098c527d021202631a9f0120100350848098c527c542120263149f50848098c527c48421202631a9f0150848098c527c08142120263149f50848098c527c542120263149f2150848098c527c1021202631a9f0150848098c527d42120263149f2100100, by decide +kernel⟩
private def leaf229 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf230 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf231 : {c : ℕ // tree 15 765 11 [0,1,2,1,0,1,2,3,1,2,1,0,1] c ≠ 0} := ⟨0x4448441202631a9f111048098c5abc441202631a9f901048098c5abc400446120263149f11848098c527c6120263188f1848098c623c400846120263149f111848098c527c6120263188f1848098c623c40046120263188f10848098c6a7c806120263188f311848098c527c46120263188f1848098c623c046120263188f010071112901848090c5abe40612024316af013901848090c5abc640612024316af901848090c5abe40612024316af11848090c923e004061202431acf1848090c923c044061202431caf101848090c72bc048040240612024316af801848090c72be40612024316af1002901848090c5abc640612024316af801848090c72be40612024316af1001101848090c72be40612024316af20901848090c5abc60061202431caf901848090c5abc240612024316af1002140112910848090c5abe44212024316af01910848090c5abe44212024316af1910848090c5abe44212024316af110848090c72bc400e0421202431caf910848090c5abc400644212024316af1110848090c72be44212024316af02910848090c5abc244212024316af1910848090c5abe0421202431caf910848090c5abc400a44212024316af1810848090c72be44212024316af0910848090c5abe44212024316af1900848090c72be44212024316af01910848090c5abc04004461202431a9f11848090c6a7e04612024316af0111848090c6a7e44612024313af111848090c6a7c080444612024316af11848090c6a7e04612024316af031111848090c5abc461202431a9f2100100120, by decide +kernel⟩
private def leaf232 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,1,2,1,0,2] c ≠ 0} := ⟨0x112111848098c527c46120263149f1848098c623c6120263188f10011848098c527c46120263149f111848098c527c6120263188f1848098c623c40046120263188f10848098c6a7c806120263188f1848098c623c46120263149f11848098c623c6120263188f011848098c623c04004446120263149f1848098c623c46120263149f1848098c623c6120263188f801848098c5abc46120263188f010012111808098c6a7c460202631a9f011808098c6a7c4460202631a9f811808098c5abc80460202631a9f11808098c6a7c460202631a9f1801808098c72bc460202631a9f0111808098c6a7c04004846120263149f1848098c623c6120263188f100130111848098c527c6120263188f1848098c623c4421202631a9f1848098c623c046120263188f021848098c623c6120263188f100211848098c527c6120263188f11848098c623c46120263149f0111848098c527c6120263188f2100100, by decide +kernel⟩
private def leaf233 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,1,0,3] c ≠ 0} := ⟨0x44486120263188f1848098c623c4441202631a9f1848098c623c046120263188f011848098c527c6120263188f1848098c623c400446120263149f11848098c527c506120263188f1848098c623c40612026316af1201001310848098c6a7c6120263188f01848098c623c6120263188f100111848098c527c846120263149f1848098c623c6120263188f901848098c4ebc46120263188f01001848098c623c4444212026316af10848098c6a7e04212026316af0215011848098c527c6120263188f1848098c623c4004c46120263149f11848098c527c6120263188f11848098c623c46120263149f012010021848098c623c446120263149f11848098c527c86120263188f10011848098c527c46120263149f11848098c623c46120263149f0111848098c527c6120263188f2100100, by decide +kernel⟩
private def leaf234 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf235 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf236 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,1,3,0] c ≠ 0} := ⟨0x4448441202631a9f1848098c623c0446120263149f11848098c527c6120263188f1848098c623c40046120263149f1848098c623c4421202631a9f211848098c623c046120263149f0111848098c527c6120263188f1848098c623c40080446120263149f1848098c623c46120263149f31848098c623c400446120263149f11848098c527c446120263149f1848098c623c6120263188f901848098c4ebc48040046120263188f10848098c6a7c6120263188f021848098c623c400446120263149f1848098c623cc0484461002631a9f11840098c6a7c0461002631a9f111840098c5abc461002631a9f901840098c5abc40046120263188f211848098c623c6120263188f901848098c4ebc40046120263149f1848098c623c6120263188f100111848098c623c421202631a9f1848098c623c046120263149f210010, by decide +kernel⟩
private def leaf237 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,2,1,3,1] c ≠ 0} := ⟨0x48446120263149f1848098c623c46120263149f1848098c623c6120263188f1001411848098c623c421202631a9f1848098c623c06120263188f1848098c623c4004446120263149f1848098c623c6120263188f110848098c6a7c6120263188f013021848098c623c6120263188f1001848098c623c446120263149f11848098c527c86120263188f10011848098c527c6120263188f11848098c623c46120263149f0120100, by decide +kernel⟩
private def leaf238 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,2,3,1,2,1,3,2] c ≠ 0} := ⟨0x11211848098c527c4441202631a9f311048098c6a7c441202631a9f111048098c5abc4005884441202631a9f11048098c6a7c44412026316af100111048098c5abc441202631a9f11048098c6a7c4041202631caf111048098c6a7c0400446120263149f1848098c623c6120263188f10011848098c623c421202631a9f201848098c623c6120263188f11848098c527c46120263188f1848098c623c046120263188f01001311848098c623c460202631a9f1848098c623c04846120263149f1848098c623c6120263188f100111848098c623c421202631a9f1848098c623c046120263149f11848098c527c44612026313af11848098c623c46120263149f0120100111848098c527c6120263188f1848098c623c4421202631a9f1848098c623c046120263188f021848098c623c6120263188f1001848098c623c446120263149f2011848098c527c6120263188f11848098c623c46120263149f0111848098c527c6120263188f2100100, by decide +kernel⟩
private def leaf239 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf240 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf241 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,2,3] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf242 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,1,3,0] c ≠ 0} := ⟨0x44484320263188f18c8098c4a3c6320263167f08c8098c59fc046320263128f8c8098c59fc0540320263149f18c8098c59fe320263167f024018c8098c59fc6120263188f8c8098c59fc046320263128f8c8098c59fc046320263167f38c8098c59fc06320263128f18c8098c4a3c400804846320263128f8c8098c59fc06320263128f8c8098c59fcc6320263128f100118c8098c4a3c6320263167f51888098c467e320263167f0128c8098c59fc046320263167f508c8098c467e320263167f018c8098c4a3c6320263128f100118c8098c4a3e320263167f18c8098c4a3c6320263167f08c8098c59fc086320263128f100112410c8098c527e320263167f0118c8098c4a3e320263167f018c8098c4a3cc04846300263188f418c0098c527c46300263188f0418c0098c527c18c46300263188f418c0098c527c0506300263149f0118c0098c623d023002631a9f18c0098c623c46300263188f02018c0098c623c6300263188f100118c8098c4a3e320263167f01118c8098c4a3e320263167f18c8098c4a3c6320263167f08c8098c59fc06320263128f210010, by decide +kernel⟩
private def leaf243 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,3,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf244 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,1,3,2] c ≠ 0} := ⟨0x449044320263188f3410c8098c527c0444320263149f21410c8098c527c140320263149f10c8098c623c4320263188f1001110c8098c623d40320263149f410c8098c527c04320263188f1110c8098c527d04320263149f010c8098c623c44320263149f120100110c8098c623c444320263149f410c8098c527c140320263149f110c8098c527c504320263149f020110c8098c623d44320263119f30110c8098c623c44320263149f1410c8098c527c140320263149f210c8098c623c40044320263188f410c8098c527d04320263149f0510c0098c527c444320263149f410c8098c527c0540320263149f110c8098c527c840040044c6320263128f8c8098c59fe320263167f18c8098c4a3c40046320263128f11888098c527c6320263128f18c8098c59fc2320263167f0128c8098c59fc0446320263128f8c8098c59fc6320263128f18c8098c59fc2320263167f018c8098c4a3c6320263128f18c8018c623c6320263167f8c8098c59fc048040044944320263119f8c8098c59fc046320263128f301108c8098c527ca320263167f018c8098c4a3c6320263167f028c8098c59fc6320263128f10018c8098c4a3c46320263128f2018c8098c4a3c6320263128f118c8098c59fd42320263119f8c8098c59fc06320263128f2100100, by decide +kernel⟩
private def leaf245 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf246 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf247 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,2,3,2,0,1] c ≠ 0} := ⟨0x4722263146f110c8898c4a3f22263146f0211048898c623f22263146fc8898c51bc0722263146fc8898c51bc0722263146fc8898c51bc4322263128f100c8898c51bf22263146f3310c0898c467c722263146fc8898c51bc0722263146f01001510c8898c4a3f22263146f0110c8898c4a3c84722263146f10c8898c4a3f22263146f010c8898c4a3f22263146f10c88988623c5322263146f0120100c8898c51bc04722263146fc8898c51bcc4122263119f1c8898c51bf22263146f01c8898c51bc322263146f0c8898c51bc722263146f31088898c467c4b22263146f0110c8898c4a3c322263146f02100, by decide +kernel⟩
private def leaf248 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,2,3,2,0,2] c ≠ 0} := ⟨0x112110c8898c4a3d0322263146f11048898c623cf22263146f01c8898c51bf22263146f01c8898c51bf22263146f10c8898c4a3c40322263146fc8898c51bc4322263128f10011c8898c51bc4322263128fc8898c51bf22263146f10c8898c4a3c4004844222263188f21088898c527c322263146fc8898c51bc04b22263146f011c8898c51bc4322263128fc8898c51bc04322263128fc8898c51bc44322223188fc8898c51bf22263146f01c8898c51bf22263146f012010020, by decide +kernel⟩
private def leaf249 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,2,0,3] c ≠ 0} := ⟨0x1112c8898c51bcc0122263149f1c8898c51bf22263146f01c8898c51bc322263146f01c8898c51bc4c0222263149fc8898c51bf22263146f012c8898c51bc0722263146fc8898c51bf22263146f300c8898c467c722263146fc8898c51bc0480400c0722263146f2c8898c51bf22263146fc8898c51bcc0322263119f1c8898c51bf22263146f01c8898c51bc0400484c0122263149f30048898c527c48401222631a9f0130048898c527c18801222631a9f30048898c527c40322263146fc8898c51bc0722263146f21c8898c51bf22263146fc8898c51bcc0322263119f1c8898c51bf22263146f0120100c8898c51bc04722263146f3c8898c51bc322263146f1c8898c51bcc0322263119f12c8898c51bc0722263146f0c8898c51bc322263146f1300c8098c527f22263146fc8898c51bc0722263146fc8898c51bc0480400b22263146f1c8898c51bcc0222263149f12c8898c51bc0722263146f0c8898c51bc322263146f1300c0898c527f22263146fc8898c51bc0722263146fc8898c51bc0722263146f0100, by decide +kernel⟩
private def leaf250 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,2,3,2,1,0] c ≠ 0} := ⟨0x11c8898c51bc722263146f30088898c527c4b22263146f0140c8898c51bc322263146f11048898c623c44122263149f21048898c527c0722263146fc8898c51bc04f22263146f10c8898c4a3c400b22263146f10c8898c4a3c400722263146f10c8898c4a3f22263146f01c8898c51bc44222263188f1088898c623cc44222263188f1088898c623c0484222263149f021088898c527c04b22263146f0130c8898c51bc0722263146f10c8898c4a3f22263146fc8898c51bc4322263128f10061110c8818c623c44322063149f210c8818c527c0844403220631a9f110c8818c527c4322063188f010c8818c623c44322063188f110c8818c527c4c04322063188f041001300c8818c527cc0322063149f300c8818c527c4403220631a9f300c8818c527c04c0322063149f02200c8818c6a7cc0322063149f10010c8818c623c44322063188f110c8818c527c44322063188f02010c8818c623cc484322063149f010012010, by decide +kernel⟩
private def leaf251 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf252 : {c : ℕ // tree 15 765 3 [0,1,2,1,0,1,2,3,2,1,2,0] c ≠ 0} := ⟨0x11c8898c51bc4322263128fc8898c51bc322263146f110c8898c4a3c8322263146f10, by decide +kernel⟩
private def leaf253 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf254 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf255 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,2,3,2,1,2,3] c ≠ 0} := ⟨0x11411088898c623c444222263149f11088898c527c4222263188f1088898c623c40084402222631a9f1088898c623c804222263188f11088898c527c400c444222263149f2111088898c527c4222263188f11088898c527c4004402222631a9f1088898c623c4222263188f01088898c623c4222263188f100111088898c623c4402222631a9f1088898c623c044222263149f21088898c623c4222263188f1001088898c623c44222263188f1088898c623c444222263149f011088898c527c84222263188f1001088898c623c4442202631a9f1088898c623c4222263188f011088898c623c44222263149f012010011088898c623c44222263188f110088898c5abc484222263188f011088898c623c044222263149f1088898c623c4222263188f1001088898c623c44222263149f111088898c527c4222263188f11088898c527c4008044222263188f1088898c623c40422226316af11088898c623c4222263188f011088898c623c0c044222263188f1088898c623c4840422226316af1088898c623c4222263188f100111088898c623c44002222631caf88898c81bc04222263188f1088898c623c04222263188f1088898c623c440422226316af1088898c623e22263206f011088898c623e22263206f012010011088898c623c44222263188f88898c81bc44222263188f01088898c623c04222263188f1088898c623c084222263188f10011088898c623c44222263149f11088898c527c4222263188f3100111080898c6a7c4222263188f40111088898c527c44222263149f1088898c623c4222263188f1001110088898c6a7c44222263149f1088898c623c04222263188f2100100, by decide +kernel⟩
private def leaf256 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,2,3,2,1,3] c ≠ 0} := ⟨0x44484322263128fc8898c51bc04f22263146f0212111048898c527f22263146f0c8898c51bf22263146f0110c8898c4a3f22263146f011c8898c51bc4322263128fc8898c51bc04322263128fc8898c51bcc4320263119f1c8898c51bf22263146f01201001c8898c51bc4322263128f20c8898c51bc44322263128fc8898c51bc322263146f110c0898c623c44302263149f210c0898c527c0722263146fc8898c51bc0722263146f0100, by decide +kernel⟩
private def leaf257 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf258 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf259 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf260 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf261 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,3,0,1] c ≠ 0} := ⟨0x131216080898e4a3f02263946f140c0898e4a3c302263946f01c0898e51bc98102263928f03140c0898e4a3f02263946f0160c0898e3e3c8302263928f60c0098e4a3f02263946f1201001c0898e51bd0302263928f20c0898e51bc50302263928fc0898e51bc302263946f100114c0898e41fd302263907fc0898e51bf02263946f4480898e4a3c40084702263946f440898e59ff02263946f1c0898e51bc302263946f0c0898e51bc5202263967fc0898e51bc4c302263946f071840c08986527e10302261949f40c08986623c610302261949f040c08986623c051302261967f01201004c0898e41fc702263946f4c0898e41ff02263946f014c0898e41fc81302263907f10011124c0898e41ff02263946f014c0898e41ff02263946f01c0898e51bc9102263967f04c0898e41fc5302263907f04c0898e41fc05302263907f4c0898e41ff02263946f011c0898e51bd302263907f480898e59fc1302263907f14c0898e41fcd302223967fc0898e51bc480401302263907f02100, by decide +kernel⟩
private def leaf262 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,0,2] c ≠ 0} := ⟨0x4484702263946f4c0898e41fd202263967f04c0898e41fc5302263907f04c0898e41fc05302263907f2c0898e51bc9102263928fc0898e51bc400702263946f3c0898e51bc05302263907fc0898e51bc05302263907f4c0898e41fd93002638f8fc0898e51bc480400702263946f140c0898e4a3f02263946f06040898e4a3f02263946f140c0898e4a3c080c702263946f40c0898e4a3f02263946f0c0898e51bc50302263928fc0898e51bc0583022638f8fc0898e51bc583022638f8fc0898e51bc0840040044491202263928f6080898e4a3c04c9202263928f16480898e3e3d202263967f6480898e3e3c40192022638f8f2480898e4a3d1202263928f10026080898e4a3c51202263928f480898e59fc0592022638f8f4480898e4a3c51202263928f480898e59fc192022638f8f6480898e3e3c48040049202263928f4480898e4a3c81192022638f8f2480898e4a3c51202263928f010014c0898e41fd302263907fc0898e51bc049302263907f0114c0898e41fd91022638f8fc0898e51bc5302263907f0c0898e51bc0702263946f4c0898e41ff02263946f013c0898e51bc049302223928f44c0888e4a3d8302263946f14c0898e41ff02263946f01201001124c0898e41ff02263946f014c0898e41ff02263946f01c0898e51bc9102263967f04c0898e41fc5302263907f04c0898e41fc09302263907f1c0898e51bd302263907fc0898e51bc05302263907fc0898e51bc05302263907f0100, by decide +kernel⟩
private def leaf263 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,0,3] c ≠ 0} := ⟨0x11121c0898e51bc9102263967f04c0898e41fc5302263907f01440c0898e4a3c81302263907fc0898e51bc40045302263907f4c0898e41fd92022638f8fc0898e51bf02263946f1001c0898e51bd302263907fc0898e51bc04b02263946f014c0898e41fd302263907f64c0818e3e3f02263946f1201004c0898e41fc702263946f4c0898e41ff02263946f014c0898e41fc81302263907f1001124440898e4a3d8102263928f016400898e4a3c9102263928f1440898e59fd91022638f8f6440898e3e3c401102263967f2440898e4a3d1102263928f100246040898e4a3c51102263928f440898e59fc1102263967f2440898e4a3c51102263928f010014c0898e41fd302263907fc0898e51bc04702263946f4c0898e41fd202263967f0214c0898e41fd302263907f4c0890e59ff02263946f1201004c0898e41fc045302263907f3c0898e51bc0702263946f4c0898e41ff02263946f014480898e4a3f02263946f14c0898e41fc302263946f01c0898e51bd302263907f4c0098e59fc302263946f14c0898e41ff02263946f012010020, by decide +kernel⟩
private def leaf264 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf265 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf266 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf267 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,3,1,0,1,2,0] c ≠ 0} := ⟨0x114448098e4a3c51120263928f448098e59fc5120263967f0448098e59fc11120263928f4448098e4a3c05120263967f448098e59fd120263967f14048098e623c1120263967f014448098e4a3d1120263928f1448098e59fd120263967f4448098e4a3d120263967f120100204448098e4a3cc51120263928f010, by decide +kernel⟩
private def leaf268 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,3,1,0,1,2,1] c ≠ 0} := ⟨0x114448098e4a3c4d120263967f140448098e527c1120263967f024448098e4a3c5120263967f448098e59fd11020263949f100448098e59fd120263967f1448098e59fd1100263988f30448098e59fc5120263967f010021448098e59fd1120263928f11448098e59fd1020263988f448098e59fc1120263967f130448098e59fc0449011202631a9f40448098c6a7c610112026316af040448098c6a7c044c9011202631a9f1840448098c5abc1011202631a9f0840448098c5abc610112026316af040448098c6a7d011202631a9f40448098c6a7e0011202631caf140448098c6a7c04021011202631a9f40448098c6a7c5011202631a9f40448098c6a7ca0011202631caf1003840448098c5abc5011202631a9f01004120100, by decide +kernel⟩
private def leaf269 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf270 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,3,1,0,1,2,3,0] c ≠ 0} := ⟨0x450120263988f144048098e527d0120263988f14048098e623d0120263988fc40048098e4ebc4010120263988f044048098e527d0120263988f144048098e527d0120263988f014048098e623c08048510120263949f4048098e623c10120263988f30144048098e527d0120263988f124048098e623c050120263988f4048098e623d10120263949f840048098e5abc4804010120263988f24048098e623c40050120263988f144048098e527d0120263988f024048098e623c5101002639a9f044048098e527c10510120263949f214048098e623d0120263988fc40048098e4ebc4010120263988f014048098e623d0120263988f144048098e527d0120263988f0210010, by decide +kernel⟩
private def leaf271 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,1,0,1,2,3,1] c ≠ 0} := ⟨0x450120263988f144048098e527d0120263988f14048098e623d0120263988fc40048098e4ebc4010120263988f024048098e623d0120263988f144048098e527d0120263988f044048098e527c400c510120263949f214048098e623d10120263949f44048098e527d20263a06f14048098e623d20263a06f01201004048098e623d0120263988f144048098e527c810120263988f100114048098e623c510120263949f4048098e623c10120263988f4048098e623c10120263988f144048098e527d0120263988f14048098e623cf10012026393af1004048098e623c110120263949f5120100, by decide +kernel⟩
private def leaf272 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,1,3,1,0,1,2,3,2] c ≠ 0} := ⟨0x12114048098e623c4d0120263988f024048098e623c5100202639a9f044048098e527c10120263988f124048098e623c050120263988f4048098e623c510120263949f4048098e623c110120263949f40048098e6a7c5001202639a9fc00048098e5abc048040050120263988f144048098e527cc10120263988f4048098e623c10120263988f144048098e527d0120263988f14048098e623d0120263988fc40048098e4ebc4008110120263949f4048098e623c510120263949f4048098e623c050120263988f0100, by decide +kernel⟩
private def leaf273 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf274 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,0,1,3] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf275 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,1,0,2] c ≠ 0} := ⟨0x4485122263907f48898e51bc1122263907f448898e41fc522263946f45048898e3e3d22263946f120100448898e41fc0454022263928f11408898e4a3d022263967f021408898e4a3c51022263928f0408898e59fc5022263928f5408898e3e3d50222638f8f1408898e59fc0400522263946f5048898e3e3d22263946f01248898e51bc0522263946f31448888e59fd122223967f448888e59fd122223967f40448888e527c40122263946f120100448898e41fc9122263907f100, by decide +kernel⟩
private def leaf276 : {c : ℕ // tree 15 765 5 [0,1,2,1,0,1,3,1,0,3] c ≠ 0} := ⟨0x111248898e51bd22263946f14048898e4a3c1122263907f01148898e51bd50222638f8f448898e41fc1122263907f1448898e41fc1122263907f0448898e41fc522263946f5048898e3e3d22263946f01448898e41fd22263946f0130248898e51bc5122263907f48898e51bc0522263946f5440898e3e3d122263907f0448898e41fc5122263907f0100, by decide +kernel⟩
private def leaf277 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf278 : {c : ℕ // tree 15 765 5 [0,1,2,1,0,1,3,1,2,0] c ≠ 0} := ⟨0x4522263946f1448898e41fd22263946f0448898e41fd122263907f01448898e41fd22263946f48898e51bc5122263907f0448898e41fc04522263946f5408898e3e3d122263907f0448898e41fc5122263907f020448898e41fc522263946f4048898e4a3d22263946f01448898e41fcc05122263907f010, by decide +kernel⟩
private def leaf279 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,1,3,1,2,1] c ≠ 0} := ⟨0x1148898e51bc5122263907f48898e51bc0905022263967f1408898e4a3c5022263967f211408098e527c501022263967f01408898e4a3c5022263967f408898e59fc048040122263946f448898e41fd102263967f48898e51bc522263946f010021448898e41fd22263946f11408898e4a3d22263946f13048898e51bc1848444122243949f1048890e623c4122243988f11048890e527c40044122243949f1048890e623c44122243988f1048890e623c44122243949f1001048890e623c4122243988f11048890e527c401222439a9f11048890e623c040045122243967f2448890e59fc4410222439a9f448890e59fc05122243967f0448890e59fd122243967f10448890e527c4008501122243967f0120100, by decide +kernel⟩
private def leaf280 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf281 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,1,2,3] c ≠ 0} := ⟨0x4484522263946f5008898e4a3d0122263928f048898e51bc4922263946f0148898e51bc4122263928f5048898e3e3d22263946f12010048898e51bd22263946f11048898e4a3c8122263946f100148898e51bc44122263928f48898e51bc0922263946f48898e51bd41222638f8f48898e51bc522263946f01003148898e51bd22263946f15048898e3e3d22263946f15048898e3e3c122263946f015048098e4a3c444120263949f5048098e4a3c14120263928f5048098e4a3d4120263928f14048098e527c40122263946f120100148898e51bc44122263928f48898e51bc122263946f48898e51bc50122263928f02048898e51bc54022263928f48898e51bc50122263928f048898e51bc0522263946f5040898e4a3d0122263928f048898e51bc50122263928f214048898e4a3c122263946f0148898e51bc4122263928f2100100, by decide +kernel⟩
private def leaf282 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf283 : {c : ℕ // tree 15 765 4 [0,1,2,1,0,1,3,2,0] c ≠ 0} := ⟨0x11c8898e39bd122263907fc8898e39bc7222638e6f0c8898e39bc3222638e6f1488898e41ff222638e6f1c8898e39bc083222638e6f10, by decide +kernel⟩
private def leaf284 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,2,1,0] c ≠ 0} := ⟨0x11124c8818e41ff22063946f014c8818e41ff22063946f013448818e3e3c89122063928f04c8818e41fc5322063907f04c8818e41fc04844322063928fc8818e51bc1322063907f4c8818e41fc0449222063928f22488818e4a3c5222063967f488818e59fc049222063928f02488818e4a3c1322063907f1304c8818e41fc14722063946f10c8818e4a3f22063946f014c8818e41ff22063946f012010, by decide +kernel⟩
private def leaf285 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf286 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,2,1,2] c ≠ 0} := ⟨0x4484722063946f13c8818e51bc322063946fc8818e51bc10722063946f0c8818e51bc045122063928f24c8818e41fc1322063907f14c8818e41fd322063907f14c8818e3e3c401322063907f0124c8818e41fc722063946f4c8818e41ff22063946f014c8818e41fc81322063907f100, by decide +kernel⟩
private def leaf287 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,1,3,2,1,3] c ≠ 0} := ⟨0x113212111088818e527d222063967f1488818e59fc1222063967f01488818e4a3d222063967f488818e59fc5222063928f10011488818e4a3c845222063928f488818e59fc445222063919f488818e59fd222063967f01488818e4a3c4804005222063928f1488818e4a3c5222063967f201488818e4a3c40044d2220638f8f3488818e3e3c5222063928f1302488818e4a3c0c222063928f1488818e59fc5222063928f13488818e3e3c1222063967f013488018e4a3cd2220638f8f3488818e3e3c0d2220638f8f11488818e4a3d222063967f012010013088818e4a3c45222063928f488818e59fc0d022063928f1488818e4a3c49222063928f02012112088818e527d222063967f1488818e59fc1222063967f02488818e4a3c9222063928f1488818e59fd222063967f012488818e4a3c09222063928f012488818e4a3c9222063928f12488818e59fc049222063928f02488818e4a3c9222063967f2488818e4a3c5222063967f488818e59fc05222063967f010013480818e4a3c8d202063928f181480818e527cd202063928f013480818e4a3c0c0c222063928f11488818e4a3d222063967f013488818e3e3c9222063928f2100100, by decide +kernel⟩
private def leaf288 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf289 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,1,3,2,3] c ≠ 0} := ⟨0x1121413008898e4a3d22263946f148898e51bd22263946f3048898e3e3c40122263946f02c8898e39bc3222638e6f1c8898e39bf222638e6f1c8098e51bc4320263928f20c8098e4a3c3222638e6f120100c8898e39bf222638e6f15110c0898e4a3f02263946f0c8898e39bf222638e6f0c8898e39bc7222638e6f0100, by decide +kernel⟩
private def leaf290 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf291 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf292 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,0,1,0] c ≠ 0} := ⟨0x444a2a2223907fa8888e51be2a2223907fa8888e51bc40062a2223907f13828888e59fe20a2223928f1828888e59fe20a2223928f828888e59fc400a20a2223928f828888e59fe0a2223967f18028888e623c040060a2223967f828888e59fe20a2223928f018828888e4a3c8060a2223967f828888e59fe20a2223928f08828888e4a3c620a2223928f010018a8888e41fcaa2223946f8a8888e41fea2223946f1008a8888e41fc62a2223907fa8888e51bea2223946f888888e59fc4004ea2223946f1a8888e51bea2223946f2a8888e51bea2223946f18a8088e59fc04022a2223907f10028a8888e41fc62a2223907fa8888e51bca2282223928f1008a8888e41fe2a2223907f14a8888e51bc84004004862a2223907fa8888e51bea2223946f8828888e4a3c4022a2223907f180a8888e4a3ea2223946f2031a8888e51bea2223946f2a8888e51bea2223946f180a0888e623c0402a2223946f80a8888e4a3c6a2223946f0100118a8888e41fe2a2223907fa8888e51be2a2223907fa8888e51bc4022a2223907f12a8888e51bea2223946f888888e59fc40062a2223907f040210, by decide +kernel⟩
private def leaf293 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf294 : {c : ℕ // tree 15 765 5 [0,1,2,1,0,2,0,1,2,0] c ≠ 0} := ⟨0x46222623907f1888988e41fce22623946f8808988e4a3c402222623907f2888988e41fe22623946f88988e51bc6222623907f01001888988e41fe222623907f88988e51be222623907f88988e51bc4006222623907f20310, by decide +kernel⟩
private def leaf295 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,0,1,2,1] c ≠ 0} := ⟨0x46222623907f1888988e41fe22623946f88988e51be2022623928f100888988e41fe222623907f18880988e4a3e202623967f8880988e4a3c06202623967f880988e59fc222623946f88988e51bc6222623907f01002111218808988a527e42022622949f188808988a527c062022622949f88808988a527e60022622949f100118808988a623e42022622949f88808988a527c062022622949f1288808988a527c05062022622949f18808988a623c62022622949f08808988a623c4004e42022622949f88808988a527c062022622949f18808988a623c8062022622949f8808988a623c622022622949f010018888988a4a3ca2222622928f08888988a4a3c6222622967f2180888988a527c2222622967f018888988a4a3c0a2222622928f888988a59fe222622967f198088988a467e222622967f018888988a4a3c0401862222622928f2888988a59fc62222622928f0888988a59fe2222622928f38088988a623c6222622967f010018888988a4a3e222622967f888988a59fc62222622928f08888988a4a3c0522222622928f0120100, by decide +kernel⟩
private def leaf296 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf297 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,0,1,2,3] c ≠ 0} := ⟨0x1121888988e41fe222623907f88988e51be22623946f8808988e4a3c6222623907f01001888988e41fca22623946f888988e41fe22623946f100888988e41fc6222623907f18888188e4a3e220623967f888188e59fe220623967f88088188e527c4006220623967f888188e59fc2222623907f1001888988e41fe222623907f20888988e41fc622623946f88988e51bca2202623928f10018088988e4a3e22623946f8088988e4a3c1060222623928f88988e51bc0460222623928f88988e51be22623946f088988e51bc622623946f88988e51bca60222223919f1002100100, by decide +kernel⟩
private def leaf298 : {c : ℕ // tree 15 765 5 [0,1,2,1,0,2,0,1,3] c ≠ 0} := ⟨0x11a8988e39bc6a26238e6fa8988e39bc6a26238e6fa8908e51bea26238e6f100a8988e39bea26238e6f828988e41fc400aa26238e6f1a8988e39be222623907f01a8988e39bea26238e6f1a8988e39be2a0623907f0a8988e39bc402a26238e6fa8988e39bc6a26238e6f8a0988e41fc2a26238e6f100, by decide +kernel⟩
private def leaf299 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,0,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf300 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,2,0,3,0] c ≠ 0} := ⟨0x4aa26238e6f1a8988e39bd08682623946f1a0988e51bc682623946fa0988e51bc800826239a9f0a0988e51be82623946f100a0988e51be82623946f0a0988e51bc682623946f2120a0988e4a3c0682623946fa0988e51bc8202623988f0a0988e51bcc40048282623928fa0988e51bc682623946f1a0988e51be82623946f20a0888e623c0904008400402a26238e6fa8988e39bc6a26238e6f12088988e4a3e22623946f88988e51bc2a26238e6fa8988e39bc4006a26238e6fa8988e39bc6a26238e6fa8888e51bcaa26238e6f100210010, by decide +kernel⟩
private def leaf301 : {c : ℕ // tree 15 765 6 [0,1,2,1,0,2,0,3,1] c ≠ 0} := ⟨0x46a26238e6f1a8988e39be0a2623907f02a8988e39be282623907fa8988e39bc402a26238e6f1a8988e39bc86a26238e6fa8980e51bea26238e6f1001888988e41fd0a222623907f88988e51bc402a26238e6fa8988e39bc400460a2623907f3a8988e39bc2a26238e6f1a8988e39be2a0623907f0a8988e39be222623907f120100, by decide +kernel⟩
private def leaf302 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,0,3,2] c ≠ 0} := ⟨0x1121828988e41fc8a2623946f828988e41fca2623946f100828988e41fc60a2623907f2808988e4a3ca2623946f828988e41fc4004a2623946f28988e51bc4a2623946f828188e59fc8a2623946f100828988e41fc4004a2623946f28988e51bc80a2623928f12028988e4a3c080a2623946f1828988e41fca082623928f228988e51bc4020a2623907f10011828988e41fe0a2623907f28988e51bca2623946f128988e51bca082623928f0828988e41fc4004a2623946f828988e41fca2623946f828988e41fca2623946f1001212808988e4a3ca2623946f28988e51bc0a2623946f828988e41fc40044a2623946f828988e41fca0a2623907f28988e51bc400a2623946f1828988e41fd8a0a2423967f2828908e4a3c4a0a2423928f0100828988e41fca2623946f1828988e41fca022623928f01201003128988e51be0a2623907f28988e51be0a2623907f28988e51bc40060a2623907f201828988e41fe0a2623907f28988e51be0a2623907f28988e51bc4020a2623907f1828988e41fca022623928f28988e51bcc4004a2623946f28988e51bc4a2623946f828888e59fc8a2623946f1002100100, by decide +kernel⟩
private def leaf303 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf304 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,0] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf305 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf306 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,1,2,0] c ≠ 0} := ⟨0x11188988e41fc6422623907f888988e41fc0622623907f188988e41fc66226238d7f988988e35fe222623907f1002980988e41fe222623907f1001908988e41fc622623907f888988e41fc04622623907f41888988e41fc0806222623907f188988e51be2022623928f1888988e41fc222623946f0288988e51bc6222623907f88988e51bc06222623907f0888988e41fe22623946f18880988e4a3e22623946f0888988e41fc4006222623907f88988e51be22623946f1888988e41fc2222623907f01888988e41fc86222623907f88988e51bc6222622967f88988e51bc222623946f100301188988e51bc62022623928f88988e51bc222623946f88988e51bc6222623907f0888988e41fc04862222223928f888888e59fc2222223967f888888e59fc6222223967f8088888e623c062222223928f08888888e4a3c046222223967f18888888e4a3e222223967f08888888e4a3e2222223928f08888888e4a3c62222223928f01888888e59fc62222223928f888888e59fc22222223928f888888e59fc0a222223967f100210010, by decide +kernel⟩
private def leaf307 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf308 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf309 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,1,2,3] c ≠ 0} := ⟨0x1121188988e41fe422623907f1988988e35fe6226238d7f888988e41fc400622623907f988988e35fe222623907f1001188988e41fc622623946f8108988e4a3c4622623907f088988e51bc08622623907f88988e51bc60602623928f88988e51bc222623946f88988e51bc4622623907f010031188988e41fc84622623907f8188988e3e3e22623946f100188988e41fe22623946f88988e51be22623946f1188988e41fc04004622623946f18108988e4a3e22623946f0188988e41fc622623907f01218188188e4a3e0620623928f0188188e59fe0620623928f011188188e59fc60620623928f188188e59fc0620623967f8188188e4a3c20620623928f18188188e4a3c04620623967f18188188e4a3c620623967f0188188e59fc620623967f02188188e59fc60220623949f1188188e59fc620623967f018188188e4a3c0400622623907f88988e51bc4622623907f88988e51bc04804006422623907f188988e41fc80622623907f1980988e41fe222623907f0188988e41fe222623907f1988988e35fe6226238d7f2100100, by decide +kernel⟩
private def leaf310 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf311 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,1,3,0,1] c ≠ 0} := ⟨0x44486202623967f24080988e623c2202623967f14880988e4a3c2202623967f01134880988e4a3e202623967f880988e59fd2002623988f1001880988e59fd2202623928f880988e59fc04a202623967f014880988e4a3d2202623928f14880908e623e202623967f130880988e59fc2202623967f1004880988e4a3c6202623967f4880988e4a3e202623967f01880988e59fc812202623928f100214880988e4a3d2202623928f880988e59fc052202623928f4880988e4a3c052202623928f1880988e59fd2202623928f880988e59fc046202623967f880988e59fd12200623949f0880988e59fc6202623967f0880988e59fc12202623928f100301980988e41fd0602623928f980988e41fc6602623907f0980988e41fc06602623907f21980988e41fe602623907f1980988659fe602623907f0980988e41fc402602623907f980988e41fd2202623928f31980988e41fc040046602623907f14900988e4a3e602623907f04180988e4a3e602623907f1980988e41fc2602623907f01980988e41fd0602623928f980988e41fc052602223928f980988e41fc6602623907f0980988e41fc92202623928f1002100, by decide +kernel⟩
private def leaf312 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,1,3,0,2] c ≠ 0} := ⟨0x44852402623928f980988e41fc6602623907f0980988e41fc04602623967f14180988e4a3d0602623928f024180988e4a3c2602623907f1980988e41fc2602623907f31980988e41fe602623907f880988e59fc2602623907f1980988e41fc040052602623907f1980988e41fe602623907f4880988e4a3e602623907f1201001980988e41fd0602623928f980988e41fc6602623907f0980988e41fc084492202623928f880988e59fc052202623928f880988e59fc0a202623967f14880988e4a3c2202623967f0980988e41fc6602623907f0100, by decide +kernel⟩
private def leaf313 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,1,3,0,3] c ≠ 0} := ⟨0x11124180988e4a3e602623907f1980988e41fc2602623907f011124900988e4a3e402623967f0134900988e4a3c0a402623967f14900988e4a3c12402623928f0980988e41fc6602623907f0980988e41fe602623907f4880988e4a3e602623907f1980988e41fc04006602623907f24180988e59fc4602623967f4180988e4a3c04602623967f180988e59fcc0602623967f14180988e4a3c0402602623907f1980988e41fe602623907f14980188e4a3e602623907f1980988e41fc2602623907f04880988e4a3e602623907f12010020, by decide +kernel⟩
private def leaf314 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,2,1,3,1] c ≠ 0} := ⟨0x12121188988e51bc422623967f88988e51bc222623946f1188988e41fc222623946f0188988e41fcc4622623907f88988e51bc4620623967f88988e51bc622623946f088988e51bc222623946f100188988e41fc622623907f88988e51be22623946f1188988e41fc040044622623907f488988e51be22623946f14188988e3e3e22623946f088988e51bc40084622623946f14188988e3e3e22623946f088988e51be22623946f088988e51bc4622603967f88988e51bc222623946f88988e51bc480400622623907f188988e41fc4622623907f88988e51bc622623907f0188988e41fc4622623907f88988e51bc506226238f8f88988e51bc0840040044622623907f14108988e4a3e22623946f1188988e41fc222623946f0188988e41fc8622623907f88988e51be22623946f1188988e41fc0400622623907f1512110188188e527c620623967f0188188e59fc620623967f0124188188e4a3c050620623928f31188188e59fd0220623988f188188e59fc0620623967f120100188988e41fca22623946f88988e51bc4622623907f01001188988e41fca22623946f140188988e41fc0622623907f120100, by decide +kernel⟩
private def leaf315 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,2,1,3,2] c ≠ 0} := ⟨0x448622623907f988988e35fc66226238d7f988988e35fe222623907f100188988e41fe602623907f888988e41fc4004c6422623907f1108988e59fca422623907f0908988e41fc6422623907f0908988e41fc04a422623907f908988e41fd2022623928f908988e41fc6422623907f010011908988e41fd0422623928f908988e41fc6422623907f0908988e41fc0486422423967f4908908e4a3c04d0422423919f224108908e527c2422423967f14908908e4a3c12422423928f0161908908e59fc82422423949f908908e59fc6422423967f0908908e59fc0492422423928f01304908908e4a3c84d2022423919f14808908e527c92022423949f0908908e59fc52422423928f01001908988e41fc52022623928f908988e41fc2422623907f908988e41fc2422623907f1201001908988e41fc622623907f888988e41fc0622623907f1988988e35fc806222623907f288988e51bc6222623907f0888988e41fc26226238d7f1988988e35fe6226238d7f2100100, by decide +kernel⟩
private def leaf316 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf317 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf318 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,3,0] c ≠ 0} := ⟨0x1112128988e51bc980a26238f8f0228988e41fc48a2623907f0228988e41fc06a26238e6fa8988e39bc2a26238e6f288988e41fc6a26238e6fa8988e39bc06a26238e6f2a8188e41fc6a26238e6fa8988e39bc2a26238e6f1002031112a0988e51bd84826238f8f011a0988e41fe82623946f01a0988e41fc4682623907fa0988e51bc8282623946f1a0988e41fc400e02623907f122a0988e41fc044e826238d7f3a0988e35fe82623946f03a0988e35fc682623907f3a0988e35fc48040044a82623946f220988e59fc04a82623907fa0988e51bc04a82623907f2a0988e51bc0a82623907f12a0988e41fc0a82623907f021a0988e41fce02623907f12a0988e41fce826238d7f21001001328988e35fc6a26238e6fa8988e39bc2a26238e6fa8988e39bc682623907f31001308988e41fc622623907f388988e35fc4e226238d7f0288988e41fc06a26238e6f21a8988e39bea2621946fa8988e39bc402a26238e6f011328988e35fea26238e6fa8988e39bc0ea22238d7f1a8988e39bea26238e6f0210010, by decide +kernel⟩
private def leaf319 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,2,3,1] c ≠ 0} := ⟨0x44484a2623907fa8988e39bc06a26238e6fa8988e39bc6a26238e6f1a8988e35fea26238e6f100a8988e39bc0aa26238e6f1a0988e41fc6a26238e6fa8988e39bc2a26238e6f100121188988e41fca22623907f03288988e41fce02623907f188988e41fc40046a26238e6fa8988e39bcaa26238d7f0212a8988e35fcea26038d7f1a8988e35fc402a26238e6fa8988e39bea26238e6fa8988e39bc4aa26238d7f010011328188e41fc46a0623907f2a8188e41fc04aa0623907f22a8188e41fc04aa0623907f5288188e3e3ea0623946f012a8188e41fcaa0623907f013023a0188e41fc6a0623907f100411a8188e41fce20623907f12a8188e41fc0aa0623907f21a8188e41fc4004ca0623907f1a8188e41fcaa0623907f3a8188e35fcea06238d7f100388188e41fc46a0623907f213a8188e35fc0aa0623907f0120100, by decide +kernel⟩
private def leaf320 : {c : ℕ // tree 15 765 9 [0,1,2,1,0,2,3,2] c ≠ 0} := ⟨0x1211128988e41fc4ca2623946f28988e51bc4a2623907f100213108988e3e3c4a2623907f28988e51bc044a2623907f128988e41fc04a2623946f3128188e3e3c4a2623946f28988e51bc04a2623907f100128988e51bc4a2623907f2013120988e3e3c4482623928f2120988e4a3c044a2623907f28988e51bc04a2623907f1001308988e41fc4a2623907f328988e35fc4ca26238d7f0228988e41fc0488a2623907f328988e35fc4a2623907f328988e35fc4ca26238d7f010011228988e41fc4a2623907f228988e41fc144484a2423928f22128908e4a3c44a2423967f128908e59fc0484a2423928f02128908e4a3c0ca2423907f13013228908e3e3c48a2423928f2228908e4a3c08ca2423907f100128988e41fcc22623907f1201001228988e41fc44a2623946f28988e51bc8a2623907f0228988e41fc48a2623907f030128988e51bc48a2623907f28988e51bc088a2623907f013208988e3e3c8a2623907f28988e51bc048a2623907f228988e41fc04a2623946f3228188e3e3c4a2623946f28988e51bc08a2623907f100213220988e3e3ca2623946f28988e51bc048a2623907f28988e51bc04a2623946f28988e51bc8a2623907f0228988e41fc48a2623907f010014128988e41fc8a2623907f01128988e41fcc22623907f1228988e41fc08044a2623907f128988e41fca2623946f328988e35fcca26238d7f100308988e41fc44a2623907f21328988e35fc08a2623907f01228988e41fcca2223907f1328988e35fca2623946f02100100, by decide +kernel⟩
private def leaf321 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf322 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf323 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,3,0,1] c ≠ 0} := ⟨0x4449102663907f600998e41fc059026638d7f240998e41fc5902463907f640998e35fd102663907f100640998e35fc902663907f40998e51bc902663907f1240998e41fc902663907f21001002600998e41fc502663946f21640998e35fd9026638d7f40998e51bc400902663907f011640998e35fd9026638d7f640198e41fc19026638d7f1640998e35fd02663946f0440998e41fc4004902663907f440998e41fc81802663907f1440998e41fc902663907f03100160998e39bd826638e6f60998e39bc580663946f60998e39bd826638e6f10060998e39bd826638e6f420998e41fc40045826638e6f60998e39bd9026638d7f0216620998641fc59826618d7f60998651bc1902661907f460998641fc480401826638e6f60998e39bd826638e6f3160898e51bd826638e6f21001001112460898e41fd82263946f60898e51bd1082263928f1001460898e41fd82263946f4060898e4a3c582263946f204060898e4a3d82263946f160898e51bc04005182263907f260898e51bd82263946f440898e59fc401182263907f1460898e41fd82263946f013460898e41fd182263907f10040160998e39bd826638e6f420998e41fc05826638e6f60998e39bc582623946f360998e39bc401826638e6f02100, by decide +kernel⟩
private def leaf324 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,3,0,2] c ≠ 0} := ⟨0x1121600998e41fc882663907f1620998e35fd082663907f620998e35fc4018826638d7f220998e41fd082663907f1001220998e41fc9802663907f0620998e35fc58826638d7f21620998e35fc82663946f620998e35fc400882663907f01120998e51bd8826638d7f620198e41fc082663946f1420998e41fc82663946f0620998e35fd8826638d7f1201001220998e41fd082663907f203600998e41fc882663907f1620998e35fd082663907f21001001160998e39bd826638e6f60998e39bc902663907f60998e39bc4005826638e6f60998e39bd8826638d7f01260998e39bc044982623907f460988e41fd41082663907f1360998e39bc19026638d7f60998e39bc480401826638e6f2160998e39bd826638e6f240998e41fc1826638e6f1160998e39bd826638e6f60898e51bc1826638e6f2100100, by decide +kernel⟩
private def leaf325 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,3,0,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf326 : {c : ℕ // tree 15 765 8 [0,1,2,1,0,3,1,0] c ≠ 0} := ⟨0x4c4844a0663907f428198e41fc1420663907f128198e41fc50a0663907f0520198e41fc4a0663907f428198e41fc40045a06638e6f548198e35fda06638e6f068198e39bc445a0623907f168188e41fc9a0623946f68188e51bc400da06638e6f10068198e39bc044920663946f48198e51bc710206638f8f0448198e41fc05120663907f448198e41fc4520663946f448118e59fd20663946f0448198e41fd20663946f100448198e41fc09120663907f1448198e41fc8701206638f8f0448198e41fc05120663907f01448198e41fd20663946f48198e51bc51100663928f020448198e41fc520663946f48198e51bc50120663928f048198e51bc1120663907f100168198e39bd0a0663907f68198e39bc05a06638e6f2168198c51bda06638e6f68198e39bc401a06638e6f012010, by decide +kernel⟩
private def leaf327 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf328 : {c : ℕ // tree 15 765 5 [0,1,2,1,0,3,1,2] c ≠ 0} := ⟨0x44a26638e6f128998e39bc8a26638e6f031528198e35fca26638e6f28998e39bc401826638e6f01168990e39bc8522643907f168990e39bc0582643907f68990e39bda26438e6f100215128990e41fc5a26438e6f68990e39bc0522643907f68990e39bc480401a26638b6f28998e39bd226638e6f68998e2dbc5a26638b6f0100, by decide +kernel⟩
private def leaf329 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,3,1,3] c ≠ 0} := ⟨0x44494226638d7f48998e39bc5226638e6f048998e39bc05226638e6f48998e39bc44522463907f148918e41fc922463946f48918e51bc401226638e6f48998e39bc401226638e6f021500998e41fc4502663907f440998e41fc10502663907f1540998e35fd5026638d7f440998e41fc4008062663925f508998e35fd226638e6f0148998e39bd226638e6f048998e39bd226638e6f118998e497d122263907f8998e497c1226638e6f2100100, by decide +kernel⟩
private def leaf330 : {c : ℕ // tree 15 765 7 [0,1,2,1,0,3,2] c ≠ 0} := ⟨0x11218998e497c4a26638e6f8998e497c08c826638d7f8998e497ca26638e6f10028998e39bc4a26638e6f21128998e35fe2663925f8998e497c400a26638e6f011328198e35fc4a0663907f228198e41fc0a26638e6f308998e35fca26638e6f120100141120998e41fc882663907f028998e39bc80a26638e6f1308998e35fca26638e6f28998e39bc0a26638e6f1328898e35fca26638e6f2100100111248998e39bd226638e6f01348998e39bc09a26638b6f168998e2dbc1826638e6f0128998e39bda26638b6f68998e2dbc049a26638b6f0141328918e35fc4a2463907f228918e41fc05a24638e6f68918e39bc4c1a24638e6f01348918e35fc522463907f348918e35fc922463907f348918e35fc401a24638e6f1201001348998e39bda26638b6f168998e2dbc1826638e6f028998e39bc5226638e6f68998e2dbc5a26638b6f020148998e39bda26638b6f68998e2dbc0a26638e6f168998e2dbda26638b6f0168898e39bda26638b6f2100100, by decide +kernel⟩
private def leaf331 : {c : ℕ // tree 15 765 1 [0,1,2,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf332 : {c : ℕ // tree 15 765 1 [0,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf333 : {c : ℕ // tree 15 765 1 [0,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf334 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf335 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,0,1,0] c ≠ 0} := ⟨0x1141998e39bc5066638e6f41998e39bc6663925fc01998e35fc4005066638e6f21998e497c6663925f441198e41fc401066638e6f141998e39bc09102663907f1840998e41ff002663907f01c40998e35fd102663907fc40998e35fc2102663907f14010041998e39bc4506623946f1841988e41fd06623946f41988e51bd2006623928f1002841988e41fc6106623907f41988e51bd06623946f100141988e51bd06623946f20841988e41fe106623907f10041998e39bc5066638e6f041998e39bc9066638e6f41998e39bc70066638d7f0100210, by decide +kernel⟩
private def leaf336 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf337 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,0,1,2] c ≠ 0} := ⟨0x44866638e6f61198e39bd866638b6f141998e39bc1866638b6f015211860998641fe182661907f60998651bc641826618f8f860998641fc06182661907f0860998641fc1866618e6f61998639be106661907f12010060998e39bc866638e6f1821898e41fc9086263907f1c21898e35fc30862638d7f03121998e39bc866638e6f2100100, by decide +kernel⟩
private def leaf338 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,0,1,3] c ≠ 0} := ⟨0x1161898e39bc44ca186063907f1861818e41fd86063946f5841818e3e3c400586063946f61818e51bc82186063907f861818e41fc401862638e6f161898e39bd862638e6fc41898e35fc4006086263907f421898e41ff082263907f0421898e41fc6086263907f20421898e41fe086263907f1c01898e41fc04009862638e6f1161898e39bd862638e6f461898e35fc085862638e6f061898e39bd862638e6f421898e41fc4004506263946f14041898e4a3d06263946f141898e51bc1106263907f0441898e41fc9106263907f4440898e4a3d06263946f141898e51bc0401106263907f11441898e41fd06263946f4441898e3e3c1106263907f1441898e41fc1106263907f25401898e3e3d06263946f141898e51bc0401106263907f441898e41fc541062638f8f21441898e41fc1106263907f012010030, by decide +kernel⟩
private def leaf339 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,0,2] c ≠ 0} := ⟨0x4485866638b6f61998e2dbc5066638e6f021998e39bc05866638b6f261198e39bc1866638b6f161998e2dbc866638e6f0161998e2dbd066638e6f61998e2dbc401826638e6f361998e2dbd866638b6f141998e39bc040045866238e6f1361988e39bc5866238e6f0121988e51be086623907f821988e41fc2086623907f821988e41fc4009866238e6f1141988e51bc506623946f841988e41fc2106623907f21840988e4a3d06623946f100841988e41fe106623907f1004061998e2dbc49866638b6f21998e39bd866638b6f100160998e39bd066638e6f1341998e39bc9066638e6f10061998e2dbd866638b6f120100121998e39bc4866638e6f2a21198e35fc0866638e6f121998e39be8066638d7f21998e39bc4008882663907f1820998e41fd00866638e6f1002121998e39bc8866638e6f1a01998e35fc0886263907fa21898e35fe086263907f10021998e39bc446663925f1998e497c86662946f02121998e39bc0866638e6f0111998e497c866638e6fa20998e35fc06663925f121998e39bc6663925f02100100, by decide +kernel⟩
private def leaf340 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,0,3,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf341 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,0,3,1] c ≠ 0} := ⟨0x45826638e6f1460998e35fd826638e6f160998e39bc1082663907f60998e39bd826638e6f1002412160198e51bd0180663928f060198e51bd80663946f14060198e4a3c180663946f01460198e41fc580663946f4420198e4a3d80663946f02460198e41fc4005180663907f460198e41fcc180663946f1460198e41fd180663907f01160198e51bd100663967f60198e51bc1180663907f2100100160998e39bc5826638e6f2260998e35fc0c5826638e6f060998e39bc04582643946f1660990e35fd9826438d7f02460990e41fc59826438d7f0660990e35fc0859026638d7f60998e39bd826638e6f100160998e39bd082663907f60998e39bc1826638e6f460998e35fd826638e6f160998e39bc040044902663907f1440998e41fd802663907f032240998e41fd102663907f1001240998e41fc4902663907f2240998e41fc0902663907f140998e51bc19026638d7f011640998e35fd102663907f640998e35fc0902663907f1640998e35fc1802663907f2440998e41fc400502663946f1640998e35fd9026638d7f0440998e41fd902263907f640998e35fd9026638d7f100240998e41fc459026638d7f40998e51bd9026638d7f02140998e51bc1802663907f0120100, by decide +kernel⟩
private def leaf342 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,0,3,2] c ≠ 0} := ⟨0x112160998e39bc980663946f60998e39bd826638e6f10060998e39bc4902663907f60998e39bd826638e6f10060998e39bc045826638e6f13420998e41fc09826638e6f1640998e35fc14982463907f460918e41fc401826638e6f12620998e35fd826638e6f60998e39bc40044902663907f60998e39bd826638e6f060998e39bd826638e6f100131420998e41fc98826638d7f0220998e41fc5802663907f02220998e41fd082663907f1001220998e41fd082663907f620998e35fc045082663907f620998e35fd8826638d7f0220998e41fc5802663907f020120998e51bc5082663907f20998e51bc098826638d7f1620998e35fc1882263907f20998e51bd8826638d7f100220998e41fc4482663946f620998e35fd8826638d7f021620998e35fc18826638d7f01600998e41fc882663907f2100100, by decide +kernel⟩
private def leaf343 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf344 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf345 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf346 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf347 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,1,2,0] c ≠ 0} := ⟨0x1141198e51bc50104663928f41198e51bc70004663928f041198e51bc060104663928f241198e51bc104663946f14041198e4a3c850104663928f041198e51bc050104663928f41198e51bf0100663928f100241198e51bc60104663928f41198e51bc10104663928f41198e51bc504663946f01001218041198e4a3d04663946f041198e51bd04663946f0118041198e4a3c904663946f1c041198e3e3c104663946f041198e51bc4904663946f014041198e4a3d04663946fc001198e4a3c40080504663946f1c041198e3e3d04663946f1c041198e3e3c104663946f02c041098e4a3c70104263928f21c041098e4a3c30104263928fc041098e4a3d0104263988f10011c041098e4a3e10104263949fc041098e4a3c30104263928f188041098e527f0104263928f0c041098e4a3c40104663946f031141198e51bd04663946f41198e51bc701046638f8f041198e51bc104663946f18041198e4a3d04663946f0210010, by decide +kernel⟩
private def leaf348 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,1,2,1,0] c ≠ 0} := ⟨0x11441198e41fc61100663928f2440198e59fc1100663967f11440198e59fe01100663949f440198e59fc08601100663949f0440198e59fd100663967f440198e59fe001006639a9f1440198e59fc04005100663967f041198e51bc104663946f1441198e41fd04663946f018401198e4a3c9004663967f1401198e59fe1004663928f01401198e59fd004663967f488401098e527c480401004663967f0412010, by decide +kernel⟩
private def leaf349 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf350 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf351 : {c : ℕ // tree 15 765 9 [0,1,2,1,3,1,0,1,2,1,3] c ≠ 0} := ⟨0x4449104663167f441198c59fc5104663167f8441198c4a3c05104663167f0441198c59fc04c61004663188f8401198c623cc640100466316af8401198c623c061004663188f08401198c623c04861004663188f8401198c623e40100466316af18401198c623c21004663188f08401198c623c61004663188f108401198c5abe1004663188f08401198c623c642000466316af3018401198c623c0400461004663188f8401198c623e1004663188f1900401198c5abe1004663188f0138401198c623e1004663188f908401198c4ebc4804021004663188f018401198c623e1004663188f900401198c5abc61004663188f08401198c623c0461004663188f108401198c5abe1004663188f08401198c623c4c21004663188f28401198c623e42000466316af18401198c623c040061004663188f2900401198c5abc602100466316af08401198c623c21004663188f18401198c623e1004663188f8401198c623e02100466316af1001201001441198c59fd104663167f441198c59fc61104663128f0441198c59fc21104663128f8441198c4a3d104663167f116108041198c5abe0104663188f021441198c59fc21104663128f01441198c59fc0401861104663128f441198c59fd104663167f1441198c59fe1104663128f018441198c4a3c081104663167f18441198c4a3d104663167f2441198c59fe0104663188f1441198c59fc040061104663128f280441198c527c61104663128f0308441198c4a3c61104663128f0100, by decide +kernel⟩
private def leaf352 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf353 : {c : ℕ // tree 15 765 5 [0,1,2,1,3,1,0,1,2,3] c ≠ 0} := ⟨0x4485104663907f441198e41fc5104663907f41198e51bf10046638f8f100441198e41fd104663907f441198e41fd04663946f141198e51bc0401104663907f31441198e41fd04663946f41198e51bd0104663928f1001441198e41fc1104663907f41198e51bc5104663907f41198e51bc1104663907f100, by decide +kernel⟩
private def leaf354 : {c : ℕ // tree 15 765 5 [0,1,2,1,3,1,0,1,3,0] c ≠ 0} := ⟨0x1141198e51bc5104663907f41198e51bc1104663907f441198e41fc5104663907f41198e51bf11006638f8f10020441198e41fc5104663907f441198e41fc5104663907f41198e51bf10046638f8f100441198e41fc90104663928f41198e51bc504663946f0100341198e51bc5104663907f41198e51bd04663946fc041198e3e3c4005104663907f010, by decide +kernel⟩
private def leaf355 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,1,0] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf356 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf357 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,1,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf358 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,1,3,1,2,0,1] c ≠ 0} := ⟨0x450104263988f113540041098e4ebd0104263988f04041098e623c510104263949f04041098e623c094510104263949f04041098e623d0104263988f144041098e527d0104263988f04041098e623c40048510104263949f4041098e623c10104263988f4041098e623c04510104263949f241098e81bc50104263988f41098e81bc0510104263949f04041098e623c08510104263949f030114041098e623c510104263949f4041098e623c110104263949f4041098e623c10104263988f114041098e623d50010426393af4041098e623c10104263988f144041098e527c10104263988f02100, by decide +kernel⟩
private def leaf359 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,0,1,3,1,2,0,2] c ≠ 0} := ⟨0x112114041098e623d50010426393af4041098e623c10104263988f144041098e527c10104263988f04041098e623d0104263988f144041098e527d0104263988f0144041098e527c10104263988f3144041098e527d0104263988f04041098e623c400450104263988f144041098e527d0104263988f02500041098e5abc5001042639a9f40041098e6a7c0510104263949f04041098e623c10104263988f124041098e623c0510104263949f4041098e623c4d0104263988f044001098e6a7d0104263988f12010020, by decide +kernel⟩
private def leaf360 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,0,1,3,1,2,0,3] c ≠ 0} := ⟨0x44490104263988f4041098e623c0450104263988f2140041098e5abc510104263949f04041098e623c10104263988f124041098e623c0510104263949f034041098e623c510104263949f204041098e623c40050104263988f144041098e527d0104263988f024041098e623c10104263988f114041098e623d50010426393af4041098e623c08510104263949f040144041098e527d0104263988f144041098e527d0104263988f044040098e6a7d0104263988f12010024041098e623c450104263988f540041098e4ebd0104263988f04041098e623c510104263949f04041098e623c10104263988f4041098e623c510104263949f4041098e623c0510104263949f0100, by decide +kernel⟩
private def leaf361 : {c : ℕ // tree 15 765 11 [0,1,2,1,3,1,0,1,3,1,2,1] c ≠ 0} := ⟨0x45104263967f13441098e59fc511104263919f04441098e4a3c0905104263967f441098e59fe044011042439caf100441090e72bc4011042439caf100441090e72bd104243a27f41441090e89fc4011042439caf01441090e89fc04005011042439a9f40441090e6a7d011042439a9f140441090e5abcc5011042439a9f0100120100441098e59fc0845104263967f441098e59fd104263967f144441098e467c1104263967f0441098e59fc501104263949f441098e59fc4c11104263928f01441098e59fd11004263949f441098e59fc11104263928f120100, by decide +kernel⟩
private def leaf362 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf363 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,0,1,3,1,2,3] c ≠ 0} := ⟨0x11211441098e59fc9104263967f14441098e4a3c1104263967f04441098e4a3c51104263928f0441098e59fd104263967f4041098e623d104263967f1441098e59fc04011104263928f314441098e4a3c11104263928f441098e59fc5104263967f441098e59fc51104263928f04441098e4a3c11104263928f100, by decide +kernel⟩
private def leaf364 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf365 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,1,3,2] c ≠ 0} := ⟨0x449104663907f441198e41fc044c9104463967f18441118e4a3d104463967f441118e59fd20104463949f10011441118e59fd01104463949f441118e59fc1104463967f441118e59fc40104663946f041198e51bc4904663946f41198e51bf01046638f8f100118401198e4a3d004663967fc401198e3e3c710046638f8f0401198e59fc1004663967f18401198e4a3f0004663928f04401198e4a3e1004663928f120100441198e41fd04663946f1441198e41fc8050904663946f1c041198e3e3c104663946f0441198e41fc5104663907f0100, by decide +kernel⟩
private def leaf366 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf367 : {c : ℕ // tree 15 765 9 [0,1,2,1,3,1,0,2] c ≠ 0} := ⟨0x4485446638e6f51198e39bc5044663907f051198e39bc1446638e6f51198e39bd446638e6f51198e39bd446638e6f1441198e41fc040045144623907f13451188e41fc49044623928f2411188e4a3c9044623928f411188e59fc5044623967f2411188e4a3c0480401144623907f51188e51bc60144623928f20451188e41fc400944623946f1451188e41fd44623946f51188e51be0144623928f100150451188e41fd44623946f1451188e41fd44623946f2451188e41fc401144623907f451188e41fc49104623928fa441188e3e3c8400401446638e6f1251198e39bc04444663946f1411198e41fc44663946f11198e51bd044663907f100411198e41fd044663907f13a410198e3e3e1040663928f100411198e41fc0c5044663907f211198e51bc690442638f8f0411198e41fc044663946f1411198e41fc44663946f11198e51bd044663907f100120100151198e39bd446638e6f51198e39bc5446638e6f50198e51bc60140663928f5051198e39bc401446638e6f02151198e39bc9446638e6f12051098e4a3d44263946f8051098e4a3c401446638e6f051198e39bc5446638e6f41198e51bc4504663946fa041198e3e3d04663946f041198e51bc68004663928f0402100100, by decide +kernel⟩
private def leaf368 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,3,0] c ≠ 0} := ⟨0x12121450198e41fd40663946f50198e51bd140663907f100450198e41fd140663907f011450198e41fc940663946f16450188e3e3c1140663907f050198e51bc4940663946f50198e51bd140663907f1001150198e51bd40663946f6410198e3e3c1140663907f450198e41fc4005140663907f50198e51bc910140663928f1002450198e41fd140663907f1440198e59fd40663946f2100100150198e51bc5140663907f50198e51bc51040663928f050198e51bd40663946f450198e41fc400940663946f1450198e41fd40663946f01450098e59fd40663946f450198e41fc40140663946f450198e41fcc401140663907f11450198e41fc940663946f1450198659fc1140663907f021410198e59fd40663946f450198e41fc40140663946f450198e41fd140663907f10011440198e59fc51100663928f6040198e4a3c11100663928f2440198e4a3c5100663967f04012440198e4a3d1100663928f440198e59fc04591006638f8f6440198e3e3d100663967f02440198e4a3c59000663928f06040198e4a3c91100663928f100210010, by decide +kernel⟩
private def leaf369 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,0,3,1] c ≠ 0} := ⟨0x45140663907f1134450198e3e3d140663907f0450198e41fc5040663967f50198e51bd140663907f10050198e51bd140663907f450198e41fc4009140663907f50198e51bc5140663907f50198e51bc9140663907f100450198e41fd140663907f1440198e59fd40663946f2100100121450198e41fd40663946f50198e51bd140663907f100450198e41fd140663907f01150198e51bc511406638f8f50198e51bc09140643967f144050190e623d140643967f450190e59fc400591406438f8f050198e51bd40663946f4450198e3e3c40084540663946f4410198e4a3d40663946f0450198e41fd140663907f100150198e51bc50140663928f50198e51bc140663946f250198e51bd0140663928f10050198e51bc50140663928f50198e51bc58040663928f02012050198e4a3c940663946f16050198e3e3c181406638f8f050198e51bc50140663928f3016040198e4a3d40663946f2100100130, by decide +kernel⟩
private def leaf370 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,0,3,2] c ≠ 0} := ⟨0x449140663907f50198e51bc5140663907f50198e51bd40663946f450198e41fc4005140663907f0450198e41fd40663946f1450198e41fd40663946f2450198e41fc401140663907f450198e41fc5100663967f50198e51bc84004004540663946f1350198e51bd40663946f450198e41fc400940663946f1450198e41fd40663946f0162450118e4a3d1140463928f10050198e51bd140663907f450198e41fd40663946f16440198e3e3c0401140663907f1250198e51bd140663907f450198e41fc4004511040663928f2410198e4a3c590406638f8f022410198e4a3d1040663928f10012410198e4a3d1040663928f6410198e3e3c045040663967f6410198e3e3d90406638f8f02410198e4a3c4c18040663928f24410198e4a3c4005040663967f14410198e4a3d1040663928f026410198e3e3c590406638f8f06410198e3e3c1040663967f14410198e4a3d8040663928f012010013150198e51bc581406638f8f50198e51bc0981406638f8f050198e51bc50140663928f50198e51bc0540663946f50198e51bd0140663928f100250198e51bc50140663928f50198e51bc10140663928f50198e51bc58100663928f0100450198e41fc5140663907f450198e41fc5040663967f50198e51bd140663907f100201450198e41fc940663946f16450098e3e3c1140663907f050198e51bc5140663907f50198e51bd40663946f3100112440198e4a3d40663946f50198e51bc1140663907f2100100, by decide +kernel⟩
private def leaf371 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf372 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf373 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,0] c ≠ 0} := ⟨0x45446638e6f151198e39bc444663907f151198e39bc1446638e6f051198e39bc540663907f11150198e41fc8540643967f150198e51bc0540663907f021150198e41fc1005446638e6f0251198e39bd446638e6f141198e41fc5446638e6f010051198e39bc45446638e6f251188e51bc60144623928f60151198e39bc1446638e6f051198e39bc48444663946f8011198e4a3c44663946f04111198e51be80446638f8f11198e51bc28004663928f111198e51bc04005446638e6f0201151098e41fc44c8544063967f151098e51bc0544263907f051098e51bc4a84442638f8f01151098e41fc0544263907f51098e51bc4544263907f20151098e41fc4008544263907f1151098e41fd44263946f1151098e41fd44263946f0151098e41fc400544263907f51098e51bc4544263907f51098e51bca0144263928f100351098e51bc4544263907f2141098e4a3c04544263907f01001141198e41fc504663907f141198e41fd04663946f1141198e41fd04663946f0141198e41fc4004504663946f13101198e59fc504663946f041198e51bc09c685046628f8fa041198a4a3c504662967f10041198e51bc084504663946f41198e51bc500663967f141198e51bc104663946f041198e51bc4504663907f41198e51bc0504663907f100301151198e39bc540663907f51198e39bc1446638e6f210010, by decide +kernel⟩
private def leaf374 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf375 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf376 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf377 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,1,2,0] c ≠ 0} := ⟨0x11111190e59fc444643967f8111190e4a3c4444643967f8111190e4a3c444643967f1008111190e4a3c0444643967f18111190e4a3c444643967f1111190e59fe0444643928f111190e59fe0044643988f1808011190e5abd80480400804444643967f2111190e59fc60444243988f111190e59fc04444643967f8111190e4a3c444643967f1008111190e4a3c0c60444643928f010, by decide +kernel⟩
private def leaf378 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,0] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf379 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf380 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf381 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,1,2,1,3,0] c ≠ 0} := ⟨0x460404643988f8101190e623e0404643988f18101190e623c8602040464396af08101190e623c060404643988f8101190e623e0404643988f800101190e72bc4804008060404643988f8101190e623e0404643988f18101190e623e0404643988f800101190e72bc4020404643988f018101190e623e0404643988f18101190e623e0404643988f8101190e623e0200046439caf1201008101190e623c060404643988f28101190e623c60404643988f21808101190e5abc20404643988f018101190e623e0404643988f800101190e72bc400c060404643988f8101190e623e0404643988f1808101190e5abc20404643988f018101190e623e0404643988f018101190e623e0404643988f1808101190e5abe0404643988f0210010, by decide +kernel⟩
private def leaf382 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,0] c ≠ 0} := ⟨0x460404643988f8101190e623e0404643988f18101190e623c8602040464396af08101190e623c04c20404643988f08101190e623c460200046439caf2808001190e72bc600200046439ebf218808001190e62fc20200046439caf0150808001190e72bc060200046439caf808001190e72be00200046439ebf18808001190e62fc20200046439caf012808001190e72bc0460200046439caf808001190e72be0200046439caf118008001190e6b3e0004643a48f01808001190e72bc20200046439caf03808001190e72bc4020404643988f08101190e623e0404643988f16211101190e89fe200040464398bf101190e89fc20004046439caf800101190e72bc4020404643988f012010, by decide +kernel⟩
private def leaf383 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf384 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,0] c ≠ 0} := ⟨0x1112808101190c72be00204046431ebf1808101190c72bc20204046431caf01808101190c72be0204046431caf01808101190c72bca0204046431caf0808101190c72bc460404643248f8008101190c7afe0404643248f0218808101190c62fc100460204046431caf3808101190c72bc20204046431caf808101190c72be20004046431ebf1201002808101190c72be0204046431caf1001808101190c72be0204046431caf8008101190c7afc6202040464318bf0808101190c72bc0460204046431caf2808101190c72bc4600204046431acf601808101190c72bc20204046431caf0808101190c72bc460204046431caf8808101190c62fe0204046431caf0808101190c72be0204046431caf8808001190c7afc4804008060204046431caf2808101190c72bc600204046431ebf218808101190c62fc1406202040464318bf0808101190c72bc060204046431caf808101190c72be00204046431ebf18808101190c62fc20204046431caf01808101190c72bc86202040464318bf03011808101190c72be0204046431caf808101190c72bc4600204046431acf8101190c923c060204046431caf0808101190c72bc20204046431caf18808101190c62fe0204046431caf0210010, by decide +kernel⟩
private def leaf385 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,1] c ≠ 0} := ⟨0x18, by decide +kernel⟩
private def leaf386 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf387 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,3,0] c ≠ 0} := ⟨0x11808101190c72be0204046431caf808101190c72bc600204046431ebf21808101190c72bc20204046431caf018808101190c62fc08060204046431caf808101190c72be00204046431ebf1808101190c72bc0c060204046431caf808101190c72bc6202040464318bf0808101190c72bc060204046431caf2808101190c72bc4600204046431acf8101190c923c060204046431caf0808101190c72bc20204046431caf11808101190c72be202040464318bf808101190c72bc20204046431caf210010, by decide +kernel⟩
private def leaf388 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,3,1] c ≠ 0} := ⟨0x4449220004046431ebf118000101190c833e20004046431ebf018800101190c7afc220004046431ebf0113210800101190c833c620004046431ebf8800101190c7afc0620004046431ebf08800101190c7afc220004046431ebf18800101190c7afc220004046431ebf0218800101190c7afc44200040464320cf8800101190c7afc220004046431ebf8800101190c7afc46000040464320cf8800101190c7afc0620004046431ebf0208800101190c7afc44200040464320cf8800101190c7afcc220004046431ebf18800101190c7afc0400c4620004046431ebf110800101190c833e20004046431ebf18800101190c7afc220004046431ebf0110800101190c833ca20004046431ebf08800101190c7afc46000040464320cf2118800101190c6b3c220004046431ebf01308800101190c7afc04844200040464320cf8800101190c7afc220004046431ebf8800101190c7afc46000040464320cf8800101190c7afc050220004046431ebf01110800101190c833e20004046431ebf8800101190c7afc220004046431ebf18800101190c7afce20004046431ebf18800101190c6b3c48040220004046431ebf018800101190c7afc44200040464320cf8800101190c7afc0a20004046431ebf118000101190c833c8620004046431ebf08800101190c7afc0620004046431ebf08800101190c7afc220004046431ebf120100, by decide +kernel⟩
private def leaf389 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,3,2] c ≠ 0} := ⟨0x48460204046431caf2618101190c923c860204046431caf08101190c923c060204046431caf0808101190c72bc20204046431caf11808101190c72be202040464318bf808101190c72bc20204046431caf808101190c72bc40060204046431caf808101190c72be00204046431ebf1808101190c72bc20204046431caf0808101190c72be0204046431caf100, by decide +kernel⟩
private def leaf390 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf391 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf392 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,2,1,0,1,2,1,3,2] c ≠ 0} := ⟨0x1128101190e623e0404643988f18101190e623e0404643988f8101190e623e0004046439caf1201008101190e623c04c60404643988f8101190e623e0404643988f1808101190e5abc20404643988f0128101190e623c060404643988f8101190e623c602040464396af8101190e623c20404643988f10018101190e623e0404643988f8101190e623c60404643988f8101190e623e0004046439caf1008101190e623c20404643988f18101190e623e0404643988f18101190e623e0404643988f808001190e72bc400820404643988f100, by decide +kernel⟩
private def leaf393 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf394 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf395 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,1,2,3] c ≠ 0} := ⟨0x11218111190e4a3e0444643928f01111190e59fca0444643928f0111190e59fc44444643967f111190e59fc444643967f1111190e59fc8700044464393af0111190e59fc04c0444643967f0111190e59fc4444643967f111190e59fc4444643967f3c00011190e5abc400444643967f0111190e59fd44444643967f21c00101190e5abc0444643967f01201001111190e59fc444643967f8111190e4a3c4444643967f020111190e59fc4444643967f111190e59fc60044643988f0111190e59fc20444643928f100, by decide +kernel⟩
private def leaf396 : {c : ℕ // tree 15 765 12 [0,1,2,1,3,1,2,1,0,1,3] c ≠ 0} := ⟨0x1112111190e59fc444643967f1111190e59fe0444643928f111190e59fc4020444643928f01132111190e59fc60444443988f111190e59fc04444643967f8111190e4a3c444643967f1008111190e4a3c0444643967f18111190e4a3c04444643967f111190e59fe0444643928f1111190e59fc0444643967f0111190e59fc4444643967f111190e59fc60044643988f0208111190e4a3c4008444643967f118111090e623c9060444243988f8111090e623c60444243988f111090e89fc60444243988f34008011090e7afe0444243988f1201008111090e623c060444243988f2111090e89fc5020444243988f08111090e623c4804020444243988f8111090e623e0444243988f8111090e623c60444243988f214408111090e56fc20444243988f018111090e623c040085820444643928f011111190e59fc444643967f8111190e4a3c4c0444643967f0111190e59fc60444643928f111190e59fc60044643988f0111190e59fc10444643967f1111190e59fc84444643967f111190e59fd0004046439caf4120100111190e59fc04804004444643967f111190e59fe0444643928f1111190e59fe0444643928f111190e59fc40080444643967f18111190e4a3c444643967f1111190e59fe0444643928f8011190e623c444643967f1201008111190e4a3c0c444643967f18111190e4a3c8460404643988f408101190e5abe0404643988f08101190e623c602040464396af8101190e623c20404643988f100111190e59fc060444643928f0100, by decide +kernel⟩
private def leaf397 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf398 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,2,0,1] c ≠ 0} := ⟨0x464044643928f29011190e4a3c64044643928f219011090e623c24044643928f019011190e4a3c4044643988f9011190e4a3c4024044643928f9011190e4a3ce4044643928f18011190e623c040064044643928f9011190e4a3e4044643928f19011190e4a3c4044643988f9011190e4a3c4024044643928f019011190e4a3c864044643928f9001190e623e4044643928f1009011190e4a3e4044643928f310011128011190e623e0044643988f1a00011190e5abc20044643988f018011190e623e0044643988f018011190e623ca0044643988f018011190e623e02004464396af8011190e623c060044643988f21a08010190e5abc20044643988f0138011190e623c60044643988fa00011190e5abc20044643988f10028011190e623e0044643988f8011190e623c602004464396af8011190e623c060044643988f010018011190e623e0044643988f8011190e623c60044643988fa00011190e5abe0044643988f1008011190e623c0460044643988f211190e81bc682004464393af8011190e623c0680004464396af08011190e623c060044643988f808011190e5abe0044643988f0128011190e623c060044643988f0402100, by decide +kernel⟩
private def leaf399 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,2,0,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf400 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,2,0,3] c ≠ 0} := ⟨0x11129011190e4a3e4044643928f19011190e4a3c4044643988f9011190e4a3c4024044643928f019011190e4a3ce4044643928f9011190e4a3e4044643928f18011190e623c040064044643928f29011190e4a3c24044643928f19011190e4a3c864044643928f9010190e623e4044643928f1009011190e4a3c064044643928f9011190e4a3c64044643928f521011190e623c4044643988f1a00011190e5abc04024044643928f9011190e4a3c480400a4044643928f9011190e4a3e4044643928f19011190e4a3e0044643988f2100100, by decide +kernel⟩
private def leaf401 : {c : ℕ // tree 15 765 10 [0,1,2,1,3,1,2,1,0,2,1] c ≠ 0} := ⟨0x11129011190e4a3e4044643928f19011190e4a3c4044643988f9011190e4a3c4024044643928f019011190e4a3e4044643928f9011190e4a3e4044643928f9011190e4a3c60044643988f0100219011180e623e4044603988f311201011180e72be80404460396afa01011180e5abc280404460396afa01011180e5abe80404460396af11801011180e62fe80404460396af01201009011180e623e4044603988f9011180e623e4044603988f1a08011180e5abc0400464044603988f49011180e623e4044603988f809011180e5abc40085c064044603988f9011180e623e4044603988f1a01011180e5abc24044603988f09011180e623c64044603988f809011180e5abe4044603988f09011180e623c602404460396af3011208011180e72be82004460396afa08011180e5abc282004460396af210010019011190e4a3e4044643928f151011190e623c44044643988f09011190e4a3c24044643928f9011190e4a3c48040064044643928f9011190e4a3e4044643928f19011190e4a3c4044643988f9011190e4a3c400824044643928f9011190e4a3e4044643928f19011190e4a3c864004643988f09011190e4a3c064044643928f8011190e623c840040064044643928f9011190e4a3e4044643928f19011190e4a3c4044643988f9011190e4a3c4024044643928f9011190e4a3e4044643928f9011190e4a3c60044643988f01001219011190e4a3e4044643928f9011190e4a3c64044643928f1011190e623e4044643928f1009011190e4a3c24044643928f9011190e4a3e4044643928f19011190e4a3e0044643988f2100100130, by decide +kernel⟩
private def leaf402 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf403 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,2,3,0] c ≠ 0} := ⟨0x119011190e4a3e4044643928f9011190e4a3c64044643928f1011190e623e4044643928f10020319011190e4a3e4044643928f29011190e4a3e4044643928f18011190e623c040064044643928f29011190e4a3c64044643928f1011190e623e4044643928f1009011190e4a3c24044643928f19011190e4a3c864044643928f9001190e623e4044643928f1009011190e4a3c064044643928f18011190e623e0044643988f8011190e623c680004464396af05019011190e4a3e4044643928f0210010, by decide +kernel⟩
private def leaf404 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,2,3,1] c ≠ 0} := ⟨0x119011190e4a3ca4044643928f9011190e4a3e4044643928f9011190e4a3c60044643988f010019011190e4a3ce4044643928f019011190e4a3e4044643928f9011190e4a3e4044643928f9011190e4a3c60044643988f0100111011190e623c44044643988f1011190e623c4044643988f1011190e623c4044643988f1a00011190e5abc04004044643988f1011190e623c44044643988f21a01010190e5abc04044643988f1011190e623e00404464396af10013021011190e623c4044643988f1011190e623c600404464396af1011190e623c044044643988fa00011190e5abc84004010444044643988f211190e81bc680404464393af1011190e623c044044643988f01011190e623c04044643988f121011190e623c4044643988f801011190e5abc40044044643988f31011190e623c4044643988f1201001011190e623c84044643988f1011190e623c600404464396af1011190e623c044044643988fa00011190e5abc840040044044643988f21011190e623c44044643988f21a01011190e4ebc280404464393af011011190e623c04044643988f1011190e623ce00404464396af1a00011190e5abc04004044643988f111011190e623e00404464396af1011190e623c0844044643988fa01001190e5abc4044643988f1001011190e623c4044643988f1011190e623cc680004464396af0100120100, by decide +kernel⟩
private def leaf405 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,2,1,0,2,3,2] c ≠ 0} := ⟨0x48464044643928f29011190e4a3c64044643928f1011190e623e4044643928f1009011190e4a3c24044643928f19011190e4a3e4044643928f9011190e4a3e4044643928f12010019011190e4a3e4044643928f9011190e4a3c64044643928f1011190e623e4044643928f1009011190e4a3c24044643928f9011190e4a3e4044643928f19011190e4a3e0044643988f2100100, by decide +kernel⟩
private def leaf406 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf407 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf408 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,0,1] c ≠ 0} := ⟨0x119110190e4a3ca4440643928f19110190e4a3c864440243988f9110190e4a3e4440643928f1009110190e4a3c044440643988f9110190e4a3e4440643928f1009110190e4a3e4440643928f310019110190e4a3e4440643928f9110190e4a3c44440643988f9110190e4a3e4440643928f1009110190e4a3c064440643928f2119100190e623e4400643988f9100190e623c580440064396af0609100190e623c64400643988f9100190e623c4c24400643988f09100190e623e4400643988f1201009110190e4a3e4440643928f9110190e4a3cc60440643988f9110190e4a3c8400400444a0440643988f8110190e623c580044064396af08110190e623c060440643988f8110190e623c060440643988f28110190e623c060440643988f408110190e5abe0440643988f018110190e623e0440643988f0138110190e623c502044064396af8110190e623c20440643988f100409110190e4a3c64440643928f9110190e4a3c64040643988f39110190e4a3c4024440643928f02100, by decide +kernel⟩
private def leaf409 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,0,2] c ≠ 0} := ⟨0x464440643928f9110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f39110190e4a3e4440643928f18110190e623e4440643928f2100100119110190e4a3ca4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f09110190e4a3c464040643988f9010190e623e4040643988f139010190e623e4040643988f100509110190e4a3e4440643928f9110190e4a3c48040064440643928f9110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f029110190e4a3e4440643928f119110190e4a3e4440643928f8110190e623c24440643928f2100100, by decide +kernel⟩
private def leaf410 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,0,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf411 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf412 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,3,1,0,1] c ≠ 0} := ⟨0x111110190e623c44d00444064396af1110190e623c04440643988f11110190e623c04440643988f1110190e623c4440643988f1110190e623c50004406439caf1110190e623c840040084440643988f11110190e623c850044402439caf1110190e623c4440643988f1001110190e623c4440643988f1110190e623c4440643988f1110190e89fc4440643988f210010011110190e623c4440643988f11110190e623c4440643988f14401010190e62fcc4440643988f1001110190e623c104004440643988f1110190e623c44440643988f1110190e623c50040406439caf1110190e623c4440643988f1001110190e623c0c4440643988f11110190e623c85100440064398bf1110190e623c4440643988f1001110190e623c0444440643988f400110190e72bc4440643988f01110190e623c840040044440643988f1110190e623c4440643988f1110190e623c4440643988f1110190e623c580044064396af0100111110190e623c84440643988f1601110190e4ebd80444064393af01401110190e5abc04440643988f1110190e623d00444064396af1002111110190e623d0044006439caf601100190e5abc5c04440643988f01110190e623c500444064396af1110190e623c04440643988f41201001110190e623c4440643988f11110190e623c4440643988f1601010190e5abc08044440643988f401110190e5abc4440643988f031600110190e5abc4440643988f2100100120, by decide +kernel⟩
private def leaf413 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,2,1,0,3,1,0,2,0] c ≠ 0} := ⟨0x111110190e623c4440643988f21110190e623c4440643988f1110190e623c580044064396af0100211110190e623c880444064396af11110190e623c04440643988f01110190e623c44440643988f21601100190e5abc04440643988f1110190e623cc400444440643988f1110190e623c4440643988f1600110190e5abc04440643988f01110190e623c500444064396af40210010, by decide +kernel⟩
private def leaf414 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,1,0,2,1] c ≠ 0} := ⟨0x444440643988f21110190e623c44440643988f21601110190e4ebc180444064393af011110190e623c4440643988f151110190e623c04440643988f1001110190e623c4440643988f1110190e623c80444064396af1600110190e5abc04004440643988f121110190e623c4440643988f1110190e623c4440643988f1600110190e5abc0400444980404064396af601010190e5abc48040406439caf0601010190e5abc050040406439caf601010190e5abc580404064396af0601010190e5abc0580404064396af2601010190e5abc08040406439caf1601010190e5abd80404064396af01602201010190e72bc580404064396af601010190e5abc10040406439caf601010190e5abc580404064396af010031201010190e72bc580404064396af601010190e5abc0980404064396af1401010190e72bc500404064398bf401010190e72bc40180404064396af01601010190e5abd80404064396af601010190e5abc48040406439caf0601010190e5abc04580404064396af1401010190e62fd80404064396af021601010190e5abc180404064396af0120100, by decide +kernel⟩
private def leaf415 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,1,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf416 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,1,0,2,3] c ≠ 0} := ⟨0x11211110190e623c4440643988f1110190e623c4440643988f1110190e623c48004406439caf1110190e623c84004004440643988f1110190e623c44440643988f1110190e623c4440643988f1110190e623c4440643988f1201110190e5abc040044440643988f41110190e623c4440643988f1201001110190e623cc44440643988f1110190e623c48040406439caf1110190e623c4440643988f1001110190e623c04440643988f1110190e623c44440643988f21201110190e5abc04440643988f0111110190e623c4440643988f110190e89fc48004406439caf01110190e623c04440643988f2100100, by decide +kernel⟩
private def leaf417 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,1,0,3] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf418 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf419 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,3,1,2] c ≠ 0} := ⟨0x119110190e4a3e4440643928f311110190e623c4440643988f11110190e623c4440643988f1201010190e72bcc4440643988f1001110190e623c04440643988f1110190e623c44440643988f21201110190e5abc04440643988f01201009110190e4a3e4440643928f9110190e4a3e4440643928f18110190e623e4440643928f2100100119110190e4a3ca4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f0215019110190e4a3e4440643928f411110190e623e4440643928f9110190e4a3c4024440643928f09110190e4a3c64440643928f9110190e4a3c64040643988f9110190e4a3e4440643928f100209110190e4a3e4440643928f118110190e623e0440643988f8110190e623c580044064396af08110190e623c20440643988f18110190e623e0440643988f1608010190e5abc20440643988f02100100, by decide +kernel⟩
private def leaf420 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,1,3] c ≠ 0} := ⟨0x11129110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f019110190e4a3e4440643928f9110190e4a3e4440643928f9110190e4a3c60440643988f9110190e4a3c8400400864440643928f49110190e4a3c44440643988f9110190e4a3e4440643928f100209110190e4a3c64440643928f9110190e4a3c64040643988f9110190e4a3e4440643928f1009110190e4a3c24440643928f9110190e4a3c64440643928f219100190e623e4440643928f9110190e4a3c4024440643928f0119110190e4a3e0440643988f9110190e4a3c64440643928f09110190e4a3c24440643928f2100100, by decide +kernel⟩
private def leaf421 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,1,2,1,0,3,2,0] c ≠ 0} := ⟨0x44e4440643928f9110190e4a3c44440643988f9110190e4a3e4440643928f10029110190e4a3e4440643928f9110190e4a3c60440643988f9110190e4a3c840040064440643928f9110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f019110190e4a3e4440643928f119010190e623e4440643928f9110190e4a3c24440643928f9110190e4a3c4008064440643928f29110190e4a3c44440643988f9110190e4a3e4440643928f1009110190e4a3c24440643928f19110190e4a3c864400643988f9110190e4a3e4440643928f1009110190e4a3c0460440643988f8110190e623e0440643988f138110190e623e0440643988f1008110190e623c24440643928f210010, by decide +kernel⟩
private def leaf422 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,1,2,1,0,3,2,1] c ≠ 0} := ⟨0x464440643928f29110190e4a3c64440643928f219110110e623c24440643928f011110190e623e4440643928f9110190e4a3c4024440643928f9110190e4a3e4440643928f9110190e4a3c60440643988f9110190e4a3c840040064440643928f9110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c4024440643928f0129110190e4a3e4440643928f9110190e4a3e4440643928f18110190e623e4440643928f2100100149110190e4a3c64440643928f9110190e4a3c4c24440643928f09110190e4a3e4440643928f120100, by decide +kernel⟩
private def leaf423 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf424 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,1,0,3,2,3] c ≠ 0} := ⟨0x11219110190e4a3ca4440643928f09110190e4a3c444440643988f1110190e623c84440643988f1110190e623c4440643988f1200110190e72bc4440643988f21001009110190e4a3e4440643928f9110190e4a3c48040064440643928f9110190e4a3e4440643928f11110190e623e4440643928f9110190e4a3c400824440643928f19110190e4a3e4440643928f19010190e623e4440643928f9110190e4a3c4024440643928f09110190e4a3e4440643928f118110190e623e4440643928f9110190e4a3c24440643928f2100100, by decide +kernel⟩
private def leaf425 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf426 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf427 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf428 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,1,3] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf429 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf430 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,1,2,3] c ≠ 0} := ⟨0x1121151198e39bc8544463907f151198e39bc1446638e6f0111198e41fc48444663907f11198e51bc444663907f100151198e39bc1446638e6f51198e39bd446638e6f141198e41fc5446638e6f0100151198e39bc5446638e6f111198e41fc5446638e6f051198e39bc09446638e6f51198e39bc504663907f10031151198e39bc540663907f51198e39bc1446638e6f51198e39bc504663907f120100151198e39bd446638e6f150198e41fc5446638e6f02051198e39bc5446638e6f111198e41fc5446638e6f051198e39bc05446638e6f2151098e41fc5446638e6f051198e39bc0504663907f11141198e41fc8504661967f141198e51bc104663946f021141198e41fc0504663907f41198e51bc4504663907f20141198e41fc4005446638e6f0100, by decide +kernel⟩
private def leaf431 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,1,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf432 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf433 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,2,0,1] c ≠ 0} := ⟨0x1112831818e41fc8c6063907f01231818e41fe846063907f1831818e41fc10088c6063907f1a31818e35fc860c6063907f0a11818e41fc0468c60638d7fa31818e35fc8c6063907f0a21818e41fe0c6063907f1001a30818e41fe0c6063907f20231818e41fc60c6063907fa21818e41fc0c8c6063907f1231818e41fcc6063946f231818e41ff08460638f8f1001231818e41fc8c6063907f2100100131918e39bc4c4463946f231918e39bc0c64638e6f131918e39bc0c64638e6f01162a11918a41fc60c6462907f0a31918a35fe886462907f231918a41fc400844c2463946f31918e39bcc64638e6f031918e39bcc64638e6f1001a10918e41fe046463907f211918e41fc0846463907f1811918e41fc80c40044c64638e6f131918e39be0c2463907f031918e39bcc64638e6f031918e39bc44c6423946f31918e39bcc64638e6f031918e39bc4c64638e6f031918e39bca086463907f1002100, by decide +kernel⟩
private def leaf434 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,0,2,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf435 : {c : ℕ // tree 15 765 10 [0,1,2,1,3,2,0,2,1] c ≠ 0} := ⟨0x444a886423907f1221908e59fc4886423967f8221908e4a3c0886423967f208221908e4a3e0886423928f10013a21908e41fc46086423967f1821908e59fe086423967f821908e59fc520208242396af20821908e59fc402086423967f2821908e59fc6000864239a9f821908e59fc2086423967f1001821908e59fe086423967f80821908e527c06086423967f821908e59fc0602086423949f821908e59fe086423967f0821908e59fc6086423967f80821908e527c048040140a806463907f1821918e41fc0886463907f221918e41fe086463907f1001a21918e35fe8864638d7fa21918e35fc6086463907f0221918e41fc048886463907fa01918e41fe8864638d7fa21918e35fc6086463907f01001121918e51bc6086463907f2820918e4a3ea0824638f8f8820918e4a3c402086463907f221918e51be086463907f100121918e51be086463907f21918e51bc04e086463907f0121918e51bc486463946fa821818e3e3c2086463907f21918e51bc2086463907f1821918e41fc86463946fa801918e3e3e086463907f100120100, by decide +kernel⟩
private def leaf436 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf437 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,2,0,2,3] c ≠ 0} := ⟨0x1121221918e41fe806463907f1821918e41fc0886463907f4821918e41fc400486463946f1a21918e35fe884463907f02221918e41fc0886463907f1a21918e35fc86086463907f0a01918e41fc0468864638d7fa21918e35fc86463946f0821918e41fe086463907f100121918e51bc4886463907f21918e51be88824638f8f21918e51bc400886463907f221918e41fc4886463907f21918e51bc86463946f1002031221918e41fc886463907f1221918e41fc86463946f21918e51bc400886463907f0121918e51bc486463946fa221818e3e3c0886463907f21918e51bc0886463907f1221918e41fc86463946fa201918e3e3c886463907f1001221918e41fc86463946f1221918e41fc86463946f02100100, by decide +kernel⟩
private def leaf438 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,2,0,3] c ≠ 0} := ⟨0x11121a30918e35fc88c2463907f0a10918e41fc60c2463907f0230918e41fcc2463946f1230918e41fc882463967f230918e51bc4008c2463907f230918e41fc4c2463946f230918e41fc8400400468c24638d7f2a30918e35fc60c2463907f030918e51be8c24638d7fa30918e35fc4008c2463907f12a10918e41fc044c2463946f830918e41fca0c2463907f30918e51bc400c2463946f1830918e41fda0824638f8f230918e51bc4020c2463907f10030131918e39bc4c64638e6fa31118e35fc08c64638e6fa21918e35fcc64638e6f10031918e39bc44c6443946f31918e39bcc64638e6f02131918e39bc0846463907fa01918e41fe8464638d7fa11918e35fc6046463907f010011830918e41fccc64638e6f031918e39bc4c64638e6fa21918e35fc0c64638e6f100231918e39bc4c64638e6f221918e41fc8886463907f221918e41fc580864638f8f21918e51bc84004004c64638e6f131918e39bc8c6063907f031918e39bcc64638e6f031918e39bc4c64638e6f211918e41fc04c64638e6f0100, by decide +kernel⟩
private def leaf439 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,2,1,0] c ≠ 0} := ⟨0x44484c2463907f830918e41fc044c2463907f910918e41fc5004c2463907f920918e41fe0c2463907f100130918e51bc64c0463907f930918e35fc08c2463946f930918e35fe0c2463907f100130918e41fc64c24638d7f21910918e41fc20c2463907f01330918e51bc44c2463907f130918e41fc50482463928f0130918e41fc04c2463907f130918e41fc48040084c2463907f1920918e41fe0c2463907f01930918e35fc4c2463907f930918e35fc2442463907f1830918e41fc0400c64638e6f11124121908e4a3e486423907f01921908e41fe486423907f921908e41fd2086423928f1002921918e35fc4486463907f0821918e41fc0486463907f12821918e41fc04c0c64638e6f231918e39bc4004c64638e6f1831818e41fcc64638e6f02811918e41fc4c64638e6f031918e39be086463907f31918e39bc400c64638e6f1131918c51bcc64638e6f31918e39bc084446463946f1810918e59fc46463946f011918e51bc46463946f0811918e41fd0400c64638e6f012010, by decide +kernel⟩
private def leaf440 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf441 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,2,1,2,0] c ≠ 0} := ⟨0x11111918e41fc6442463907f811918e41fc064464638d7f2911918e35fc0446463907f1811918e41fc0a406463907f811918e41fc40064464638d7f111918e41fe046463907f011911918e35fc446463907f911918e35fc2406463907f1811918e41fc0804486046063928f811818e59fc6046063967f81011818e527c06046063967f0811818e59fe046063967f11811818e4a3e046063967f0811818e59fc40046046063928f1811818e4a3c46046063928f811818e59fc46046063928f811818e59fc2046063967f1001811818e4a3c6046063928f11811818e4a3c82046063967f100211918e51bc6046463907f11918e51bc06046463907f0811918e41fc46463946f11801918e4a3c46463946f0811918e41fc400446463946f811918e41fc46463946f111918e51bc2046463907f01111918e51bc6046462967f11918e51bc046463946f811918e41fc086046463907f0301111918e51bc46042463928f11918e51bc2046463907f11918e51bc446463946f0811918e41fc046463946f1811918e41fc6006463928f111918e51bc2046463907f0210010, by decide +kernel⟩
private def leaf442 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf443 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf444 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,2,1,2,3] c ≠ 0} := ⟨0x1121111918e41fd06046463907f0111918e41fe406463907f811918e41fc400448444463967f111118e59fc444463967f11111118e4a3c444463967f01111118e4a3c40044444463928f1111118e4a3c44444463928f111118e59fc44444463928f111118e59fc04444463928f1001111118e4a3c444463967f11111118e4a3c804444463928f1011118e623c4444463967f111118e59fc04444463967f01002111918e41fc46463946f11101918e4a3c46463946f0111918e41fc46463946f111918e51bc0400c4444464638f8f11918e51bc446463907f021111918e41fc0446463907f111918e41fc446463907f11918e51bc446463946f01001111918e51bc44442463928f11918e51bc0446463907f111918e41fc046463946f1111918e41fc4406463928f111918e51bc0446463907f0111918e41fc46463946f1111918e41fc46463946f01201001910918e41fc446463907f20111918e41fc6406463907f811918e41fc064464638d7f111918e41fe4464638d7f0811918e41fc6046463907f0100, by decide +kernel⟩
private def leaf445 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,1,3] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf446 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf447 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf448 : {c : ℕ // tree 15 765 6 [0,1,2,1,3,2,3,0,1] c ≠ 0} := ⟨0x444c6063907f131918e39bcc64638e6f02111918e41fc4c64638e6f031918e39bc486463907f3100131918e39bcc64638e6f1111918e41fc46463946f20111918e41fd040044c6461946f31918e39bcc64638e6f02131918e39bc0c64638e6f011130918e41fcc64638e6f31918e39bc0486463907f131918e39bcc64638e6f02100, by decide +kernel⟩
private def leaf449 : {c : ℕ // tree 15 765 7 [0,1,2,1,3,2,3,0,2] c ≠ 0} := ⟨0x1121121918e41fc4486463907f21918e51bc86463946f021918e51bc486463907f10011221918e51bc484463967f0121918e51bc86463946f0221918e51bc0486463946f32101918e4a3c04486463907f121918e41fc044486463907f21918e51bc86463946f0121918e41fc486463907f1003011122121908e4a3c8486423928f1121908e59fc1804486463907f21918e51bc088406463928f1121918e41fc86463946f01121918e41fc04486463907f21918e51bc8086463946f121918e41fc400486463946f121918e41fc86463946f2101918e4a3c86463946f100121121918e41fc86463946f21918e51bc086463946f121918e41fc400448482463928f121918e51bc86463946f0121918e41fc86463946f0121918e41fc486463907f10011221918e51bc8482463928f01121918e41fc86463946f0121918e41fc886463946f2021918e4a3c8086463928f121918e51bc0400844886463946f121818e59fc0486463946f21918e51bc0486463907f21918e51bc0486463946f121918e41fc8406463928f01121918e41fc486463907f011121918e41fc86463946f21918e51bc0486463907f2100100, by decide +kernel⟩
private def leaf450 : {c : ℕ // tree 15 765 9 [0,1,2,1,3,2,3,0,3] c ≠ 0} := ⟨0x4448449080c0463988f30918e51bcc2463946f100130918e51bcc2463946f022030918e4a3c04c2463946f32010918e623cc2463946f30918e51bc400480c2463928f2130918e51bc0c2463946f0130918e51bc4c2463946f30918e51bc800824639a9f30918e51bcc2463946f100130918e51bcc2463946f030918e51bc401004c64638e6f31918e39bc0448c64638e6f31118e51bc04c64638e6f31918e39bc08c64638e6f0131918e39bcc64638e6f11918e51bc8046463928f11918e51bc4004c64638e6f31918e39bc04c64638e6f020, by decide +kernel⟩
private def leaf451 : {c : ℕ // tree 15 765 5 [0,1,2,1,3,2,3,1,0] c ≠ 0} := ⟨0x11130918e41fc4c64638e6f31918e39bc0c64638e6f31918e39bc04c64638e6f121918e41fcc64638e6f01131918e35fcc64638e6f131918e39bc0c64638e6f01131818e41fc4c64638e6f31918e39bc0c64638e6f31918e39bc0446463907f131918e39bcc64638e6f012010, by decide +kernel⟩
private def leaf452 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf453 : {c : ℕ // tree 15 765 9 [0,1,2,1,3,2,3,1,2] c ≠ 0} := ⟨0x1121111918e41fc4446463907f11918e51bc46463946f0111918e41fc446463907f10031111918e41fc446463907f11918e51bc446463946f020111918e51bc4406463928f301111918e41fc446463907f0111918e41fc4004584c4446443928f11111910e4a3c4446443928f111910e59fc400444046443949f11011910e623cc044046443949f1011910e623c44046443988f1011910e623c44046443949f100211011910e527c44046443988f1011910e623c04046443988f10011910e6a7c44046443988f01001111910e4a3c4446443928f111910e59fc4446443967f0100111918e41fc4446463907f11918e51bc80406463967f111918e51bc46463946f0111918e41fc400844442463967f111918e51bc46463946f0111918e41fc46463946f111918e51bc0446463907f0111918e51bc4406463928f11918e51bc04446463907f111918e41fc0446463907f1001121110918e4a3c46463946f0111918e51bc446463907f011291011118e467c46463946f0111918e51bc46463946f0211918e51bc4046463928f11918e51bc40046463946f11011918e4a3d0044046463928f1011918e4a3c46463946f1002111918e41fc446463907f100111918e51bc446463907f1101918e4a3c446463946f0111918e41fc04446463907f201111818e59fc446463946f11918e51bc0446463907f111918e41fc0446463907f11111918e41fc46463946f11918e51bc0446463907f2100100, by decide +kernel⟩
private def leaf454 : {c : ℕ // tree 15 765 8 [0,1,2,1,3,2,3,1,3] c ≠ 0} := ⟨0x45044c4463907f131118e51bc444463967f31118e51bc0484c4463907f011131118e41fcc4463946f31118e51bc04c4463907f131118e41fc40044840c0463988f31118e51bc4c4463946f031118e51bc04c4463946f3031118e51bc40c4463928f131118e51bc0840c4463928f31118e51bc4004c4463946f1121118e4a3cc4463946f01131118e41fc804c4463907f10021121130118e4a3cc4463946f01131118e41fc4c4463907f0131118e51bc9004c4463907f1131118e41fc0804844484463928f1121118e4a3c484463967f121118e59fc4004484463928f1121118e4a3c44484463928f121118e59fc484463967f10011121118e4a3c4084463988f121118e59fc4484463967f020311121118e4a3c484463967f121118e59fc04484463928f1121118e59fc040044c4463907f1131118e41fcc4463946f31118e51bc084c4463907f100112131018e59fcc4463946f131118e51bc0c4463946f0131118e51bcc4463946f0131118e41fcc04c4463946f111118e59fcc4463946f01131118e41fc4c4463907f011131118e41fcc4463946f31118e51bc04c4463907f2100100, by decide +kernel⟩
private def leaf455 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,3,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf456 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf457 : {c : ℕ // tree 15 765 1 [0,1,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf458 : {c : ℕ // tree 15 765 1 [0,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf459 : {c : ℕ // tree 15 765 1 [0,1,2,3,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf460 : {c : ℕ // tree 15 765 8 [0,1,2,3,0,1] c ≠ 0} := ⟨0x11631ce317c58e73895f239ce317c098e73895f1439ce317c0586738c5f619ce317c8186738c5f3100411128619c639bd8671925f619c6497c6186718d7f10018619c639be186718e6f619c6497c608671907f10028619c639bc58671925f8619c639bc06186718e6f8619c639be6106718d7f10018619c639be4186718d7f208619c639be186718e6f10021639c6317d8e718c5f8439c639bc400718a718b6f18629c639bf18a718b6f0c629c62dbd18a718e6f1c629c62dbc318a718b6f0639c6317c708e718b6f4239c639bf08e718b6f031c039c639bc0400450e738c5f1439ce317f00e738b6f0439ce317c90e738c5fc429ce2dbc40048610e338e6fc438ce2dbc110e338e6fc438ce2dbc050e738c5f439ce317cb00e738b6f1002100, by decide +kernel⟩
private def leaf461 : {c : ℕ // tree 15 765 10 [0,1,2,3,0,2] c ≠ 0} := ⟨0x1121638ce317c4808e33907f1238ce497cc048e33925f220238ce41fc0808e33907f1238ce497c8800e33928f1238ce497c8e33925f0238ce497c400848808a33928f220228ce4a3c808a33967f1220228ce4a3c08808a33928f01238ce497c8e33925f0238ce497c40050408e33907f238ce497c04408e33907f30238ce35fc4808e33907f020110238ce41fc408e33907f238ce497cc08e338d7f238ce497c400c08e338d7f110238ce41fc808e33907f0120238ce41fcc00e33907f21001001638ce317c98e338c5f8618ce39bd8e338c5f1001638ce317ce18e338b6f01638ce317d8e338c5f01130438ce35fc50e33925f8438ce39bc210e338e6f238428ce35fd0e33925f1008438ce39be10e338e6f1003011639ce257d8e73895f619ce317c04858e638c5f86398e2dbc218e638b6f6398e317c0498e73895f239ce317d8e73895f1001639ce257c90e738b6f13439ce317c18e73895f1001239ce317c8e738c5f239ce317c680e738b6f02a229ce2dbe08a738e6f10021239ce317c8e738c5fa219ce2dbc04e73904f39ce413c48e72925f239ca497c8188e72925f1001239ce317c8e738c5f01239ce317e80e738b6f2100100, by decide +kernel⟩
private def leaf462 : {c : ℕ // tree 15 765 10 [0,1,2,3,0,3] c ≠ 0} := ⟨0x1112629ce317d8a738c5f12429ce39bc10988738e6f120621ce41fc98873925f120621ce41fc044818073928f1621ce497d8873925f0621ce497c818873925f31002621ce39bc4988738e6f010011629ce317d8a738c5f6609ce2dbc098a738b6f12629ce317c0590a738b6f629ce317d8a738c5f100134229ce39bd88a738b6f16229ce2dbc188a738b6f012229ce39bd88a738b6f6229ce2dbc0508a738e6f2014229ce39bd88a738b6f6229ce2dbc048a73925f6229ce2dbd88a738b6f016229ce2dbc8a73925f016029ce39bc04004498a738c5f4629ce2dbc058a738c5f4229ce39bc09182738e6f629ce317d8a738c5f10012166294e2dbd98a538b6f0126294e39bc898a538e6f031424294e41fc98a538e6f6294e497c40198a538b6f014629ce2dbc858a738c5f06229ce2dbd8a738c5f629ce317c4004490a738e6f16429ce2dbd90a738b6f036429ce2dbc0590a738b6f2429ce39bd90a738b6f014429ce39bd80a738e6f016429ce2dbd10a738e6f6429ce2dbc0590a738b6f429ce497d90a738b6f016429ce2dbd90a738b6f012010020, by decide +kernel⟩
private def leaf463 : {c : ℕ // tree 15 765 6 [0,1,2,3,1,0] c ≠ 0} := ⟨0x11539ce257c44e738c5f539ce257c054a738c5f2529ce317c054a738c5fc5294e2dbd4a738c5f01529ce317d4a738c5f01302539ce257d0e738c5f100121c138ce2dbd4e338c5f0538ce317d4e338c5f538ce317f10e338b6f1001539ce257d4e73895f1139ce317c14e73895f2439ce317c40044b10c738b6f39ce413c0700e738b6f439ce317c090e738c5f1c419ce2dbc10e738c5f0121c039cc39be10e730e6f054439cc39bc0450e738c5fc419ce2dbce73904f021c039ce2dbc04e73904f8429ce39bce73904f0439ce317d0e738c5f10012010, by decide +kernel⟩
private def leaf464 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf465 : {c : ℕ // tree 15 765 7 [0,1,2,3,1,2,0] c ≠ 0} := ⟨0x444a54a538b6f95294e2dbc0644a538e6f315294e39bc454a538e6f2015294e39bc400454a538e6f295294e2dbc254a538b6f185294e39bc0a14a538e6f94294e39bc40054e538c5f5394e317e14e138e6f15394e317c14e538c5f015394e317d4e538c5f1281394e39bc054e538c5f02015394e317e546538b6f5394e317c048650e538b6f4394e497c04850e52907f294394a39bc18650e528e6f284394a41fe50e528e6f10094394e2dbc0650e538b6f2194394e2dbc0c054e538c5f010, by decide +kernel⟩
private def leaf466 : {c : ℕ // tree 15 765 7 [0,1,2,3,1,2,1,0] c ≠ 0} := ⟨0x1111394e39be44e538b6f91294e39bc644e538b6f0281394e39be44e538b6f1001211394e497c4e53925f081394e39bc604e13907f1181384e41fc604e13907f81384e51be04e13946f10011394e497c204e538e6f0181394e39be04e538e6f0111394e39be44e538b6f91394e2dbc244e538b6f190394e39be44e538b6f012010, by decide +kernel⟩
private def leaf467 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf468 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,2,1,2] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf469 : {c : ℕ // tree 15 765 5 [0,1,2,3,1,2,1,3,0] c ≠ 0} := ⟨0x1191194e39bc4444653907f91194e39bc2446538e6f91194e39bc4644253907f91194e39bc06446538e6f02091194e39bc4604653907f91194e39bc6446538e6f091194e39bc2446538e6f91194e39bc4640653907f91194e39bc06446538e6f010, by decide +kernel⟩
private def leaf470 : {c : ℕ // tree 15 765 4 [0,1,2,3,1,2,1,3,1] c ≠ 0} := ⟨0x1291194e39bc6446538e6f91194e39bc4604653907f91194e39bc2446538e6f100, by decide +kernel⟩
private def leaf471 : {c : ℕ // tree 15 765 9 [0,1,2,3,1,2,1,3,2] c ≠ 0} := ⟨0x448444653907f11111114e4a3cc444453967f1111114e4a3c4444453928f1001621111114e59fc4444453928f1111114e4a3c4004444453967f1111114e4a3c444453967f01111114e4a3c44044453988f1011114e623c44044453949f1011114e623c4044453988f1001111114e4a3c4444453967f01001111194e41fc444653907f11101194e4a3c44653946f011194e51bc444653907f120100111194e41fc444653907f1101194e59fc44653946f111194e51bc0444653907f011194e51bc444653907f11110194e4a3c44653946f01111194e41fc04004c444653946f11194e51bc44446538f8f1111194e41fc0444653907f012111194e41fc444653907f11194e51bc444653907f111194e51bc04004444653907f111194e41fc4404653967f11194e51bc4c0444653907f011194e51bc444653907f1201001111194e41fc44653946f11194e51bc4444253967f2111194e51bc044653946f01111194e41fc08444653907f11194e51bc444653907f111194e51bc0400444653907f111101194e4a3c44653946f11194e51bc0444653907f1111194e41fc08044044653928f111194e51bd00844653946f111194e51bc4044653928f11194e51bc40044653946f1011194e4a3c4044653928f100111194e41fc4440653967f2111194e51bc0444653907f01111194e41fc444653907f2100100, by decide +kernel⟩
private def leaf472 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf473 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf474 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,2,3] c ≠ 0} := ⟨0x13, by decide +kernel⟩
private def leaf475 : {c : ℕ // tree 15 765 10 [0,1,2,3,1,3,0] c ≠ 0} := ⟨0x11519ce317c4546738c5f519ce317d004673907f0519ce317c546738c5f0519ce317c0448509014073967f509ce497d4273925f100509ce497c54273925f0509ce497c044d4273925f440109ce4a3c14273925f1509ce497c14273925f0240519ce317c546738c5f0201519ce317c546338e6f519ce317c546738c5f0519ce317c04446738e6f519ce317c546738c5f0519ce317c044850473946f419ce497c50673925f0419ce497c05040673907f1419ce39bc50673925f01419ce39bc08506738e6f140419ce41fc506738e6f419ce497c400c048440673946f419ce497c50673925f0419ce497c18c5050671907f41419c641fc50671946f1419c651bc400461010671928f440419c64a3d010671967f041419c641fc50671946f1001419ce39bc044506738e6f419ce497d040673907f0211419ce39bc04506738e6f1409ce51bd0673925f1419ce497c10673925f01419ce39bc506738e6f100111419ce39bc50673925f241409ce41fc0506738e6f1419ce497c090673925f419ce497c4004506738e6f1418ce51bd0673925f1419ce497c10673925f011419ce39bc506738e6f0210010, by decide +kernel⟩
private def leaf476 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,3,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf477 : {c : ℕ // tree 15 765 9 [0,1,2,3,1,3,2] c ≠ 0} := ⟨0x112411511ce39bcc544738e6f011511ce39bc544738e6f01110511ce41fc48414073928f1511ce497d4473925f02511ce497c14473925f1302511ce497c414473907f1001511ce39bc544738e6f1001511ce497c4544738e6f511ce497c04454073907f2511ce497c0544738e6f1511ce497c080544738e6f111411ce41fc450473907f11411ce41fc50473946f31001511ce39bc4544738e6f010011321119ce39bc4404673907f1119ce39bc446738e6f1001119ce497c446738e6f201119ce39bc440673907f1119ce39bc44673925f010011119ce39bc588444663907f11198e51bc444663907f1001119ce39bc44673925f01119ce39bc4673925f11119ce35fc4004844673925f11119ce35fc446738e6f01119ce39bc446738e6f1001110119ce41fc44673925f119ce497c04444273907f2119ce497c0446738e6f1119ce497c0446738e6f01119ce497c4446738d7f1119ce39bc04446738e6f1119ce39bc04440673907f119ce497c446738e6f01119ce39bc480400546738c5f1509ce39bd46738c5f1519ce317c146738c5f0519ce317c506738e6f519ce317c546738c5f0100, by decide +kernel⟩
private def leaf478 : {c : ℕ // tree 15 765 1 [0,1,2,3,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf479 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf480 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,0,1] c ≠ 0} := ⟨0x44cc738c5f1331ce317c8c4738e6f02331ce317c4cc738c5f2131ce39bc04cc738c5f0331ce317c88c738e6f331ce317c400548cc728e6f3142131ca41fc85084c72907f042131ca41fc048cc728e6f2331ca39bccc72925f1002331ca39bd088c72907f182231ca41ff088c728d7f02331ca39bc40044c473925f331ce317ccc738c5f021331ce317c05084873907f1c2121ce35fe084873907f1c2121ce35fc30848738d7f02131ce39bc84c738e6f02131ce39bc484c738e6f20310011331ce317c4cc738c5f331ce317ccc738c5f321ce497c400cc738c5f331ce317c04cc33925f331ce317ccc738c5f01331ce317ccc738c5f240231ce41fe008c73907f1401002100, by decide +kernel⟩
private def leaf481 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,0] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf482 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,0,2,1] c ≠ 0} := ⟨0x4488c738e6f132231ce39bc48c73925f022211ce41fe8884738d7f82211ce41fc400888c738e6f12231ce39be880c738d7f012231ce39be808c738d7f231ce497c40088c738e6f0121822318e41fd04a0088c63928f0122318e51be2008c63928f22318e51bc40060088c63928f22318e51bc88c63946f06822318e41fc40088c738e6f82231ce35fc48c73925f02231ce39bc04848c73925f1231ce497e088c738d7f02231ce39bc8c73925f0121802031ce4a3e080c73907f082031ce41fc80c73946f014202231ce39bc400448c73925f1231ce497c8c73925fa0221ce41fc8c73925f10020231ce41fe808c738d7f1231ce497e808c738d7f01231ce497c088c73925f231ce497c4004848c73925fa0231ce35fc2008c73907f231ce497c04c808c73907f2231ce497c40048c73925f1231ce497e808c738d7f080231ce41fc8c73925f0121231ce497e808c738d7f0a0231ce35fc8c73925f0180231ce41fe800c73907f0120100, by decide +kernel⟩
private def leaf483 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf484 : {c : ℕ // tree 15 765 4 [0,1,2,3,2,0,2,3,0] c ≠ 0} := ⟨0x448c73925f1231ce497e8888738d7f02231ce39bc8088c738e6f2231ce39bc88c738e6f12231ce39be808c738d7f210010, by decide +kernel⟩
private def leaf485 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,0,2,3,1] c ≠ 0} := ⟨0x11231ce497c48c73925fa2211ce35fc0888c738e6f0121231ce497e088c738d7f03231ce497c0488c738e6f12031ce51bc6880c738d7fa2031ce35fc2880c738d7f2031ce51bc2880c738d7f82031ce41fc400488c738e6f121231ce497e808c738d7f04231ce497c048c73925f231ce497c088c738e6f100, by decide +kernel⟩
private def leaf486 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,2,0] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf487 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,2,1,0,0] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf488 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,0,2,3,2,1,0,1] c ≠ 0} := ⟨0x444848008c33949f200230ce623c04c0008c33949f200230ce623c4c0008c33949f230ce797d44008008c33988f3200230ce467c488008c33949f201200230ce527c4008c8008c33919f11200230ce527c88008c33949f01200230ce623c88008c33949f1200230ce527c4004c8008c33919f1200230ce527c808008c33988f13200230ce467c8008c33988f1200230ce623c08008c33988f03200230ce623c48008c33988f01001211200230ce527c8008c33988f3200230ce467c48c339e5f20200230ce623c400c0008c33949f1200230ce527c48008c33988f0200230ce623c88008c33949f1200230ce527c40044c0008c33949f1200230ce527c8008c33988f021200230ce623c8008c33988f11200230ce527c8008c33988f130200230ce623c104004c8008c33919f1200230ce527c8008c33988f03200030ce527c4c8008c33919f200230ce623c48008c33988f0203000230ce527cc48008c33988f0100120, by decide +kernel⟩
private def leaf489 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,0,2,3,2,1,0,2] c ≠ 0} := ⟨0x448548008c33988f2200230ce527c48008c33949f10013000230ce527c88008c33988f03200230ce467c448008c33949f2200230ce527c048008c33988f2200230ce527c48008c33949f10013200230ce467c48008c33949f20312200230ce527c8008c33988f1200230ce623c08008c33988f03000230ce527c8008c33988f1200230ce623c0400448008c33988f132000230ce6a7c4880008c339a9f012000230ce6a7c088008c33949f02200230ce623c48008c33988f2200230ce527c048008c33988f0200230ce623c88008c33949f2200230ce527c8008c33988f1200230ce623c0400488008c33949f2200230ce527cc48008c33988f2200230ce527c048008c33988f0200230ce623c04888008c33949f2200230ce527c88008c33949f200230ce623c48008c33988f01001301200230ce623c448008c33949f2200230ce527c0c0008c33949f1200230ce527c48008c33988f022200230ce527c48008c33949f100213000230ce527c48008c33949f200230ce623c0c8008c33919f11200230ce527c88008c33949f01200230ce623c88008c33949f2100100, by decide +kernel⟩
private def leaf490 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,0,2,3,2,1,0,3] c ≠ 0} := ⟨0x11123000230ce527c48008c33949f1200230ce623c08008c33988f2200230ce527c48008c33949f100113000230ce527c48008c33949f200230ce623c0c8008c33919f122200230ce527c05004c48008c33949f200230ce623c04c8008833949f200230ce623c8008c33988f013200230ce467c8008c33988f1200230ce623c080c0008c33949f200230ce623c48008c33988f01001200230ce623c4c8008c33919f200230ce623c4c0008c33949f02200230ce527c088008c33988f2200230ce527c48008c33949f10013200230ce467c48008c33949f200230ce623c04c0008c33949f21200230ce623c0c8008c33919f3200230ce467c488008c33949f201200230ce527c4004c8008c33988f13200230ce467c8008c33988f1200230ce623c08008c33988f03000230ce527c8008c33988f12010021200230ce623c48008c33949f200230ce623c04c0008c33949f200230ce623c48008c33988f0200230ce623c848008c33949f10013000230ce527c48008c33949f200230ce623c0c8008c33919f11200230ce527c88008c33949f01200230ce623c88008c33949f2100100, by decide +kernel⟩
private def leaf491 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf492 : {c : ℕ // tree 15 765 9 [0,1,2,3,2,0,2,3,2,1,2] c ≠ 0} := ⟨0x112142230ce51bc8088c23988f12230ce51bc8088c33946f1002230ce51bcc488c33946f2230ce51bc48088c33919f12230ce51bc8088c33946f1001202230ce4a3c088c33946f01212230ce51bc488c33946f31202230ce467c488c33946f202230ce51bc40088c33946f2230ce51bc048588080c33988f411202030ce527c8080c33988f1202030ce623c0808080c33988f1002230ce51bc88c33946f012230ce51bc8088c33946f2230ce51bc48088c33928f0100, by decide +kernel⟩
private def leaf493 : {c : ℕ // tree 15 765 8 [0,1,2,3,2,0,2,3,2,1,3] c ≠ 0} := ⟨0x4488c33946f132230ce51bc4c0088433949f3002210ce527cc0088433949f11002210ce6a7cc0088433949f013002210ce527c0c0088433949f312002210ce6a7cc0088433949f03002210ce527c400488c33946f202230ce51bc400848488c33946f2230ce51bcc0088c33919f1230ce797c8088c33946f1002230ce51bc88c33946f012230ce51bc88c33946f3002030ce527c488c33946f202230ce51bc400488c33946f13000230ce527c88c33946f2230ce51bc0488c33946f2230ce51bc088c33946f10012230ce51bc488c33946f2230ce51bcc0088c33919f12230ce51bc8088c33946f1002230ce51bc8088c33946f2230ce51bc88c33946f12230ce51bcc0008c33949f12230ce51bc88c33946f02100100, by decide +kernel⟩
private def leaf494 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf495 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf496 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf497 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,0,3,0] c ≠ 0} := ⟨0x48484c873925f2320ce51bcc873925f321ce497c4008c8738e6f2321ce39bc048c8738e6f2321ce39bc4c873925f2321ce39bcc873925f100122221ce41fd088873907f40242221ce41fc888873907f160221ce41fc04004c873925f1321ce497d08c073907f321ce497cc873925f1002321ce39bc8c8738e6f0121321ce497c8c871946f02321ce39bc8c8738e6f012321ce39bd8848738d7f2321ce39bcc873925f10011321ce497c8c8738e6f60321ce35fc08c8738e6f210010, by decide +kernel⟩
private def leaf498 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,0,3,1] c ≠ 0} := ⟨0x448c8738e6f12321ce39bc8c8738e6f1321ce497c108c073907f2321ce39bcc873925f10022321ce39bc8c8738e6f1321ce497d088873907f02321ce39bc40048508c853907f623214e35fc588c8538d7f0623214e35fc08c8738e6f31321ce497c0c873925f22321ce35fcc873925f1001122321ce35fc8c8738e6f2321ce39bc084c873925f2321ce39bcc873925f100122121ce41fd18848738d7f022121ce41fc5084873907f2042121ce41fc884873907f160121ce41fc040044c873925f32321ce497c4c873925f60321ce35fc0c873925f100122321ce35fc8c8738e6f2321ce39bc048c8738e6f62221ce35fc8c873925f1002321ce39bc8c8738e6f120100, by decide +kernel⟩
private def leaf499 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,0,3,2] c ≠ 0} := ⟨0x4488c8738e6f2321ce39bc48c8738e6f22121ce41fc04c873925f2321ce39bcc873925f1002321ce39bc8c8738e6f1321ce497c888873907f02321ce39bc40044c873925f132301ce51bcc873925f321ce497c4008c8738e6f2321ce39bc0488c8738d7f2321ce39bc8c8738e6f01262121ce35fc8c8738e6f321ce497c40044c873925f40321ce41fd80c8738d7f0121321ce497d80c8738d7f0321ce497cc873925f01321ce497d808873907f040321ce41fc80c873907f12010030, by decide +kernel⟩
private def leaf500 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,0,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf501 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,1,0] c ≠ 0} := ⟨0x44cc738c5f11321ce39bccc738c5f0331ce317ccc738c5f11131ce39bccc738c5f01331ce317c0848c738e6f331ce317c4004844cc338e6f1330ce39bc4cc338e6f330ce497c400cc738c5f331ce317c0448c73925f1c1211ce35fc8c73925f01231ce39bc48c738e6f012112318e51bc8c73925f01231ce39bc8c73925f0121231ce39bc04c0cc738c5f01331ce317c4cc738c5f331ce317c4c473925f0331ce317c0cc738c5f331ce317c04cc73125f331ce317ccc738c5f01331ce317c85004c73907f80131ce41fd0400cc738c5f012010, by decide +kernel⟩
private def leaf502 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,1] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf503 : {c : ℕ // tree 15 765 8 [0,1,2,3,2,1,2,0] c ≠ 0} := ⟨0x444a4448738d7f81121ce41fc04444873907f91121ce35fc6044873907f0311121ce41fc4444873907f2011121ce41fc444873907f11121ce51be0404873928f0111121ce41fc040044c738e6f21131ce39bc6440c738d7f131ce497c044c738e6f90131ce35fc44c73925f0100121131ce497e044c33907f1131ce497c04c73925f01131ce39bc44c738e6f011131ce39bc48440c73946f810318e59fc440c73946f01031ce51bc40c73946f81031ce41fc40040c73946f81031ce41fc04900444c738e6f0201131ce497c44c73925f90111ce41fc44c73925f0131ce497c0a404c738d7f1131ce497c0404c73907f131ce497c6404c738d7f131ce497c04c73925f1001211810131ca4a3e404c72907f90131ca41fc1c6404c72907f80131ca59fe404c72907f100131ce497c04c73925f131ce497c4c73925f190131ce35fc4c73925f0131ce497c400444c73925f190131ce35fc4c73925f0131ce497c4c73925f021131ce497c0c0444c73925f190131ce35fc4c73925f0131ce497e004c73907f012190131ce35fc4c73925f0131ce497c4c73925f0190031ce41fc4c73925f0210010, by decide +kernel⟩
private def leaf504 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,2,1] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf505 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf506 : {c : ℕ // tree 15 765 8 [0,1,2,3,2,1,2,3,0] c ≠ 0} := ⟨0x11111318e41fc6444c638d7f911218e41fc6444c638d7f0911318e35fe044c63907f911318e35fc400444c63907f911318e35fc6044c63907f020121121010318e527c4e040c63967f0810318e59fe040c63967f0121810308e527c6040c23988f7012810318e59fc06040c63967f810318e59fc6040c63928f10011810318e4a3e040c63967f810318e59fc2040c63967f1810318e4a3c86000c63949f1810318e59fe040c63967f01810318e59fc040044a040c63967f21010318e527c046040c63928f1810318e4a3c0a040c63967f810318e59fc6040c63928f1001810318e4a3c46040c63928f11810318e4a3e040c63967f810318e59fc2040c63967f1810318e4a3c400446040c63928f810318e59fe040c63967f01810318e4a3c6040c63928f1003011110318e59fc6440c63907f910318e41fc2440c63907f910318e41fc2440c63907f1910318e41fc6040c63928f13910318e41fc2440c63907f1001110318e59fc6440c63907f910318e41fc2440c63907f910318e41fc0a440c63907f1900318e4a3c6440c63907f910318e41fc06440c63907f0100111318e51bc6444c638d7f911318e35fc2444c638d7f811318e41fc0486404c63907f901318659fc6404c63907f0901318e41fc2404c63907f401911318e35fe044c63907f01111318e41fe044c63907f210010, by decide +kernel⟩
private def leaf507 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,1,2,3,1] c ≠ 0} := ⟨0x11111318e41fc6444c638d7f911118e41fc6444c638d7f0911318e35fe044c63907f911318e35fc4008444c63907f811318e41fc6444c638d7f911318e35fc2404c63907f10031111318e51bc6444c638d7f911318e35fc044c63946f911318e35fc086044c63907f0111318e51bc6444c638d7f911318e35fc044c63946f911318e35fc2044c63907f901318e41fc4004444c63946f1911318e35fe444c638d7f0911318e35fe044c63907f01211811318e3e3e044c63907f011318e51be044c63907f01910318e41fe044c63907f0111318e41fe404c63907f120100, by decide +kernel⟩
private def leaf508 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,2,3,2] c ≠ 0} := ⟨0x14, by decide +kernel⟩
private def leaf509 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf510 : {c : ℕ // tree 15 765 6 [0,1,2,3,2,1,3,0] c ≠ 0} := ⟨0x444c4738e6f141301ce41fc4c4738e6f1311ce497c04c4738e6f1311ce39bcc473925f1001311ce39bc4c4738e6f141111ce41fc4c4738e6f011311ce39bc08048544c4338d7f311ce497c04c4738e6f1311ce39bc044448473907f51211ce35fd0054484738d7f51211ce35fc448473907f01241211ce41fc05048473907f11211ce41fd408473907f1001311ce39bc8c473925f1311ce39bc4c473925f01001311ce497c840c473907f150311ce35fcc473925f01311ce497c0c04844c471946f311ce497c04c4738e6f1311ce39bc054444738d7f21311ce497c04c4738e6f011311ce39bc4c4738e6f210010, by decide +kernel⟩
private def leaf511 : {c : ℕ // tree 15 765 7 [0,1,2,3,2,1,3,1] c ≠ 0} := ⟨0x121216113114e41fc44c453946f13114e51bc44c453907f100311ce497c0c473925f31311ce497c04c4738e6f11311ce35fcc473925f1001111111ce41fd1044473907f02141111ce41fc444473907f50111ce41fc400444c4738d7f1311ce39bc4c4738e6f01311ce39bcc473925f1311ce39bc4c473925f010011311ce497c504c073907f311ce497c4c473925f0311ce497c04c4738e6f1311ce39bc0444c4738d7f1311ce39bc4c4738e6f0151211ce35fc4c4738e6f1311ce497c04c4738e6f01311ce497d40c4738d7f1311ce39bc04c4738e6f120100, by decide +kernel⟩
private def leaf512 : {c : ℕ // tree 15 765 8 [0,1,2,3,2,1,3,2] c ≠ 0} := ⟨0x4484c4738e6f1311ce39bc4444473907f1311ce39bc044c4738e6f01311ce39bc4c4738e6f111211ce41fcc473925f0311ce497c4c4738e6f1311ce497c04004c4c473925f11301ce51bcc473925f1311ce497c0c04c4738e6f1311ce39bc04c4738e6f111211ce41fc4c4738e6f1311ce497c0804c473925f10311ce41fcc473925f10311ce41fcc473925f10012110311ca59fcc473925f1311ce497c0c473925f010311ce41fc40c473907f011310111ce3e3cc473925f311ce497c084c473925f01311ce497c440c473907f311ce497c0c473925f311ce497c0c473925f310011311ce497c440c473907f311ce497c0c473925f311ce497c040c473907f2100100, by decide +kernel⟩
private def leaf513 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,1,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf514 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,2] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf515 : {c : ℕ // tree 15 765 1 [0,1,2,3,2,3] c ≠ 0} := ⟨0x12, by decide +kernel⟩
private def leaf516 : {c : ℕ // tree 15 765 1 [0,1,2,3,3] c ≠ 0} := ⟨0x11, by decide +kernel⟩
private def leaf517 : {c : ℕ // tree 3 18 2 [0,1,2] c ≠ 0} := ⟨0x473843f198e10fe33843f0, by decide +kernel⟩
private def leaf518 : {c : ℕ // tree 7 30 4 [0,1,2] c ≠ 0} := ⟨0x111ce18fe73843f9ce10fc04463893f98e18fe63863f02198e18fe23893f98e18fc40273843f8ce18fe72863f100, by decide +kernel⟩
private def leaf519 : {c : ℕ // tree 11 42 5 [0,1,2] c ≠ 0} := ⟨0x111ce1cfe73853f9ce14fc046463874f98e1cfe63873f02198e1cfe623874f98e1cfe630c3f1201009ce14fe33873f18ce1cfe238c3f18ce1cfc0806872874f9ca1cfe72873f0319ca1cfe232894f2100100, by decide +kernel⟩
private theorem limb0 : Covered 15 765 [0,1,2,0,1,0,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf6.property) (cert leaf7.property) (cert leaf8.property) (cert leaf9.property)
private theorem limb1 : Covered 15 765 [0,1,2,0,1,0,2,0] :=
  fork _ _ _ (by decide) (cert leaf3.property) (cert leaf4.property) (cert leaf5.property) limb0
private theorem limb2 : Covered 15 765 [0,1,2,0,1,0,2,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf11.property) (cert leaf12.property) (cert leaf13.property) (cert leaf14.property)
private theorem limb3 : Covered 15 765 [0,1,2,0,1,0,2,1,0,3,2] :=
  fork _ _ _ (by decide) (cert leaf18.property) (cert leaf19.property) (cert leaf20.property) (cert leaf21.property)
private theorem limb4 : Covered 15 765 [0,1,2,0,1,0,2,1,0,3] :=
  fork _ _ _ (by decide) (cert leaf16.property) (cert leaf17.property) limb3 (cert leaf22.property)
private theorem limb5 : Covered 15 765 [0,1,2,0,1,0,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf10.property) limb2 (cert leaf15.property) limb4
private theorem limb6 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0,1,0,3] :=
  fork _ _ _ (by decide) (cert leaf28.property) (cert leaf29.property) (cert leaf30.property) (cert leaf31.property)
private theorem limb7 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0,1,0] :=
  fork _ _ _ (by decide) (cert leaf25.property) (cert leaf26.property) (cert leaf27.property) limb6
private theorem limb8 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0,1,3,0] :=
  fork _ _ _ (by decide) (cert leaf34.property) (cert leaf35.property) (cert leaf36.property) (cert leaf37.property)
private theorem limb9 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0,1,3] :=
  fork _ _ _ (by decide) limb8 (cert leaf38.property) (cert leaf39.property) (cert leaf40.property)
private theorem limb10 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0,1] :=
  fork _ _ _ (by decide) limb7 (cert leaf32.property) (cert leaf33.property) limb9
private theorem limb11 : Covered 15 765 [0,1,2,0,1,0,2,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf24.property) limb10 (cert leaf41.property) (cert leaf42.property)
private theorem limb12 : Covered 15 765 [0,1,2,0,1,0,2,1,2,3] :=
  fork _ _ _ (by decide) (cert leaf45.property) (cert leaf46.property) (cert leaf47.property) (cert leaf48.property)
private theorem limb13 : Covered 15 765 [0,1,2,0,1,0,2,1,2] :=
  fork _ _ _ (by decide) limb11 (cert leaf43.property) (cert leaf44.property) limb12
private theorem limb14 : Covered 15 765 [0,1,2,0,1,0,2,1,3,0] :=
  fork _ _ _ (by decide) (cert leaf49.property) (cert leaf50.property) (cert leaf51.property) (cert leaf52.property)
private theorem limb15 : Covered 15 765 [0,1,2,0,1,0,2,1,3,1] :=
  fork _ _ _ (by decide) (cert leaf53.property) (cert leaf54.property) (cert leaf55.property) (cert leaf56.property)
private theorem limb16 : Covered 15 765 [0,1,2,0,1,0,2,1,3,2] :=
  fork _ _ _ (by decide) (cert leaf57.property) (cert leaf58.property) (cert leaf59.property) (cert leaf60.property)
private theorem limb17 : Covered 15 765 [0,1,2,0,1,0,2,1,3] :=
  fork _ _ _ (by decide) limb14 limb15 limb16 (cert leaf61.property)
private theorem limb18 : Covered 15 765 [0,1,2,0,1,0,2,1] :=
  fork _ _ _ (by decide) limb5 (cert leaf23.property) limb13 limb17
private theorem limb19 : Covered 15 765 [0,1,2,0,1,0,2,3,0] :=
  fork _ _ _ (by decide) (cert leaf63.property) (cert leaf64.property) (cert leaf65.property) (cert leaf66.property)
private theorem limb20 : Covered 15 765 [0,1,2,0,1,0,2,3,1] :=
  fork _ _ _ (by decide) (cert leaf67.property) (cert leaf68.property) (cert leaf69.property) (cert leaf70.property)
private theorem limb21 : Covered 15 765 [0,1,2,0,1,0,2,3,2] :=
  fork _ _ _ (by decide) (cert leaf71.property) (cert leaf72.property) (cert leaf73.property) (cert leaf74.property)
private theorem limb22 : Covered 15 765 [0,1,2,0,1,0,2,3] :=
  fork _ _ _ (by decide) limb19 limb20 limb21 (cert leaf75.property)
private theorem limb23 : Covered 15 765 [0,1,2,0,1,0,2] :=
  fork _ _ _ (by decide) limb1 limb18 (cert leaf62.property) limb22
private theorem limb24 : Covered 15 765 [0,1,2,0,1,0,3,0,1,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf82.property) (cert leaf83.property) (cert leaf84.property) (cert leaf85.property)
private theorem limb25 : Covered 15 765 [0,1,2,0,1,0,3,0,1,0,2] :=
  fork _ _ _ (by decide) (cert leaf79.property) (cert leaf80.property) (cert leaf81.property) limb24
private theorem limb26 : Covered 15 765 [0,1,2,0,1,0,3,0,1,0] :=
  fork _ _ _ (by decide) (cert leaf77.property) (cert leaf78.property) limb25 (cert leaf86.property)
private theorem limb27 : Covered 15 765 [0,1,2,0,1,0,3,0,1] :=
  fork _ _ _ (by decide) limb26 (cert leaf87.property) (cert leaf88.property) (cert leaf89.property)
private theorem limb28 : Covered 15 765 [0,1,2,0,1,0,3,0] :=
  fork _ _ _ (by decide) (cert leaf76.property) limb27 (cert leaf90.property) (cert leaf91.property)
private theorem limb29 : Covered 15 765 [0,1,2,0,1,0,3,1] :=
  fork _ _ _ (by decide) (cert leaf92.property) (cert leaf93.property) (cert leaf94.property) (cert leaf95.property)
private theorem limb30 : Covered 15 765 [0,1,2,0,1,0,3] :=
  fork _ _ _ (by decide) limb28 limb29 (cert leaf96.property) (cert leaf97.property)
private theorem limb31 : Covered 15 765 [0,1,2,0,1,0] :=
  fork _ _ _ (by decide) (cert leaf1.property) (cert leaf2.property) limb23 limb30
private theorem limb32 : Covered 15 765 [0,1,2,0,1,3,1] :=
  fork _ _ _ (by decide) (cert leaf101.property) (cert leaf102.property) (cert leaf103.property) (cert leaf104.property)
private theorem limb33 : Covered 15 765 [0,1,2,0,1,3,2] :=
  fork _ _ _ (by decide) (cert leaf105.property) (cert leaf106.property) (cert leaf107.property) (cert leaf108.property)
private theorem limb34 : Covered 15 765 [0,1,2,0,1,3] :=
  fork _ _ _ (by decide) (cert leaf100.property) limb32 limb33 (cert leaf109.property)
private theorem limb35 : Covered 15 765 [0,1,2,0,1] :=
  fork _ _ _ (by decide) limb31 (cert leaf98.property) (cert leaf99.property) limb34
private theorem limb36 : Covered 15 765 [0,1,2,0,2,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf112.property) (cert leaf113.property) (cert leaf114.property) (cert leaf115.property)
private theorem limb37 : Covered 15 765 [0,1,2,0,2,1,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf119.property) (cert leaf120.property) (cert leaf121.property) (cert leaf122.property)
private theorem limb38 : Covered 15 765 [0,1,2,0,2,1,0,2] :=
  fork _ _ _ (by decide) (cert leaf116.property) (cert leaf117.property) (cert leaf118.property) limb37
private theorem limb39 : Covered 15 765 [0,1,2,0,2,1,0,3] :=
  fork _ _ _ (by decide) (cert leaf123.property) (cert leaf124.property) (cert leaf125.property) (cert leaf126.property)
private theorem limb40 : Covered 15 765 [0,1,2,0,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf111.property) limb36 limb38 limb39
private theorem limb41 : Covered 15 765 [0,1,2,0,2,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf128.property) (cert leaf129.property) (cert leaf130.property) (cert leaf131.property)
private theorem limb42 : Covered 15 765 [0,1,2,0,2,1,2,3,2] :=
  fork _ _ _ (by decide) (cert leaf136.property) (cert leaf137.property) (cert leaf138.property) (cert leaf139.property)
private theorem limb43 : Covered 15 765 [0,1,2,0,2,1,2,3] :=
  fork _ _ _ (by decide) (cert leaf134.property) (cert leaf135.property) limb42 (cert leaf140.property)
private theorem limb44 : Covered 15 765 [0,1,2,0,2,1,2] :=
  fork _ _ _ (by decide) limb41 (cert leaf132.property) (cert leaf133.property) limb43
private theorem limb45 : Covered 15 765 [0,1,2,0,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf141.property) (cert leaf142.property) (cert leaf143.property) (cert leaf144.property)
private theorem limb46 : Covered 15 765 [0,1,2,0,2,1] :=
  fork _ _ _ (by decide) limb40 (cert leaf127.property) limb44 limb45
private theorem limb47 : Covered 15 765 [0,1,2,0,2,3,0,1] :=
  fork _ _ _ (by decide) (cert leaf147.property) (cert leaf148.property) (cert leaf149.property) (cert leaf150.property)
private theorem limb48 : Covered 15 765 [0,1,2,0,2,3,0,2] :=
  fork _ _ _ (by decide) (cert leaf151.property) (cert leaf152.property) (cert leaf153.property) (cert leaf154.property)
private theorem limb49 : Covered 15 765 [0,1,2,0,2,3,0,3] :=
  fork _ _ _ (by decide) (cert leaf155.property) (cert leaf156.property) (cert leaf157.property) (cert leaf158.property)
private theorem limb50 : Covered 15 765 [0,1,2,0,2,3,0] :=
  fork _ _ _ (by decide) (cert leaf146.property) limb47 limb48 limb49
private theorem limb51 : Covered 15 765 [0,1,2,0,2,3,1] :=
  fork _ _ _ (by decide) (cert leaf159.property) (cert leaf160.property) (cert leaf161.property) (cert leaf162.property)
private theorem limb52 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf166.property) (cert leaf167.property) (cert leaf168.property) (cert leaf169.property)
private theorem limb53 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,2,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf176.property) (cert leaf177.property) (cert leaf178.property) (cert leaf179.property)
private theorem limb54 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,2,0,2] :=
  fork _ _ _ (by decide) (cert leaf173.property) (cert leaf174.property) (cert leaf175.property) limb53
private theorem limb55 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf171.property) (cert leaf172.property) limb54 (cert leaf180.property)
private theorem limb56 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,2] :=
  fork _ _ _ (by decide) limb55 (cert leaf181.property) (cert leaf182.property) (cert leaf183.property)
private theorem limb57 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf184.property) (cert leaf185.property) (cert leaf186.property) (cert leaf187.property)
private theorem limb58 : Covered 15 765 [0,1,2,0,2,3,2,0,2,1] :=
  fork _ _ _ (by decide) limb52 (cert leaf170.property) limb56 limb57
private theorem limb59 : Covered 15 765 [0,1,2,0,2,3,2,0,2] :=
  fork _ _ _ (by decide) (cert leaf165.property) limb58 (cert leaf188.property) (cert leaf189.property)
private theorem limb60 : Covered 15 765 [0,1,2,0,2,3,2,0] :=
  fork _ _ _ (by decide) (cert leaf163.property) (cert leaf164.property) limb59 (cert leaf190.property)
private theorem limb61 : Covered 15 765 [0,1,2,0,2,3,2,1] :=
  fork _ _ _ (by decide) (cert leaf191.property) (cert leaf192.property) (cert leaf193.property) (cert leaf194.property)
private theorem limb62 : Covered 15 765 [0,1,2,0,2,3,2] :=
  fork _ _ _ (by decide) limb60 limb61 (cert leaf195.property) (cert leaf196.property)
private theorem limb63 : Covered 15 765 [0,1,2,0,2,3] :=
  fork _ _ _ (by decide) limb50 limb51 limb62 (cert leaf197.property)
private theorem limb64 : Covered 15 765 [0,1,2,0,2] :=
  fork _ _ _ (by decide) (cert leaf110.property) limb46 (cert leaf145.property) limb63
private theorem limb65 : Covered 15 765 [0,1,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf198.property) (cert leaf199.property) (cert leaf200.property) (cert leaf201.property)
private theorem limb66 : Covered 15 765 [0,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf0.property) limb35 limb64 limb65
private theorem limb67 : Covered 15 765 [0,1,2,1,0,1,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf208.property) (cert leaf209.property) (cert leaf210.property) (cert leaf211.property)
private theorem limb68 : Covered 15 765 [0,1,2,1,0,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf205.property) (cert leaf206.property) (cert leaf207.property) limb67
private theorem limb69 : Covered 15 765 [0,1,2,1,0,1,2,3,0] :=
  fork _ _ _ (by decide) (cert leaf214.property) (cert leaf215.property) (cert leaf216.property) (cert leaf217.property)
private theorem limb70 : Covered 15 765 [0,1,2,1,0,1,2,3,1,0] :=
  fork _ _ _ (by decide) (cert leaf218.property) (cert leaf219.property) (cert leaf220.property) (cert leaf221.property)
private theorem limb71 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf226.property) (cert leaf227.property) (cert leaf228.property) (cert leaf229.property)
private theorem limb72 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf223.property) (cert leaf224.property) (cert leaf225.property) limb71
private theorem limb73 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf230.property) (cert leaf231.property) (cert leaf232.property) (cert leaf233.property)
private theorem limb74 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf236.property) (cert leaf237.property) (cert leaf238.property) (cert leaf239.property)
private theorem limb75 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2,1] :=
  fork _ _ _ (by decide) limb73 (cert leaf234.property) (cert leaf235.property) limb74
private theorem limb76 : Covered 15 765 [0,1,2,1,0,1,2,3,1,2] :=
  fork _ _ _ (by decide) limb72 limb75 (cert leaf240.property) (cert leaf241.property)
private theorem limb77 : Covered 15 765 [0,1,2,1,0,1,2,3,1,3] :=
  fork _ _ _ (by decide) (cert leaf242.property) (cert leaf243.property) (cert leaf244.property) (cert leaf245.property)
private theorem limb78 : Covered 15 765 [0,1,2,1,0,1,2,3,1] :=
  fork _ _ _ (by decide) limb70 (cert leaf222.property) limb76 limb77
private theorem limb79 : Covered 15 765 [0,1,2,1,0,1,2,3,2,0] :=
  fork _ _ _ (by decide) (cert leaf246.property) (cert leaf247.property) (cert leaf248.property) (cert leaf249.property)
private theorem limb80 : Covered 15 765 [0,1,2,1,0,1,2,3,2,1,2] :=
  fork _ _ _ (by decide) (cert leaf252.property) (cert leaf253.property) (cert leaf254.property) (cert leaf255.property)
private theorem limb81 : Covered 15 765 [0,1,2,1,0,1,2,3,2,1] :=
  fork _ _ _ (by decide) (cert leaf250.property) (cert leaf251.property) limb80 (cert leaf256.property)
private theorem limb82 : Covered 15 765 [0,1,2,1,0,1,2,3,2] :=
  fork _ _ _ (by decide) limb79 limb81 (cert leaf257.property) (cert leaf258.property)
private theorem limb83 : Covered 15 765 [0,1,2,1,0,1,2,3] :=
  fork _ _ _ (by decide) limb69 limb78 limb82 (cert leaf259.property)
private theorem limb84 : Covered 15 765 [0,1,2,1,0,1,2] :=
  fork _ _ _ (by decide) limb68 (cert leaf212.property) (cert leaf213.property) limb83
private theorem limb85 : Covered 15 765 [0,1,2,1,0,1,3,0] :=
  fork _ _ _ (by decide) (cert leaf260.property) (cert leaf261.property) (cert leaf262.property) (cert leaf263.property)
private theorem limb86 : Covered 15 765 [0,1,2,1,0,1,3,1,0,1,2,3] :=
  fork _ _ _ (by decide) (cert leaf270.property) (cert leaf271.property) (cert leaf272.property) (cert leaf273.property)
private theorem limb87 : Covered 15 765 [0,1,2,1,0,1,3,1,0,1,2] :=
  fork _ _ _ (by decide) (cert leaf267.property) (cert leaf268.property) (cert leaf269.property) limb86
private theorem limb88 : Covered 15 765 [0,1,2,1,0,1,3,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf265.property) (cert leaf266.property) limb87 (cert leaf274.property)
private theorem limb89 : Covered 15 765 [0,1,2,1,0,1,3,1,0] :=
  fork _ _ _ (by decide) (cert leaf264.property) limb88 (cert leaf275.property) (cert leaf276.property)
private theorem limb90 : Covered 15 765 [0,1,2,1,0,1,3,1,2] :=
  fork _ _ _ (by decide) (cert leaf278.property) (cert leaf279.property) (cert leaf280.property) (cert leaf281.property)
private theorem limb91 : Covered 15 765 [0,1,2,1,0,1,3,1] :=
  fork _ _ _ (by decide) limb89 (cert leaf277.property) limb90 (cert leaf282.property)
private theorem limb92 : Covered 15 765 [0,1,2,1,0,1,3,2,1] :=
  fork _ _ _ (by decide) (cert leaf284.property) (cert leaf285.property) (cert leaf286.property) (cert leaf287.property)
private theorem limb93 : Covered 15 765 [0,1,2,1,0,1,3,2] :=
  fork _ _ _ (by decide) (cert leaf283.property) limb92 (cert leaf288.property) (cert leaf289.property)
private theorem limb94 : Covered 15 765 [0,1,2,1,0,1,3] :=
  fork _ _ _ (by decide) limb85 limb91 limb93 (cert leaf290.property)
private theorem limb95 : Covered 15 765 [0,1,2,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf203.property) (cert leaf204.property) limb84 limb94
private theorem limb96 : Covered 15 765 [0,1,2,1,0,2,0,1,2] :=
  fork _ _ _ (by decide) (cert leaf294.property) (cert leaf295.property) (cert leaf296.property) (cert leaf297.property)
private theorem limb97 : Covered 15 765 [0,1,2,1,0,2,0,1] :=
  fork _ _ _ (by decide) (cert leaf292.property) (cert leaf293.property) limb96 (cert leaf298.property)
private theorem limb98 : Covered 15 765 [0,1,2,1,0,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf300.property) (cert leaf301.property) (cert leaf302.property) (cert leaf303.property)
private theorem limb99 : Covered 15 765 [0,1,2,1,0,2,0] :=
  fork _ _ _ (by decide) (cert leaf291.property) limb97 (cert leaf299.property) limb98
private theorem limb100 : Covered 15 765 [0,1,2,1,0,2,1,2] :=
  fork _ _ _ (by decide) (cert leaf306.property) (cert leaf307.property) (cert leaf308.property) (cert leaf309.property)
private theorem limb101 : Covered 15 765 [0,1,2,1,0,2,1,3,0] :=
  fork _ _ _ (by decide) (cert leaf310.property) (cert leaf311.property) (cert leaf312.property) (cert leaf313.property)
private theorem limb102 : Covered 15 765 [0,1,2,1,0,2,1,3] :=
  fork _ _ _ (by decide) limb101 (cert leaf314.property) (cert leaf315.property) (cert leaf316.property)
private theorem limb103 : Covered 15 765 [0,1,2,1,0,2,1] :=
  fork _ _ _ (by decide) (cert leaf304.property) (cert leaf305.property) limb100 limb102
private theorem limb104 : Covered 15 765 [0,1,2,1,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf318.property) (cert leaf319.property) (cert leaf320.property) (cert leaf321.property)
private theorem limb105 : Covered 15 765 [0,1,2,1,0,2] :=
  fork _ _ _ (by decide) limb99 limb103 (cert leaf317.property) limb104
private theorem limb106 : Covered 15 765 [0,1,2,1,0,3,0] :=
  fork _ _ _ (by decide) (cert leaf322.property) (cert leaf323.property) (cert leaf324.property) (cert leaf325.property)
private theorem limb107 : Covered 15 765 [0,1,2,1,0,3,1] :=
  fork _ _ _ (by decide) (cert leaf326.property) (cert leaf327.property) (cert leaf328.property) (cert leaf329.property)
private theorem limb108 : Covered 15 765 [0,1,2,1,0,3] :=
  fork _ _ _ (by decide) limb106 limb107 (cert leaf330.property) (cert leaf331.property)
private theorem limb109 : Covered 15 765 [0,1,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf202.property) limb95 limb105 limb108
private theorem limb110 : Covered 15 765 [0,1,2,1,3,0,1] :=
  fork _ _ _ (by decide) (cert leaf335.property) (cert leaf336.property) (cert leaf337.property) (cert leaf338.property)
private theorem limb111 : Covered 15 765 [0,1,2,1,3,0,3] :=
  fork _ _ _ (by decide) (cert leaf340.property) (cert leaf341.property) (cert leaf342.property) (cert leaf343.property)
private theorem limb112 : Covered 15 765 [0,1,2,1,3,0] :=
  fork _ _ _ (by decide) (cert leaf334.property) limb110 (cert leaf339.property) limb111
private theorem limb113 : Covered 15 765 [0,1,2,1,3,1,0,1,2,1] :=
  fork _ _ _ (by decide) (cert leaf348.property) (cert leaf349.property) (cert leaf350.property) (cert leaf351.property)
private theorem limb114 : Covered 15 765 [0,1,2,1,3,1,0,1,2] :=
  fork _ _ _ (by decide) (cert leaf347.property) limb113 (cert leaf352.property) (cert leaf353.property)
private theorem limb115 : Covered 15 765 [0,1,2,1,3,1,0,1,3,1,2,0] :=
  fork _ _ _ (by decide) (cert leaf357.property) (cert leaf358.property) (cert leaf359.property) (cert leaf360.property)
private theorem limb116 : Covered 15 765 [0,1,2,1,3,1,0,1,3,1,2] :=
  fork _ _ _ (by decide) limb115 (cert leaf361.property) (cert leaf362.property) (cert leaf363.property)
private theorem limb117 : Covered 15 765 [0,1,2,1,3,1,0,1,3,1] :=
  fork _ _ _ (by decide) (cert leaf355.property) (cert leaf356.property) limb116 (cert leaf364.property)
private theorem limb118 : Covered 15 765 [0,1,2,1,3,1,0,1,3] :=
  fork _ _ _ (by decide) (cert leaf354.property) limb117 (cert leaf365.property) (cert leaf366.property)
private theorem limb119 : Covered 15 765 [0,1,2,1,3,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf345.property) (cert leaf346.property) limb114 limb118
private theorem limb120 : Covered 15 765 [0,1,2,1,3,1,0,3] :=
  fork _ _ _ (by decide) (cert leaf368.property) (cert leaf369.property) (cert leaf370.property) (cert leaf371.property)
private theorem limb121 : Covered 15 765 [0,1,2,1,3,1,0] :=
  fork _ _ _ (by decide) (cert leaf344.property) limb119 (cert leaf367.property) limb120
private theorem limb122 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2,3] :=
  fork _ _ _ (by decide) (cert leaf387.property) (cert leaf388.property) (cert leaf389.property) (cert leaf390.property)
private theorem limb123 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2,1,3,1,2] :=
  fork _ _ _ (by decide) (cert leaf384.property) (cert leaf385.property) (cert leaf386.property) limb122
private theorem limb124 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2,1,3,1] :=
  fork _ _ _ (by decide) (cert leaf382.property) (cert leaf383.property) limb123 (cert leaf391.property)
private theorem limb125 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf381.property) limb124 (cert leaf392.property) (cert leaf393.property)
private theorem limb126 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2,1] :=
  fork _ _ _ (by decide) (cert leaf378.property) (cert leaf379.property) (cert leaf380.property) limb125
private theorem limb127 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1,2] :=
  fork _ _ _ (by decide) (cert leaf377.property) limb126 (cert leaf394.property) (cert leaf395.property)
private theorem limb128 : Covered 15 765 [0,1,2,1,3,1,2,1,0,1] :=
  fork _ _ _ (by decide) (cert leaf375.property) (cert leaf376.property) limb127 (cert leaf396.property)
private theorem limb129 : Covered 15 765 [0,1,2,1,3,1,2,1,0,2,0] :=
  fork _ _ _ (by decide) (cert leaf397.property) (cert leaf398.property) (cert leaf399.property) (cert leaf400.property)
private theorem limb130 : Covered 15 765 [0,1,2,1,3,1,2,1,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf403.property) (cert leaf404.property) (cert leaf405.property) (cert leaf406.property)
private theorem limb131 : Covered 15 765 [0,1,2,1,3,1,2,1,0,2] :=
  fork _ _ _ (by decide) limb129 (cert leaf401.property) (cert leaf402.property) limb130
private theorem limb132 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3,0] :=
  fork _ _ _ (by decide) (cert leaf407.property) (cert leaf408.property) (cert leaf409.property) (cert leaf410.property)
private theorem limb133 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3,1,0,2] :=
  fork _ _ _ (by decide) (cert leaf413.property) (cert leaf414.property) (cert leaf415.property) (cert leaf416.property)
private theorem limb134 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3,1,0] :=
  fork _ _ _ (by decide) (cert leaf411.property) (cert leaf412.property) limb133 (cert leaf417.property)
private theorem limb135 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3,1] :=
  fork _ _ _ (by decide) limb134 (cert leaf418.property) (cert leaf419.property) (cert leaf420.property)
private theorem limb136 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3,2] :=
  fork _ _ _ (by decide) (cert leaf421.property) (cert leaf422.property) (cert leaf423.property) (cert leaf424.property)
private theorem limb137 : Covered 15 765 [0,1,2,1,3,1,2,1,0,3] :=
  fork _ _ _ (by decide) limb132 limb135 limb136 (cert leaf425.property)
private theorem limb138 : Covered 15 765 [0,1,2,1,3,1,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf374.property) limb128 limb131 limb137
private theorem limb139 : Covered 15 765 [0,1,2,1,3,1,2,1] :=
  fork _ _ _ (by decide) limb138 (cert leaf426.property) (cert leaf427.property) (cert leaf428.property)
private theorem limb140 : Covered 15 765 [0,1,2,1,3,1,2] :=
  fork _ _ _ (by decide) (cert leaf373.property) limb139 (cert leaf429.property) (cert leaf430.property)
private theorem limb141 : Covered 15 765 [0,1,2,1,3,1] :=
  fork _ _ _ (by decide) limb121 (cert leaf372.property) limb140 (cert leaf431.property)
private theorem limb142 : Covered 15 765 [0,1,2,1,3,2,0,2] :=
  fork _ _ _ (by decide) (cert leaf434.property) (cert leaf435.property) (cert leaf436.property) (cert leaf437.property)
private theorem limb143 : Covered 15 765 [0,1,2,1,3,2,0] :=
  fork _ _ _ (by decide) (cert leaf432.property) (cert leaf433.property) limb142 (cert leaf438.property)
private theorem limb144 : Covered 15 765 [0,1,2,1,3,2,1,2] :=
  fork _ _ _ (by decide) (cert leaf441.property) (cert leaf442.property) (cert leaf443.property) (cert leaf444.property)
private theorem limb145 : Covered 15 765 [0,1,2,1,3,2,1] :=
  fork _ _ _ (by decide) (cert leaf439.property) (cert leaf440.property) limb144 (cert leaf445.property)
private theorem limb146 : Covered 15 765 [0,1,2,1,3,2,3,0] :=
  fork _ _ _ (by decide) (cert leaf447.property) (cert leaf448.property) (cert leaf449.property) (cert leaf450.property)
private theorem limb147 : Covered 15 765 [0,1,2,1,3,2,3,1] :=
  fork _ _ _ (by decide) (cert leaf451.property) (cert leaf452.property) (cert leaf453.property) (cert leaf454.property)
private theorem limb148 : Covered 15 765 [0,1,2,1,3,2,3] :=
  fork _ _ _ (by decide) limb146 limb147 (cert leaf455.property) (cert leaf456.property)
private theorem limb149 : Covered 15 765 [0,1,2,1,3,2] :=
  fork _ _ _ (by decide) limb143 limb145 (cert leaf446.property) limb148
private theorem limb150 : Covered 15 765 [0,1,2,1,3] :=
  fork _ _ _ (by decide) limb112 limb141 limb149 (cert leaf457.property)
private theorem limb151 : Covered 15 765 [0,1,2,1] :=
  fork _ _ _ (by decide) limb109 (cert leaf332.property) (cert leaf333.property) limb150
private theorem limb152 : Covered 15 765 [0,1,2,3,0] :=
  fork _ _ _ (by decide) (cert leaf459.property) (cert leaf460.property) (cert leaf461.property) (cert leaf462.property)
private theorem limb153 : Covered 15 765 [0,1,2,3,1,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf469.property) (cert leaf470.property) (cert leaf471.property) (cert leaf472.property)
private theorem limb154 : Covered 15 765 [0,1,2,3,1,2,1] :=
  fork _ _ _ (by decide) (cert leaf466.property) (cert leaf467.property) (cert leaf468.property) limb153
private theorem limb155 : Covered 15 765 [0,1,2,3,1,2] :=
  fork _ _ _ (by decide) (cert leaf465.property) limb154 (cert leaf473.property) (cert leaf474.property)
private theorem limb156 : Covered 15 765 [0,1,2,3,1,3] :=
  fork _ _ _ (by decide) (cert leaf475.property) (cert leaf476.property) (cert leaf477.property) (cert leaf478.property)
private theorem limb157 : Covered 15 765 [0,1,2,3,1] :=
  fork _ _ _ (by decide) (cert leaf463.property) (cert leaf464.property) limb155 limb156
private theorem limb158 : Covered 15 765 [0,1,2,3,2,0,2,3,2,1,0] :=
  fork _ _ _ (by decide) (cert leaf487.property) (cert leaf488.property) (cert leaf489.property) (cert leaf490.property)
private theorem limb159 : Covered 15 765 [0,1,2,3,2,0,2,3,2,1] :=
  fork _ _ _ (by decide) limb158 (cert leaf491.property) (cert leaf492.property) (cert leaf493.property)
private theorem limb160 : Covered 15 765 [0,1,2,3,2,0,2,3,2] :=
  fork _ _ _ (by decide) (cert leaf486.property) limb159 (cert leaf494.property) (cert leaf495.property)
private theorem limb161 : Covered 15 765 [0,1,2,3,2,0,2,3] :=
  fork _ _ _ (by decide) (cert leaf484.property) (cert leaf485.property) limb160 (cert leaf496.property)
private theorem limb162 : Covered 15 765 [0,1,2,3,2,0,2] :=
  fork _ _ _ (by decide) (cert leaf481.property) (cert leaf482.property) (cert leaf483.property) limb161
private theorem limb163 : Covered 15 765 [0,1,2,3,2,0,3] :=
  fork _ _ _ (by decide) (cert leaf497.property) (cert leaf498.property) (cert leaf499.property) (cert leaf500.property)
private theorem limb164 : Covered 15 765 [0,1,2,3,2,0] :=
  fork _ _ _ (by decide) (cert leaf479.property) (cert leaf480.property) limb162 limb163
private theorem limb165 : Covered 15 765 [0,1,2,3,2,1,2,3] :=
  fork _ _ _ (by decide) (cert leaf506.property) (cert leaf507.property) (cert leaf508.property) (cert leaf509.property)
private theorem limb166 : Covered 15 765 [0,1,2,3,2,1,2] :=
  fork _ _ _ (by decide) (cert leaf503.property) (cert leaf504.property) (cert leaf505.property) limb165
private theorem limb167 : Covered 15 765 [0,1,2,3,2,1,3] :=
  fork _ _ _ (by decide) (cert leaf510.property) (cert leaf511.property) (cert leaf512.property) (cert leaf513.property)
private theorem limb168 : Covered 15 765 [0,1,2,3,2,1] :=
  fork _ _ _ (by decide) (cert leaf501.property) (cert leaf502.property) limb166 limb167
private theorem limb169 : Covered 15 765 [0,1,2,3,2] :=
  fork _ _ _ (by decide) limb164 limb168 (cert leaf514.property) (cert leaf515.property)
private theorem limb170 : Covered 15 765 [0,1,2,3] :=
  fork _ _ _ (by decide) limb152 limb157 limb169 (cert leaf516.property)
private theorem limb171 : Covered 15 765 [0,1,2] :=
  fork _ _ _ (by decide) limb66 limb151 (cert leaf458.property) limb170

theorem early (B : ℕ) (x : Word) (hb : 2 ≤ B) (hf : B < 256) (hl : x.length = 3*B)
    (hx : SquareFree x) (hne : x[0]? ≠ x[2]?) : goal B x := by
  refine normalize ?_ B x hb hf hl hx hne
  intro b w h1 h2 h3 h4 h5
  by_cases sm : b ≤ 4
  · exact tiny b w h1 sm h3 h4 h5
  by_cases s6 : b ≤ 6
  · exact cert leaf517.property b w (by omega) h3 (by omega) h4 h5
  by_cases s10 : b ≤ 10
  · exact cert leaf518.property b w (by omega) h3 (by omega) h4 h5
  by_cases s14 : b ≤ 14
  · exact cert leaf519.property b w (by omega) h3 (by omega) h4 h5
  exact limb171 b w (by omega) h3 (by omega) h4 h5

end Early

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1.H1 := Early.early
