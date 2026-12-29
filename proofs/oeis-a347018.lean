import OMAStatements.S_oeis_a347018
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Proof of the recurrence for A347018. Reversal is an involution on the language, so
2 a(k+3) = |L_k| + (number of palindromes in L_k). Both counts are driven by the same
automaton whose state is the last five letters of the left context (window of length six,
the longest forbidden factor), palindromes being grown from the middle outward. The order-15
recurrence is checked on the state vectors for the first one (resp. two) steps and then
propagated through the linear transition.
-/

namespace OMA.P_oeis_a347018
open OMA.S_oeis_a347018

/-! ## Words -/

@[simp] lemma prepend_apply (b : Bool) (l : List Bool) : prepend b l = b :: l := rfl

lemma mem_words (k : ℕ) (w : List Bool) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

lemma card_succ (k : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((words (k + 1)).filter P).card =
      ((words k).filter (fun w => P (false :: w))).card +
        ((words k).filter (fun w => P (true :: w))).card := by
  rw [words, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
    rfl
  · apply Finset.disjoint_filter_filter
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, prepend_apply] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨c, _, h⟩ := hy
    simp at h

lemma card_zero (P : List Bool → Prop) [DecidablePred P] :
    ((words 0).filter P).card = if P [] then 1 else 0 := by
  simp only [words, Finset.filter_singleton]
  split_ifs <;> simp

/-! ## Forbidden factors -/

def pats : List (List Bool) :=
  [[false, true, false, true], [true, false, true, false], [true, false, true, true, false, true]]

def bad (y : List Bool) : Prop := ∃ p ∈ pats, p <:+: y

instance : DecidablePred bad := fun y => by unfold bad; infer_instance

def pre6 (v : List Bool) : Prop := ∃ p ∈ pats, p <+: v

instance : DecidablePred pre6 := fun y => by unfold pre6; infer_instance

lemma valid_iff (w : List Bool) : valid w ↔ ¬ bad ([false] ++ w ++ [false]) := by
  simp only [valid, bad, pats, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, not_or]

lemma bad_reverse (l : List Bool) : bad l.reverse ↔ bad l := by
  have h : ∀ p : List Bool, p <:+: l.reverse ↔ p.reverse <:+: l := fun p => by
    rw [← List.reverse_infix, List.reverse_reverse]
  simp only [bad, pats, h, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  tauto

lemma pats_len : ∀ p ∈ pats, p.length ≤ 6 := by decide

lemma bad_cons_long (v rest : List Bool) (hv : v.length = 6) :
    bad (v ++ rest) ↔ pre6 v ∨ bad (v.tail ++ rest) := by
  obtain _ | ⟨x, v'⟩ := v
  · simp at hv
  simp only [List.cons_append, List.tail_cons, bad, pre6, List.infix_cons_iff]
  have hp : ∀ p ∈ pats, (p <+: x :: (v' ++ rest) ↔ p <+: x :: v') := by
    intro p hp
    have hl := pats_len p hp
    rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, ← List.cons_append,
      List.take_append_of_le_length (by simp only [List.length_cons] at hv ⊢; omega)]
  constructor
  · rintro ⟨p, hp', h | h⟩
    · exact Or.inl ⟨p, hp', (hp p hp').1 h⟩
    · exact Or.inr ⟨p, hp', h⟩
  · rintro (⟨p, hp', h⟩ | ⟨p, hp', h⟩)
    · exact ⟨p, hp', Or.inl ((hp p hp').2 h)⟩
    · exact ⟨p, hp', Or.inr h⟩

/-! ## The automaton -/

def nxt (u : List Bool) (b : Bool) : List Bool :=
  if (u ++ [b]).length = 6 then (u ++ [b]).tail else u ++ [b]

def cf (u : List Bool) (b : Bool) : ℕ :=
  if (u ++ [b]).length = 6 ∧ pre6 (u ++ [b]) then 0 else 1

/-- count with left context `u`, right context `[false]` -/
def cntA (k : ℕ) (u : List Bool) : ℕ :=
  ((words k).filter (fun w => ¬ bad (u ++ w ++ [false]))).card

/-- palindromic count with left context `u` and mirrored right context -/
def cntQ (j : ℕ) (m u : List Bool) : ℕ :=
  ((words j).filter (fun h => ¬ bad (u ++ (h ++ m ++ h.reverse) ++ u.reverse))).card

lemma step_gen (k : ℕ) (u : List Bool) (b : Bool)
    (G : List Bool → List Bool → List Bool)
    (hG : ∀ v w, v.length = 6 → (bad (v ++ G v w) ↔ pre6 v ∨ bad (v.tail ++ G v.tail w))) :
    ((words k).filter (fun w => ¬ bad ((u ++ [b]) ++ G (u ++ [b]) w))).card =
      cf u b * ((words k).filter (fun w => ¬ bad (nxt u b ++ G (nxt u b) w))).card := by
  unfold cf nxt
  by_cases h6 : (u ++ [b]).length = 6
  · rw [if_pos h6]
    by_cases hp : pre6 (u ++ [b])
    · rw [if_pos ⟨h6, hp⟩, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp only [not_not]
      exact (hG _ w h6).2 (Or.inl hp)
    · rw [if_neg (fun h => hp h.2), one_mul]
      congr 1
      apply Finset.filter_congr
      intro w _
      rw [hG _ w h6]
      simp [hp]
  · rw [if_neg h6, if_neg (fun h => h6 h.1), one_mul]

lemma stepA (k : ℕ) (u : List Bool) :
    cntA (k + 1) u = cf u false * cntA k (nxt u false) + cf u true * cntA k (nxt u true) := by
  have hG : ∀ v w : List Bool, v.length = 6 →
      (bad (v ++ (w ++ [false])) ↔ pre6 v ∨ bad (v.tail ++ (w ++ [false]))) :=
    fun v w hv => bad_cons_long v _ hv
  have key : ∀ b : Bool, ((words k).filter (fun w => ¬ bad (u ++ b :: w ++ [false]))).card =
      cf u b * cntA k (nxt u b) := by
    intro b
    have h := step_gen k u b (fun _ w => w ++ [false]) hG
    unfold cntA
    refine (Eq.trans ?_ h).trans ?_
    · congr 1; apply Finset.filter_congr; intro w _; simp
    · congr 2; apply Finset.filter_congr; intro w _; simp
  unfold cntA
  rw [card_succ, key false, key true]
  rfl

lemma stepQ (j : ℕ) (m u : List Bool) (hm : m.reverse = m) :
    cntQ (j + 1) m u = cf u false * cntQ j m (nxt u false) + cf u true * cntQ j m (nxt u true) := by
  unfold cntQ
  rw [card_succ]
  have hG : ∀ v h : List Bool, v.length = 6 →
      (bad (v ++ ((h ++ m ++ h.reverse) ++ v.reverse)) ↔
        pre6 v ∨ bad (v.tail ++ ((h ++ m ++ h.reverse) ++ v.tail.reverse))) := by
    intro v h hv
    obtain _ | ⟨x, v'⟩ := v
    · simp at hv
    simp only [List.tail_cons]
    rw [bad_cons_long _ _ hv]
    simp only [List.tail_cons]
    have hv' : (x :: v').length = 6 := hv
    have : bad (v' ++ (h ++ m ++ h.reverse ++ (x :: v').reverse)) ↔
        bad ((x :: v') ++ (h ++ m ++ h.reverse ++ v'.reverse)) := by
      rw [← bad_reverse]
      congr! 1
      simp [hm, List.append_assoc]
    rw [this, bad_cons_long _ _ hv']
    simp only [List.tail_cons]
    tauto
  have key : ∀ b : Bool, ((words j).filter
      (fun h => ¬ bad (u ++ (b :: h ++ m ++ (b :: h).reverse) ++ u.reverse))).card =
      cf u b * cntQ j m (nxt u b) := by
    intro b
    have h := step_gen j u b (fun v h => (h ++ m ++ h.reverse) ++ v.reverse) hG
    unfold cntQ
    refine (Eq.trans ?_ h).trans ?_
    · congr 1; apply Finset.filter_congr; intro w _; simp
    · congr 2; apply Finset.filter_congr; intro w _; simp
  rw [key false, key true]
  rfl

-- The first four layers begin with the left separator. After that,
-- five bits of context suffice. Generate the state set and the tables
-- from the transition itself, including the three possible centers.
def bits : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).flatMap fun u => [false::u,true::u]

def St := ((List.range 4).flatMap fun n => (bits n).map (false::·)) ++ bits 5

lemma St_closed : ∀ u ∈ St, nxt u false ∈ St ∧ nxt u true ∈ St := by decide +kernel

-- Group contexts with equal initial counts and equal labeled successors.
-- Append bits after a leading one to preserve the length of the context.
def ix (u : List Bool) : ℕ :=
  ([0,0,0,0,0,1,0,0,0,1,2,3,0,0,0,0,0,1,2,3,0,4,5,3,0,0,0,0,0,0,0,0,0,1,2,3,0,4,5,3,0,1,6,6,0,7,5,3,0,1,2,3,6,6,8,3,0,1,4,9,0,7,5,3] : List ℕ).getD (u.foldl (fun n b => 2*n+b.toNat) 1) 0

-- A zero edge is forbidden. Other edges are one-based state numbers.
def edges : List (ℕ × ℕ) := [(1,2),(3,4),(1,5),(6,4),(7,7),(1,8),(0,0),(5,10),(1,0),(9,4)]
def edge (u : List Bool) (b : Bool) :=
  if cf u b=0 then 0 else ix (nxt u b)+1
def getV (v : List ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => v.getD i 0
def update (v : List ℤ) := edges.map fun p => getV v p.1 + getV v p.2
def start : List ℤ := [1,1,1,1,0,1,0,0,1,1]
def tabA : ℕ → List ℤ
  | 0 => start
  | n+1 => update (tabA n)
def tabV : ℕ → List ℤ
  | 0 => start
  | 1 => [2,1,1,2,0,1,0,1,1,1]
  | n+2 => update (tabV n)
def readAt (v : List ℤ) (u : List Bool) := v.getD (ix u) 0

lemma links : ∀ u ∈ St, ix u < 10 ∧ edges[ix u]? = some (edge u false,edge u true) := by
  decide +kernel

lemma readNext (v : List ℤ) (u) (h : u ∈ St) : readAt (update v) u =
    (cf u false:ℤ)*readAt v (nxt u false) + (cf u true:ℤ)*readAt v (nxt u true) := by
  have e (b) : getV v (edge u b)=(cf u b:ℤ)*readAt v (nxt u b) := by
    unfold edge cf
    split <;> simp [getV,readAt]
  rw [readAt,update,List.getD_eq_getElem?_getD,List.getElem?_map,(links u h).2]
  exact congrArg₂ (· + ·) (e false) (e true)

def rc (i : ℕ) : ℤ := [2, 1, -3, 2, -1, -2, 1, 3, -4, -1, 2, -2, 2, 1, -1].getD i 0

def Rop (f : ℕ → ℤ) (k : ℕ) : ℤ := f (k + 15) - ∑ i ∈ Finset.range 15, rc i * f (k + 14 - i)

lemma propagate (f : ℕ → List Bool → ℤ) (d : ℕ) (hd : 0 < d)
    (hstep : ∀ k, ∀ u ∈ St, f (k + d) u =
      (cf u false : ℤ) * f k (nxt u false) + (cf u true : ℤ) * f k (nxt u true))
    (hbase : ∀ k < d, ∀ u ∈ St, Rop (fun t => f t u) k = 0) :
    ∀ k, ∀ u ∈ St, Rop (fun t => f t u) k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    by_cases hk : k < d
    · exact hbase k hk u hu
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + d := ⟨k - d, by omega⟩
    have e1 := ih k' (by omega) _ (St_closed u hu).1
    have e2 := ih k' (by omega) _ (St_closed u hu).2
    simp only [Rop] at e1 e2 ⊢
    have hs : ∀ i ∈ Finset.range 15, rc i * f (k' + d + 14 - i) u =
        (cf u false : ℤ) * (rc i * f (k' + 14 - i) (nxt u false)) +
          (cf u true : ℤ) * (rc i * f (k' + 14 - i) (nxt u true)) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [show k' + d + 14 - i = (k' + 14 - i) + d by omega, hstep _ u hu]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show k' + d + 15 = (k' + 15) + d by omega, hstep _ u hu]
    linear_combination (cf u false : ℤ) * e1 + (cf u true : ℤ) * e2

def fA (k : ℕ) (u : List Bool) : ℤ := cntA k u

def fV (k : ℕ) (u : List Bool) : ℤ :=
  ∑ m ∈ (words (k % 2)).filter (fun m => m.reverse = m), (cntQ (k / 2) m u : ℤ)

lemma words_one_pal : (words 1).filter (fun m => m.reverse = m) = {[false], [true]} := by decide
lemma words_zero_pal : (words 0).filter (fun m => m.reverse = m) = {[]} := by decide

lemma fV_eval (k : ℕ) (u : List Bool) : fV k u =
    if k % 2 = 0 then (cntQ (k / 2) [] u : ℤ)
    else (cntQ (k / 2) [false] u : ℤ) + (cntQ (k / 2) [true] u : ℤ) := by
  unfold fV
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, words_zero_pal, if_pos rfl, Finset.sum_singleton]
  · rw [h, words_one_pal, if_neg (by omega), Finset.sum_pair (by decide)]

lemma moveA (k) (u) : fA (k+1) u =
    (cf u false:ℤ)*fA k (nxt u false) + (cf u true:ℤ)*fA k (nxt u true) := by
  unfold fA
  rw [stepA]
  push_cast
  rfl

lemma moveV (k) (u) : fV (k+2) u =
    (cf u false:ℤ)*fV k (nxt u false) + (cf u true:ℤ)*fV k (nxt u true) := by
  rw [fV_eval,fV_eval,fV_eval,show (k+2)%2=k%2 by omega,show (k+2)/2=k/2+1 by omega]
  split_ifs
  · rw [stepQ _ _ u rfl]; push_cast; ring
  · rw [stepQ _ _ u rfl,stepQ _ _ u rfl]; push_cast; ring

lemma valA (k u) (h : u ∈ St) : fA k u = readAt (tabA k) u := by
  induction k generalizing u with
  | zero => revert u; decide +kernel
  | succ k ih =>
    rw [tabA,readNext _ _ h,moveA,ih _ (St_closed _ h).1,ih _ (St_closed _ h).2]

lemma valV (k u) (h : u ∈ St) : fV k u = readAt (tabV k) u := by
  induction k using Nat.twoStepInduction generalizing u with
  | zero => revert u; decide +kernel
  | one => revert u; decide +kernel
  | more k ih _ =>
    rw [tabV,readNext _ _ h,moveV,ih _ (St_closed _ h).1,ih _ (St_closed _ h).2]

lemma recA (k) : Rop (fun t => fA t [false]) k = 0 := by
  refine propagate fA 1 (by decide) (fun i u _ => moveA i u) ?_ k [false] (by decide)
  intro j hj u hu
  obtain rfl : j=0 := by omega
  have r : ∀ i < 10, Rop (fun t => (tabA t).getD i 0) 0 = 0 := by
    simp only [Rop,Finset.sum_range_succ,Finset.sum_range_zero]
    decide +kernel
  simp_rw [fun t => valA t u hu]
  exact r _ (links u hu).1

lemma recV (k) : Rop (fun t => fV t [false]) k = 0 := by
  refine propagate fV 2 (by decide) (fun i u _ => moveV i u) ?_ k [false] (by decide)
  intro j hj u hu
  have r : ∀ n < 2, ∀ i < 10, Rop (fun t => (tabV t).getD i 0) n = 0 := by
    simp only [Rop,Finset.sum_range_succ,Finset.sum_range_zero]
    decide +kernel
  simp_rw [fun t => valV t u hu]
  exact r _ hj _ (links u hu).1

/-! ## Reversal involution and palindromes -/

lemma valid_reverse (w : List Bool) (h : valid w) : valid w.reverse := by
  rw [valid_iff] at h ⊢
  rwa [show [false] ++ w.reverse ++ [false] = ([false] ++ w ++ [false]).reverse by simp,
    bad_reverse]

lemma invol (k : ℕ) :
    2 * ((language k).filter (fun w => w ≤ w.reverse)).card =
      (language k).card + ((language k).filter (fun w => w = w.reverse)).card := by
  have hL : ∀ w ∈ language k, w.reverse ∈ language k := by
    intro w hw
    simp only [language, Finset.mem_filter, mem_words] at hw ⊢
    exact ⟨by simp [hw.1], valid_reverse w hw.2⟩
  have h1 : ((language k).filter (fun w => w.reverse ≤ w)).card =
      ((language k).filter (fun w => w ≤ w.reverse)).card := by
    apply Finset.card_bij (fun w _ => w.reverse)
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hL w hw.1, by simpa using hw.2⟩
    · intro a _ b _ h
      exact List.reverse_injective h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      refine ⟨b.reverse, ?_, by simp⟩
      simp only [Finset.mem_filter]
      exact ⟨hL b hb.1, by simpa using hb.2⟩
  have h2 := Finset.card_union_add_card_inter ((language k).filter (fun w => w ≤ w.reverse))
    ((language k).filter (fun w => w.reverse ≤ w))
  rw [← Finset.filter_or, ← Finset.filter_and] at h2
  have e1 : (language k).filter (fun w => w ≤ w.reverse ∨ w.reverse ≤ w) = language k :=
    Finset.filter_true_of_mem (fun w _ => le_total _ _)
  have e2 : (language k).filter (fun w => w ≤ w.reverse ∧ w.reverse ≤ w) =
      (language k).filter (fun w => w = w.reverse) := by
    apply Finset.filter_congr
    intro w _
    constructor
    · intro h
      exact le_antisymm h.1 h.2
    · intro h
      rw [← h]
      exact ⟨le_rfl, le_rfl⟩
  rw [e1, e2] at h2
  omega

lemma pal_decomp (w : List Bool) (j e : ℕ) (hl : w.length = 2 * j + e) (hp : w = w.reverse) :
    ∃ h m : List Bool, h.length = j ∧ m.length = e ∧ m.reverse = m ∧ h ++ m ++ h.reverse = w := by
  have hw : w = w.take j ++ ((w.drop j).take e ++ (w.drop j).drop e) := by
    simp only [List.take_append_drop]
  have lh : (w.take j).length = j := by simp; omega
  have lm : ((w.drop j).take e).length = e := by simp; omega
  have lt : ((w.drop j).drop e).length = j := by simp; omega
  have hp' : w.take j ++ ((w.drop j).take e ++ (w.drop j).drop e) =
      ((w.drop j).drop e).reverse ++ (((w.drop j).take e).reverse ++ (w.take j).reverse) := by
    calc _ = w := hw.symm
      _ = w.reverse := hp
      _ = _ := by rw [hw]; simp [List.append_assoc]
  obtain ⟨_, e2⟩ := List.append_inj hp' (by rw [List.length_reverse, lh, lt])
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by rw [List.length_reverse])
  refine ⟨w.take j, (w.drop j).take e, lh, lm, e3.symm, ?_⟩
  conv_rhs => rw [hw]
  rw [e4, List.append_assoc]

lemma pal_count (j e : ℕ) :
    ((language (2 * j + e)).filter (fun w => w = w.reverse)).card =
      ∑ m ∈ (words e).filter (fun m => m.reverse = m), cntQ j m [false] := by
  have hset : (language (2 * j + e)).filter (fun w => w = w.reverse) =
      ((words j ×ˢ (words e).filter (fun m => m.reverse = m)).filter
        (fun p => valid (p.1 ++ p.2 ++ p.1.reverse))).image
        (fun p => p.1 ++ p.2 ++ p.1.reverse) := by
    ext w
    constructor
    · intro hw
      simp only [language, Finset.mem_filter, mem_words] at hw
      obtain ⟨⟨hl, hv⟩, hp⟩ := hw
      obtain ⟨h, m, lh, lm, mr, rfl⟩ := pal_decomp w j e hl hp
      exact Finset.mem_image.2 ⟨(h, m), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(mem_words _ _).2 lh, Finset.mem_filter.2 ⟨(mem_words _ _).2 lm, mr⟩⟩, hv⟩, rfl⟩
    · intro hw
      obtain ⟨⟨h, m⟩, hmem, rfl⟩ := Finset.mem_image.1 hw
      simp only [Finset.mem_filter, Finset.mem_product, mem_words] at hmem
      obtain ⟨⟨lh, lm, mr⟩, hv⟩ := hmem
      simp only [language, Finset.mem_filter, mem_words]
      refine ⟨⟨by simp; omega, hv⟩, ?_⟩
      simp [mr, List.append_assoc]
  rw [hset, Finset.card_image_of_injOn]
  · rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro m _
    rw [cntQ, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    simp only [valid_iff, List.reverse_cons, List.reverse_nil, List.nil_append]
  · rintro ⟨h1, m1⟩ hp1 ⟨h2, m2⟩ hp2 heq
    simp only [Finset.coe_filter, Finset.mem_product, mem_words, Set.mem_ofPred_eq,
      Finset.mem_filter] at hp1 hp2
    simp only [List.append_assoc] at heq
    obtain ⟨r1, r2⟩ := List.append_inj heq (by rw [hp1.1.1, hp2.1.1])
    obtain ⟨r3, _⟩ := List.append_inj r2 (by rw [hp1.1.2.1, hp2.1.2.1])
    rw [r1, r3]

lemma two_a (k : ℕ) : 2 * a (k + 3) = fA k [false] + fV k [false] := by
  have h := invol k
  have hA : (language k).card = cntA k [false] := by
    unfold language cntA
    congr 1
    apply Finset.filter_congr
    intro w _
    rw [valid_iff]
  have hP := pal_count (k / 2) (k % 2)
  rw [Nat.div_add_mod] at hP
  have ha : a (k + 3) = (((language k).filter (fun w => w ≤ w.reverse)).card : ℤ) := rfl
  rw [ha, fA, fV]
  have : ((2 * ((language k).filter (fun w => w ≤ w.reverse)).card : ℕ) : ℤ) =
      ((cntA k [false] + ∑ m ∈ (words (k % 2)).filter (fun m => m.reverse = m),
        cntQ (k / 2) m [false] : ℕ) : ℤ) := by
    rw [h, hA, hP]
  push_cast at this
  exact this

def vals : List ℤ := [1, 2, 3, 5, 8, 14, 24, 43, 74, 134, 238, 433, 778, 1416, 2564]

lemma hv (k) (h : k ≤ 14) : a (k+3) = vals.getD k 0 := by
  have b : ∀ i ≤ 14, readAt (tabA i) [false] + readAt (tabV i) [false] = 2*vals.getD i 0 :=
    by decide +kernel
  have e := two_a k
  rw [valA _ _ (by decide),valV _ _ (by decide),b k h] at e
  omega

lemma rec_all (k : ℕ) : 2 * a (k + 18) =
    ∑ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) := by
  have e1 := recA k
  have e2 := recV k
  simp only [Rop] at e1 e2
  rw [show k + 18 = k + 15 + 3 by omega, two_a]
  have : ∀ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) =
      rc i * fA (k + 14 - i) [false] + rc i * fV (k + 14 - i) [false] := by
    intro i _
    rw [two_a]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  linarith

lemma rec_expand (n : ℕ) : ∑ i ∈ Finset.range 15, rc i * a (n - 1 - i) =
    2*a (n-1) + a (n-2) - 3*a (n-3) + 2*a (n-4) - a (n-5)
        - 2*a (n-6) + a (n-7) + 3*a (n-8) - 4*a (n-9) - a (n-10)
        + 2*a (n-11) - 2*a (n-12) + 2*a (n-13) + a (n-14) - a (n-15) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rc, Nat.sub_sub]
  norm_num
  ring

end OMA.P_oeis_a347018

open OMA.S_oeis_a347018 OMA.P_oeis_a347018 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347018.main := by
  have small (n) (hn : n ≤ 17) : a n = (0::1::1::vals).getD n 0 := by
    rcases n with _|_|_|k
    · rfl
    · rfl
    · rfl
    exact hv k (by omega)
  constructor
  · simp (disch := decide) only [List.range_succ,List.range_zero,List.nil_append,
      List.map_cons,List.map_nil,List.map_append,small]
    rfl
  · intro n hn
    rw [← rec_expand]
    obtain ⟨k, rfl⟩ | h1617 : (∃ k, n = k + 18) ∨ (n = 16 ∨ n = 17) := by
      by_cases h : 18 ≤ n
      · exact Or.inl ⟨n - 18, by omega⟩
      · right; omega
    · have hr := rec_all k
      have : ∀ i ∈ Finset.range 15, rc i * (2 * a (k + 14 - i + 3)) =
          2 * (rc i * a (k + 18 - 1 - i)) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        rw [show k + 14 - i + 3 = k + 18 - 1 - i by omega]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum] at hr
      linarith
    · rcases h1617 with rfl|rfl <;>
        simp (disch := decide) only [Finset.sum_range_succ,Finset.sum_range_zero,small] <;>
        decide +kernel
