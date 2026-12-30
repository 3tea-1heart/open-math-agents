import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

open scoped Fin.CommRing

def positive (k t : ℕ) : Prop :=
  if k % 2 = 0 ∧ k ≤ t then t % 2 = 0 else t % 2 = 1

instance (k t : ℕ) : Decidable (positive k t) := by
  unfold positive
  infer_instance

def diff (k : ℕ) [NeZero k] (t : ℕ) : Fin k :=
  if positive k t then (t : Fin k) else -(t : Fin k)

lemma sum_diff (k : ℕ) [NeZero k] (t : ℕ) :
    diff k t + diff k (t+1) = if positive k t then -1 else 1 := by
  have add : ((t+1 : ℕ) : Fin k) = (t : Fin k) + 1 := by push_cast; rfl
  by_cases hzero : ((t+1 : ℕ) : Fin k) = 0
  · have ht : (t : Fin k) = -1 := eq_neg_of_add_eq_zero_left (add ▸ hzero)
    unfold diff
    simp only [hzero, neg_zero, ite_self, add_zero, ht]
    split_ifs <;> simp
  · have hcut : t + 1 ≠ k := by
      intro e
      apply hzero
      rw [e]
      apply Fin.ext
      simp
    have flip : positive k (t+1) ↔ ¬positive k t := by
      unfold positive
      split_ifs <;> omega
    unfold diff
    by_cases hp : positive k t
    · simp [hp, flip, add]
    · simp [hp, flip, add]

lemma injective_key (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (fun t : Fin (2*k) =>
      (diff k t.val, diff k t.val + diff k (t.val+1))) := by
  intro x y he
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  simp only [sum_diff] at he2
  have hn : (-1 : Fin k) ≠ 1 := by
    intro h
    have h' : (2 : Fin k) = 0 := by linear_combination -h
    have hv := congrArg Fin.val h'
    change 2 % k = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hp : positive k x.val ↔ positive k y.val := by
    by_cases hx : positive k x.val <;> by_cases hy : positive k y.val
    · exact iff_of_true hx hy
    · exact False.elim (hn (by simpa only [hx, hy, if_true, if_false] using he2))
    · exact False.elim (hn (by simpa only [hx, hy, if_true, if_false] using he2.symm))
    · exact iff_of_false hx hy
  have hemod : x.val % k = y.val % k := by
    change diff k x.val = diff k y.val at he1
    unfold diff at he1
    by_cases hx : positive k x.val
    · simp only [hx, hp.mp hx, if_true] at he1
      exact congrArg Fin.val he1
    · simp only [hx, show ¬positive k y.val from fun h => hx (hp.mpr h), if_false,
        neg_inj] at he1
      exact congrArg Fin.val he1
  have hmod (t : Fin (2*k)) : t.val % k = if t.val < k then t.val else t.val-k := by
    split_ifs with ht
    · exact Nat.mod_eq_of_lt ht
    · have ht' := t.isLt
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod x, hmod y] at hemod
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  unfold positive at hp
  split_ifs at hemod <;> split_ifs at hp <;> omega

lemma scaled_key (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) :
    Function.Injective (fun t : Fin (2*k) =>
      ((c : Fin k) * diff k t.val, (c : Fin k) * diff k (t.val+1))) := by
  intro x y h
  have eq1 : diff k x.val = diff k y.val := by
    have e := congrArg (fun a : Fin k => ((c⁻¹ : (Fin k)ˣ) : Fin k) * a) (congrArg Prod.fst h)
    simpa [← mul_assoc] using e
  have eq2 : diff k (x.val+1) = diff k (y.val+1) := by
    have e := congrArg (fun a : Fin k => ((c⁻¹ : (Fin k)ˣ) : Fin k) * a) (congrArg Prod.snd h)
    simpa [← mul_assoc] using e
  apply injective_key k hk
  simp [eq1, eq2]

lemma scaled_sums (k : ℕ) [NeZero k] (c : Fin k) (t : ℕ) :
    c * diff k t + c * diff k (t+1) = if positive k t then -c else c := by
  rw [← mul_add, sum_diff]
  split_ifs <;> simp


def rank (k t : ℕ) : ℕ :=
  if k % 2 = 0 ∧ k ≤ t then
    if t % 2 = 0 then k - t / 2 else t / 2
  else
    if t % 2 = 0 ∨ t / 2 = 0 then t / 2 else k - t / 2

def first (k j : ℕ) : ℕ :=
  if j = 0 then 0
  else if k % 2 = 0 ∧ 2*j = k then k
  else if 2*j ≤ k then 2*j else 2*(k-j)+1

def second (k j : ℕ) : ℕ :=
  if j = 0 then 1
  else if k % 2 = 0 then
    if 2*j = k then k+1 else if 2*j < k then 2*k-2*j else 2*j+1
  else if 2*j ≤ k then 2*(k-j)+1 else 2*j

lemma first_le (k j : ℕ) (hj : j < k) : first k j ≤ k := by
  unfold first
  split_ifs <;> omega

lemma second_gt (k j : ℕ) (hj : j < k) (h : j ≠ 0) : k < second k j := by
  unfold second
  split_ifs <;> omega

lemma second_lt (k j : ℕ) (hk : 3 ≤ k) (hj : j < k) : second k j < 2*k := by
  unfold second
  split_ifs <;> omega

lemma first_lt_second (k j : ℕ) (hj : j < k) : first k j < second k j := by
  by_cases h : j = 0
  · simp [first, second, h]
  · have h1 := first_le k j hj
    have h2 := second_gt k j hj h
    omega

lemma rank_lt (k t : ℕ) (ht : t < 2*k) : rank k t < k := by
  unfold rank
  split_ifs <;> omega

lemma rank_iff (k t j : ℕ) (ht : t < 2*k) (hj : j < k) :
    rank k t = j ↔ t = first k j ∨ t = second k j := by
  unfold rank first second
  split_ifs <;> omega

def count (f : ℕ → Fin k) (t : ℕ) (a : Fin k) : ℤ :=
  ((List.range t).filter (fun i => f i == a)).length

def letter (k : ℕ) [NeZero k] (c : (Fin k)ˣ) (t : ℕ) : Fin k :=
  -1 + (c : Fin k) * (rank k t : Fin k)

lemma cancel_unit [NeZero k] (c : (Fin k)ˣ) {a b : Fin k}
    (h : (c : Fin k) * a = (c : Fin k) * b) : a = b := by
  have e := congrArg (fun v : Fin k => ((c⁻¹ : (Fin k)ˣ) : Fin k) * v) h
  simpa [← mul_assoc] using e

lemma letter_iff (k : ℕ) [NeZero k] (c : (Fin k)ˣ) (j : Fin k)
    (t : ℕ) (ht : t < 2*k) :
    letter k c t = -1 + (c : Fin k) * j ↔ t = first k j.val ∨ t = second k j.val := by
  rw [← rank_iff _ _ _ ht j.isLt]
  unfold letter
  constructor
  · intro h
    have he := cancel_unit c (add_left_cancel h)
    have hv := congrArg Fin.val he
    simpa [Nat.mod_eq_of_lt (rank_lt k t ht)] using hv
  · intro h
    rw [h, Fin.cast_val_eq_self]

lemma count_succ (f : ℕ → Fin k) (t : ℕ) (a : Fin k) :
    count f (t+1) a = count f t a + if f t = a then 1 else 0 := by
  unfold count
  rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add]
  congr 1
  by_cases h : f t = a <;> simp [h]

lemma count_letter (k : ℕ) [NeZero k] (c : (Fin k)ˣ) (j : Fin k)
    (t : ℕ) (ht : t ≤ 2*k) :
    count (letter k c) t (-1 + (c : Fin k) * j) =
      (if first k j.val < t then 1 else 0) + (if second k j.val < t then 1 else 0) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count_succ, ih (by omega)]
    simp only [letter_iff k c j t (by omega)]
    have hs := first_lt_second k j.val j.isLt
    split_ifs <;> omega



lemma cast_modulus (k : ℕ) [NeZero k] : (k : Fin k) = 0 := by
  apply Fin.ext
  simp

lemma rank_cast (k t : ℕ) [NeZero k] (ht : t ≤ 2*k) :
    (rank k t : Fin k) =
      if positive k t then -(((t/2 : ℕ) : Fin k)) else ((t/2 : ℕ) : Fin k) := by
  unfold rank positive
  split_ifs <;> first
    | rfl
    | have hx : t/2 = 0 := by omega
      simp [hx]
    | rw [Nat.cast_sub (show t/2 ≤ k by omega), cast_modulus, zero_sub]

lemma letter_step (k : ℕ) [NeZero k] (c : (Fin k)ˣ) (t : ℕ) (ht : t < 2*k) :
    letter k c (t+1) - letter k c t = (c : Fin k) * diff k t := by
  unfold letter
  rw [add_sub_add_left_eq_sub, ← mul_sub, rank_cast k t (by omega),
    rank_cast k (t+1) (by omega)]
  congr 1
  have zeroCut : t + 1 = k → k % 2 = 0 →
      -((((t+1)/2 : ℕ) : Fin k)) = (((t+1)/2 : ℕ) : Fin k) := by
    intro he ev
    have h2 : (t+1)/2 + (t+1)/2 = k := by omega
    apply eq_of_sub_eq_zero
    calc
      _ = -((((t+1)/2 + (t+1)/2 : ℕ) : Fin k)) := by push_cast; ring
      _ = 0 := by rw [h2,cast_modulus,neg_zero]
  have flip (h : t+1 ≠ k) : positive k (t+1) ↔ ¬positive k t := by
    unfold positive
    split_ifs <;> omega
  have odd_flip (h : k%2 ≠ 0) : positive k (t+1) ↔ ¬positive k t := by
    unfold positive
    simp [h]
    omega
  have base_even (h : t % 2 = 0) :
      (((t+1)/2 : ℕ) : Fin k) + (t/2 : ℕ) = (t : Fin k) := by
    rw [← Nat.cast_add, show (t+1)/2 + t/2 = t by omega]
  have base_odd (h : t % 2 ≠ 0) :
      (((t+1)/2 : ℕ) : Fin k) + (t/2 : ℕ) = (t : Fin k) := by
    rw [← Nat.cast_add, show (t+1)/2 + t/2 = t by omega]
  have base : (((t+1)/2 : ℕ) : Fin k) + (t/2 : ℕ) = (t : Fin k) := by
    by_cases h : t%2=0
    · exact base_even h
    · exact base_odd h
  unfold diff
  by_cases he : t+1 = k
  · by_cases ev : k%2 = 0
    · have ht1 : positive k t := by unfold positive; split_ifs <;> omega
      have ht2 : positive k (t+1) := by unfold positive; split_ifs <;> omega
      rw [if_pos ht1, if_pos ht1, if_pos ht2, zeroCut he ev, ← base]
      ring
    · simp only [odd_flip ev]
      split_ifs <;> rw [← base] <;> ring
  · simp only [flip he]
    split_ifs <;> rw [← base] <;> ring

lemma letter_first (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) :
    letter k c 0 = -1 ∧ letter k c 1 = -1 := by
  simp [letter, rank, show ¬k ≤ 1 by omega, show ¬k ≤ 0 by omega]

lemma letter_last (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) :
    letter k c (2*k) = -1 := by
  unfold letter
  rw [rank_cast k (2*k) (by omega), show 2*k/2=k by omega, cast_modulus]
  split_ifs <;> simp


def offset (k : ℕ) [NeZero k] (a : Fin k) : ℤ :=
  if a = 0 then 1 else if a = -1 then -2 else 0

lemma index_letter (k : ℕ) [NeZero k] (c : (Fin k)ˣ) (a : Fin k) :
    ∃ j : Fin k, a = -1 + (c : Fin k) * j := by
  refine ⟨((c⁻¹ : (Fin k)ˣ) : Fin k) * (a+1), ?_⟩
  simp [← mul_assoc, add_comm]

lemma count_full (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) (a : Fin k) :
    count (letter k c) (2*k) a = 2 := by
  obtain ⟨j,rfl⟩ := index_letter k c a
  rw [count_letter _ _ _ _ (by omega)]
  have h1 := first_le k j.val j.isLt
  have h2 := second_lt k j.val hk j.isLt
  split_ifs <;> omega

lemma count_rows (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) (t : ℕ)
    (ht : t ≤ 2*k) (a : Fin k) :
    let p := count (letter k c) t
    0 ≤ p a ∧ p a ≤ 2 ∧ p a ≤ p (-1) ∧
      (a ≠ -1 → (t ≤ k+1 → p a ≤ 1) ∧ (k < t → 1 ≤ p a)) := by
  obtain ⟨j,rfl⟩ := index_letter k c a
  have h0 := count_letter k c 0 t ht
  simp only [mul_zero, add_zero, Fin.val_zero, first, second, if_true] at h0
  dsimp only
  rw [count_letter _ _ j t ht, h0]
  have hj := j.isLt
  by_cases hz : j = 0
  · subst j
    simp [first,second]
    split_ifs <;> omega
  · have jpos : j.val ≠ 0 := fun e => hz (Fin.ext e)
    have h1 := first_le k j.val hj
    have h2 := second_gt k j.val hj jpos
    have hpos : 2 ≤ first k j.val := by
      unfold first
      split_ifs <;> omega
    split_ifs <;> omega

lemma count_spread (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) (t : ℕ)
    (ht : t ≤ 2*k) {a b : Fin k} (ha : a ≠ -1) (hb : b ≠ -1) :
    count (letter k c) t a - count (letter k c) t b ≤ 1 := by
  have ha' := count_rows k hk c t ht a
  have hb' := count_rows k hk c t ht b
  dsimp only at ha' hb'
  obtain ⟨ha0,ha2,_,ha'⟩ := ha'
  obtain ⟨hb0,_,_,hb'⟩ := hb'
  obtain ⟨ha1,_⟩ := ha' ha
  obtain ⟨_,hb1⟩ := hb' hb
  by_cases h : t ≤ k+1
  · specialize ha1 h
    omega
  · specialize hb1 (by omega)
    omega


def localEdge (w : ℕ → Fin k) [NeZero k] (t : ℕ) : Fin k × Fin k :=
  (w (t+1) - w t, w (t+2) - w (t+1))

def edgeSum (w : ℕ → Fin k) [NeZero k] (t : ℕ) : Fin k :=
  (localEdge w t).1 + (localEdge w t).2

def hr (r a : Fin k) : ℤ :=
  if a.val < r.val then 1 else if a.val = r.val then -1 else 0

def hd (i a : Fin k) : ℤ :=
  if a.val < i.val then 1 else 0

def Touch [NeZero k] (w : ℕ → Fin k) (n : ℕ) : Prop :=
  ∃ t < n, ∃ m : Fin k, w t = (t : Fin k) - 1 ∧ (localEdge w t).1 = 1 ∧
    ∀ a b : Fin k,
      (hr (-m) a + count w t (a+m)) - (hr (-m) b + count w t (b+m)) =
        hd (w t-m) a - hd (w t-m) b

def Balance (p : Fin k → ℤ) : Prop :=
  ∀ (z : Fin k), z.val = 0 →
    (∀ a : Fin k, a ≠ z → 0 ≤ p z - p a ∧ p z - p a ≤ 3) ∧
    (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p a - p b ∧ p a - p b ≤ 2)

structure Track (k : ℕ) [NeZero k] (C : Finset (Fin k)) (n r : ℕ) where
  word : ℕ → Fin k
  long : 4 ≤ n
  head : word 0 = 0 ∧ word 1 = 0 ∧ word 2 = 0 ∧ word 3 = 1
  tail : ∀ t ≥ n, word t = -1
  distinct : ∀ t u, t < n → u < n → localEdge word t = localEdge word u → t = u
  omits : ∀ t < n, localEdge word t ≠ (1,1)
  avoid : ∀ c ∈ C, ∀ t < n, edgeSum word t ≠ c ∧ edgeSum word t ≠ -c
  total : ∀ a, count word n a = (r : ℤ) + offset k a
  prefixBalance : ∀ t ≤ n, Balance (count word t)
  touch : Touch word n

structure Chunk (k : ℕ) [NeZero k] (c : Fin k) where
  word : ℕ → Fin k
  head : word 0 = -1 ∧ word 1 = -1
  tail : ∀ t ≥ 2*k, word t = -1
  distinct : ∀ t u, t < 2*k → u < 2*k → localEdge word t = localEdge word u → t = u
  sums : ∀ t < 2*k, edgeSum word t = c ∨ edgeSum word t = -c
  total : ∀ a, count word (2*k) a = 2
  prefixBalance : ∀ t ≤ 2*k, Balance (fun a => offset k a + count word t a)

def Eligible [NeZero k] (c : Fin k) : Prop :=
  IsUnit c ∧ c.val < (-c).val ∧ c ≠ 1 ∧ c ≠ -1 ∧ c ≠ 2 ∧ c ≠ -2

noncomputable def mask (k : ℕ) [NeZero k] : Finset (Fin k) := by
  classical
  exact Finset.univ.filter Eligible

def join (l r : ℕ → Fin k) (n t : ℕ) : Fin k :=
  if t < n then l t else r (t-n)

lemma count_congr_lt (f g : ℕ → Fin k) (t : ℕ)
    (he : ∀ i < t, f i = g i) : count f t = count g t := by
  funext a
  unfold count
  congr 2
  apply List.filter_congr
  intro i hi
  rw [he i (List.mem_range.mp hi)]

lemma count_join (l r : ℕ → Fin k) (n t : ℕ) (a : Fin k) :
    count (join l r n) (n+t) a = count l n a + count r t a := by
  induction t with
  | zero =>
    have h := count_congr_lt (join l r n) l n (fun i hi => if_pos hi)
    rw [Nat.add_zero, h]
    simp [count]
  | succ t ih =>
    rw [show n+(t+1)=n+t+1 by omega, count_succ, count_succ, ih, add_assoc]
    simp [join]

lemma join_left [NeZero k] (l r : ℕ → Fin k) (n t : ℕ)
    (tail : ∀ i ≥ n, l i = -1) (head : r 0 = -1 ∧ r 1 = -1)
    (ht : t < n) : localEdge (join l r n) t = localEdge l t := by
  have he : ∀ i ≤ n+1, join l r n i = l i := by
    intro i hi
    by_cases hb : i < n
    · exact if_pos hb
    · rw [tail i (by omega)]
      unfold join
      rw [if_neg hb]
      have h : i-n = 0 ∨ i-n = 1 := by omega
      rcases h with h|h
      · simpa only [h] using head.1
      · simpa only [h] using head.2
  simp only [localEdge, he _ (by omega : t ≤ n+1), he _ (by omega : t+1 ≤ n+1),
    he _ (by omega : t+2 ≤ n+1)]

lemma join_right [NeZero k] (l r : ℕ → Fin k) (n t : ℕ)
    (ht : n ≤ t) : localEdge (join l r n) t = localEdge r (t-n) := by
  have h1 : t+1-n = t-n+1 := by omega
  have h2 : t+2-n = t-n+2 := by omega
  simp [localEdge, join, not_lt.mpr ht, not_lt.mpr (by omega : n ≤ t+1),
    not_lt.mpr (by omega : n ≤ t+2), h1, h2]

def appendTrack [NeZero k] {C : Finset (Fin k)} {c : Fin k} {n r : ℕ}
    (T : Track k (insert c C) n r) (B : Chunk k c) (hc : Eligible c) (hnc : c ∉ C)
    (hC : ∀ a ∈ C, Eligible a) : Track k C (n+2*k) (r+2) := by
  let f := join T.word B.word n
  have hl (t : ℕ) (ht : t < n) : localEdge f t = localEdge T.word t :=
    join_left _ _ _ _ T.tail B.head ht
  have hh (t : ℕ) (ht : n ≤ t) : localEdge f t = localEdge B.word (t-n) :=
    join_right _ _ _ _ ht
  have hs (a : Fin k) (ha : a ∈ C) : c ≠ a ∧ c ≠ -a := by
    constructor
    · exact fun h => hnc (h ▸ ha)
    · intro h
      have e : -c = a := by simp [h]
      have x := hc.2.1
      have y := (hC a ha).2.1
      rw [e, h] at x
      omega
  have apart (t u : ℕ) (ht : t < n) (hu : n ≤ u) (hul : u < n+2*k) :
      localEdge f t ≠ localEdge f u := by
    intro he
    have hav := T.avoid c (Finset.mem_insert_self c C) t ht
    have hsum := B.sums (u-n) (by omega)
    rw [hl t ht, hh u hu] at he
    unfold edgeSum at hav hsum
    rw [← he] at hsum
    exact hsum.elim hav.1 hav.2
  refine ⟨f, by have := T.long; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := T.long
    simpa [f,join, show 0<n by omega, show 1<n by omega, show 2<n by omega,
      show 3<n by omega] using T.head
  · intro t ht
    simp only [f,join, if_neg (show ¬t<n by omega)]
    exact B.tail _ (by omega)
  · intro t u ht hu he
    by_cases ht' : t < n <;> by_cases hu' : u < n
    · rw [hl t ht', hl u hu'] at he
      exact T.distinct t u ht' hu' he
    · exact False.elim (apart t u ht' (by omega) hu he)
    · exact False.elim (apart u t hu' (by omega) ht he.symm)
    · rw [hh t (by omega), hh u (by omega)] at he
      have h := B.distinct (t-n) (u-n) (by omega) (by omega) he
      omega
  · intro t ht
    by_cases hl' : t < n
    · rw [hl t hl']
      exact T.omits t hl'
    · intro e
      rw [hh t (by omega)] at e
      have h := B.sums (t-n) (by omega)
      simp only [edgeSum, e, one_add_one_eq_two] at h
      exact h.elim (Ne.symm hc.2.2.2.2.1) (fun q => hc.2.2.2.2.2 (by
        have z := congrArg Neg.neg q
        simpa using z.symm))
  · intro a ha t ht
    by_cases h : t<n
    · have e : edgeSum f t = edgeSum T.word t := by unfold edgeSum; rw [hl t h]
      rw [e]
      exact T.avoid a (Finset.mem_insert_of_mem ha) t h
    · have e : edgeSum f t = edgeSum B.word (t-n) := by unfold edgeSum; rw [hh t (by omega)]
      rw [e]
      have hsum := B.sums (t-n) (by omega)
      obtain ⟨ha1,ha2⟩ := hs a ha
      rcases hsum with hsum|hsum
      · simpa only [hsum] using And.intro ha1 ha2
      · rw [hsum]
        exact ⟨fun z => ha2 (by simpa using congrArg Neg.neg z),
          fun z => ha1 (neg_inj.mp z)⟩
  · intro a
    rw [count_join, T.total, B.total, Nat.cast_add]
    ring
  · intro t ht
    by_cases h : t ≤ n
    · have e : count f t = count T.word t := count_congr_lt _ _ _ (fun i hi =>
          if_pos (by omega : i<n))
      rw [e]
      exact T.prefixBalance t h
    · have e (a : Fin k) : count f t a = (r : ℤ)+ (offset k a + count B.word (t-n) a) := by
        change count (join T.word B.word n) t a = _
        rw [show t = n+(t-n) by omega, count_join, T.total]
        simp only [Nat.add_sub_cancel_left]
        ring
      obtain hb := B.prefixBalance (t-n) (by omega)
      intro z hz
      simpa only [e, add_sub_add_left_eq_sub] using hb z hz
  · obtain ⟨t,ht,m,hw,hd,hm⟩ := T.touch
    have ew : f t = T.word t := if_pos ht
    have e : count f t = count T.word t := count_congr_lt _ _ _ (fun i hi =>
      if_pos (by omega : i<n))
    exact ⟨t,by omega,m,by simpa only [ew] using hw,by simpa only [hl t ht] using hd,by
      simpa only [e,ew] using hm⟩

lemma last_val (k : ℕ) [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k).val = k-1 := by
  have h : (((k-1 : ℕ) : Fin k)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (((k-1+1 : ℕ)) : Fin k) := by rw [Nat.cast_add,Nat.cast_one]
      _ = 0 := by rw [show k-1+1=k by omega, cast_modulus]
  rw [← h, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma chunk_balance (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) (t : ℕ)
    (ht : t ≤ 2*k) : Balance (fun a => offset k a + count (letter k c) t a) := by
  have hz : (0 : Fin k) ≠ -1 := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_zero, last_val k hk] at h
    omega
  intro z hz'
  have ez : z = 0 := Fin.ext hz'
  subst z
  constructor
  · intro a ha
    have hrows := count_rows k hk c t ht a
    have hzero := count_rows k hk c t ht 0
    dsimp only at hrows hzero
    by_cases hl : a = -1
    · subst a
      simp [offset, Ne.symm hz]
      omega
    · have h1 := count_spread k hk c t ht hz hl
      have h2 := count_spread k hk c t ht hl hz
      simp [offset, ha, hl]
      omega
  · intro a b ha hab
    have ha0 : a ≠ 0 := fun e => by simpa [e] using ha
    have hb0 : b ≠ 0 := fun e => by simpa [e] using hab
    have hal : a ≠ -1 := fun e => by
      have h := b.isLt
      rw [e,last_val k hk] at hab
      omega
    by_cases hbl : b = -1
    · subst b
      have h := count_rows k hk c t ht a
      have hb := count_rows k hk c t ht (-1)
      dsimp only at h hb
      simp [offset, ha0, hal, Ne.symm hz]
      omega
    · have h1 := count_spread k hk c t ht hal hbl
      have h2 := count_spread k hk c t ht hbl hal
      simp [offset, ha0, hb0, hal, hbl]
      omega

def makeChunk (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : (Fin k)ˣ) : Chunk k c := by
  let w (t : ℕ) := if t < 2*k then letter k c t else -1
  have he (t : ℕ) (ht : t ≤ 2*k) : w t = letter k c t := by
    by_cases h : t < 2*k
    · exact if_pos h
    · have et : t = 2*k := by omega
      subst t
      simp [w,letter_last k hk]
  have hdiff (t : ℕ) (ht : t ≤ 2*k) :
      w (t+1) - w t = (c : Fin k) * diff k t := by
    by_cases h : t < 2*k
    · rw [he t ht, he (t+1) (by omega)]
      exact letter_step k c t h
    · have et : t = 2*k := by omega
      subst t
      have hcast : ((2*k : ℕ) : Fin k) = 0 := by
        rw [Nat.cast_mul, cast_modulus, mul_zero]
      simp [w,show ¬2*k+1<2*k by omega,diff,hcast]
  have hedges (t : ℕ) (ht : t < 2*k) :
      localEdge w t = ((c : Fin k) * diff k t, (c : Fin k) * diff k (t+1)) := by
    unfold localEdge
    rw [hdiff t (by omega), show t+2 = t+1+1 by omega, hdiff (t+1) (by omega)]
  have hcounts (t : ℕ) (ht : t ≤ 2*k) :
      count w t = count (letter k c) t :=
    count_congr_lt _ _ _ (fun i hi => he i (by omega))
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [he 0 (by omega), he 1 (by omega)] using letter_first k hk c
  · intro t ht
    exact if_neg (by omega)
  · intro t u ht hu h
    rw [hedges t ht, hedges u hu] at h
    have e := scaled_key k hk c (a₁ := ⟨t,ht⟩) (a₂ := ⟨u,hu⟩) h
    exact congrArg Fin.val e
  · intro t ht
    simp only [edgeSum,hedges t ht,scaled_sums]
    split_ifs <;> simp
  · intro a
    rw [hcounts (2*k) (by omega)]
    exact count_full k hk c a
  · intro t ht
    simpa only [hcounts t ht] using chunk_balance k hk c t ht

theorem drain (k : ℕ) [NeZero k] (hk : 10 ≤ k)
    (C : Finset (Fin k)) (hC : ∀ c ∈ C, Eligible c) (n r : ℕ)
    (T : Track k C n r) :
    Nonempty (Track k ∅ (n+(2*k)*C.card) (r+2*C.card)) := by
  induction C using Finset.induction_on generalizing n r with
  | empty => simpa using Nonempty.intro T
  | @insert c C hn ih =>
    have hc := hC c (Finset.mem_insert_self c C)
    have hC' (a : Fin k) (ha : a ∈ C) := hC a (Finset.mem_insert_of_mem ha)
    obtain ⟨u,hu⟩ := hc.1
    let B : Chunk k c := hu ▸ makeChunk k (by omega) u
    have U := appendTrack T B hc hn hC'
    have ans := ih hC' _ _ U
    convert ans using 2 <;> simp [Finset.card_insert_of_notMem hn, Nat.mul_add] <;> omega

end OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.P_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k _ hk
  dsimp only
  intro C n r w hC hw
  obtain ⟨long,h0,h1,h2,h3,tail,distinct,omits,avoid,total,prefixBalance,touch⟩ := hw
  have hdiff t u (ht : t < n) (hu : u < n)
      (he : localEdge w t = localEdge w u) : t = u := distinct ht hu he
  have hb t (ht : t ≤ n) : Balance (count w t) := by
    intro z hz
    have h : z = 0 := Fin.ext hz
    subst z
    exact prefixBalance t ht
  have tt : Touch w n := by
    obtain ⟨t,ht,m,hm,hd',hh⟩ := touch
    exact ⟨t,ht,m,hm,hd', by
      intro a b
      exact hh a b⟩
  let T : Track k C n r := ⟨w,long,⟨h0,h1,h2,h3⟩,tail,hdiff,omits,avoid,total,hb,tt⟩
  obtain ⟨U⟩ := drain k hk C hC n r T
  refine ⟨U.word,U.long,U.head.1,U.head.2.1,U.head.2.2.1,U.head.2.2.2,U.tail,
    ?_,U.omits,U.avoid,U.total,?_,?_⟩
  · intro t ht u hu he
    exact U.distinct t u ht hu he
  · intro t ht
    exact U.prefixBalance t ht 0 rfl
  · obtain ⟨t,ht,m,hm,hd',hh⟩ := U.touch
    exact ⟨t,ht,m,hm,hd',by
      intro a b
      exact hh a b⟩
