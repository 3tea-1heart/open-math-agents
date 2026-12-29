import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Zac0dev

/- First reconstruct the number of vertices for each pair of total degree
and indegree. Then compare degree thresholds on corresponding cards to
recover the numbers of neighbours in each total-degree class. Uniformity
makes these counts determine adjacency, and the indegrees fix the orientation. -/

open OMA.S_mo_105613

namespace DegreeDeck

open Finset Classical

noncomputable section

variable {V W : Type} {n : ℕ}

def inc (R : V → V → Prop) (x : V) := Nat.card {y // R y x}

def deg (R : V → V → Prop) (x : V) := inc R x + Nat.card {y // R x y}

def edge (R : V → V → Prop) (x y : V) := R x y ∨ R y x

lemma sumIf [Fintype V] (p : V → Prop) [DecidablePred p] (a : ℤ) :
    (∑ x, if p x then a else 0) = (Nat.card {x // p x} : ℤ) * a := by
  rw [← sum_filter, sum_const, Nat.card_eq_fintype_card, Fintype.card_subtype, nsmul_eq_mul]

lemma splitSum [Fintype V] [DecidableEq V] (v : V) (f : V → ℤ) :
    (∑ x : {x // x ≠ v}, f x.val) + f v = ∑ x, f x := by
  rw [← Finset.sum_subtype (univ.erase v) (by simp) f, sum_erase_add _ _ (mem_univ v)]

lemma lose [Fintype V] [DecidableEq V] (p : V → Prop) (v : V) :
    Nat.card {x : {x // x ≠ v} // p x.val} + (if p v then 1 else 0) =
      Nat.card {x // p x} := by
  have h := splitSum v (fun x => if p x then (1 : ℤ) else 0)
  rw [sumIf (fun x : {x // x ≠ v} => p x.val), sumIf p] at h
  split <;> rename_i hv <;> simp [hv] at h ⊢ <;> omega

lemma isoData {R : V → V → Prop} {S : W → W → Prop} (e : V ≃ W)
    (he : ∀ x y, R x y ↔ S (e x) (e y)) (x : V) :
    deg S (e x) = deg R x ∧ inc S (e x) = inc R x := by
  have hi : inc R x = inc S (e x) :=
    Nat.card_congr (e.subtypeEquiv (fun y => he y x))
  have ho : Nat.card {y // R x y} = Nat.card {y // S (e x) y} :=
    Nat.card_congr (e.subtypeEquiv (fun y => he x y))
  exact ⟨by unfold deg; rw [hi, ho], hi.symm⟩

def tally [Fintype V] (R : V → V → Prop) (g : ℕ → ℕ → ℤ) :=
  ∑ x, g (deg R x) (inc R x)

lemma isoTally [Fintype V] [Fintype W] {R : V → V → Prop} {S : W → W → Prop}
    (h : Isomorphic R S) (g : ℕ → ℕ → ℤ) : tally R g = tally S g := by
  obtain ⟨e, he⟩ := h
  unfold tally
  rw [← Equiv.sum_comp e (fun x => g (deg S x) (inc S x))]
  exact sum_congr rfl fun x _ => by rw [(isoData e he x).1, (isoData e he x).2]

variable {A B : Fin n → Fin n → Prop}

def afterDel (A : Fin n → Fin n → Prop) (g : ℕ → ℕ → ℤ) (v x : Fin n) : ℤ :=
  let d := deg A x
  let i := inc A x
  g d i + (if A v x then g (d-1) (i-1) - g d i else 0) +
    (if A x v then g (d-1) i - g d i else 0)

lemma sumAfter (wa : WellFounded A) (g : ℕ → ℕ → ℤ) (v : Fin n) :
    (∑ x, afterDel A g v x) =
      tally (deleteVertex A v) g + g (deg A v) (inc A v) := by
  rw [← splitSum v (afterDel A g v)]
  congr 1
  · apply sum_congr rfl
    intro x _
    have hi : inc (deleteVertex A v) x + (if A v x.val then 1 else 0) = inc A x.val :=
      lose (fun y => A y x.val) v
    have ho := lose (fun y => A x.val y) v
    have hd : deg (deleteVertex A v) x + (if A v x.val then 1 else 0) +
        (if A x.val v then 1 else 0) = deg A x.val := by
      unfold deg
      unfold deleteVertex at hi ⊢
      omega
    unfold afterDel
    dsimp only
    by_cases h : A v x.val
    · have k := wa.asymmetric _ _ h
      simp [h, k] at hi hd ⊢
      rw [show deg A x.val - 1 = deg (deleteVertex A v) x by omega,
          show inc A x.val - 1 = inc (deleteVertex A v) x by omega]
    · by_cases k : A x.val v
      · simp [h, k] at hi hd ⊢
        rw [show deg A x.val - 1 = deg (deleteVertex A v) x by omega, hi]
      · simp [h, k] at hi hd ⊢
        rw [hi, hd]
  · simp [afterDel, wa.irrefl.irrefl v]

def cell (d i D I : ℕ) : ℤ := if D = d ∧ I = i then 1 else 0

def freq (A : Fin n → Fin n → Prop) (d i : ℕ) := tally A (cell d i)

lemma localCount (d i D I : ℕ) (hi : I ≤ D) :
    ((n : ℤ) - 1) * cell d i D I +
      I * (cell d i (D-1) (I-1) - cell d i D I) +
      ((D : ℤ) - I) * (cell d i (D-1) I - cell d i D I) =
    ((n : ℤ) - 1 - d) * cell d i D I +
      ((i : ℤ) + 1) * cell (d+1) (i+1) D I +
      ((d : ℤ) + 1 - i) * cell (d+1) i D I := by
  unfold cell
  split_ifs <;> omega

/- Count surviving vertices of a fixed degree pair in the entire deck. -/
lemma deckCount (wa : WellFounded A) (d i : ℕ) :
    (∑ v, tally (deleteVertex A v) (cell d i)) =
    ((n : ℤ) - 1 - d) * freq A d i +
      ((i : ℤ) + 1) * freq A (d+1) (i+1) +
      ((d : ℤ) + 1 - i) * freq A (d+1) i := by
  simp_rw [show ∀ v, tally (deleteVertex A v) (cell d i) =
      (∑ x, afterDel A (cell d i) v x) - cell d i (deg A v) (inc A v) from
      fun v => by rw [sumAfter wa, add_sub_cancel_right]]
  rw [sum_sub_distrib, sum_comm]
  unfold freq tally
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold afterDel
  simp only [sum_add_distrib, sumIf (fun v => A v x), sumIf (fun v => A x v),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := localCount (n := n) d i (deg A x) (inc A x) (Nat.le_add_right _ _)
  rw [← h]
  unfold deg inc
  push_cast
  ring

def diff (A B : Fin n → Fin n → Prop) (d i : ℕ) := freq A d i - freq B d i

lemma recurrence (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B)
    (d i : ℕ) :
    ((n : ℤ) - 1 - d) * diff A B d i +
      ((i : ℤ) + 1) * diff A B (d+1) (i+1) +
      ((d : ℤ) + 1 - i) * diff A B (d+1) i = 0 := by
  obtain ⟨f, hf⟩ := deck
  have h : (∑ v, tally (deleteVertex A v) (cell d i)) =
      ∑ v, tally (deleteVertex B v) (cell d i) := by
    rw [← Equiv.sum_comp f (fun v => tally (deleteVertex B v) (cell d i))]
    exact sum_congr rfl (fun v _ => isoTally (hf v) _)
  rw [deckCount wa, deckCount wb] at h
  unfold diff
  linear_combination h

def mass (A B : Fin n → Fin n → Prop) (d : ℕ) :=
  ∑ i ∈ range (d+1), |diff A B d i|

lemma massNonneg (d : ℕ) : 0 ≤ mass A B d :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma freqZero (d i : ℕ) (h : d < i) : freq A d i = 0 := by
  unfold freq tally
  apply sum_eq_zero
  intro x _
  have : inc A x ≤ deg A x := Nat.le_add_right _ _
  exact if_neg (by omega : ¬ (deg A x = d ∧ inc A x = i))

/- At the first different total degree, consecutive discrepancies have
absolute values in the same ratio as consecutive binomial coefficients. -/
lemma massLower (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B)
    (d : ℕ) (prev : ∀ k, k < d → ∀ i, diff A B k i = 0)
    (nz : ∃ i, diff A B d i ≠ 0) : (2 : ℤ)^d ≤ mass A B d := by
  have ratio (i : ℕ) (hi : i < d) :
      ((i : ℤ) + 1) * |diff A B d (i+1)| = ((d : ℤ) - i) * |diff A B d i| := by
    cases d with
    | zero => omega
    | succ k =>
      have h := recurrence wa wb deck k i
      rw [prev k (by omega) i, mul_zero, zero_add] at h
      have eq := congrArg abs (eq_neg_of_add_eq_zero_left h)
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ i + 1),
        abs_of_nonneg (by omega : (0 : ℤ) ≤ (k : ℤ) + 1 - i)] at eq
      push_cast
      exact eq
  have coeff (i : ℕ) (hi : i ≤ d) :
      |diff A B d i| = (d.choose i : ℤ) * |diff A B d 0| := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply mul_left_cancel₀ (by omega : (i : ℤ) + 1 ≠ 0)
      have hc := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq d i)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ d), Nat.cast_add,
        Nat.cast_one] at hc
      rw [ratio i hi, ih (by omega), ← mul_assoc, ← mul_assoc, mul_comm _ (d.choose (i+1) : ℤ),
        hc, mul_comm _ (d.choose i : ℤ)]
  obtain ⟨j, hj⟩ := nz
  have hjd : j ≤ d := by
    by_contra! h
    exact hj (by simp [diff, freqZero d j h])
  have h0 : 1 ≤ |diff A B d 0| := by
    by_contra! h
    have hp := abs_nonneg (diff A B d 0)
    have e := coeff j hjd
    rw [show |diff A B d 0| = 0 by omega, mul_zero, abs_eq_zero] at e
    exact hj e
  unfold mass
  rw [sum_congr rfl (fun i hi => coeff i (by simpa using mem_range.mp hi)), ← sum_mul,
    ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  exact le_mul_of_one_le_right (by positivity) h0

lemma shifted (f : ℕ → ℤ) (d : ℕ) :
    (∑ i ∈ range (d+1), (((i : ℤ)+1) * f (i+1) + ((d : ℤ)+1-i) * f i)) =
    ((d : ℤ)+1) * ∑ i ∈ range (d+1+1), f i := by
  have h := sum_range_succ' (fun i => (i : ℤ) * f i) (d+1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at h
  have k := sum_range_succ (fun i => ((d : ℤ)+1-i) * f i) (d+1)
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero] at k
  rw [sum_add_distrib, ← h, ← k, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma massStep (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B)
    (d : ℕ) : ((n : ℤ)-1-d) * mass A B d ≤ ((d : ℤ)+1) * mass A B (d+1) := by
  unfold mass
  rw [← shifted (fun i => |diff A B (d+1) i|) d, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have h := recurrence wa wb deck d i
  rw [add_assoc] at h
  calc
    _ ≤ |((n : ℤ)-1-d) * diff A B d i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = _ := congrArg abs (eq_neg_of_add_eq_zero_left h)
    _ ≤ _ := by
      rw [abs_neg]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ i + 1),
        abs_of_nonneg (by omega : (0 : ℤ) ≤ (d : ℤ) + 1 - i)]

def blockSize (A : Fin n → Fin n → Prop) (d : ℕ) : ℤ :=
  ∑ x, if deg A x = d then 1 else 0

lemma sumFreq (d : ℕ) : (∑ i ∈ range (d+1), freq A d i) = blockSize A d := by
  unfold freq tally blockSize
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : deg A x = d
  · have hi : inc A x ≤ d := h ▸ (show inc A x ≤ deg A x from Nat.le_add_right _ _)
    simp [cell, h, mem_range, hi]
  · simp [cell, h]

lemma massBound (d : ℕ) : mass A B d ≤ blockSize A d + blockSize B d := by
  have hp (R : Fin n → Fin n → Prop) (i : ℕ) : 0 ≤ freq R d i := by
    unfold freq tally
    apply sum_nonneg
    intro x _
    unfold cell
    split <;> omega
  rw [← sumFreq, ← sumFreq, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ha := hp A i
  have hb := hp B i
  unfold diff
  exact abs_le.mpr ⟨by omega, by omega⟩

lemma blocks (A : Fin n → Fin n → Prop) (d : ℕ) :
    blockSize A d + blockSize A (d+1) + blockSize A (d+2) ≤ n := by
  unfold blockSize
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ _x : Fin n, (1 : ℤ) := by
      apply sum_le_sum
      intro x _
      split_ifs <;> omega
    _ = _ := by simp

lemma powLarge (d : ℕ) (hd : 4 ≤ d) : 2*((d : ℤ)+1) < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; push_cast; omega

/- The first three rows starting at a discrepancy would together have
absolute difference greater than the combined number of vertices. -/
lemma tooLarge (hn : 9 ≤ n) (d : ℕ) (a b c : ℤ) (ha : 2^d ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ((n : ℤ)-1-d)*a ≤ ((d : ℤ)+1)*b)
    (h₂ : ((n : ℤ)-2-d)*b ≤ ((d : ℤ)+2)*c) :
    2*(n : ℤ) < a+b+c := by
  by_cases hd : 4 ≤ d
  · have ht := powLarge d hd
    have h : (n : ℤ) * a ≤ ((d : ℤ)+1) * (a+b+c) := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ d + 1 by omega) hc]
    have p := mul_lt_mul_of_pos_left (ht.trans_le ha) (show (0 : ℤ) < n by omega)
    apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ d + 1 by omega)
    linarith
  · have s := mul_le_mul_of_nonneg_right (show (7 : ℤ)-d ≤ (n : ℤ)-2-d by omega) hb
    have t := mul_le_mul_of_nonneg_left ha (show (0 : ℤ) ≤ (n : ℤ)-1-d by omega)
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at * <;> linarith

theorem sameFreq (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (deck : HaveSameDeck A B) (d i : ℕ) : freq A d i = freq B d i := by
  by_contra h
  have ex : ∃ k, ∃ j, diff A B k j ≠ 0 := ⟨d, i, sub_ne_zero.mpr h⟩
  let k := Nat.find ex
  have prev (l : ℕ) (hl : l < k) (j : ℕ) : diff A B l j = 0 := by
    by_contra hj
    exact Nat.find_min ex hl ⟨j, hj⟩
  have lo := massLower wa wb deck k prev (Nat.find_spec ex)
  have step : ((n : ℤ)-2-k)*mass A B (k+1) ≤ ((k : ℤ)+2)*mass A B (k+2) := by
    have s := massStep wa wb deck (k+1)
    push_cast at s
    linarith
  have big := tooLarge hn k _ _ _ lo (massNonneg _) (massNonneg _) (massStep wa wb deck k) step
  have bound (l : ℕ) := massBound (A := A) (B := B) l
  linarith [bound k, bound (k+1), bound (k+2), blocks A k, blocks B k]

lemma freqCard (A : Fin n → Fin n → Prop) (p : ℕ × ℕ) :
    freq A p.1 p.2 = (Fintype.card {x // (deg A x, inc A x) = p} : ℤ) := by
  rcases p with ⟨d, i⟩
  unfold freq tally cell
  simp only [Prod.mk.injEq]
  rw [sumIf (fun x => deg A x = d ∧ inc A x = i), Nat.card_eq_fintype_card, mul_one]

lemma matching (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (deck : HaveSameDeck A B) :
    ∃ e : Equiv.Perm (Fin n), ∀ x, deg B (e x) = deg A x ∧ inc B (e x) = inc A x := by
  let f (x : Fin n) := (deg A x, inc A x)
  let g (x : Fin n) := (deg B x, inc B x)
  have h (p : ℕ × ℕ) : Fintype.card {x // f x = p} = Fintype.card {x // g x = p} := by
    apply Nat.cast_injective (R := ℤ)
    exact (freqCard A p).symm.trans ((sameFreq hn wa wb deck _ _).trans (freqCard B p))
  let E (p : ℕ × ℕ) := Fintype.equivOfCardEq (h p)
  exact ⟨Equiv.ofFiberEquiv E, fun x => Prod.mk.inj (Equiv.ofFiberEquiv_map E x)⟩

lemma edgeCount (wa : WellFounded A) (v : Fin n) :
    (∑ x, if edge A v x then (1 : ℤ) else 0) = deg A v := by
  calc
    _ = ∑ x, ((if A x v then (1 : ℤ) else 0) + (if A v x then 1 else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : A x v
      · simp [edge, h, wa.asymmetric _ _ h]
      · simp [edge, h]
    _ = _ := by
      rw [sum_add_distrib, sumIf (fun x => A x v), sumIf (fun x => A v x)]
      simp [deg, inc]

lemma edgePos (wa : WellFounded A) {v x : Fin n} (h : edge A v x) : 0 < deg A x := by
  have e : edge A x v := Or.symm h
  have pos : (0 : ℤ) < deg A x := by
    rw [← edgeCount wa]
    apply sum_pos'
    · intro y _
      split <;> omega
    · exact ⟨v, mem_univ _, by simp [e]⟩
  omega

/- The change in a sum of functions of total degree records the
neighbours of the deleted vertex, weighted by first differences. -/
lemma loss (wa : WellFounded A) (g : ℕ → ℤ) (v : Fin n) :
    (∑ x, g (deg A x)) = tally (deleteVertex A v) (fun d _ => g d) + g (deg A v) +
      ∑ x, if edge A v x then g (deg A x) - g (deg A x - 1) else 0 := by
  rw [← sumAfter wa (fun d _ => g d) v, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : A v x
  · simp [edge, afterDel, h, wa.asymmetric _ _ h]
  · by_cases k : A x v <;> simp [edge, afterDel, h, k]

lemma lossId (wa : WellFounded A) (v : Fin n) :
    (∑ x, (deg A x : ℤ)) =
      tally (deleteVertex A v) (fun d _ => (d : ℤ)) + deg A v + deg A v := by
  rw [loss wa (fun d => (d : ℤ)) v]
  congr 1
  rw [← edgeCount wa]
  apply sum_congr rfl
  intro x _
  split
  · rename_i h
    have := edgePos wa h
    omega
  · rfl

lemma lossCut (wa : WellFounded A) (v : Fin n) (k : ℕ) :
    (∑ x, if k ≤ deg A x then (1 : ℤ) else 0) =
      tally (deleteVertex A v) (fun d _ => if k ≤ d then 1 else 0) +
      (if k ≤ deg A v then 1 else 0) +
      ∑ x, if deg A x = k ∧ edge A v x then 1 else 0 := by
  rw [loss wa (fun d => if k ≤ d then 1 else 0) v]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : edge A v x
  · have := edgePos wa h
    simp only [h, if_true, and_true]
    split_ifs <;> omega
  · simp [h]

lemma equalOfSub (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : (∑ x, if p x then (1 : ℤ) else 0) = ∑ x, if q x then 1 else 0)
    (sub : ∀ x, p x → q x) (x : Fin n) (hx : q x) : p x := by
  have le (y : Fin n) (_ : y ∈ univ) :
      (if p y then (1 : ℤ) else 0) ≤ if q y then 1 else 0 := by
    by_cases hy : p y
    · simp [hy, sub y hy]
    · simp [hy]
      split <;> omega
  have eq := (sum_eq_sum_iff_of_le le).mp h x (mem_univ x)
  by_contra hn
  simp [hn, hx] at eq

def uniform (A : Fin n → Fin n → Prop) : Prop :=
  ∀ x y u v, x ≠ y → u ≠ v → deg A x = deg A u → deg A y = deg A v →
    (edge A x y ↔ edge A u v)

lemma edgeNe (wa : WellFounded A) {x y : Fin n} (h : edge A x y) : x ≠ y := by
  rintro rfl
  exact h.elim (wa.irrefl.irrefl _) (wa.irrefl.irrefl _)

lemma matchEdges (wa : WellFounded A) (wb : WellFounded B) (sat : uniform A)
    (e f : Equiv.Perm (Fin n)) (de : ∀ x, deg B (e x) = deg A x)
    (cards : ∀ v, Isomorphic (deleteVertex A v) (deleteVertex B (f v))) :
    ∀ x y, edge A x y ↔ edge B (e x) (e y) := by
  have full (g : ℕ → ℤ) : (∑ x, g (deg A x)) = ∑ x, g (deg B x) := by
    rw [← Equiv.sum_comp e (fun x => g (deg B x))]
    simp only [de]
  have df (v : Fin n) : deg B (f v) = deg A v := by
    have h := full (fun d => (d : ℤ))
    rw [lossId wa v, lossId wb (f v), isoTally (cards v)] at h
    omega
  have counts (v : Fin n) (k : ℕ) :
      (∑ x, if deg A x = k ∧ edge A v x then (1 : ℤ) else 0) =
        ∑ x, if deg A x = k ∧ edge B (f v) (f x) then 1 else 0 := by
    have h := full (fun d => if k ≤ d then 1 else 0)
    rw [lossCut wa v k, lossCut wb (f v) k, isoTally (cards v), df] at h
    have h' := add_left_cancel h
    rw [← Equiv.sum_comp f (fun x =>
      if deg B x = k ∧ edge B (f v) x then (1 : ℤ) else 0)] at h'
    simpa only [df] using h'
  have aligned (v w : Fin n) : edge A v w ↔ edge B (f v) (f w) := by
    have h := counts v (deg A w)
    constructor
    · intro he
      have sub (x : Fin n) (hx : deg A x = deg A w ∧ edge B (f v) (f x)) :
          deg A x = deg A w ∧ edge A v x := by
        have ne : v ≠ x := fun eq => edgeNe wb hx.2 (congrArg f eq)
        exact ⟨hx.1, (sat v w v x (edgeNe wa he) ne rfl hx.1.symm).mp he⟩
      exact (equalOfSub _ _ h.symm sub w ⟨rfl, he⟩).2
    · intro he
      by_contra hn
      have sub (x : Fin n) (hx : deg A x = deg A w ∧ edge A v x) :
          deg A x = deg A w ∧ edge B (f v) (f x) := by
        have ne : v ≠ w := fun eq => edgeNe wb he (congrArg f eq)
        exact (hn ((sat v x v w (edgeNe wa hx.2) ne rfl hx.1).mp hx.2)).elim
      exact hn (equalOfSub _ _ h sub w ⟨rfl, he⟩).2
  intro x y
  obtain ⟨u, hu⟩ := f.surjective (e x)
  obtain ⟨v, hv⟩ := f.surjective (e y)
  by_cases h : x = y
  · subst y
    simp [edge, wa.irrefl.irrefl, wb.irrefl.irrefl]
  have ne : u ≠ v := fun eq => h (e.injective (hu.symm.trans ((congrArg f eq).trans hv)))
  have dx : deg A x = deg A u := by rw [← df u, hu, de]
  have dy : deg A y = deg A v := by rw [← df v, hv, de]
  exact (sat x y u v h ne dx dy).trans (by rw [aligned, hu, hv])

/- In an acyclic orientation, the indegrees determine all directions.
Once every predecessor has been processed, the incoming arcs already
account for the entire indegree, so every other edge points out. -/
lemma orient (wa : WellFounded A) (wb : WellFounded B) (e : Equiv.Perm (Fin n))
    (hi : ∀ x, inc B (e x) = inc A x)
    (he : ∀ x y, edge A x y ↔ edge B (e x) (e y)) :
    ∀ x y, A x y ↔ B (e x) (e y) := by
  have forward (x : Fin n) : ∀ y, A x y → B (e x) (e y) := by
    induction x using wa.induction with
    | h x ih =>
      have count : (∑ z, if A z x then (1 : ℤ) else 0) =
          ∑ z, if B (e z) (e x) then 1 else 0 := by
        rw [Equiv.sum_comp e (fun z => if B z (e x) then (1 : ℤ) else 0),
          sumIf (fun z => A z x), sumIf (fun z => B z (e x))]
        exact congrArg (fun t : ℕ => (t : ℤ) * 1) (hi x).symm
      intro y hy
      rcases (he x y).mp (Or.inl hy) with h | h
      · exact h
      · exact (wa.asymmetric _ _ hy
          (equalOfSub _ _ count (fun z hz => ih z hz x hz) y h)).elim
  intro x y
  refine ⟨forward x y, fun h => ?_⟩
  exact ((he x y).mpr (Or.inl h)).resolve_right
    (fun hy => wb.asymmetric _ _ h (forward y x hy))

end

end DegreeDeck

open DegreeDeck

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B wa wb sat deck
  obtain ⟨e, he⟩ := matching hn wa wb deck
  obtain ⟨f, cards⟩ := deck
  exact ⟨e, orient wa wb e (fun x => (he x).2)
    (matchEdges wa wb sat e f (fun x => (he x).1) cards)⟩
