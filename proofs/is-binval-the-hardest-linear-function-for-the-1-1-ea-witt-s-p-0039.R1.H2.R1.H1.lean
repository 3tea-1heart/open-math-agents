-- Credit: @longvvy
import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1

namespace OMA.Penultimate

open Finset
open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039 (mutProb linear binVal)

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-!
We compare the two directions of a pair separately, writing x for the
BinVal winner and K for the mutation kernel. If the linear rule favors y
but y has fewer ones than x, restore all bits lost from x except the
highest one. The resulting z still loses to x under BinVal and has more
ones than x. Since z extends y, membership in an upper family is preserved.

Group these y by z, including z itself in its group F. Every flip from x
to z occurs on the way from x to every y in F. Thus
  K(x,y) K(z,z) = K(x,z) K(z,y).
At least one bit stays fixed from z to every y in F, and K(z,z) ≥ p.
Consequently ∑_{y ∈ F} K(x,y) ≤ r K(x,z) for r = (1-p)/p.
The reward satisfies V(z) ≥ r V(x), so the group has nonnegative gain.
-/

def ones (x : Word n) : Finset (Fin n) := univ.filter fun i => x i = true

def word (s : Finset (Fin n)) : Word n := fun i => decide (i ∈ s)

theorem mem_ones {x : Word n} {i : Fin n} : i ∈ ones x ↔ x i = true := by
  simp [ones]

theorem ones_word (s : Finset (Fin n)) : ones (word s) = s := by
  ext i
  simp [mem_ones, word]

theorem word_ones (x : Word n) : word (ones x) = x := by
  funext i
  simp [word, mem_ones]

theorem linear_ones (w : Fin n → ℝ) (x : Word n) :
    linear w x = ∑ i ∈ ones x, w i := by
  rw [ones, sum_filter]
  rfl

theorem linear_mono {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {x y : Word n} (h : ones x ⊆ ones y) : linear w x ≤ linear w y := by
  rw [linear_ones, linear_ones]
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ => (hw i).le

theorem linear_diff (w : Fin n → ℝ) (x y : Word n) :
    linear w x - linear w y =
      ∑ i ∈ ones x \ ones y, w i - ∑ i ∈ ones y \ ones x, w i := by
  rw [linear_ones, linear_ones, sum_sdiff_sub_sum_sdiff]

theorem powers_below (s : Finset (Fin n)) (k : Fin n) (h : ∀ i ∈ s, i < k) :
    ∑ i ∈ s, (2:ℝ)^i.val < 2^k.val := by
  have sub : s.image Fin.val ⊆ range k.val := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (h i hi)
  have le := sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => (2:ℝ)^i) (fun _ _ _ => by positivity)
  rw [sum_image Fin.val_injective.injOn] at le
  refine le.trans_lt ?_
  linarith only [geom_sum_mul (2:ℝ) k.val]

theorem upper {A : Finset (Word n)}
    (ha : ∀ (x : Word n) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A)
    {x y : Word n} (hx : x ∈ A) (h : ones x ⊆ ones y) : y ∈ A := by
  suffices aux : ∀ s : Finset (Fin n), ones x ⊆ s → word s ∈ A by
    simpa only [word_ones] using aux (ones y) h
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases he : ones x = s
    · rw [← he, word_ones]
      exact hx
    obtain ⟨i, hi, hsub⟩ := ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
    have step : (fun k => if k = i then false else word s k) = word (s.erase i) := by
      funext k
      by_cases hk : k = i <;> simp [word, hk]
    apply ha _ i (by simp [word, hi])
    rw [step]
    exact ih _ (erase_ssubset hi) hsub

theorem leading_loss {x y : Word n} (hb : binVal y ≤ binVal x)
    (hl : (ones x \ ones y).Nonempty) :
    ∃ k ∈ ones x \ ones y, ∀ i ∈ ones y \ ones x, i < k := by
  let L := ones x \ ones y
  let k := L.max' hl
  refine ⟨k, max'_mem _ _, ?_⟩
  intro i hi
  by_contra! hki
  have below (j) (hj : j ∈ L) : j < i := by
    have hji : j ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ (mem_sdiff.mp hj).1)
    exact lt_of_le_of_ne ((le_max' _ j hj).trans hki) hji
  have hpow := (powers_below L i below).trans_le
    (single_le_sum (f := fun j : Fin n => (2:ℝ)^j.val) (fun _ _ => by positivity) hi)
  have diff := sub_nonneg.mpr hb
  unfold binVal at diff
  rw [linear_diff, sub_nonneg] at diff
  exact hpow.not_ge diff

theorem two_gains {L G : Finset (Fin n)} {k : Fin n} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hs : Monotone w)
    (hk : k ∈ L) (hi : ∀ i ∈ G, i < k)
    (hle : ∑ i ∈ L, w i ≤ ∑ i ∈ G, w i) (hcard : G.card < L.card) :
    2 ≤ G.card := by
  have hk' := single_le_sum (f := w) (fun i _ => (hw i).le) hk
  have pos : 0 < G.card := by
    apply card_pos.mpr
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp, sum_empty] at hle
    exact (hw k).not_ge (hk'.trans hle)
  have rest : (L.erase k).Nonempty := by
    rw [← card_pos, card_erase_of_mem hk]
    omega
  have more : w k < ∑ i ∈ L, w i := by
    rw [← add_sum_erase L w hk]
    exact lt_add_of_pos_right _ (sum_pos (fun i _ => hw i) rest)
  have bound := sum_le_card_nsmul G w (w k) fun i h => hs (hi i h).le
  by_contra! h
  rw [show G.card = 1 by omega, one_smul] at bound
  exact more.not_ge (hle.trans bound)

/-- Keep the highest loss k and all the gains. Restoring every lower loss
    gives a point above y with strictly more ones than x. All mutations
    needed to reach this point from x also occur on the way to y. -/
theorem complete {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hs : Monotone w)
    {x y : Word n} (hb : binVal y ≤ binVal x) (hwxy : linear w x ≤ linear w y)
    (hcard : (ones y).card < (ones x).card) :
    ∃ z : Word n, ones y ⊆ ones z ∧ binVal z < binVal x ∧
      (ones x).card < (ones z).card ∧ ∀ i, x i ≠ z i → y i = z i := by
  let L := ones x \ ones y
  let G := ones y \ ones x
  have hsize : G.card < L.card := card_sdiff_lt_card_sdiff_iff.mpr hcard
  obtain ⟨k, hk, low⟩ := leading_loss hb (card_pos.mp (by change 0 < L.card; omega))
  obtain ⟨hkx, hky⟩ := mem_sdiff.mp hk
  have hle := sub_nonpos.mpr hwxy
  rw [linear_diff, sub_nonpos] at hle
  have hg : 2 ≤ G.card := two_gains hw hs hk low hle hsize
  let z := word ((ones x ∪ ones y).erase k)
  have hz : ones z = (ones x ∪ ones y).erase k := ones_word _
  have lost : ones x \ ones z = {k} := by
    rw [hz]
    ext i
    by_cases hi : i = k <;> simp [hi, hkx]
    tauto
  have gained : ones z \ ones x = G := by
    rw [hz]
    ext i
    by_cases hi : i = k <;> simp [G, hi, hkx]
    tauto
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    intro i hi
    exact mem_erase.mpr ⟨fun e => hky (e ▸ hi), mem_union_right _ hi⟩
  · apply sub_pos.mp
    unfold binVal
    rw [linear_diff, lost, gained, sum_singleton, sub_pos]
    exact powers_below G k low
  · rw [← card_sdiff_lt_card_sdiff_iff, lost, gained, card_singleton]
    exact hg
  · intro i h
    by_cases hi : i = k
    · subst i
      have hkz : k ∉ ones z := by simp [hz]
      rw [mem_ones] at hky hkz
      rw [Bool.eq_false_of_not_eq_true hky, Bool.eq_false_of_not_eq_true hkz]
    have hzi : z i = true ↔ x i = true ∨ y i = true := by
      rw [← mem_ones, hz, mem_erase, mem_union, mem_ones, mem_ones]
      simp [hi]
    cases hx : x i <;> cases hy : y i <;> cases hz' : z i <;>
      simp [hx, hy, hz'] at h hzi ⊢

/- The rate enters through the odds ratio and a bound on the probability
   of leaving every bit unchanged. -/

structure Valid (n : ℕ) (p r : ℝ) : Prop where
  pos : 0 < p
  le_one : p ≤ 1
  odds : p * r = 1 - p
  ratio : 1 ≤ r
  stay : p ≤ (1 - p)^n

theorem standard_rate (hn : 4 ≤ n) : Valid n (1 / (n:ℝ)) ((n:ℝ) - 1) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  let p := 1 / (n:ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn'
  have hpn : p * (n:ℝ) = 1 := by unfold p; field_simp
  refine ⟨hp, show p ≤ 1 by linarith, ?_, by linarith, ?_⟩
  · change p * ((n:ℝ) - 1) = 1 - p
    rw [mul_sub, hpn, mul_one]
  · have h2 : 2 * p ≤ (1 - p)^(n-2) := by
      have h := one_add_mul_le_pow (a := -p) (by linarith) (n-2)
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, ← sub_eq_add_neg] at h
      linarith only [h, hpn]
    have hsq : 1 ≤ 2 * (1 - p)^2 := by nlinarith
    calc
      p ≤ 2 * p * (1 - p)^2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]
      _ ≤ (1 - p)^(n-2) * (1 - p)^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (1 - p)^n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

variable {p r : ℝ}

theorem mut_nonneg (h : Valid n p r) (x y : Word n) : 0 ≤ mutProb p x y := by
  refine prod_nonneg fun i _ => ?_
  split
  · exact sub_nonneg.mpr h.le_one
  · exact h.pos.le

theorem mut_symm (p : ℝ) (x y : Word n) : mutProb p x y = mutProb p y x := by
  unfold mutProb
  exact prod_congr rfl fun i _ => by cases x i <;> cases y i <;> rfl

def reward (p : ℝ) (x : Word n) : ℝ :=
  if x = (fun _ => true) then 1 else mutProb p x (fun _ => true)

theorem reward_nonneg (h : Valid n p r) (x : Word n) : 0 ≤ reward p x := by
  unfold reward
  split
  · exact zero_le_one
  · exact mut_nonneg h _ _

theorem raw_reward (h : Valid n p r) (x : Word n) :
    mutProb p x (fun _ => true) = p^n * r^(ones x).card := by
  have eq (i : Fin n) :
      (if x i = true then 1 - p else p) = p * (if x i = true then r else 1) := by
    split <;> simp [h.odds]
  unfold mutProb
  simp_rw [eq]
  rw [prod_mul_distrib, ← prod_filter]
  simp [ones]

theorem reward_compare (h : Valid n p r) {x y : Word n} {m : ℕ}
    (hc : (ones x).card + m ≤ (ones y).card) :
    r^m * reward p x ≤ reward p y := by
  by_cases hx : x = (fun _ => true)
  · have hsub : ones y ⊆ ones x := by simp [hx, ones]
    have hsize := card_le_card hsub
    have eq := eq_of_subset_of_card_le hsub (by omega)
    have he : y = x := by simpa only [word_ones] using congrArg word eq
    rw [he, show m = 0 by omega, pow_zero, one_mul]
  have hh : mutProb p y (fun _ => true) ≤ reward p y := by
    unfold reward
    split
    · have hp := h.pos
      have hq := h.le_one
      apply prod_le_one <;> intro i _ <;> split <;> linarith
    · exact le_rfl
  refine le_trans ?_ hh
  rw [reward, if_neg hx, raw_reward h, raw_reward h, mul_left_comm, ← pow_add,
    Nat.add_comm m]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.ratio hc) (pow_nonneg h.pos.le _)

theorem reward_mono (h : Valid n p r) {x y : Word n}
    (hc : (ones x).card ≤ (ones y).card) : reward p x ≤ reward p y := by
  simpa only [pow_zero, one_mul] using reward_compare h (x := x) (y := y) (m := 0) hc

/-- The mutation mass of any collection with one prescribed unflipped bit
    is at most the probability that this bit stays put. -/
theorem fixed_bit_mass (h : Valid n p r) (z : Word n) (k : Fin n) (F : Finset (Word n))
    (hF : ∀ y ∈ F, y k = z k) :
    ∑ y ∈ F, mutProb p z y ≤ 1 - p := by
  let g (i : Fin n) (b : Bool) :=
    if i = k ∧ z i ≠ b then (0:ℝ) else if z i = b then 1 - p else p
  have term (y) (hy : y ∈ F) : mutProb p z y = ∏ i, g i (y i) := by
    refine prod_congr rfl fun i _ => ?_
    have hne : ¬ (i = k ∧ z i ≠ y i) := by
      rintro ⟨rfl, ne⟩
      exact ne (hF y hy).symm
    exact (if_neg hne).symm
  have total (i) : ∑ b, g i b = if i = k then 1 - p else 1 := by
    unfold g
    cases z i <;> by_cases e : i = k <;> simp [e]
  calc
    _ = ∑ y ∈ F, ∏ i, g i (y i) := sum_congr rfl term
    _ ≤ ∑ y : Word n, ∏ i, g i (y i) := by
      apply sum_le_univ_sum_of_nonneg
      intro y
      apply prod_nonneg
      intro i _
      unfold g
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.mpr h.le_one
      · exact h.pos.le
    _ = 1 - p := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) g]
      simp only [total, prod_ite_eq', mem_univ, if_true]

/-- Every flip from x to z is required for all y in F. Multiplying by
    the diagonal kernel factors out the cost of these common flips. -/
theorem mass_bound (h : Valid n p r) {x z : Word n} (hne : x ≠ z)
    (F : Finset (Word n)) (hF : ∀ y ∈ F, ∀ i, x i ≠ z i → y i = z i) :
    ∑ y ∈ F, mutProb p x y ≤ mutProb p x z * r := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have diag : p ≤ mutProb p z z := by simpa [mutProb] using h.stay
  have cross (y) (hy : y ∈ F) :
      mutProb p x y * mutProb p z z = mutProb p x z * mutProb p z y := by
    unfold mutProb
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases e : x i = z i
    · rw [e, mul_comm]
    · rw [hF y hy i e]
  apply le_of_mul_le_mul_right _ h.pos
  calc
    _ ≤ (∑ y ∈ F, mutProb p x y) * mutProb p z z :=
      mul_le_mul_of_nonneg_left diag (sum_nonneg fun y _ => mut_nonneg h _ _)
    _ = mutProb p x z * ∑ y ∈ F, mutProb p z y := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl cross
    _ ≤ mutProb p x z * (1 - p) :=
      mul_le_mul_of_nonneg_left (fixed_bit_mass h z k F fun y hy => hF y hy k hk)
        (mut_nonneg h _ _)
    _ = mutProb p x z * r * p := by rw [← h.odds]; ring

def gain (p : ℝ) (x y : Word n) : ℝ :=
  mutProb p x y * (reward p y - reward p x)

/-- The single term K(x,z) V(z) bounds the sum of K(x,y) V(x)
    over the entire fiber. -/
theorem fiber_nonneg (h : Valid n p r) {x z : Word n}
    (hz : (ones x).card < (ones z).card) {F : Finset (Word n)} (hm : z ∈ F)
    (hF : ∀ y ∈ F, ∀ i, x i ≠ z i → y i = z i) :
    0 ≤ ∑ y ∈ F, gain p x y := by
  have hne : x ≠ z := by rintro rfl; exact lt_irrefl _ hz
  have bigger : r * reward p x ≤ reward p z := by
    simpa only [pow_one] using reward_compare h (x := x) (y := z) (m := 1) hz
  simp only [gain, mul_sub, sum_sub_distrib, ← sum_mul, sub_nonneg]
  calc
    _ ≤ mutProb p x z * r * reward p x :=
      mul_le_mul_of_nonneg_right (mass_bound h hne F hF) (reward_nonneg h x)
    _ ≤ mutProb p x z * reward p z := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left bigger (mut_nonneg h _ _)
    _ ≤ ∑ y ∈ F, mutProb p x y * reward p y :=
      single_le_sum (f := fun y => mutProb p x y * reward p y)
        (fun y _ => mul_nonneg (mut_nonneg h _ _) (reward_nonneg h _)) hm

/-- For a fixed BinVal winner x, S contains the opposite endpoints on
    which the two rules disagree in one specified direction. We need
    closure only for extensions that still lose to x under BinVal. -/
theorem row_nonneg (h : Valid n p r) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hs : Monotone w) (x : Word n) (S : Finset (Word n))
    (hb : ∀ y ∈ S, binVal y ≤ binVal x) (hl : ∀ y ∈ S, linear w x ≤ linear w y)
    (up : ∀ y ∈ S, ∀ z, ones y ⊆ ones z → binVal z < binVal x → z ∈ S) :
    0 ≤ ∑ y ∈ S, gain p x y := by
  have assign (y : Word n) : ∃ z : Word n,
      (∀ i, x i ≠ z i → y i = z i) ∧
      ((ones x).card ≤ (ones y).card → z = y) ∧
      (y ∈ S → (ones y).card < (ones x).card → z ∈ S ∧ (ones x).card < (ones z).card) := by
    by_cases bad : y ∈ S ∧ (ones y).card < (ones x).card
    · obtain ⟨z, sub, lt, more, fixed⟩ :=
        complete hw hs (hb y bad.1) (hl y bad.1) bad.2
      exact ⟨z, fixed, fun le => (bad.2.not_ge le).elim,
        fun _ _ => ⟨up y bad.1 z sub lt, more⟩⟩
    · exact ⟨y, fun _ _ => rfl, fun _ => rfl, fun hy lt => (bad ⟨hy, lt⟩).elim⟩
  choose f hf using assign
  rw [← sum_fiberwise S f]
  refine sum_nonneg fun z _ => ?_
  let F := S.filter fun y => f y = z
  by_cases bad : ∃ y ∈ F, (ones y).card < (ones x).card
  · obtain ⟨y, hy, hyx⟩ := bad
    obtain ⟨hys, he⟩ := mem_filter.mp hy
    have hz := (hf y).2.2 hys hyx
    rw [he] at hz
    have hm : z ∈ F := mem_filter.mpr ⟨hz.1, (hf z).2.1 hz.2.le⟩
    refine fiber_nonneg h hz.2 hm ?_
    intro u hu
    rw [← (mem_filter.mp hu).2]
    exact (hf u).1
  · push Not at bad
    exact sum_nonneg fun y hy => mul_nonneg (mut_nonneg h x y)
      (sub_nonneg.mpr (reward_mono h (bad y hy)))

/- When x wins under BinVal, selection from x can change on a weak
   linear comparison. Selection from y changes only on a strict one. -/

def forward (p : ℝ) (w : Fin n → ℝ) (A : Finset (Word n)) (x y : Word n) : ℝ :=
  if x ∈ A ∧ binVal y < binVal x ∧ linear w x ≤ linear w y then gain p x y else 0

def backward (p : ℝ) (w : Fin n → ℝ) (A : Finset (Word n)) (x y : Word n) : ℝ :=
  if y ∈ A ∧ binVal y ≤ binVal x ∧ linear w x < linear w y then gain p x y else 0

def payoff (p : ℝ) (f : Word n → ℝ) (x y : Word n) : ℝ :=
  mutProb p x y * (if f x ≤ f y then reward p y else reward p x)

theorem split_edge (p : ℝ) (w : Fin n → ℝ) (A : Finset (Word n)) (x y : Word n) :
    (if x ∈ A then payoff p (linear w) x y - payoff p binVal x y else 0) =
      forward p w A x y + backward p w A y x := by
  unfold forward backward gain payoff
  rw [mut_symm p y x]
  simp only [← not_le]
  by_cases ha : x ∈ A
  · by_cases hb : binVal x ≤ binVal y <;> by_cases hw : linear w x ≤ linear w y <;>
      simp [ha, hb, hw, mul_sub]
  · simp [ha]

theorem forward_nonneg (h : Valid n p r) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hs : Monotone w) (A : Finset (Word n)) (x : Word n) :
    0 ≤ ∑ y, forward p w A x y := by
  unfold forward
  rw [← sum_filter]
  refine row_nonneg h hw hs x _ ?_ ?_ ?_
  · exact fun y hy => (mem_filter.mp hy).2.2.1.le
  · exact fun y hy => (mem_filter.mp hy).2.2.2
  · intro y hy z sub lt
    obtain ⟨ha, _, le⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, ha, lt, le.trans (linear_mono hw sub)⟩

theorem backward_nonneg (h : Valid n p r) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hs : Monotone w) {A : Finset (Word n)}
    (ha : ∀ (x : Word n) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A)
    (x : Word n) : 0 ≤ ∑ y, backward p w A x y := by
  unfold backward
  rw [← sum_filter]
  refine row_nonneg h hw hs x _ ?_ ?_ ?_
  · exact fun y hy => (mem_filter.mp hy).2.2.1
  · exact fun y hy => (mem_filter.mp hy).2.2.2.le
  · intro y hy z sub lt
    obtain ⟨hyA, _, better⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, upper ha hyA sub, lt.le, better.trans_le (linear_mono hw sub)⟩

/-- The comparison holds for every upper family, including the full cube.
    No closure under transpositions is needed. -/
theorem comparison (h : Valid n p r) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hs : Monotone w) {A : Finset (Word n)}
    (ha : ∀ (x : Word n) (i : Fin n), x i = true →
      (fun k => if k = i then false else x k) ∈ A → x ∈ A) :
    (∑ x ∈ A, ∑ y, payoff p binVal x y) ≤
      ∑ x ∈ A, ∑ y, payoff p (linear w) x y := by
  have split_row (x : Word n) :
      (if x ∈ A then (∑ y, payoff p (linear w) x y) - ∑ y, payoff p binVal x y else 0) =
        (∑ y, forward p w A x y) + ∑ y, backward p w A y x := by
    rw [← sum_add_distrib]
    simp_rw [← split_edge]
    by_cases hx : x ∈ A <;> simp [hx, sum_sub_distrib]
  rw [← sub_nonneg, ← sum_sub_distrib, ← sum_ite_mem_eq A]
  simp_rw [split_row, sum_add_distrib]
  rw [sum_comm (f := fun x y => backward p w A y x)]
  exact add_nonneg (sum_nonneg fun x _ => forward_nonneg h hw hs A x)
    (sum_nonneg fun x _ => backward_nonneg h hw hs ha x)

end

end OMA.Penultimate

open OMA.Penultimate in
theorem OMA.solution : OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1_H2_R1.H1 := by
  intro n hn w hw hs A _ ha _
  exact comparison (standard_rate hn) hw hs ha
