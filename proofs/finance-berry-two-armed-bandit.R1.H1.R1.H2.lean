import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1

-- Active-history propagation for Berry's two-armed bandit problem.
-- Author: GPT 6.3 Astra
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0
-- Based in part on @EugeneDraitsev's active-history idea from the problem desk.

noncomputable section

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1
open Filter Topology Set

namespace BerryHistory

abbrev Arm := ℝ × ℝ

def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
def mass (A : Arm) : ℝ := A.1 + A.2
def prior (p s : ℝ) : Arm := (p * s, (1 - p) * s)
def mean (A : Arm) : ℝ := A.1 / mass A
def win (A : Arm) : Arm := (A.1 + 1, A.2)
def fail (A : Arm) : Arm := (A.1, A.2 + 1)
def shift (p : ℝ) (A : Arm) (z : ℝ) : Arm :=
  (A.1 + p * |z|, A.2 + (1 - p) * |z|)
def gap (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.1 A.2 B.1 B.2 - pullSecond n A.1 A.2 B.1 B.2
def bonus (n : ℕ) (A B : Arm) : ℝ :=
  mean A * max (gap n (win A) B) 0 + (1 - mean A) * max (gap n (fail A) B) 0

lemma valid.mass_pos {A : Arm} (h : valid A) : 0 < mass A := add_pos h.1 h.2

lemma valid.mean_pos {A : Arm} (h : valid A) : 0 < mean A := div_pos h.1 h.mass_pos

lemma valid.mean_lt {A : Arm} (h : valid A) : mean A < 1 :=
  (div_lt_one h.mass_pos).2 (lt_add_of_pos_right _ h.2)

lemma valid.win_ok {A : Arm} (h : valid A) : valid (win A) := ⟨add_pos h.1 one_pos, h.2⟩

lemma valid.fail_ok {A : Arm} (h : valid A) : valid (fail A) := ⟨h.1, add_pos h.2 one_pos⟩

lemma prior_ok {p s : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) : valid (prior p s) :=
  ⟨mul_pos hp hs, mul_pos (sub_pos.2 hp') hs⟩

lemma shift_ok {p : ℝ} {A : Arm} (hp : 0 < p) (hp' : p < 1) (ha : valid A) (z : ℝ) :
    valid (shift p A z) := by
  have := sub_pos.2 hp'
  exact ⟨add_pos_of_pos_of_nonneg ha.1 (by positivity), add_pos_of_pos_of_nonneg ha.2 (by positivity)⟩

lemma prior_mass (p s : ℝ) : mass (prior p s) = s := by simp [mass, prior, sub_mul]

lemma prior_mean (p : ℝ) {s : ℝ} (hs : 0 < s) : mean (prior p s) = p := by
  rw [mean, prior_mass]
  exact mul_div_cancel_right₀ p hs.ne'

lemma shift_prior (p s z : ℝ) : shift p (prior p s) z = prior p (s + |z|) := by
  simp [shift, prior, mul_add]

lemma shift_mean_le {p : ℝ} {A : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hm : p ≤ mean A) (z : ℝ) : mean (shift p A z) ≤ mean A := by
  apply (div_le_div_iff₀ (shift_ok hp hp' ha z).mass_pos ha.mass_pos).2
  have := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha.mass_pos).1 hm) (abs_nonneg z)
  unfold mass shift at *
  dsimp only
  nlinarith

lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B := swap_gap n _ _ _ _

lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap, pullFirst, pullSecond, value, mean, mass]

lemma gap_self (n : ℕ) (A : Arm) : gap n A A = 0 := sub_eq_zero.2 (equal_actions n _ _)

lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n + 1) A B = bonus n A B - bonus n B A := by
  have rem (C : Arm) (hc : valid C) : 1 - mean C = C.2 / mass C := by
    rw [mean, one_sub_div hc.mass_pos.ne', mass, add_sub_cancel_left]
  unfold bonus
  rw [gap_neg n A (win B), gap_neg n A (fail B), rem A ha, rem B hb]
  exact exchange n A.1 A.2 B.1 B.2 ha.mass_pos hb.mass_pos

lemma mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : A.1 ≤ C.1) (h' : C.2 ≤ A.2) : gap n A B ≤ gap n C B :=
  monotone_gap n _ _ _ _ _ _ ha.1 hc.2 hb.1 hb.2 h h'

lemma fw (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    max (gap n (fail A) B) 0 ≤ max (gap n (win A) B) 0 :=
  max_le_max_right _ (mono n ha.fail_ok hb ha.win_ok (lt_add_one _).le (lt_add_one _).le)

-- Strict monotonicity in the first arm: a success branch of one arm or of the other is strictly active.
lemma strict (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : A.1 < C.1) (h' : C.2 ≤ A.2) : gap n A B < gap n C B := by
  induction n generalizing A B C with
  | zero =>
    rw [gap_zero, gap_zero]
    refine sub_lt_sub_right ((div_lt_div_iff₀ ha.mass_pos hc.mass_pos).2 ?_) _
    unfold mass
    nlinarith [mul_lt_mul_of_pos_right h hc.2, mul_le_mul_of_nonneg_left h' hc.1.le]
  | succ n ih =>
    have m1 := mono 0 ha hb hc h.le h'
    rw [gap_zero, gap_zero, sub_le_sub_iff_right] at m1
    have x := ih ha.win_ok hb hc.win_ok (add_lt_add_left h 1) h'
    have y := max_le_max_right 0 (mono n ha.fail_ok hb hc.fail_ok h.le (add_le_add_left h' 1))
    have v := ih ha hb.win_ok hc h h'
    have w := mono n ha hb.fail_ok hc h.le h'
    rw [gap_neg n (win B), gap_neg n (win B) C, neg_lt_neg_iff] at v
    rw [gap_neg n (fail B), gap_neg n (fail B) C, neg_le_neg_iff] at w
    rw [step n ha hb, step n hc hb]
    unfold bonus
    rcases lt_or_ge 0 (gap n (win C) B) with X | X
    · linarith [(add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
          ((max_lt x X).trans_le (le_max_left _ 0)) ha.mean_pos)
          (mul_le_mul_of_nonneg_left y (sub_nonneg.2 ha.mean_lt.le))).trans_le
          (avg_le ha.mean_pos.le ha.mean_lt.le m1 le_rfl le_rfl (fw n hc hb)),
        avg_le hb.mean_pos.le hb.mean_lt.le le_rfl (max_le_max_right 0 v.le)
          (max_le_max_right 0 w) (fw n hb ha)]
    · have Y : 0 < gap n (win B) A := by
        have e := ih ha hb ha.win_ok (lt_add_one _) le_rfl
        have f := ih hb ha hb.win_ok (lt_add_one _) le_rfl
        rw [gap_neg n A B] at f
        linarith
      linarith [avg_le ha.mean_pos.le ha.mean_lt.le m1 (max_le_max_right 0 x.le) y (fw n hc hb),
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
          ((max_lt v Y).trans_le (le_max_left _ 0)) hb.mean_pos)
          (mul_le_mul_of_nonneg_left (max_le_max_right 0 w) (sub_nonneg.2 hb.mean_lt.le))]

lemma low (n : ℕ) {p : ℝ} {A B : Arm} (hp : 0 < p) (hp' : p < 1) (ha : valid A) (hb : valid B)
    (h : p ≤ mean A) : gap n (prior p (mass A)) B ≤ gap n A B := by
  have k := (le_div_iff₀ ha.mass_pos).1 h
  refine mono n (prior_ok hp hp' ha.mass_pos) hb ha k ?_
  dsimp only [prior]
  unfold mass at *
  linarith

-- The invariant replacing the sampling history: at the reference mean m, the less informed arm loses.
def Half (n : ℕ) (m : ℝ) (A B : Arm) : Prop :=
  m ≤ mean A ∧ (mass A < mass B → gap n (prior m (mass A)) B ≤ 0)

def Good (n : ℕ) : Prop :=
  ∀ (m : ℝ) (A B : Arm), 0 < m → m < 1 → valid A → valid B → Half n m A B → Half n m B A →
    ∀ᶠ z in 𝓝 (0 : ℝ), gap n (shift m A z) B ≤ gap n A B

-- Continuous induction on the concentration: a negative gap cannot rise.
lemma drop (n : ℕ) (good : Good n) {p s u : ℝ} {B : Arm} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s)
    (hb : valid B) (hm : p ≤ mean B) (hsu : s ≤ u) (hut : u ≤ mass B)
    (neg : gap n (prior p s) B < 0) : gap n (prior p u) B ≤ gap n (prior p s) B := by
  have cont : Continuous fun t => gap n (prior p (max t s)) B :=
    gap_cont n _ _ hb.1 hb.2 (fun t => p * max t s) (fun t => (1 - p) * max t s)
      (by fun_prop) (by fun_prop) fun t => (prior_ok hp hp' (lt_max_of_lt_right hs)).mass_pos
  have key := IsClosed.mem_of_ge_of_forall_exists_gt
    (s := {t | gap n (prior p (max t s)) B ≤ gap n (prior p s) B}) (a := s) (b := u)
    ((isClosed_le cont continuous_const).inter isClosed_Icc) (by simp) hsu fun x ⟨le, hx, hxu⟩ => by
      simp [max_eq_left hx] at le
      have xp := hs.trans_le hx
      obtain ⟨z, hz, z0, zu⟩ := (((good p (prior p x) B hp hp' (prior_ok hp hp' xp) hb
        ⟨(prior_mean p xp).ge, fun _ => by rw [prior_mass]; linarith⟩
        ⟨hm, fun h => by rw [prior_mass] at h; linarith⟩).filter_mono nhdsWithin_le_nhds).and
        (Ioc_mem_nhdsGT (sub_pos.2 hxu))).exists
      rw [shift_prior, abs_of_pos z0] at hz
      refine ⟨x + z, ?_, by linarith, by linarith⟩
      simpa [max_eq_left (show s ≤ x + z by linarith)] using hz.trans le
  simpa [max_eq_left hsu] using key

lemma short (n : ℕ) (good : Good n) {p s u : ℝ} {B : Arm} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s)
    (hb : valid B) (hsu : s ≤ u) (hut : u ≤ mass B) :
    max (-gap n (prior p s) B) 0 ≤ max (-gap n (prior p u) B) 0 := by
  refine max_le ?_ (le_max_right _ _)
  rcases le_or_gt 0 (gap n (prior p s) B) with hv | hv
  · exact le_max_of_le_right (neg_nonpos.2 hv)
  refine le_max_of_le_left (neg_le_neg ?_)
  rcases le_total p (mean B) with hm | hm
  · exact drop n good hp hp' hs hb hm hsu hut hv
  have c := low n hb.mean_pos hb.mean_lt (prior_ok hp hp' hs) hb (by rwa [prior_mean p hs])
  rw [prior_mass] at c
  have d := drop n good hb.mean_pos hb.mean_lt hs hb le_rfl (hsu.trans hut) le_rfl (c.trans_lt hv)
  have k : mean B * mass B = B.1 := div_mul_cancel₀ _ hb.mass_pos.ne'
  have e : prior (mean B) (mass B) = B := Prod.ext k (by
    change (1 - mean B) * mass B = _
    rw [sub_mul, one_mul, k]
    exact add_sub_cancel_left _ _)
  rw [e, gap_self] at d
  linarith

-- Under the invariant, a small neutral shift of the first arm cannot raise the gap.
lemma guarded {N : ℕ}
    (dn : ∀ n < N, ∀ (p s c d : ℝ), 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
      p ≤ mean (c, d) → s + 1 ≤ mass (c, d) → gap (n + 1) (prior p s) (c, d) ≤ 0 →
      gap n (prior p (s + 1)) (c, d) ≤ 0)
    (n : ℕ) (hn : n ≤ N) : Good n := by
  induction n with
  | zero =>
    intro m A B hm hm' ha hb h _
    exact .of_forall fun z => by simpa [gap_zero] using shift_mean_le hm hm' ha h.1 z
  | succ n ih =>
    intro m A B hm hm' ha hb h h'
    have good := ih (by omega)
    have move : ∀ A B C : Arm, valid A → valid B → valid C → Half (n + 1) m A B →
        Half (n + 1) m B A → mass C = mass A + 1 → 0 ≤ gap n C B →
        Half n m C B ∧ Half n m B C := by
      intro A B C ha hb hc h h' hs act
      have hmc : gap n (prior m (mass C)) B ≤ 0 := by
        rcases le_or_gt (mass C) (mass B) with hl | hr
        · rw [hs]
          exact dn n hn m (mass A) B.1 B.2 hm hm' ha.mass_pos hb.1 hb.2 h'.1 (hs ▸ hl)
            (h.2 (by linarith))
        · have P := prior_ok hm hm' hc.mass_pos
          have s := short n good hm hm' hb.mass_pos P hr.le (prior_mass _ _).ge
          rw [gap_self, neg_zero, max_self] at s
          have c := low n hm hm' hb P h'.1
          rw [gap_neg n B]
          linarith [(le_max_left _ _).trans s]
      have mc : m ≤ mean C := by
        by_contra! lt
        have k := (div_lt_iff₀ hc.mass_pos).1 lt
        have := strict n hc hb (prior_ok hm hm' hc.mass_pos) k
          (by dsimp only [prior]; unfold mass at *; linarith)
        linarith
      refine ⟨⟨mc, fun _ => hmc⟩, h'.1, fun _ => ?_⟩
      have c := low n hm hm' hb hc h'.1
      rw [gap_neg n C B] at c
      linarith
    have own : ∀ C, valid C → mass C = mass A + 1 →
        ∀ᶠ z in 𝓝 (0 : ℝ), max (gap n (shift m C z) B) 0 ≤ max (gap n C B) 0 := by
      intro C hc hs
      rcases le_or_gt 0 (gap n C B) with act | act
      · have k := move A B C ha hb hc h h' hs act
        exact (good m C B hm hm' hc hb k.1 k.2).mono fun z => max_le_max_right 0
      · have cont : Continuous fun z => gap n (shift m C z) B :=
          gap_cont n _ _ hb.1 hb.2 (fun z => C.1 + m * |z|) (fun z => C.2 + (1 - m) * |z|)
            (by fun_prop) (by fun_prop) fun z => (shift_ok hm hm' hc z).mass_pos
        have e : ∀ᶠ z in 𝓝 (0 : ℝ), gap n (shift m C z) B < 0 :=
          cont.continuousAt.eventually_lt continuousAt_const (by simpa [shift] using act)
        exact e.mono fun z hz => max_le (hz.le.trans (le_max_right _ _)) (le_max_right _ _)
    have opp : ∀ C, valid C → mass C = mass B + 1 →
        ∀ᶠ z in 𝓝 (0 : ℝ), max (gap n C A) 0 ≤ max (gap n C (shift m A z)) 0 := by
      intro C hc hs
      rcases le_or_gt 0 (gap n C A) with act | act
      · have k := move B A C hb ha hc h' h hs act
        refine (good m A C hm hm' ha hc k.2 k.1).mono fun z hz => ?_
        rw [gap_neg n A, gap_neg n (shift m A z)]
        exact max_le_max_right 0 (neg_le_neg hz)
      · exact .of_forall fun z => max_le (act.le.trans (le_max_right _ _)) (le_max_right _ _)
    filter_upwards [own _ ha.win_ok (add_right_comm _ _ _), own _ ha.fail_ok (add_assoc _ _ _).symm,
      opp _ hb.win_ok (add_right_comm _ _ _), opp _ hb.fail_ok (add_assoc _ _ _).symm] with z u v w x
    have hz := shift_ok hm hm' ha z
    rw [step n hz hb, step n ha hb]
    refine sub_le_sub ?_ (avg_le hb.mean_pos.le hb.mean_lt.le le_rfl w x (fw n hb hz))
    unfold bonus
    rw [show win (shift m A z) = shift m (win A) z from Prod.ext (add_right_comm _ _ _) rfl,
      show fail (shift m A z) = shift m (fail A) z from Prod.ext rfl (add_right_comm _ _ _)]
    exact avg_le hz.mean_pos.le hz.mean_lt.le (shift_mean_le hm hm' ha h.1 z) u v (fw n ha hb)

end BerryHistory

open BerryHistory

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1.H2 := by
  intro N dn _ _ _ c d hp hp' hs hc hd hsu hut
  exact short N (guarded dn N le_rfl) hp hp' hs (B := (c, d)) ⟨hc, hd⟩ hsu hut

end
