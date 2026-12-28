import OMAStatements.S_sync_aperiodic_strong_n_1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Short words with two or three outputs
-- Credit: @winsid96

For Volkov's question B2 (https://arxiv.org/abs/2508.15655), a word of length s
with at most two outputs suffices when 4s < n. With at most three outputs
it suffices when 16s < n. In the latter case leave the smallest fiber, then
use the ban on nontrivial cycles to bound the cost of merging the remaining two points.

The two open cases concern an intermediate three-point image with constrained
fiber sizes, and automata retaining at least four points through 4s < n.
The path and iteration lemmas below are from @Qwert-ly's R1.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2

open OMA.S_sync_aperiodic_strong_n_1
open Finset

/-- An intermediate three-point image. Two fibers must be small, but together
they must also be large enough to obstruct a short reset. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (v : List (Fin k)), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 16 * u.length →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    (let a := (univ.filter fun x => act δ u x = p).card
     let b := (univ.filter fun x => act δ u x = q).card
     a ≤ b ∧ b ≤ 3 * u.length ∧ n ≤ 4 * u.length + 3 * a + b) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- No three points cover the image of any word in the short range. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L90-L95 (via LTS Wiki)
theorem act_append {n k : ℕ} (δ : Aut n k)
    (u v : List (Fin k)) (q : Fin n) :
    act δ (u ++ v) q =
      act δ v
        (act δ u q) := by
  simp [act]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L130-L138 (via LTS Wiki)
theorem iterate_stable_add {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (j : ℕ) : f^[s + j] = f^[s] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : f^[s + (j + 1)] = f^[s + 1 + j] := by
      rw [show s + (j + 1) = s + 1 + j by omega]
    rw [h1, Function.iterate_add, ← hs, ← Function.iterate_add]
    exact ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L140-L143 (via LTS Wiki)
theorem iterate_stable_ge {α : Type} {f : α → α} {s t : ℕ}
    (hs : f^[s] = f^[s + 1]) (ht : s ≤ t) : f^[t] = f^[s] := by
  rw [show t = s + (t - s) by omega]
  exact iterate_stable_add hs (t - s)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L145-L149 (via LTS Wiki)
theorem iterate_fixed {α : Type} {f : α → α} {s : ℕ}
    (hs : f^[s] = f^[s + 1]) (x : α) : f (f^[s] x) = f^[s] x := by
  have h := congrFun hs x
  rw [Function.iterate_succ_apply'] at h
  exact h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L164-L184 (via LTS Wiki)
theorem aperiodic_no_cycle {α : Type} {f : α → α} {s i j : ℕ} {x : α}
    (hs : f^[s] = f^[s + 1]) (hij : i < j) (heq : f^[i] x = f^[j] x) :
    f^[i] x = f^[s] x := by
  let d : ℕ := j - i
  have hd : 0 < d := by omega
  have hper : ∀ t : ℕ, f^[i + t * d] x = f^[i] x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : i + (t + 1) * d = d + (i + t * d) := by
        calc i + (t + 1) * d = i + (t * d + d) := by rw [Nat.add_mul, Nat.one_mul]
          _ = d + (i + t * d) := by omega
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply]
      rw [show d + i = j by omega]
      exact heq.symm
  have hge : s ≤ i + s * d := by
    have : s ≤ s * d := Nat.le_mul_of_pos_right s hd
    omega
  rw [← hper s]
  exact congrFun (iterate_stable_ge hs hge) x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L253-L302 (via LTS Wiki)
theorem shortest_path_to_set {n k : ℕ}
    {δ : Aut n k}
    (hstrong : Strong δ)
    (x : Fin n) (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ v : List (Fin k),
      act δ v x ∈ T ∧
      (∀ u : List (Fin k), act δ u x ∈ T →
        v.length ≤ u.length) ∧
      (∀ i : ℕ, i < v.length →
        act δ (v.take i) x ∉ T) ∧
      (∀ i j : ℕ, i < v.length → j < v.length →
        act δ (v.take i) x =
          act δ (v.take j) x → i = j) := by
  classical
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨w0, hw0⟩ := hstrong x t0
  have hex : ∃ l : ℕ, ∃ u : List (Fin k), u.length = l ∧
      act δ u x ∈ T :=
    ⟨w0.length, w0, rfl, hw0.symm ▸ ht0⟩
  let L : ℕ := Nat.find hex
  obtain ⟨v, hvlen, hvT⟩ := Nat.find_spec hex
  have hmin : ∀ u : List (Fin k), act δ u x ∈ T →
      v.length ≤ u.length := by
    intro u hu
    rw [hvlen]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  refine ⟨v, hvT, hmin, ?_, ?_⟩
  · intro i hi hmem
    have hle := hmin (v.take i) hmem
    rw [List.length_take] at hle
    omega
  · intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · let v' := v.take i ++ v.drop j
      have hv'T : act δ v' x ∈ T := by
        rw [act_append, heq, ← act_append, List.take_append_drop]
        exact hvT
      have hle := hmin v' hv'T
      have hlen : v'.length = i + (v.length - j) := by
        simp [v', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hi)]
      omega
    · let v' := v.take j ++ v.drop i
      have hv'T : act δ v' x ∈ T := by
        rw [act_append, ← heq, ← act_append, List.take_append_drop]
        exact hvT
      have hle := hmin v' hv'T
      have hlen : v'.length = j + (v.length - i) := by
        simp [v', List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hj)]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/reductions/sync-aperiodic-strong-n-1.R1.lean#L304-L322 (via LTS Wiki)
theorem shortest_path_len_le {n k : ℕ}
    {δ : Aut n k}
    (hstrong : Strong δ)
    (x : Fin n) (T : Finset (Fin n)) (hT : T.Nonempty) :
    ∃ v : List (Fin k), v.length ≤ n - T.card ∧
      act δ v x ∈ T := by
  classical
  obtain ⟨v, hvT, _, hnotT, hinj⟩ := shortest_path_to_set hstrong x T hT
  refine ⟨v, ?_, hvT⟩
  let g : Fin v.length → {q : Fin n // q ∈ Finset.univ \ T} := fun i =>
    ⟨act δ (v.take i.1) x,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT i.1 i.2⟩⟩
  have hginj : Function.Injective g := by
    intro i j hij
    exact Fin.ext (hinj i.1 j.1 i.2 j.2 (congrArg Subtype.val hij))
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

variable {n k : ℕ} {δ : Aut n k}

lemma no_swap (ha : Aperiodic δ) (v : List (Fin k)) (x y : Fin n)
    (h : act δ v x = y) (g : act δ v y = x) : x = y := by
  obtain ⟨m, hm⟩ := ha v
  have hc : (act δ v)^[0] x = (act δ v)^[2] x := by
    change x = act δ v (act δ v x)
    rw [h, g]
  have e : x = (act δ v)^[m] x := aperiodic_no_cycle hm (by decide) hc
  have t := iterate_fixed hm x
  rw [← e, h] at t
  exact t.symm

lemma no_triangle (ha : Aperiodic δ) (v : List (Fin k)) (x y z : Fin n)
    (h : act δ v x = y) (g : act δ v y = z) (j : act δ v z = x) : x = y := by
  obtain ⟨m, hm⟩ := ha v
  have hc : (act δ v)^[0] x = (act δ v)^[3] x := by
    change x = act δ v (act δ v (act δ v x))
    rw [h, g, j]
  have e : x = (act δ v)^[m] x := aperiodic_no_cycle hm (by decide) hc
  have t := iterate_fixed hm x
  rw [← e, h] at t
  exact t.symm

/-- Start at p and take a shortest route out of its fiber. The intermediate
points are distinct and all lie inside that fiber. -/
lemma exit_fiber (hs : Strong δ) (u : List (Fin k)) (p : Fin n)
    (hne : ∃ z, act δ u z ≠ p) :
    ∃ v : List (Fin k), v.length ≤ (univ.filter fun x => act δ u x = p).card ∧
      act δ (v ++ u) p ≠ p := by
  let A := univ.filter fun x => act δ u x = p
  obtain ⟨z, hz⟩ := hne
  have ht : (univ \ A).Nonempty := ⟨z, by simp [A, hz]⟩
  obtain ⟨v, hv, hv'⟩ := shortest_path_len_le hs p _ ht
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at hv
  refine ⟨v, by change v.length ≤ A.card; omega, ?_⟩
  rw [act_append]
  simpa [A] using hv'

lemma add_fibers (f : Fin n → Fin n) {p q : Fin n} (hpq : p ≠ q) :
    (univ.filter fun x => f x = p).card + (univ.filter fun x => f x = q).card =
      (univ.filter fun x => f x = p ∨ f x = q).card := by
  have hd : Disjoint (univ.filter fun x => f x = p) (univ.filter fun x => f x = q) := by
    rw [disjoint_left]
    intro x hx hy
    exact hpq ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← card_union_of_disjoint hd, filter_or]

/-- If u has only two possible outputs then an exit from either fiber
synchronizes after one more copy of u. Swapping the two outputs is impossible. -/
theorem pair_cost (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (p q : Fin n) (h : ∀ x, act δ u x = p ∨ act δ u x = q) :
    ∃ w : List (Fin k), w.length ≤ 2 * u.length +
      (univ.filter fun x => act δ u x = p).card ∧ Reset δ w := by
  by_cases h0 : ∀ x, act δ u x = p
  · exact ⟨u, by omega, p, h0⟩
  obtain ⟨v, hv, hp⟩ := exit_fiber hs u p (not_forall.mp h0)
  let f := v ++ u
  have hh (x) : act δ f x = p ∨ act δ f x = q := by
    rw [show f = v ++ u from rfl, act_append]
    exact h _
  have h1 : act δ f p = q := (hh p).resolve_left hp
  have h2 : act δ f q = q := by
    rcases hh q with e | e
    · exact (hp (h1.trans (no_swap ha f p q h1 e).symm)).elim
    · exact e
  refine ⟨u ++ f, by simp only [f, List.length_append]; omega, q, ?_⟩
  intro x
  rw [act_append]
  rcases h x with hx | hx
  · rwa [hx]
  · rwa [hx]

theorem pair_short (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (hu : 4 * u.length < n)
    (p q : Fin n) (h : ∀ x, act δ u x = p ∨ act δ u x = q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  by_cases hpq : p = q
  · subst q
    exact ⟨u, by omega, p, fun x => (h x).elim id id⟩
  have hc := add_fibers (act δ u) hpq
  have he : (univ.filter fun x => act δ u x = p ∨ act δ u x = q) = univ := by
    ext x
    simp [h x]
  rw [he, card_univ, Fintype.card_fin] at hc
  obtain ⟨w, hw, hr⟩ := pair_cost hs ha u p q h
  obtain ⟨v, hv, ht⟩ := pair_cost hs ha u q p (fun x => (h x).symm)
  by_cases hw' : w.length < n
  · exact ⟨w, by omega, hr⟩
  · exact ⟨v, by omega, ht⟩

/-- On three points, moving p to q leaves just two possibilities. -/
lemma first_exit (ha : Aperiodic δ) (f : List (Fin k)) (p q r : Fin n)
    (hpq : p ≠ q) (hqr : q ≠ r) (h : act δ f p = q)
    (hc : ∀ x, act δ f x = p ∨ act δ f x = q ∨ act δ f x = r) :
    (act δ f q = q ∧ act δ f r = r) ∨
    (act δ f (act δ f p) = act δ f (act δ f q) ∧
     act δ f (act δ f p) = act δ f (act δ f r)) := by
  have hq := hc q
  have hr := hc r
  have e1 := no_swap ha f p q h
  have e2 := no_swap ha f q r
  have e3 := no_triangle ha f p q r h
  grind

/-- If f collapses p onto q and fixes q and r, an exit from r via g
synchronizes the triple in one of the two possible orders. -/
lemma second_exit (ha : Aperiodic δ) (f g : List (Fin k)) (p q r : Fin n)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : act δ f p = q) (h2 : act δ f q = q) (h3 : act δ f r = r)
    (hg : act δ g r ≠ r) (hc : ∀ x, act δ g x = p ∨ act δ g x = q ∨ act δ g x = r) :
    act δ g q = act δ g r ∨
    (act δ f (act δ g p) = q ∧ act δ f (act δ g q) = q ∧ act δ f (act δ g r) = q) := by
  have ep := hc p
  have eq := hc q
  have er := hc r
  have e1 := no_swap ha g p r
  have e2 := no_swap ha g q r
  have e3 := no_swap ha (g ++ f) q r
  have e4 := no_triangle ha g p r q
  simp only [act_append] at e3
  grind

lemma reset_triple (u v : List (Fin k)) (p q r : Fin n)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (hq : act δ v p = act δ v q) (hr : act δ v p = act δ v r) :
    Reset δ (u ++ v) := by
  refine ⟨act δ v p, fun x => ?_⟩
  rw [act_append]
  rcases h x with e | e | e
  · rw [e]
  · rw [e, hq]
  · rw [e, hr]

/-- Bounds on the sizes a,b of the first two fibers when no short reset exists.
Here p has a smallest fiber and f sends p to q. -/
lemma ordered_bounds (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u f : List (Fin k)) (p q r : Fin n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (hf : ∀ x, act δ f x = p ∨ act δ f x = q ∨ act δ f x = r)
    (hne : ∃ x, act δ u x ≠ r)
    (hm : act δ f p = q)
    (hmin : (univ.filter fun x => act δ u x = p).card ≤
      (univ.filter fun x => act δ u x = q).card)
    (hmin' : (univ.filter fun x => act δ u x = p).card ≤
      (univ.filter fun x => act δ u x = r).card)
    (hlen : f.length ≤ (univ.filter fun x => act δ u x = p).card + u.length) :
    let a := (univ.filter fun x => act δ u x = p).card
    let b := (univ.filter fun x => act δ u x = q).card
    b ≤ 3 * u.length ∧ n ≤ 4 * u.length + 3 * a + b := by
  let A := univ.filter fun x => act δ u x = p
  let B := univ.filter fun x => act δ u x = q
  let C := univ.filter fun x => act δ u x = r
  change A.card ≤ B.card at hmin
  change A.card ≤ C.card at hmin'
  change f.length ≤ A.card + u.length at hlen
  change B.card ≤ 3 * u.length ∧ n ≤ 4 * u.length + 3 * A.card + B.card
  have hab : A.card + B.card = (univ.filter fun x => act δ u x = p ∨ act δ u x = q).card :=
    add_fibers _ hpq
  have hsum : A.card + B.card + C.card ≤ n := by
    rw [hab]
    have hd : Disjoint (univ.filter fun x => act δ u x = p ∨ act δ u x = q) C := by
      rw [disjoint_left]
      intro x hx hy
      have e : act δ u x = r := (mem_filter.mp hy).2
      rcases (mem_filter.mp hx).2 with j | j
      · exact hpr (j.symm.trans e)
      · exact hqr (j.symm.trans e)
    rw [← card_union_of_disjoint hd]
    exact (card_le_univ _).trans (by simp)
  rcases first_exit ha f p q r hpq hqr hm hf with ⟨hq, hr⟩ | ⟨eq, er⟩
  · -- The two-output estimate applied to u f uses only the first two fibers.
    have ht : ∀ x, act δ (u ++ f) x = q ∨ act δ (u ++ f) x = r := by
      intro x
      rw [act_append]
      rcases h x with e | e | e
      · left; rw [e, hm]
      · left; rw [e, hq]
      · right; rw [e, hr]
    obtain ⟨w, hw, hw'⟩ := pair_cost hs ha (u ++ f) q r ht
    have hcard : (univ.filter fun x => act δ (u ++ f) x = q).card ≤ A.card + B.card := by
      rw [hab]
      apply card_le_card
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have e := (mem_filter.mp hx).2
      rw [act_append] at e
      rcases h x with j | j | j
      · exact Or.inl j
      · exact Or.inr j
      · rw [j, hr] at e
        exact (hqr e.symm).elim
    have hwmin := bad w hw'
    rw [List.length_append] at hw
    have lower : n ≤ 4 * u.length + 3 * A.card + B.card := by omega
    -- Exiting the third fiber costs only one further bridge.
    obtain ⟨v, hv, hex⟩ := exit_fiber hs u r hne
    change v.length ≤ C.card at hv
    let g := v ++ u
    have hg : ∀ x, act δ g x = p ∨ act δ g x = q ∨ act δ g x = r := by
      intro x
      simp only [g, act_append]
      exact h _
    have bound : n ≤ u.length + f.length + g.length := by
      rcases second_exit ha f g p q r hpr hqr hm hq hr hex hg with e | ⟨e1, e2, e3⟩
      · have he := reset_triple u (f ++ g) p q r h (by simp only [act_append, hm, hq])
          (by simp only [act_append, hm, hr, e])
        have hle := bad _ he
        simp only [List.length_append] at hle
        omega
      · have he := reset_triple u (g ++ f) p q r h (by simp only [act_append, e1, e2])
          (by simp only [act_append, e1, e3])
        have hle := bad _ he
        simp only [List.length_append] at hle
        omega
    simp only [g, List.length_append] at bound
    exact ⟨by omega, lower⟩
  · have he := reset_triple u (f ++ f) p q r h (by simpa only [act_append] using eq)
      (by simpa only [act_append] using er)
    have hle := bad _ he
    simp only [List.length_append] at hle
    constructor <;> omega

/-- Reorder the three outputs so the first fiber is a smallest one. -/
lemma choose_smallest (u : List (Fin k)) (p q r : Fin n)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) :
    ∃ a b c, (∀ x, act δ u x = a ∨ act δ u x = b ∨ act δ u x = c) ∧
      (univ.filter fun x => act δ u x = a).card ≤ (univ.filter fun x => act δ u x = b).card ∧
      (univ.filter fun x => act δ u x = a).card ≤ (univ.filter fun x => act δ u x = c).card := by
  let m := fun y => (univ.filter fun x => act δ u x = y).card
  have cmp : (m p ≤ m q ∧ m p ≤ m r) ∨ (m q ≤ m p ∧ m q ≤ m r) ∨
      (m r ≤ m p ∧ m r ≤ m q) := by omega
  rcases cmp with hp | hq | hr
  · exact ⟨p, q, r, h, hp⟩
  · exact ⟨q, p, r, fun x => by have := h x; tauto, hq⟩
  · exact ⟨r, p, q, fun x => by have := h x; tauto, hr⟩

/-- In a counterexample every three-point cover in the short range can be
ordered as in H1. In particular n ≤ 16 times the length of the word. -/
theorem triple_obstruction (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (hu : 4 * u.length < n)
    (P Q R : Fin n) (H : ∀ x, act δ u x = P ∨ act δ u x = Q ∨ act δ u x = R) :
    ∃ p q r, (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) ∧
      (let a := (univ.filter fun x => act δ u x = p).card
       let b := (univ.filter fun x => act δ u x = q).card
       a ≤ b ∧ b ≤ 3 * u.length ∧ n ≤ 4 * u.length + 3 * a + b) := by
  have two (x y) (e : ∀ z, act δ u z = x ∨ act δ u z = y) : False := by
    obtain ⟨w, hw, hr⟩ := pair_short hs ha u hu x y e
    have := bad w hr
    omega
  have nonconst (x : Fin n) : ∃ z, act δ u z ≠ x := by
    by_contra! e
    exact two x x (fun z => Or.inl (e z))
  obtain ⟨p, q, r, h, hq, hr⟩ := choose_smallest u P Q R H
  have hpq : p ≠ q := by
    intro e
    apply two p r
    intro z
    have := h z
    grind
  have hpr : p ≠ r := by
    intro e
    apply two p q
    intro z
    have := h z
    grind
  have hqr : q ≠ r := by
    intro e
    apply two p q
    intro z
    have := h z
    grind
  obtain ⟨v, hv, hex⟩ := exit_fiber hs u p (nonconst p)
  let f := v ++ u
  have hf (x) : act δ f x = p ∨ act δ f x = q ∨ act δ f x = r := by
    simp only [f, act_append]
    exact h _
  have hlen : f.length ≤ (univ.filter fun x => act δ u x = p).card + u.length := by
    simp only [f, List.length_append]
    omega
  rcases (hf p).resolve_left hex with e | e
  · exact ⟨p, q, r, h, hq, ordered_bounds hs ha bad u f p q r hpq hpr hqr h hf
      (nonconst r) e hq hr hlen⟩
  · have h' (x) : act δ u x = p ∨ act δ u x = r ∨ act δ u x = q :=
      (h x).imp_right Or.symm
    have hf' (x) : act δ f x = p ∨ act δ f x = r ∨ act δ f x = q :=
      (hf x).imp_right Or.symm
    exact ⟨p, r, q, h', hr, ordered_bounds hs ha bad u f p r q hpr hpq hqr.symm h' hf'
      (nonconst q) e hr hq hlen⟩

theorem triple_short (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (hu : 16 * u.length < n)
    (p q r : Fin n) (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  by_contra hn
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! e
    exact hn ⟨w, by omega, hw⟩
  obtain ⟨a, b, c, _, hab, hb, hl⟩ := triple_obstruction hs ha bad u (by omega) p q r h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_sync_aperiodic_strong_n_1.main := by
  intro h1 h2 n k δ hn hs ha
  by_contra hbad
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! e
    exact hbad ⟨w, by omega, hw⟩
  apply hbad
  apply h2 n k δ hn hs ha
  intro u hu p q r
  by_contra! h
  have cover (x) : act δ u x = p ∨ act δ u x = q ∨ act δ u x = r := by
    have := h x
    tauto
  obtain ⟨a, b, c, habc, bounds⟩ := triple_obstruction hs ha bad u hu p q r cover
  have low : n ≤ 16 * u.length := by
    by_contra! e
    exact hbad (triple_short hs ha u e p q r cover)
  apply hbad
  refine h1 n k δ hn hs ha ?_ u a b c hu low habc bounds
  intro v hv x y
  by_contra! he
  apply hbad
  apply pair_short hs ha v hv x y
  intro z
  have := he z
  tauto

end OMA.R_sync_aperiodic_strong_n_1_R2
