import OMAStatements.S_oeis_a268947
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A268947 (OEIS Foundation, CC BY-SA 4.0).
-- Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @jleguina.
-- R. H. Hardin, Feb 16 2016. Conjectures from Colin Barker, Jan 17 2019.
--
-- Shortening of the existing proof. Once a repeat has been recorded, the
-- only relevant distinction is whether the current value may repeat next.
-- This gives a single recurrence for every alphabet with at least two letters.

namespace OMA.S_oeis_a268947

open PowerSeries Finset


/-- The relation between consecutive repeated values. -/
def R {n : ℕ} (p c : Fin (n + 1)) : Prop := c = p + 1

instance {n : ℕ} : DecidableRel (@R n) := fun p c => by unfold R; infer_instance

lemma reps_cons {m N : ℕ} (v : Fin N) (t : Fin (m + 1) → Fin N) :
    reps (Fin.cons v t : Fin (m + 2) → Fin N) = (if v = t 0 then [v] else []) ++ reps t := by
  unfold reps
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  have hf : ((fun i : Fin (m + 1) => if (Fin.cons v t : Fin (m + 2) → Fin N) i.castSucc =
      (Fin.cons v t : Fin (m + 2) → Fin N) i.succ then some ((Fin.cons v t : Fin (m + 2) → Fin N)
        i.castSucc) else none) ∘ Fin.succ) =
      fun i : Fin m => if t i.castSucc = t i.succ then some (t i.castSucc) else none := by
    funext i
    simp only [Function.comp_apply, ← Fin.succ_castSucc, Fin.cons_succ]
  rw [hf]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
  by_cases h : v = t 0 <;> simp [h]

/-- The arrays continuing from last value v with last repeated value r (none: no repeat yet). -/
def Vd {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin m → Fin (n + 1)) : Prop :=
  (r.toList ++ reps (Fin.cons v t : Fin (m + 1) → Fin (n + 1))).IsChain R

instance {m n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) :
    DecidablePred (@Vd m n r v) := fun t => by unfold Vd; infer_instance

lemma chain_opt {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (l : List (Fin (n + 1))) :
    (r.toList ++ v :: l).IsChain R ↔ (∀ p ∈ r, R p v) ∧ (v :: l).IsChain R := by
  rcases r with _ | p
  · simp
  · simp [List.isChain_cons_cons]

lemma Vd_zero {n : ℕ} (r : Option (Fin (n + 1))) (v : Fin (n + 1)) (t : Fin 0 → Fin (n + 1)) :
    Vd r v t := by
  rcases r with _ | p <;> simp [Vd, reps]

lemma Vd_cons {m n : ℕ} (r : Option (Fin (n + 1))) (v a : Fin (n + 1)) (s : Fin m → Fin (n + 1)) :
    Vd r v (Fin.cons a s : Fin (m + 1) → Fin (n + 1)) ↔
      if v = a then (∀ p ∈ r, R p v) ∧ Vd (some v) a s else Vd r a s := by
  unfold Vd
  rw [reps_cons, Fin.cons_zero]
  split_ifs with h
  · subst h
    rw [List.singleton_append, chain_opt]
    simp
  · rw [List.nil_append]

/-- G m v r: the valid continuations by m entries. -/
def G {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : ℕ :=
  ((univ : Finset (Fin m → Fin (n + 1))).filter (Vd r v)).card

lemma G_zero {n : ℕ} (v : Fin (n + 1)) (r : Option (Fin (n + 1))) : G 0 v r = 1 := by
  unfold G
  rw [card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _
    funext i
    exact i.elim0
  · intro _
    exact Vd_zero r v t

lemma split_sum {q : ℕ} (v : Fin q) (P : ℕ) (Q : Fin q → ℕ) :
    ∑ b : Fin q, (if b = v then P else Q b) = P + ∑ b : Fin q, (if b = v then 0 else Q b) := by
  rw [← Finset.add_sum_erase univ _ (mem_univ v),
    ← Finset.add_sum_erase univ (fun b => if b = v then 0 else Q b) (mem_univ v)]
  simp only [if_true, zero_add]
  congr 1
  refine sum_congr rfl (fun b hb => ?_)
  rw [if_neg (ne_of_mem_erase hb), if_neg (ne_of_mem_erase hb)]

lemma G_succ {n : ℕ} (m : ℕ) (v : Fin (n + 1)) (r : Option (Fin (n + 1))) :
    G (m + 1) v r = (if ∀ p ∈ r, R p v then G m v (some v) else 0) +
      ∑ a : Fin (n + 1), if a = v then 0 else G m a r := by
  rw [← split_sum]
  unfold G
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Vd_cons]
  by_cases ha : a = v
  · rw [if_pos ha]
    simp only [if_pos ha.symm]
    rw [ha]
    split_ifs with hr
    · simp only [eq_true hr, true_and]
    · exact Finset.sum_eq_zero fun s _ => if_neg fun h => hr h.1
  · simp only [if_neg ha, if_neg (Ne.symm ha)]

/-- Length m+1, so the first entry has m letters remaining after it. -/
def count (m n : ℕ) : ℕ :=
  ((univ : Finset (Fin (m + 1) → Fin (n + 1))).filter fun x => (reps x).IsChain R).card

lemma count_sum (m n : ℕ) : count m n = ∑ v : Fin (n + 1), G m v none := by
  unfold count G
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- After a repeat, true means that the current value is the required successor.
In that state all n+1 choices lead to false. Otherwise only a change is
allowed and exactly one of the n changes leads to true. -/
def g (n : ℕ) : ℕ → Bool → ℚ
  | 0, _ => 1
  | m + 1, true => (n + 1 : ℚ) * g n m false
  | m + 1, false => g n m true + ((n : ℚ) - 1) * g n m false

/-- Before the first repeat, a change leaves this state unchanged. -/
def h (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => g n m false + n * h n m

lemma different {n : ℕ} (hn : 1 ≤ n) (v : Fin (n + 1)) : v ≠ v + 1 := by
  intro e
  have z : (0 : Fin (n + 1)) = 1 := add_left_cancel (a := v) (by rwa [add_zero])
  have := congrArg Fin.val z
  rw [Fin.val_zero, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega)] at this
  omega

lemma sum_choice {n : ℕ} (u : Fin (n + 1)) (x y : ℚ) :
    (∑ v : Fin (n + 1), if v = u then x else y) = x + n * y := by
  have e (v : Fin (n + 1)) :
      (if v = u then x else y) = (if v = u then x - y else 0) + y := by
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  ring

lemma compress {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (∀ v r : Fin (n + 1), (G m v (some r) : ℚ) =
      if v = r + 1 then g n m true else g n m false) ∧
    ∀ v : Fin (n + 1), (G m v none : ℚ) = h n m := by
  induction m with
  | zero =>
    refine ⟨fun v r => ?_, fun v => ?_⟩ <;> simp [G_zero, g, h]
  | succ m ih =>
    obtain ⟨yes, no⟩ := ih
    have hsum : ∀ (r : Option (Fin (n + 1))) (v : Fin (n + 1)),
        (∑ a : Fin (n + 1), if a = v then (0 : ℚ) else (G m a r : ℚ)) =
          (∑ a : Fin (n + 1), (G m a r : ℚ)) - G m v r := by
      intro r v
      rw [← Finset.add_sum_erase univ _ (mem_univ v),
        ← Finset.add_sum_erase univ (fun a => (G m a r : ℚ)) (mem_univ v)]
      rw [if_pos rfl, zero_add, add_sub_cancel_left]
      refine sum_congr rfl (fun b hb => ?_)
      rw [if_neg (ne_of_mem_erase hb)]
    refine ⟨fun v r => ?_, fun v => ?_⟩
    · rw [G_succ]
      push_cast
      rw [hsum]
      simp only [Option.mem_def, Option.some.injEq, forall_eq', R, yes, if_neg (different hn v)]
      rw [sum_choice]
      split_ifs <;> simp only [g] <;> ring
    · rw [G_succ]
      push_cast
      rw [hsum]
      simp only [Option.mem_def, reduceCtorEq, false_imp_iff, imp_true_iff, if_true,
        yes, no, if_neg (different hn v), h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The three-state formula applies to every positive length. -/
theorem count_eq (m n : ℕ) (hn : 1 ≤ n) :
    (count m n : ℚ) = (n + 1 : ℚ) * h n m := by
  rw [count_sum]
  push_cast
  rw [sum_congr rfl (fun v _ => (compress hn m).2 v), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_one]

/-- At length six, five transitions give Hardin's polynomial. -/
lemma a_poly (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = 2 - (n : ℚ) + 3 * (n : ℚ) ^ 2 + 6 * (n : ℚ) ^ 3 +
      5 * (n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 5 + (n : ℚ) ^ 6 := by
  change (count 5 n : ℚ) = _
  rw [count_eq 5 n hn]
  simp only [h, g]
  ring

/-- A polynomial of degree six has vanishing seventh differences. -/
lemma recur (n : ℕ) (hn : 7 < n) :
    (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  simp (disch := omega) only [a_poly, Nat.cast_sub]
  push_cast
  ring

/-- Barker's g.f. -/
theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      2 * X * (11 + 121 * X + 235 * X ^ 2 + 18 * X ^ 3 - 19 * X ^ 4 - 7 * X ^ 5 + X ^ 6) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 7 =
      A - C (7 : ℚ) * (A * X ^ 1) + C (21 : ℚ) * (A * X ^ 2) -
      C (35 : ℚ) * (A * X ^ 3) + C (35 : ℚ) * (A * X ^ 4) -
      C (21 : ℚ) * (A * X ^ 5) + C (7 : ℚ) * (A * X ^ 6) - A * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have e2 :
      (2 * X * (11 + 121 * X + 235 * X ^ 2 + 18 * X ^ 3 - 19 * X ^ 4 - 7 * X ^ 5 + X ^ 6) : ℚ⟦X⟧) =
      X ^ 1 * C (22 : ℚ) + X ^ 2 * C (242 : ℚ) + X ^ 3 * C (470 : ℚ) +
      X ^ 4 * C (36 : ℚ) - X ^ 5 * C (38 : ℚ) - X ^ 6 * C (14 : ℚ) + X ^ 7 * C (2 : ℚ) := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk,
    coeff_C_mul]
  by_cases hn : 7 < n
  · simp (disch := omega) only [if_pos, if_neg]
    rw [recur n hn]
    ring
  · have hle : n ≤ 7 := by omega
    interval_cases n <;> simp (disch := omega) only [if_pos, if_neg, a_poly] <;> norm_num

end OMA.S_oeis_a268947

theorem OMA.solution : type_of% @OMA.S_oeis_a268947.main := by
  refine ⟨OMA.S_oeis_a268947.gf, ?_⟩
  intro n hn
  exact_mod_cast OMA.S_oeis_a268947.recur n hn
