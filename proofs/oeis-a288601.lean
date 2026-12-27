import OMAStatements.S_oeis_a288601
import Mathlib

open OMA.S_oeis_a288601 Filter Topology

def H : ℕ → List ℕ
  | 0 => [0, 1, 0]
  | n + 1 => step (H n)

theorem H0 (u v) : step (u ++ 1 :: v) = step u ++ step (1 :: v) := by
  induction u using step.induct <;> try simp_all [step]
  rename_i x l h k i
  obtain _ | ⟨y, l⟩ := l
  · simp [step]
  · have := h l
    have := k l
    simp at this h k i ⊢
    rw [step.eq_3, i] <;> simp_all

theorem H1 (n) : iter (n + 1) = H n ++ [1] := by
  induction n with
  | zero => rfl
  | succ n h => rw [iter, h, H0]; rfl

theorem H2 : ∀ n, (∃ u, H (n + 1) = u ++ [1]) ∧ (∃ v, H n = 0 :: 1 :: 0 :: v) ∧ H (n + 2) = H (n + 1) ++ (H n).drop 2 ++ [1]
  | 0 => ⟨⟨[0, 1, 0, 0], rfl⟩, ⟨_, rfl⟩, rfl⟩
  | n + 1 => by
    obtain ⟨⟨u, h⟩, ⟨v, i⟩, j⟩ := H2 n
    refine ⟨⟨_, j⟩, ⟨_, by rw [H, i]; rfl⟩, ?_⟩
    show step (H (n + 2)) = step (H (n + 1)) ++ (step (H n)).drop 2 ++ [1]
    rw [j, h, i]
    simp [step, H0]

theorem H3 : ∀ n, 2 * (H n).count 0 = (H n).length + 1 ∧ 2 * (H (n + 1)).count 0 = (H (n + 1)).length + 1 ∧ 3 ≤ (H n).length ∧ (H n).length < (H (n + 1)).length
  | 0 => by decide
  | n + 1 => by
    obtain ⟨_, ⟨v, i⟩, j⟩ := H2 n
    have := H3 n
    simp_all
    grind

theorem Q {g s : ℕ} (h : 1 ≤ g) (r : g ^ 2 + 6 ≤ 2 * s + g) : (g + 1) ^ 2 + 10 ≤ 4 * s + (g + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  nlinarith [k.le_mul_self]

theorem M : ∀ n t, 3 ≤ t → t ≤ (H n).length → ∃ g, t + g = 2 * ((H n).take t).count 0 ∧ 1 ≤ g ∧ g ^ 2 + 6 ≤ 2 * t + g
  | 0, t, h, i => ⟨1, by simp_all [H]; interval_cases t; decide⟩
  | 1, t, h, i => by
    simp [H, step] at i
    interval_cases t <;> [use 1; use 2; use 1] <;> decide
  | n + 2, t, h, i => by
    by_cases j : t ≤ (H (n + 1)).length
    · obtain ⟨g, k⟩ := M (n + 1) t h j
      exact ⟨g, by rwa [(H2 n).2.2, List.append_assoc, List.take_append_of_le_length j]⟩
    have k := H3 n
    have k' := H3 (n + 1)
    obtain ⟨_, ⟨v, e⟩, f⟩ := H2 n
    have m := congrArg List.length f
    simp [e] at m k
    obtain l | l := i.eq_or_lt
    · exact ⟨1, by rw [l, List.take_length]; lia⟩
    obtain ⟨g, p, q, r⟩ := M n (t - (H (n + 1)).length + 2) (by lia) (by simp [e]; lia)
    refine ⟨g + 1, ?_, by lia, by have := Q q r; lia⟩
    rw [f, e, List.append_assoc, List.take_append, List.take_of_length_le (by lia), show List.drop 2 (0 :: 1 :: 0 :: v) = 0 :: v from rfl, List.take_append_of_le_length (by simp; lia), List.count_append]
    simp [e] at p ⊢
    lia

theorem L : ∀ n, n < (H n).length
  | 0 => by decide
  | n + 1 => by
    have := H3 n
    have := L n
    lia

theorem G {i n} (h : i < (H n).length) : ∀ k, (H (n + k)).getD i 0 = (H n).getD i 0 ∧ i < (H (n + k)).length
  | 0 => ⟨rfl, h⟩
  | k + 1 => by
    obtain ⟨u, e⟩ : ∃ u, H (n + k + 1) = H (n + k) ++ u := by
      obtain _ | m := n + k
      · exact ⟨[0, 1], rfl⟩
      · exact ⟨_, by rw [(H2 m).2.2, List.append_assoc]⟩
    have := G h k
    rw [← add_assoc, e, List.getD_append _ _ _ _ this.2]
    simp
    grind

theorem W1 {n i} (h : i < (H n).length) : W i = (H n).getD i 0 := by
  have k := (Nat.lt_succ_self i).trans (L (i + 1))
  rw [W, H1, List.getD_append _ _ _ _ k, ← (G k n).1, add_comm, (G h _).1]

theorem W2 (n) : ∀ t ≤ (H n).length, Nat.count (fun i => W i = 0) t = ((H n).take t).count 0
  | 0, _ => by simp
  | t + 1, h => by
    rw [Nat.count_succ, W2 n t (by lia), W1 h, List.take_add_one, List.count_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp [List.count_singleton]

theorem W3 {t} (h : 3 ≤ t) : ∃ g, t + g = 2 * Nat.count (fun i => W i = 0) t ∧ 1 ≤ g ∧ g ^ 2 + 6 ≤ 2 * t + g := by
  rw [W2 t t (L t).le]
  exact M t t h (L t).le

theorem T {n} (h : 2 ≤ n) : ∃ g, a n + g = 2 * n ∧ 1 ≤ g ∧ g ^ 2 + 6 ≤ 2 * a n + g := by
  have i : (setOf fun i => W i = 0).Infinite := Set.infinite_of_forall_exists_gt fun N => by
    have := H3 (N + 1)
    have := L (N + 1)
    obtain ⟨_, ⟨v, e⟩, f⟩ := H2 N
    refine ⟨(H (N + 1)).length, ?_, by lia⟩
    show W _ = 0
    rw [W1 (n := N + 2) (by lia), f, e]
    simp [List.getD_append_right]
  have := Nat.count_nth_of_infinite i (n - 1)
  have := Nat.nth_mem_of_infinite i (n - 1)
  have k : Nat.count (fun i => W i = 0) (a n) = n := by
    rw [a, Nat.count_succ]
    simp_all
    lia
  have := W3 (t := a n) (by
    by_contra j
    have := Nat.count_monotone (fun i => W i = 0) (by lia : a n ≤ 2)
    rw [k, show Nat.count (fun i => W i = 0) 2 = 1 from rfl] at this
    lia)
  rwa [k] at this


theorem OMA.solution : type_of% @OMA.S_oeis_a288601.main := by
  have t {n : ℕ} (h : 2 ≤ n) : ∃ g : ℕ, 2 - (a n : ℝ) / n = g / n ∧ 1 ≤ g ∧ g < n ∧ g ^ 2 ≤ 8 * n := by
    obtain ⟨g, e, p, q⟩ := T h
    refine ⟨g, ?_, p, by nlinarith, by lia⟩
    rw [eq_sub_of_add_eq (mod_cast e : (a n + g : ℝ) = 2 * n)]
    field_simp
    ring
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun n : ℕ => √(8 / n)) (eventually_atTop.2 ⟨2, fun n h => ?_⟩) (by simpa using (tendsto_const_div_atTop_nhds_zero_nat 8).sqrt)), fun n h => ?_⟩
  · obtain ⟨g, e, p, q, r⟩ := t h
    rw [norm_sub_rev, e]
    apply Real.abs_le_sqrt
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by nlinarith : g ^ 2 * n ≤ 8 * n ^ 2)
  · obtain ⟨g, e, p, q, r⟩ := t h
    rw [e, div_lt_one (by positivity)]
    exact ⟨by linarith [(by positivity : (0 : ℝ) ≤ g / n)], mod_cast q⟩
