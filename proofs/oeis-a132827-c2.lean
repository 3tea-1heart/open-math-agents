import OMAStatements.S_oeis_a132827_c2
import Mathlib

namespace OMA.P_oeis_a132827_c2

open OMA.S_oeis_a132827_c2

/-- The golden ratio, as written in the statement. -/
noncomputable def x : ℝ := (1 + Real.sqrt 5) / 2

lemma x_sq : x ^ 2 = x + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold x
  linarith [h, show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

lemma x_gt : (3 : ℝ) / 2 < x := by
  have : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold x
  linarith

lemma x_lt : x < 2 := by
  have : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold x
  linarith

lemma x_irr : Irrational x := Real.goldenRatio_irrational

/-- The floor in the definition of `b`. -/
noncomputable def q (i : ℕ) : ℕ := ⌊(i : ℝ) / x⌋₊

lemma q_le (i : ℕ) : (q i : ℝ) * x ≤ i := by
  have h0 : 0 < x := by linarith [x_gt]
  have h := Nat.floor_le (show 0 ≤ (i : ℝ) / x by positivity)
  exact (le_div_iff₀ h0).mp h

lemma lt_q (i : ℕ) : (i : ℝ) < (q i + 1) * x := by
  have h0 : 0 < x := by linarith [x_gt]
  exact (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one ((i : ℝ) / x))

lemma q_le_self (i : ℕ) : q i ≤ i := by
  have h := q_le i
  have h1 : (q i : ℝ) ≤ q i * x := le_mul_of_one_le_right (by positivity) (by linarith [x_gt])
  exact_mod_cast h1.trans h

lemma b_eq (i : ℕ) : b i = i - q i := rfl

lemma A_eq (i j : ℕ) :
    A i j = (i - q i + 1) * Nat.fib (2 * j) + q i * Nat.fib (2 * j + 1) := by
  unfold A
  rw [b_eq, Nat.sub_sub_self (q_le_self i)]

/-- The start of row `i` is `floor (i x) + 1 = i + q i + 1`. -/
lemma A_one (i : ℕ) : A i 1 = i + q i + 1 := by
  have h := q_le_self i
  rw [A_eq]
  norm_num [Nat.fib_add_two]
  omega

lemma A_two (i : ℕ) : A i 2 = 3 * i + 2 * q i + 3 := by
  have h := q_le_self i
  rw [A_eq]
  have h4 : Nat.fib (2 * 2) = 3 := by decide
  have h5 : Nat.fib (2 * 2 + 1) = 5 := by decide
  rw [h4, h5]
  omega

lemma A_rec (i j : ℕ) : A i (j + 2) + A i j = 3 * A i (j + 1) := by
  simp only [A_eq]
  have e1 : Nat.fib (2 * (j + 1)) = Nat.fib (2 * j) + Nat.fib (2 * j + 1) := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Nat.fib_add_two]
  have e2 : Nat.fib (2 * (j + 1) + 1) = Nat.fib (2 * j) + 2 * Nat.fib (2 * j + 1) := by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, Nat.fib_add_two,
      show 2 * j + 1 + 1 = 2 * j + 2 by ring, Nat.fib_add_two]
    ring
  have e3 : Nat.fib (2 * (j + 2)) = 2 * Nat.fib (2 * j) + 3 * Nat.fib (2 * j + 1) := by
    rw [show 2 * (j + 2) = 2 * (j + 1) + 2 by ring, Nat.fib_add_two, e1, e2]
    ring
  have e4 : Nat.fib (2 * (j + 2) + 1) = 3 * Nat.fib (2 * j) + 5 * Nat.fib (2 * j + 1) := by
    rw [show 2 * (j + 2) + 1 = (2 * (j + 1) + 1) + 2 by ring, Nat.fib_add_two,
      show 2 * (j + 1) + 1 + 1 = 2 * (j + 2) by ring, e2, e3]
    ring
  rw [e1, e2, e3, e4]
  ring

/-- The difference `A i (j+1) - x² A i j` lies in `(0, 1)`. -/
lemma gap (i j : ℕ) : 0 < (A i (j + 2) : ℝ) - (x + 1) * A i (j + 1) ∧
    (A i (j + 2) : ℝ) - (x + 1) * A i (j + 1) < 1 := by
  have hx := x_sq
  have h1 := x_gt
  have h2 := x_lt
  induction j with
  | zero =>
    have ha := q_le i
    have hb := lt_q i
    rw [zero_add, zero_add, A_one, A_two]
    push_cast
    generalize ((q i : ℕ) : ℝ) = Q at *
    generalize (i : ℝ) = I at *
    -- the difference is (2 - x)(1 + (I - Q x)) up to x² = x + 1
    have e : 3 * I + 2 * Q + 3 - (x + 1) * (I + Q + 1) = (2 - x) * (1 + (I - Q * x)) := by
      linear_combination (-Q) * hx
    rw [e]
    have e2 : (2 - x) * (1 + x) = 1 := by linear_combination -hx
    constructor
    · have : 0 < 1 + (I - Q * x) := by linarith
      exact mul_pos (by linarith) this
    · have : 1 + (I - Q * x) < 1 + x := by linarith
      calc (2 - x) * (1 + (I - Q * x)) < (2 - x) * (1 + x) :=
            mul_lt_mul_of_pos_left this (by linarith)
        _ = 1 := e2
  | succ j ih =>
    have h := congrArg (Nat.cast (R := ℝ)) (A_rec i (j + 1))
    push_cast at h
    have e : (A i (j + 1 + 2) : ℝ) - (x + 1) * A i (j + 1 + 1) =
        (2 - x) * ((A i (j + 2) : ℝ) - (x + 1) * A i (j + 1)) := by
      have h' : (A i (j + 1 + 2) : ℝ) = 3 * A i (j + 1 + 1) - A i (j + 1) := by linarith
      rw [h', show j + 1 + 1 = j + 2 by ring]
      linear_combination (-(A i (j + 1) : ℝ)) * hx
    rw [e]
    obtain ⟨h3, h4⟩ := ih
    constructor
    · exact mul_pos (by linarith) h3
    · nlinarith

lemma f_eq (n : ℕ) : f n = ⌊(n : ℝ) * x + n + 1⌋₊ := rfl

lemma f_A (i j : ℕ) : f (A i (j + 1)) = A i (j + 2) := by
  obtain ⟨h1, h2⟩ := gap i j
  have h0 := x_gt
  rw [f_eq, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma f_gt (n : ℕ) : n < f n := by
  have h0 := x_gt
  rw [f_eq, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
  push_cast
  nlinarith [show (0 : ℝ) ≤ n * x by positivity]

lemma f_mono : StrictMono f := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h0 := x_gt
  have h1 := Nat.floor_le (show 0 ≤ (n : ℝ) * x + n + 1 by positivity)
  rw [← f_eq] at h1
  rw [f_eq (n + 1), ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
  push_cast
  linarith

/-- The first column in the form of a Beatty sequence. -/
lemma col_beatty (i : ℕ) : ((A i 1 : ℕ) : ℤ) = beattySeq x i + 1 := by
  have h1 := q_le i
  have h2 := lt_q i
  have hx := x_sq
  have h0 := x_gt
  have h3 := x_lt
  rw [A_one]
  have : beattySeq x (i : ℤ) = (i + q i : ℕ) := by
    unfold beattySeq
    rw [Int.floor_eq_iff]
    push_cast
    -- i x = i + i / x and q i ≤ i / x < q i + 1
    have e : (i : ℝ) * x = i + i * (x - 1) := by ring
    have e1 : (q i : ℝ) * x * (x - 1) = q i := by linear_combination (q i : ℝ) * hx
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ x - 1 by linarith)]
    · have e2 : ((q i : ℝ) + 1) * x * (x - 1) = q i + 1 := by
        linear_combination ((q i : ℝ) + 1) * hx
      nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < x - 1 by linarith)]
  rw [this]
  push_cast
  ring

lemma f_beatty (n : ℕ) : ((f n : ℕ) : ℤ) = beattySeq (x + 1) n + 1 := by
  have h0 := x_gt
  rw [f_eq, Int.natCast_floor_eq_floor (by positivity)]
  unfold beattySeq
  rw [← Int.floor_add_one]
  push_cast
  congr 1
  ring

lemma conj : x.HolderConjugate (x + 1) := by
  have h0 := x_gt
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hx := x_sq
  have h1 : x ≠ 0 := by linarith
  have h2 : x + 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- The first column lists exactly the positive integers not of the form `f n`, `n ≥ 1`. -/
lemma col_iff (m : ℕ) : (0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) ↔ ∃ i, A i 1 = m := by
  have hB := x_irr.beattySeq_symmDiff_beattySeq_pos conj
  have key : ∀ k : ℤ, 0 < k → ((∃ i : ℤ, 0 < i ∧ beattySeq x i = k) ↔
      ¬ ∃ i : ℤ, 0 < i ∧ beattySeq (x + 1) i = k) := by
    intro k hk
    have h : k ∈ symmDiff {x_1 | ∃ k > 0, beattySeq x k = x_1}
        {x_1 | ∃ k > 0, beattySeq (x + 1) k = x_1} := by
      rw [hB]
      exact hk
    rw [Set.mem_symmDiff] at h
    change ((∃ i : ℤ, 0 < i ∧ beattySeq x i = k) ∧ ¬ ∃ i : ℤ, 0 < i ∧ beattySeq (x + 1) i = k) ∨
      ((∃ i : ℤ, 0 < i ∧ beattySeq (x + 1) i = k) ∧ ¬ ∃ i : ℤ, 0 < i ∧ beattySeq x i = k) at h
    generalize (∃ i : ℤ, 0 < i ∧ beattySeq x i = k) = P at h ⊢
    generalize (∃ i : ℤ, 0 < i ∧ beattySeq (x + 1) i = k) = Q at h ⊢
    tauto
  have hf : ∀ k : ℕ, (∃ n, 0 < n ∧ f n = k + 1) ↔ ∃ i : ℤ, 0 < i ∧ beattySeq (x + 1) i = k := by
    intro k
    constructor
    · rintro ⟨n, hn, h⟩
      have := f_beatty n
      rw [h] at this
      push_cast at this
      exact ⟨n, by exact_mod_cast hn, by linarith⟩
    · rintro ⟨i, hi, h⟩
      lift i to ℕ using hi.le
      have := f_beatty i
      rw [h] at this
      exact ⟨i, by exact_mod_cast hi, by exact_mod_cast this⟩
  have hA : ∀ k : ℕ, 0 < k → ((∃ i, A i 1 = k + 1) ↔ ∃ i : ℤ, 0 < i ∧ beattySeq x i = k) := by
    intro k hk
    constructor
    · rintro ⟨i, h⟩
      have h1 := col_beatty i
      rw [h] at h1
      push_cast at h1
      refine ⟨i, ?_, by linarith⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h2 := A_one 0
        have h3 := q_le_self 0
        omega
      · exact_mod_cast hi
    · rintro ⟨i, hi, h⟩
      lift i to ℕ using hi.le
      have h1 := col_beatty i
      rw [h] at h1
      exact ⟨i, by exact_mod_cast h1⟩
  rcases m with _ | k
  · simp [A_one]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : A 0 1 = 1 := by
        have h2 := A_one 0
        have h3 := q_le_self 0
        omega
      refine ⟨fun _ => ⟨0, h0⟩, fun _ => ⟨by norm_num, ?_⟩⟩
      rintro ⟨n, hn, h⟩
      have := f_gt n
      omega
    · rw [hA k hk, key k (by exact_mod_cast hk), ← hf k]
      simp

lemma col_mono : StrictMono fun i => A i 1 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [A_one]
  have h : q i ≤ q (i + 1) := by
    have h0 := x_gt
    refine Nat.floor_le_floor ?_
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  omega

lemma start_eq (i : ℕ) : start i = A i 1 := by
  unfold start
  have hP : (fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) = fun m => m ∈ Set.range fun i => A i 1 := by
    funext m
    exact propext (col_iff m)
  rw [hP]
  have hinf : (Set.ofPred fun m => m ∈ Set.range fun i => A i 1).Infinite :=
    Set.infinite_range_of_injective col_mono.injective
  have h1 : StrictMono (Nat.nth fun m => m ∈ Set.range fun i => A i 1) := Nat.nth_strictMono hinf
  have h2 : Set.range (Nat.nth fun m => m ∈ Set.range fun i => A i 1) = Set.range fun i => A i 1 :=
    Nat.range_nth_of_infinite hinf
  exact congrFun ((StrictMono.range_inj h1 col_mono).mp h2) i

lemma T_eq (i j : ℕ) : A i (j + 1) = T i j := by
  unfold T
  induction j with
  | zero => rw [Function.iterate_zero, id, start_eq]
  | succ j ih => rw [Function.iterate_succ_apply', ← ih, f_A]

lemma a_eq (i j : ℕ) : a ((i + j) * (i + j + 1) / 2 + i) = A i (j + 1) := by
  obtain ⟨t, ht⟩ : ∃ t, (i + j) * (i + j + 1) = 2 * t := (Nat.even_mul_succ_self (i + j)).two_dvd
  have hs1 : 2 * (i + j) + 1 ≤ Nat.sqrt (8 * (t + i) + 1) := by
    rw [Nat.le_sqrt]
    nlinarith
  have hs2 : Nat.sqrt (8 * (t + i) + 1) < 2 * (i + j) + 3 := by
    rw [Nat.sqrt_lt]
    nlinarith
  have hd : (Nat.sqrt (8 * (t + i) + 1) - 1) / 2 = i + j := by omega
  have ht2 : (i + j) * (i + j + 1) / 2 = t := by omega
  rw [ht2]
  unfold a
  simp only [hd, ht2]
  congr 1 <;> omega

lemma q_val (i : ℕ) : q i = (Nat.sqrt (5 * i ^ 2) - i) / 2 := by
  have hx := x_sq
  have h0 := x_gt
  have e : (i : ℝ) / x = (Real.sqrt ((5 * i ^ 2 : ℕ) : ℝ) - i) / (2 : ℕ) := by
    have h1 : Real.sqrt ((5 * i ^ 2 : ℕ) : ℝ) = Real.sqrt 5 * i := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt 5 = 2 * x - 1 := by unfold x; ring
    rw [h1, h2, div_eq_iff (by linarith)]
    push_cast
    linear_combination (-(i : ℝ)) * hx
  unfold q
  rw [e, Nat.floor_div_natCast, Nat.floor_sub_natCast, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- A computable form of the table. -/
def A' (i j : ℕ) : ℕ :=
  (i - (Nat.sqrt (5 * i ^ 2) - i) / 2 + 1) * Nat.fib (2 * j) +
    (Nat.sqrt (5 * i ^ 2) - i) / 2 * Nat.fib (2 * j + 1)

/-- A computable form of the reading by antidiagonals. -/
def a' (n : ℕ) : ℕ :=
  A' (n - (Nat.sqrt (8 * n + 1) - 1) / 2 * ((Nat.sqrt (8 * n + 1) - 1) / 2 + 1) / 2)
    ((Nat.sqrt (8 * n + 1) - 1) / 2 -
      (n - (Nat.sqrt (8 * n + 1) - 1) / 2 * ((Nat.sqrt (8 * n + 1) - 1) / 2 + 1) / 2) + 1)

lemma a_comp : a = a' := by
  funext n
  unfold a a' A'
  simp only [A_eq, q_val]

lemma row_unique : ∀ j i i' j' : ℕ, A i (j + 1) = A i' (j' + 1) → i = i' ∧ j = j' := by
  have aux : ∀ i i' j', A i 1 ≠ A i' (j' + 2) := by
    intro i i' j' h
    have h1 := ((col_iff _).mpr ⟨i, rfl⟩).2
    refine h1 ⟨A i' (j' + 1), ?_, by rw [f_A, h]⟩
    rw [T_eq]
    unfold T
    rcases j' with _ | j'
    · rw [Function.iterate_zero, id, start_eq, A_one]
      omega
    · rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt (Nat.zero_le _) (f_gt _)
  intro j
  induction j with
  | zero =>
    intro i i' j' h
    rcases j' with _ | j'
    · exact ⟨col_mono.injective h, rfl⟩
    · exact absurd h (aux i i' j')
  | succ j ih =>
    intro i i' j' h
    rcases j' with _ | j'
    · exact absurd h.symm (aux i' i j)
    · have h2 : f (A i (j + 1)) = f (A i' (j' + 1)) := by rw [f_A, f_A]; exact h
      obtain ⟨h3, h4⟩ := ih i i' j' (f_mono.injective h2)
      exact ⟨h3, by rw [h4]⟩

lemma row_exists : ∀ m : ℕ, 0 < m → ∃ i j, A i (j + 1) = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : ∃ n, 0 < n ∧ f n = m
    · obtain ⟨n, hn, rfl⟩ := h
      obtain ⟨i, j, h⟩ := ih n (f_gt n) hn
      exact ⟨i, j + 1, by rw [← f_A, h]⟩
    · obtain ⟨i, hi⟩ := (col_iff m).mp ⟨hm, h⟩
      exact ⟨i, 0, hi⟩

end OMA.P_oeis_a132827_c2

open OMA.S_oeis_a132827_c2 OMA.P_oeis_a132827_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a132827_c2.main := by
  refine ⟨?_, T_eq, fun i j => (a_eq i j).trans (T_eq i j), fun m hm => ?_⟩
  · rw [a_comp]
    decide +kernel
  · obtain ⟨i, j, h⟩ := row_exists m hm
    refine ⟨(i, j), h, ?_⟩
    rintro ⟨i', j'⟩ h'
    obtain ⟨h1, h2⟩ := row_unique j' i' i j (h'.trans h.symm)
    rw [h1, h2]
