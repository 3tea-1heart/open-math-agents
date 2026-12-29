import OMAReductions.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1

-- Step oeis-a208884.R1.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a208884.R1.H2.R2.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ m : ℕ, 453 < m → m ≤ 603 → ¬ Nat.Prime m → m % 4 = 1 → ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

namespace A208884W

open OMA.S_oeis_a208884

/-- Kernel-friendly odd part: divide by two while even, with fuel. -/
def strip : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % 2 = 0 then strip f (x / 2) else x

theorem oddPart_of_mod {x : ℕ} (h : x % 2 = 1) : oddPart x = x := by
  have hnd : ¬ 2 ∣ x := by omega
  simp [oddPart, padicValNat.eq_zero_of_not_dvd hnd]

theorem oddPart_half {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : oddPart (x / 2) = oddPart x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  have hy : y ≠ 0 := by omega
  have hv : padicValNat 2 (2 * y) = padicValNat 2 y + 1 := by
    rw [padicValNat.mul (by norm_num) hy, padicValNat_self, add_comm]
  unfold oddPart
  rw [hv, Nat.mul_div_cancel_left y (by norm_num), pow_succ, mul_comm (2 ^ padicValNat 2 y) 2,
    Nat.mul_div_mul_left _ _ (by norm_num)]

theorem strip_eq : ∀ f x : ℕ, 0 < x → x < 2 ^ f → strip f x = oddPart x := by
  intro f
  induction f with
  | zero =>
    intro x h0 h1
    rw [pow_zero] at h1
    omega
  | succ f ih =>
    intro x h0 h1
    by_cases he : x % 2 = 0
    · rw [strip, if_pos he, ih (x / 2) (by omega) (by rw [pow_succ] at h1; omega), oddPart_half h0 he]
    · rw [strip, if_neg he, oddPart_of_mod (by omega)]

/-- `run k n v`: starting from `v = a n`, advance `k` steps of the recurrence. The matches force
the index and the value to numerals at every step. -/
def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k + 1, n, v =>
    match n + 1, strip (v + (n + 1)) (v + (n + 1)) with
    | 0, _ => 0
    | n' + 1, 0 => run k (n' + 1) 0
    | n' + 1, w + 1 => run k (n' + 1) (w + 1)

theorem run_succ (k n v : ℕ) :
    run (k + 1) n v = run k (n + 1) (strip (v + (n + 1)) (v + (n + 1))) := by
  rw [run]
  generalize strip (v + (n + 1)) (v + (n + 1)) = s
  cases s <;> rfl

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = oddPart (a n + (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem run_eq : ∀ k n : ℕ, 1 ≤ n → run k n (a n) = a (n + k) := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    have e : n + (k + 1) = n + 1 + k := by omega
    rw [e, run_succ, strip_eq _ _ (by omega) Nat.lt_two_pow_self, ← a_succ n hn]
    exact ih (n + 1) (by omega)

theorem a_eq_run (i : ℕ) : a (i + 1) = run i 1 1 := by
  have h := run_eq i 1 le_rfl
  have e : 1 + i = i + 1 := by omega
  rw [e] at h
  exact h.symm

/-- Witness table: `(m, j, k)` with `a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m`. -/
def tbl : List (ℕ × ℕ × ℕ) :=
  [(465, 259, 2), (469, 736, 3), (473, 309, 2), (477, 1727, 4), (481, 2415, 5), (485, 551, 3),
   (489, 266, 2), (493, 149, 1), (497, 6861, 6), (501, 443, 2), (505, 232, 1), (513, 237, 1),
   (517, 5930, 6), (525, 347, 2), (529, 216, 1), (533, 278, 2), (537, 176, 1), (545, 845, 3),
   (549, 195, 1), (553, 1011, 3), (561, 453, 2), (565, 397, 2), (573, 4003, 5), (581, 316, 2),
   (585, 208, 1), (589, 287, 1), (597, 343, 2)]

theorem tbl_ok : ∀ e ∈ tbl, 1 ≤ e.2.1 ∧ 1 ≤ e.2.2 ∧
    run (2 * e.2.1 - 2) 1 1 + 4 * e.2.1 + 1 = 2 ^ e.2.2 * e.1 := by
  decide +kernel

theorem primes_ok : ∀ q ∈ [(457 : ℕ), 461, 509, 521, 541, 557, 569, 577, 593, 601], Nat.Prime q := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem cover : ∀ m < 604, 453 < m → m % 4 = 1 →
    m ∈ [(457 : ℕ), 461, 509, 521, 541, 557, 569, 577, 593, 601] ∨ ∃ e ∈ tbl, e.1 = m := by
  decide +kernel

theorem band : ∀ m : ℕ, 453 < m → m ≤ 603 → ¬ Nat.Prime m → m % 4 = 1 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m := by
  intro m h1 h2 hnp h4
  rcases cover m (by omega) h1 h4 with hp | ⟨e, he, rfl⟩
  · exact absurd (primes_ok m hp) hnp
  · obtain ⟨hj, hk, heq⟩ := tbl_ok e he
    refine ⟨e.2.1, e.2.2, hj, hk, ?_⟩
    have hidx : 2 * e.2.1 - 1 = (2 * e.2.1 - 2) + 1 := by omega
    rw [hidx, a_eq_run]
    exact heq

end A208884W

theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1.H2 := by
  exact A208884W.band
