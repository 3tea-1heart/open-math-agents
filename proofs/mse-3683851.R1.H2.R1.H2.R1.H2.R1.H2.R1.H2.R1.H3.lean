import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Smooth count for 24 ≤ k ≤ 25 and 1400000000 < n ≤ 5354228880, without using compositeness. A term n + i
-- whose prime factors are all below k is 23-smooth and below 2 ^ 33, so it divides
-- R = (2·3·5·7·11·13·17·19·23) ^ 32. If a window has a smooth term, let g be its first one:
-- g is a product of powers of the primes up to 23 and every smooth term of the window lies in
-- [g, g + 25). A kernel enumeration of all such g in (1400000000, 5354228904] checks that [g, g + 25)
-- holds at most 9 = π(k - 1) divisors of R.

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3
/-- Walk `x, x p, x p ^ 2, ...` while the value is at most `B`. -/
def run (p B : ℕ) (body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, x => if x ≤ B then body x && run p B body f (x * p) else true

theorem run_sound (p B : ℕ) (hp : 0 < p) (body : ℕ → Bool) :
    ∀ f x, run p B body f x = true → ∀ e < f, x * p ^ e ≤ B → body (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hB
    have hx : x ≤ B := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp)) hB
    simp only [run, if_pos hx, Bool.and_eq_true] at h
    rcases e with _ | e
    · simpa using h.1
    · have := ih (x * p) h.2 e (by omega) (by rw [Nat.mul_assoc, ← Nat.pow_succ']; exact hB)
      rwa [Nat.mul_assoc, ← Nat.pow_succ'] at this

/-- Enumerate all products `x * ∏ p ^ e p` (each `e p < 33`) that stay at most `B`. -/
def chk (B : ℕ) (Q : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], x => Q x
  | p :: ps, x => run p B (fun y => chk B Q ps y) 33 x

theorem chk_sound (B : ℕ) (Q : ℕ → Bool) : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 < p) →
    ∀ x (e : ℕ → ℕ), chk B Q ps x = true → (∀ p ∈ ps, e p < 33) →
    x * (ps.map (fun p => p ^ e p)).prod ≤ B →
      Q (x * (ps.map (fun p => p ^ e p)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro _ x e h _ _; simpa [chk] using h
  | cons p ps ih =>
    intro hpos x e h he hB
    have hp : 0 < p := hpos p (by simp)
    have hpos' : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
    have hrest : 0 < (ps.map (fun p => p ^ e p)).prod := by
      apply List.prod_pos
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact Nat.pow_pos (hpos' q hq)
    simp only [List.map_cons, List.prod_cons] at hB ⊢
    rw [← Nat.mul_assoc] at hB ⊢
    have h1 : x * p ^ e p ≤ B := le_trans (Nat.le_mul_of_pos_right _ hrest) hB
    have h2 := run_sound p B hp _ 33 x h (e p) (he p (by simp)) h1
    exact ih hpos' _ e h2 (fun q hq => he q (by simp [hq])) hB

theorem decomp (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) :
    (ps.map (fun p => p ^ m.factorization p)).prod = m := by
  classical
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  symm
  apply Finsupp.prod_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    simpa using hs p hp
  · intro _ _
    simp

theorem exp_lt (m p : ℕ) (hm : m ≠ 0) (hmB : m < 8589934592) : m.factorization p < 33 := by
  by_cases hp : p.Prime
  · have h1 : p ^ m.factorization p ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
    have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    by_contra h0
    have h : 33 ≤ m.factorization p := Nat.le_of_not_lt h0
    have h3 : (8589934592 : ℕ) ≤ 2 ^ m.factorization p := by
      calc (8589934592 : ℕ) = 2 ^ 33 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h
    exact absurd hmB (not_lt.mpr (h3.trans (h2.trans h1)))
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    norm_num

theorem prod_dvd (ps : List ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ ps, e p ≤ 32) :
    (ps.map (fun p => p ^ e p)).prod ∣ ps.prod ^ 32 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow p (he p (by simp))) (ih (fun q hq => he q (by simp [hq])))

theorem dvd_R (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0) (hmB : m < 8589934592)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) : m ∣ ps.prod ^ 32 := by
  have := prod_dvd ps m.factorization (fun p _ => by have := exp_lt m p hm hmB; omega)
  rwa [decomp ps hnd m hm hs] at this

/-- Number of `j < k` with `g + j ∣ R`. -/
def cnt (R g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cnt R g j + (if R % (g + j) = 0 then 1 else 0)

theorem cnt_eq (R g : ℕ) : ∀ k,
    ((Finset.range k).filter (fun j => R % (g + j) = 0)).card = cnt R g k := by
  intro k
  induction k with
  | zero => simp [cnt]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : R % (g + j) = 0
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]
      simp [cnt, h]
    · rw [if_neg h, ih]
      simp [cnt, h]

theorem cnt_mono (R g k : ℕ) : ∀ m, k ≤ m → cnt R g k ≤ cnt R g m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih => exact le_trans ih (by simp only [cnt]; omega)

/-- The window test at a smooth start `g`. -/
def Q (R B : ℕ) (g : ℕ) : Bool :=
  decide (1400000000 < g → g ≤ B → cnt R g 25 ≤ 9)

def ps23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

theorem ps23_pos : ∀ p ∈ ps23, 0 < p := by decide
theorem ps23_nd : ps23.Nodup := by decide

theorem sm23 (k : ℕ) (hk : k ≤ 25) : ∀ p, p.Prime → p < k → p ∈ ps23 := by
  intro p hp hpk
  have : p < 25 := by omega
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem pc9 (k : ℕ) (hk : 24 ≤ k) : 9 ≤ ((Finset.range k).filter Nat.Prime).card := by
  have : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by norm_num⟩
  exact le_trans (by decide) (Finset.card_le_card this)

theorem run_step {p B : ℕ} {body : ℕ → Bool} {f x y : ℕ} (h1 : body x = true) (hy : x * p = y)
    (h2 : run p B body f y = true) : run p B body (f + 1) x = true := by
  subst hy
  simp only [run, h1, h2, Bool.and_self, ite_self]

/-- The window test of `call`. -/
abbrev q : ℕ → Bool := Q (ps23.prod ^ 32) 5354228904

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pieces0 :
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 1 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 15 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 81 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 10 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 54 = true ∧
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 4 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 108 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 40 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 648 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 144 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 96 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 192 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 384 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 512 = true ∧
    chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] 4096 = true := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pieces1 :
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 5 = true ∧
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 9 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 243 = true ∧
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 6 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 162 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 20 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 324 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 24 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 28 1944 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 432 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 288 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 576 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 31 1152 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 32 1536 = true ∧
    chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] 8192 = true := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pieces2 :
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 31 25 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 45 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 27 729 = true ∧
    run 5 5354228904 (fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) 32 30 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 486 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 12 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 28 972 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 72 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 16 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 29 1296 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 30 864 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 30 1728 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 256 = true ∧
    chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] 1024 = true ∧
    chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] 16384 = true := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pieces3 :
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 3 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 27 = true ∧
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 2 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 18 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 27 1458 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 36 = true ∧
    chk 5354228904 q [7, 11, 13, 17, 19, 23] 8 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 216 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 48 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 32 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 64 = true ∧
    chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] 128 = true ∧
    run 3 5354228904 (fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) 32 768 = true ∧
    chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] 2048 = true ∧
    run 2 5354228904 (fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) 18 32768 = true := by
  exact ⟨by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel,
   by decide +kernel⟩

theorem call : chk 5354228904 (Q (ps23.prod ^ 32) 5354228904) ps23 1 = true :=
  (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces0.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces1.1 (by norm_num) pieces2.1)) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces3.1 (by norm_num) pieces0.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces1.2.1 (by norm_num) pieces2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.1 (by norm_num) pieces2.2.2.1)))))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces3.2.2.1 (by norm_num) pieces0.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.1 (by norm_num) pieces2.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.1 (by norm_num) pieces3.2.2.2.2.1)))))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.1 (by norm_num) pieces1.2.2.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.1 (by norm_num) pieces2.2.2.2.2.2.2.1))))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.1 (by norm_num) pieces0.2.2.2.2.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.1 (by norm_num) pieces1.2.2.2.2.2.2.2.2.1))))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces2.2.2.2.2.2.2.2.2.2.1)))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces2.2.2.2.2.2.2.2.2.2.2.1))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces2.2.2.2.2.2.2.2.2.2.2.2.1))) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces1.2.2.2.2.2.2.2.2.2.2.2.2.1)) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces3.2.2.2.2.2.2.2.2.2.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) (run_step (body := fun y => chk 5354228904 q [5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) pieces1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) pieces3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) pieces0.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) pieces1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) (run_step (body := fun y => chk 5354228904 q [3, 5, 7, 11, 13, 17, 19, 23] y) pieces2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) pieces3.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))))))

theorem count_le (k : ℕ) (hk1 : 24 ≤ k) (hk2 : k ≤ 25)
    (n : ℕ) (hlo : 1400000000 < n) (hnL : n ≤ 5354228880) :
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤ 9 := by
  classical
  set ps := ps23
  set B := 5354228904 with hBdef
  set R := ps.prod ^ 32 with hR
  have hsm := sm23 k hk2
  set A := (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k) with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hi0 : A.min' hne ∈ A := A.min'_mem hne
  have hi0' := Finset.mem_filter.mp hi0
  have hi0k : A.min' hne < k := Finset.mem_range.mp hi0'.1
  have hg0 : n + A.min' hne ≠ 0 := by omega
  have hgB : n + A.min' hne < 8589934592 := by omega
  have hgs : ∀ p ∈ (n + A.min' hne).primeFactors, p ∈ ps := fun p hp =>
    hsm p (Nat.prime_of_mem_primeFactors hp) (hi0'.2 p hp)
  have hQ := chk_sound B (Q R B) ps ps23_pos 1
    (n + A.min' hne).factorization call
    (fun p _ => exp_lt _ p hg0 hgB) (by rw [Nat.one_mul, decomp ps ps23_nd _ hg0 hgs]; omega)
  rw [Nat.one_mul, decomp ps ps23_nd _ hg0 hgs] at hQ
  have hT0 : cnt R (n + A.min' hne) 25 ≤ 9 := by
    simp only [Q, decide_eq_true_eq] at hQ
    exact hQ (by omega) (by omega)
  have hT := le_trans (cnt_mono R _ k 25 hk2) hT0
  rw [← cnt_eq] at hT
  refine le_trans ?_ hT
  apply Finset.card_le_card_of_injOn (fun i => i - A.min' hne)
  · intro i hi
    have hi1 : i ∈ A := by simpa using hi
    have hi' := Finset.mem_filter.mp hi1
    have hik := Finset.mem_range.mp hi'.1
    have hle : A.min' hne ≤ i := A.min'_le i hi1
    simp only [Finset.coe_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have he : n + A.min' hne + (i - A.min' hne) = n + i := by omega
    rw [he]
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_R ps ps23_nd (n + i) (by omega) (by omega)
      (fun p hp => hsm p (Nat.prime_of_mem_primeFactors hp) (hi'.2 p hp))
  · intro i hi j hj hij
    have hi1 : i ∈ A := by simpa using hi
    have hj1 : j ∈ A := by simpa using hj
    have := A.min'_le i hi1
    have := A.min'_le j hj1
    simp only at hij
    omega

theorem l24 : (Finset.Icc 1 (24 - 1)).lcm id = 5354228880 := by decide +kernel
theorem l25 : (Finset.Icc 1 (25 - 1)).lcm id = 5354228880 := by decide +kernel

theorem lcm_le (k : ℕ) (hk1 : 24 ≤ k) (hk2 : k ≤ 25) :
    (Finset.Icc 1 (k - 1)).lcm id ≤ 5354228880 := by
  interval_cases k
  · exact le_of_eq l24
  · exact le_of_eq l25

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n k _ _ hlo hL hk1 hk2
  exact le_trans (count_le k hk1 hk2 n hlo (le_trans hL (lcm_le k hk1 hk2))) (pc9 k hk1)
