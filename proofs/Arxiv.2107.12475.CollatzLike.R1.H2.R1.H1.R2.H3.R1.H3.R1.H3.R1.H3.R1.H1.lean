import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA_Helpers

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

def M : ℕ := 3 ^ 60

def step : ℕ → ℕ
  | 0 => 2 ^ 162 % M
  | k + 1 => (step k) ^ 3 % M

def start (r : ℕ) := 2 ^ r * step 13 % M

def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x % 3 == 2) || scan k (x / 3)

def tree : ℕ → ℕ → Bool
  | 0, x => scan 42 (x / 387420489) && scan 42 (x * step 13 % M / 387420489)
  | k + 1, x =>
    let y := step (12 - k)
    let p := 3 ^ (17 - k)
    let z := x * y % M
    let w := z * y % M
    (((x / p % 3 == 2) || tree k x) &&
    ((z / p % 3 == 2) || tree k z)) &&
    ((w / p % 3 == 2) || tree k w)

theorem step_eq (j : ℕ) : step j = 2 ^ (162 * 3 ^ j) % M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [step, ih, pow_succ 3 j, ← mul_assoc, pow_mul 2 (162 * 3 ^ j) 3]
    exact (Nat.mod_modEq _ _).pow 3

theorem period (j : ℕ) : 2 ^ (162 * 3 ^ j) ≡ 1 [MOD 3 ^ (5 + j)] := by
  have hc : Nat.Coprime 2 (3 ^ (5 + j)) :=
    (Nat.coprime_pow_right_iff (by omega : 0 < 5 + j) 2 3).mpr (by decide)
  have ht : Nat.totient (3 ^ (5 + j)) = 162 * 3 ^ j := by
    rw [show 5 + j = 4 + j + 1 by omega, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
      pow_add, show 3 - 1 = 2 by decide]
    ring
  rw [← ht]
  exact Nat.ModEq.pow_totient hc

theorem next_eq (x b j : ℕ) (hx : x = 2 ^ b % M) :
    x * step j % M = 2 ^ (b + 162 * 3 ^ j) % M := by
  rw [hx, step_eq, pow_add, ← Nat.mul_mod]

theorem scan_sound (k x : ℕ) (h : scan k x = true) :
    ∃ i < k, x / 3 ^ i % 3 = 2 := by
  induction k generalizing x with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    obtain ⟨i, hi, he⟩ := ih _ h
    exact ⟨i + 1, by omega, by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact he⟩

theorem leaf (b x : ℕ) (hx : x = 2 ^ b % M) (h : scan 42 (x / 387420489) = true) :
    2 ∈ Nat.digits 3 (2 ^ b) := by
  obtain ⟨i, hi, he⟩ := scan_sound _ _ h
  apply digitTwo (i := 18 + i)
  rw [digitModPow (2 ^ b) 60 (18 + i) (by omega), pow_add, ← Nat.div_div_eq_div_mul]
  rw [hx] at he
  exact he

def Covers (k b : ℕ) : Prop :=
  ∀ t : ℕ, t < 2 * 3 ^ k →
    2 ∈ Nat.digits 3 (2 ^ (b + 162 * 3 ^ (13 - k) * t))

theorem prune (k b x : ℕ) (hk : k < 13) (hx : x = 2 ^ b % M)
    (hd : x / 3 ^ (17 - k) % 3 = 2) : Covers k b := by
  intro t _
  have hp := ((period (13 - k)).pow t).mul_left (2 ^ b)
  rw [one_pow, mul_one, ← pow_mul, ← pow_add,
    show 5 + (13 - k) = 17 - k + 1 by omega] at hp
  have he : 2 ^ (b + 162 * 3 ^ (13 - k) * t) ≡ x [MOD 3 ^ (17 - k + 1)] := by
    rw [hx]
    exact hp.trans ((Nat.mod_modEq _ M).symm.of_dvd (Nat.pow_dvd_pow 3 (by omega : 17 - k + 1 ≤ 60)))
  apply digitTwo (i := 17 - k)
  unfold Nat.ModEq at he
  rw [digitModPow _ (17 - k + 1) (17 - k) (by omega), he,
    ← digitModPow x (17 - k + 1) (17 - k) (by omega)]
  exact hd

theorem join (k b : ℕ) (hk : k < 13) (h0 : Covers k b)
    (h1 : Covers k (b + 162 * 3 ^ (12 - k)))
    (h2 : Covers k (b + 162 * 3 ^ (12 - k) + 162 * 3 ^ (12 - k))) :
    Covers (k + 1) b := by
  intro t ht
  rw [pow_succ, ← mul_assoc] at ht
  have ht' : t / 3 < 2 * 3 ^ k := by omega
  rw [show 13 - (k + 1) = 12 - k by omega]
  have hs : 162 * 3 ^ (13 - k) = 162 * 3 ^ (12 - k) * 3 := by
    rw [show 13 - k = 12 - k + 1 by omega, pow_succ, mul_assoc]
  have h := h0 _ ht'
  have h' := h1 _ ht'
  have h'' := h2 _ ht'
  rw [hs] at h h' h''
  rcases (show t = 3 * (t / 3) ∨ t = 1 + 3 * (t / 3) ∨ t = 2 + 3 * (t / 3) by omega)
    with e | e | e
  · rw [e, ← mul_assoc]; exact h
  · rw [e, mul_add, mul_one, ← mul_assoc, ← add_assoc]; exact h'
  · rw [e, mul_add, mul_two, ← mul_assoc, ← add_assoc, ← add_assoc]; exact h''

theorem tree_sound (k : ℕ) (hk : k ≤ 13) (b x : ℕ) (hx : x = 2 ^ b % M)
    (h : tree k x = true) : Covers k b := by
  induction k generalizing b x with
  | zero =>
    rw [tree, Bool.and_eq_true] at h
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by norm_num at ht; omega
    rcases ht' with rfl | rfl
    · rw [mul_zero, add_zero]
      exact leaf _ _ hx h.1
    · rw [mul_one]
      exact leaf _ _ (next_eq _ _ 13 hx) h.2
  | succ k ih =>
    have branch (a y : ℕ) (hy : y = 2 ^ a % M)
        (hh : ((y / 3 ^ (17 - k) % 3 == 2) || tree k y) = true) : Covers k a := by
      rw [Bool.or_eq_true, beq_iff_eq] at hh
      exact hh.elim (prune k a y hk hy) (ih (by omega) a y hy)
    simp only [tree, Bool.and_eq_true] at h
    have hz := next_eq _ _ (12 - k) hx
    exact join k b hk (branch _ _ hx h.1.1) (branch _ _ hz h.1.2)
      (branch _ _ (next_eq _ _ (12 - k) hz) h.2)

theorem cert2 : tree 13 (start 2) = true := by decide +kernel

theorem cert8 : tree 13 (start 8) = true := by decide +kernel

theorem cert20 : tree 13 (start 20) = true := by decide +kernel

theorem cert24 : tree 13 (start 24) = true := by decide +kernel

theorem cert26 : tree 13 (start 26) = true := by decide +kernel

theorem cert56 : tree 13 (start 56) = true := by decide +kernel

theorem cert62 : tree 13 (start 62) = true := by decide +kernel

theorem cert72 : tree 13 (start 72) = true := by decide +kernel

theorem cert74 : tree 13 (start 74) = true := by decide +kernel

theorem cert78 : tree 13 (start 78) = true := by decide +kernel

theorem cert80 : tree 13 (start 80) = true := by decide +kernel

theorem cert96 : tree 13 (start 96) = true := by decide +kernel

theorem cert126 : tree 13 (start 126) = true := by decide +kernel

theorem cert150 : tree 13 (start 150) = true := by decide +kernel

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hn hmax hr
  let r := n % 162
  have check : tree 13 (start r) = true := by
    dsimp only [r]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact cert2
    · rw [h]; exact cert8
    · rw [h]; exact cert20
    · rw [h]; exact cert24
    · rw [h]; exact cert26
    · rw [h]; exact cert56
    · rw [h]; exact cert62
    · rw [h]; exact cert72
    · rw [h]; exact cert74
    · rw [h]; exact cert78
    · rw [h]; exact cert80
    · rw [h]; exact cert96
    · rw [h]; exact cert126
    · rw [h]; exact cert150
  have hs : start r = 2 ^ (r + 258280326) % M := by
    unfold start
    rw [step_eq, show 162 * 3 ^ 13 = 258280326 by decide, pow_add]
    exact (Nat.mod_modEq _ M).mul_left (2 ^ r)
  have hc := tree_sound 13 (by decide) _ _ hs check
  have hrpos : 0 < n % 162 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  let t := n / 162 - 1594323
  have ht : t < 2 * 3 ^ 13 := by
    change n / 162 - 1594323 < 3188646
    omega
  have he : r + 258280326 + 162 * 3 ^ (13 - 13) * t = n := by
    change n % 162 + 258280326 + 162 * (n / 162 - 1594323) = n
    omega
  specialize hc t ht
  rw [he] at hc
  exact hc
