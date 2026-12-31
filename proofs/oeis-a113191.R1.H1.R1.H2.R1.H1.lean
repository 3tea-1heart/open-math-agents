import OMAReductions.R_oeis_a113191_R1_H1_R1_H2_R1

/-!
Finite Lucas perfect-power exclusion. Compare Bugeaud, Mignotte and Siksek,
https://arxiv.org/abs/math/0403046, for the general classification.
Here the bounded range allows an independent elementary computation.
We check all exponents at least five and all indices in the window.
-/

namespace LucasWindow

open OMA.S_oeis_a113191

def pair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n+1 => let t := pair n; (t.2, t.1 + t.2)

lemma pair_eq (n : ℕ) : pair n = (lucas n, lucas (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair, ih]; rfl

/-- Trial lower endpoint. Only the two inequalities in the certificate matter. -/
def seek (x p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a =>
    let b := a + 2^n
    seek x p n (if b^p < x then b else a)

def gap (x p : ℕ) : Bool :=
  let a := seek x p (210/p + 1) 0
  decide (a^p < x) && decide (x < (a+1)^p)

lemma gap_sound {x p : ℕ} (h : gap x p = true) (a : ℕ) : x ≠ a^p := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at h
  let b := seek x p (210/p + 1) 0
  rcases le_or_gt a b with hle | hgt
  · exact ne_of_gt (lt_of_le_of_lt (Nat.pow_le_pow_left hle p) h.1)
  · exact ne_of_lt (lt_of_lt_of_le h.2 (Nat.pow_le_pow_left hgt p))

def test (x : ℕ) : ℕ → ℕ → Bool
  | 0, p => decide (x < 2^p)
  | n+1, p =>
    if x < 2^p then true else gap x p && test x n (p+1)

lemma test_sound {x a : ℕ} (ha : 2 ≤ a) (n p e : ℕ) (he : p ≤ e)
    (h : test x n p = true) : x ≠ a^e := by
  have small (p : ℕ) (he : p ≤ e) (hx : x < 2^p) : x ≠ a^e :=
    ne_of_lt (lt_of_lt_of_le hx ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      (Nat.pow_le_pow_left ha e)))
  induction n generalizing p with
  | zero =>
    rw [test, decide_eq_true_eq] at h
    exact small p he h
  | succ n ih =>
    rw [test] at h
    split at h
    · exact small p he (by assumption)
    rw [Bool.and_eq_true] at h
    rcases he.eq_or_lt with rfl | hlt
    · exact gap_sound h.1 a
    · exact ih (p+1) hlt h.2

def block (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => block lo n && test (pair (lo+n)).1 210 5

lemma block_sound {lo k : ℕ} (n : ℕ) (h : block lo n = true)
    (hl : lo ≤ k) (hu : k < lo+n) : test (lucas k) 210 5 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases he : k = lo+n
    · rw [he]; simpa only [pair_eq] using h.2
    · exact ih h.1 (by omega)

def Checked (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → test (lucas k) 210 5 = true

lemma chain {a b c : ℕ} (h : Checked a b) (g : Checked b c) : Checked a c := by
  intro k ha hc
  rcases lt_or_ge k b with hlt | hge
  · exact h k ha hlt
  · exact g k hge hc

lemma fromBlock (lo n : ℕ) (h : block lo n = true) : Checked lo (lo+n) :=
  fun _ => block_sound n h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part0 : Checked 0 12 :=
  fromBlock 0 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part12 : Checked 12 24 :=
  fromBlock 12 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part24 : Checked 24 36 :=
  fromBlock 24 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part36 : Checked 36 48 :=
  fromBlock 36 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part48 : Checked 48 60 :=
  fromBlock 48 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part60 : Checked 60 72 :=
  fromBlock 60 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part72 : Checked 72 84 :=
  fromBlock 72 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part84 : Checked 84 96 :=
  fromBlock 84 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part96 : Checked 96 108 :=
  fromBlock 96 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part108 : Checked 108 120 :=
  fromBlock 108 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part120 : Checked 120 132 :=
  fromBlock 120 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part132 : Checked 132 144 :=
  fromBlock 132 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part144 : Checked 144 156 :=
  fromBlock 144 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part156 : Checked 156 168 :=
  fromBlock 156 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part168 : Checked 168 180 :=
  fromBlock 168 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part180 : Checked 180 192 :=
  fromBlock 180 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part192 : Checked 192 204 :=
  fromBlock 192 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part204 : Checked 204 216 :=
  fromBlock 204 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part216 : Checked 216 228 :=
  fromBlock 216 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part228 : Checked 228 240 :=
  fromBlock 228 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part240 : Checked 240 252 :=
  fromBlock 240 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part252 : Checked 252 264 :=
  fromBlock 252 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part264 : Checked 264 276 :=
  fromBlock 264 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part276 : Checked 276 288 :=
  fromBlock 276 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part288 : Checked 288 300 :=
  fromBlock 288 12 (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma part300 : Checked 300 301 :=
  fromBlock 300 1 (by decide +kernel)

lemma all_checked : Checked 0 301 :=
  (chain (chain (chain (chain part0 (chain part12 part24)) (chain part36 (chain part48 part60))) (chain (chain part72 (chain part84 part96)) (chain (chain part108 part120) (chain part132 part144)))) (chain (chain (chain part156 (chain part168 part180)) (chain part192 (chain part204 part216))) (chain (chain part228 (chain part240 part252)) (chain (chain part264 part276) (chain part288 part300)))))

end LucasWindow

theorem OMA.solution : OMA.R_oeis_a113191_R1_H1_R1_H2_R1.H1 := by
  intro k a p hk _ _ _ _ hp ha
  have hbase : 2 ≤ a := by
    by_contra! h
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact ha ⟨0,rfl⟩
    · exact ha ⟨1,rfl⟩
  exact LucasWindow.test_sound hbase 210 5 p hp
    (LucasWindow.all_checked k (Nat.zero_le _) (by omega))
