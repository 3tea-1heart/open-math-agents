import OMAReductions.R_oeis_a238695_R1_H3_R2

/-!
For the second test of winsid96's reduction of OEIS A238695, write T(w)
for the number of occurrences of w followed by 1, and M for the count of 1.
The counts use starting positions below N in the Nth partial product.

Use a test for a single predecessor and a product inequality for words
split at the midpoint. The latter compares T(u) T(v) with M T(uv),
without prescribing a frequency for either half. Both tests remain open.
-/

namespace OMA.R_oeis_a238695_R1_H3_R2_H2_R1

open Filter Finset

/-- Each predecessor digit accounts for at least M/10 up to sublinear error. -/
def H1 : Prop :=
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
    ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  let T := fun (k : ℕ) (w : Fin k → ℕ) => C (k+1) (Fin.snoc w 1)
  ∀ w : Fin 1 → ℕ, (∀ j, w j < 10) →
    ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * M N ≤ b * (10 * T 1 w N) + N

/-- A one-sided factorization estimate at the midpoint, with subquadratic error. -/
def H2 : Prop :=
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
    ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  let T := fun (k : ℕ) (w : Fin k → ℕ) => C (k+1) (Fin.snoc w 1)
  ∀ m n : ℕ, 0 < m → m ≤ n → n ≤ m + 1 →
    ∀ w : Fin (m+n) → ℕ, (∀ j, w j < 10) →
      ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop,
        b * (T m (fun j => w (Fin.castAdd n j)) N * T n (fun j => w (Fin.natAdd m j)) N) ≤
          b * (M N * T (m+n) w N) + N^2

/-- Transfer the two lower bounds across one split. A failure at tolerance
N/b forces b M > N, so the quadratic error can be absorbed even when M is small. -/
theorem join_bound {A B W M D E N b : ℕ}
    (ha : 4*b*M ≤ 4*b*(D*A) + N) (hb : 4*b*M ≤ 4*b*(E*B) + N)
    (hp : 2*b^2*(D*E)*(A*B) ≤ 2*b^2*(D*E)*(M*W) + N^2) :
    b*M ≤ b*(D*E*W) + N := by
  by_contra! h
  have large : N < b*M := by omega
  have hn : N ≤ 4*b*M := by rw [mul_assoc]; omega
  have hs := Nat.mul_le_mul (Nat.sub_le_iff_le_add.mpr ha) (Nat.sub_le_iff_le_add.mpr hb)
  have he := Nat.sub_add_cancel hn
  have hsq := congrArg (fun x : ℕ => x^2) he
  have hcross := congrArg (fun x : ℕ => x*N) he
  have low := Nat.mul_lt_mul_of_pos_left h (show 0 < b*M by omega)
  have err := Nat.mul_le_mul_right N large.le
  linarith only [hs, hsq, hcross, hp, low, err, Nat.zero_le (N^2)]

theorem histories (M : ℕ → ℕ) (T : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ)
    (empty : ∀ w, T 0 w = M)
    (single : ∀ w : Fin 1 → ℕ, (∀ j, w j < 10) →
      ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * M N ≤ b * (10 * T 1 w N) + N)
    (split : ∀ m n : ℕ, 0 < m → m ≤ n → n ≤ m + 1 →
      ∀ w : Fin (m+n) → ℕ, (∀ j, w j < 10) →
        ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop,
          b * (T m (fun j => w (Fin.castAdd n j)) N * T n (fun j => w (Fin.natAdd m j)) N) ≤
            b * (M N * T (m+n) w N) + N^2) :
    ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
      ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * M N ≤ b * (10^k * T k w N) + N := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · intro w _ b _
      exact Eventually.of_forall fun N => by simp [empty]
    · simpa only [zero_add, pow_one] using single
    obtain ⟨m, n, eq, hm, le, near⟩ :
        ∃ m n, k + 2 = m+n ∧ 0 < m ∧ m ≤ n ∧ n ≤ m+1 :=
      ⟨(k+2)/2, (k+3)/2, by omega, by omega, by omega, by omega⟩
    rw [eq] at ih ⊢
    intro w hw b hb
    have left := ih m (by omega) (fun j => w (Fin.castAdd n j)) (fun _ => hw _) (4*b)
      (by positivity)
    have right := ih n (by omega) (fun j => w (Fin.natAdd m j)) (fun _ => hw _) (4*b)
      (by positivity)
    have pair := split m n hm le near w hw (2*b^2*(10^m*10^n)) (by positivity)
    filter_upwards [left, right, pair] with N hL hR hP
    rw [pow_add]
    exact join_bound hL hR hP

theorem main : H1 → H2 → OMA.R_oeis_a238695_R1_H3_R2.H2 := by
  intro h₁ h₂
  let a := fun N i : ℕ =>
    ((∏ j ∈ range N, (j.factorial + 1)) * 10 ^ (i+1) / (∏ j ∈ range N, j.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
    ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  let T := fun (k : ℕ) (w : Fin k → ℕ) => C (k+1) (Fin.snoc w 1)
  refine histories M T ?_ h₁ h₂
  intro w
  have e : Fin.snoc w (1 : ℕ) = (fun _ : Fin 1 => 1) := by
    funext j
    fin_cases j
    rfl
  change C 1 (Fin.snoc w 1) = M
  rw [e]

end OMA.R_oeis_a238695_R1_H3_R2_H2_R1
