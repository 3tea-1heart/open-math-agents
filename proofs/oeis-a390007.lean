import OMAStatements.S_oeis_a390007
import Mathlib.Tactic.Linarith

-- Problem: A390007 (Rodrigo): for every integer n ≥ 3, the square of side n has a unique minimum-defect
--   set of three distinct rectangular tiles, except n = 4.
-- First proof: @alan-phobos-claude (the mathematics below is theirs). Shorter version.
-- Let t = n - 2B be 1 or 2 for the most balanced second cut.
-- With 3A within 1 of n, six times the defect is at most
-- (3t + 2)n + 2t. Moving the first cut forces |3a - n| ≥ 2,
-- and even the most balanced second cut then exceeds that bound.

open OMA.S_oeis_a390007

def S (n : ℤ) : TileSet := .tee ((n + 1) / 3) ((n - 1) / 2)

lemma K (n : ℤ) (hn : 3 ≤ n) : defect n (S n) < 2 * n ∧
    ∀ a b, valid n (.tee a b) → n ≠ 4 → defect n (.tee a b) ≤ defect n (S n) →
      a = (n + 1) / 3 ∧ b = (n - 1) / 2 := by
  simp only [defect, S, valid]
  generalize hA : (n + 1) / 3 = A
  generalize hB : (n - 1) / 2 = B
  have lo : n-1 ≤ 3*A := by omega
  have hi : 3*A ≤ n+1 := by omega
  have u : 1 ≤ n-2*B := by omega
  have v : n-2*B ≤ 2 := by omega
  let D := (3*(n-2*B)+2)*n + 2*(n-2*B)
  have d : 6*spread (n*A) (B*(n-A)) ((n-B)*(n-A)) ≤ D := by
    unfold D spread
    simp only [mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤6),max_le_iff]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  unfold D at d
  refine ⟨by nlinarith, fun a b w h4 hd => ?_⟩
  have k : (n-2*B)*(n+4) < 4*n := by
    by_cases q : n = 3
    · rw [q,show B=1 by omega]; decide
    nlinarith [show 5 ≤ n by omega]
  have m : 0 ≤ n-a := by omega
  have g : 0 ≤ 2*(B-b) := by omega
  have e := (mul_le_mul_of_nonneg_left hd (by decide : (0:ℤ)≤6)).trans d
  simp only [spread,mul_max_of_nonneg _ _ (by decide : (0:ℤ)≤6),max_le_iff] at e
  have p : a=A := by
    by_contra h
    rcases (by omega : 3*a≤n-2 ∨ n+2≤3*a) with j|j <;>
      nlinarith [show 0 ≤ 3*n-(n-2*B) by omega,show 0 ≤ 3*n+(n-2*B) by omega]
  subst a
  refine ⟨rfl,?_⟩
  by_contra h
  nlinarith [show 0 ≤ 2*(B-b)-2 by omega]

lemma F (a : ℤ) (ha : a = 1 ∨ a = 2) : optimal 4 (.tee a 1) := by
  refine ⟨by simp only [valid]; omega, fun t ht => ?_⟩
  rcases t with _ | ⟨c, d⟩ <;> simp only [valid] at ht
  · omega
  obtain rfl : d = 1 := by omega
  rcases ha with rfl | rfl <;> rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a390007.main := by
  intro n hn
  obtain ⟨l, u⟩ := K n hn
  have v : valid n (S n) := by simp only [S, valid]; omega
  have g : n ≠ 4 → ∀ t, valid n t → t ≠ S n → defect n (S n) < defect n t := by
    rintro h4 (⟨x, y, z⟩ | ⟨a, b⟩) ht hne
    · simp only [valid] at ht; change _ < n * (z - x)
      nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ z - x - 2) (by omega : (0:ℤ) ≤ n)]
    · exact not_le.1 fun e => hne (by obtain ⟨rfl, rfl⟩ := u a b ht h4 e; rfl)
  refine ⟨?_, fun h4 => ⟨S n, ⟨v, fun t ht => ?_⟩, fun s hs => not_not.1 fun e => not_lt.2 (hs.2 _ v) (g h4 s hs.1 e)⟩⟩
  · rintro ⟨s, -, hu⟩ rfl
    cases (hu _ (F 1 (.inl rfl))).trans (hu _ (F 2 (.inr rfl))).symm
  · exact (eq_or_ne t _).elim (· ▸ le_rfl) fun e => (g h4 t ht e).le
