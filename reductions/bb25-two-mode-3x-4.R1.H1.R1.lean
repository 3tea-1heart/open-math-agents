import OMAReductions.R_bb25_two_mode_3x_4_R1

-- Credit: @ckpxgfnksd-max
-- Counter rules: Racheline, BBChallenge 1RB3LA1LA1RA3RA_2LB2RA---4RB1LB.
-- Parent: @TheBeems, #395410. The power invariant for A follows its shape argument.

namespace OMA.R_bb25_two_mode_3x_4_R1_H1_R1
open OMA.S_bb25_two_mode_3x_4

/-- Preimages two B transitions back, first residue one.
The first alternative ends with second counter 7 and the second with 5. -/
def H1 : Prop :=
  ∀ n r y j : ℕ, (y = 5 ∨ y = 7) →
    (343*r + 49*y + 168 + 9*(j+14) = 216*3^j ∨
     343*r + 49*y + 182 + 9*(j+12) = 216*3^j) →
    run n ≠ some (.B (3*r+1) y)

/-- Preimages two B transitions back, first residue two. -/
def H2 : Prop :=
  ∀ n r y j : ℕ, (y = 5 ∨ y = 7) →
    (343*r + 49*y + 273 + 9*(j+14) = 216*3^j ∨
     343*r + 49*y + 287 + 9*(j+12) = 216*3^j) →
    run n ≠ some (.B (3*r+2) y)

/-- Three ranges to exclude for 9q. The gaps correspond to consecutive
powers of three in the target equality. -/
lemma gaps (q b j l : ℕ) (hb : b = 5 ∨ b = 7)
    (hit : 7*q + b + j + 7 = 24 * 3^j)
    (band :
      (24*3^l ≤ 9*q+12 ∧ 9*q+9 ≤ 24*3^l) ∨
      (56*3^l ≤ 9*q+19 ∧ 9*q+14 ≤ 72*3^l) ∨
      (120*3^l ≤ 9*q+36 ∧ 9*q+10 ≤ 168*3^l)) : False := by
  have large : 3 ≤ 3^j := by
    cases j with
    | zero => rw [pow_zero] at hit; omega
    | succ j => exact Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (Nat.succ_le_succ (Nat.zero_le j))
  have small : j < 3^j := Nat.lt_pow_self (by decide)
  have pos : 0 < 3^l := by positivity
  by_cases le : j ≤ l
  · rcases lt_or_eq_of_le le with h | h
    · have h' := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show j+1 ≤ l from h)
      rw [pow_succ] at h'
      omega
    · subst j
      omega
  by_cases eq : j = l+1
  · subst j
    rw [pow_succ] at hit large small
    omega
  have cmp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show l+2 ≤ j by omega)
  rw [pow_succ, pow_succ] at cmp
  omega

private lemma a_power (n : ℕ) : ∀ a b, run n = some (.A a b) →
    ∃ l : ℕ, 3*a + 6 = 24*3^l := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro a b h
    rw [run] at h
    cases prev : run n with
    | none => simp [prev] at h
    | some state =>
      rw [prev] at h
      change step state = _ at h
      cases state with
      | A x y =>
        obtain ⟨l, hl⟩ := ih x y prev
        refine ⟨l+1, ?_⟩
        rw [pow_succ]
        simp only [step] at h
        split_ifs at h <;> simp at h
        omega
      | B x y =>
        refine ⟨0, ?_⟩
        simp only [step] at h
        split_ifs at h <;> simp at h
        omega

/-- Record all entries from A, including the exceptional second counter 2.
In a B-to-B step, clearing the division gives a linear relation. -/
private lemma source (n a b : ℕ) (h : run n = some (.B a b)) :
    (a = 2 ∧ b = 7) ∨
    (∃ l : ℕ,
      (3*a+b+4 = 24*3^l ∨ 3*a+b+5 = 24*3^l) ∨
      ((a+5 = 24*3^l ∧ (b = 5 ∨ b = 7)) ∨ (a+2 = 24*3^l ∧ b = 2))) ∨
    ∃ k x y : ℕ, run k = some (.B x y) ∧
      ((x % 3 = 1 ∧ b = 7 ∧ 3*a+4 = 7*x+3*y) ∨
       (x % 3 = 2 ∧ b = 5 ∧ 3*a+2 = 7*x+3*y)) := by
  cases n with
  | zero => left; simp [run] at h; omega
  | succ n =>
    rw [run] at h
    cases prev : run n with
    | none => simp [prev] at h
    | some state =>
      rw [prev] at h
      change step state = _ at h
      cases state with
      | A x y =>
        obtain ⟨l, hl⟩ := a_power n _ _ prev
        right; left
        refine ⟨l, ?_⟩
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega
      | B x y =>
        right; right
        refine ⟨n, x, y, prev, ?_⟩
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega

/-- If two preceding B states exist, the earlier one must already
have a fixed counter. The exceptional value 2 shifts the exponent by one. -/
private lemma two_back (m z w q b j x y : ℕ) (earlier : run m = some (.B z w))
    (hb : b = 5 ∨ b = 7) (hit : 7*q + b + j + 7 = 24 * 3^j)
    (low : 9*q+2 ≤ 7*x+3*y) (high : 7*x+3*y ≤ 9*q+4)
    (small : 3*x+2 ≤ 7*z+3*w) (big : 7*z+3*w ≤ 3*x+4)
    (ymin : 5 ≤ y) (ymax : y ≤ 7) : w = 5 ∨ w = 7 := by
  rcases source m z w earlier with initial | ⟨l, basic | special⟩ | ⟨_, _, _, _, stepB⟩
  · exact Or.inr initial.2
  · exfalso
    apply gaps q b j l hb hit
    right; right
    clear hit hb
    omega
  · rcases special with s | s
    · exact s.2
    · exfalso
      apply gaps q b j (l+1) hb hit
      right; right
      rw [pow_succ]
      have hp : 0 < 3^l := by positivity
      clear hit hb
      omega
  · rcases stepB with s | s
    · exact Or.inr s.2.1
    · exact Or.inl s.2.1

theorem main : H1 → H2 → OMA.R_bb25_two_mode_3x_4_R1.H1 := by
  intro one two n q b j atB hb hit
  have away := gaps q b j
  rcases source n _ _ atB with initial | ⟨l, fromA⟩ | ⟨k, x, y, prev, last⟩
  · omega
  · apply away l hb hit
    left
    omega
  rcases source k x y prev with initial | ⟨l, fromA⟩ | ⟨m, z, w, earlier, mid⟩
  · omega
  · apply away l hb hit
    rcases fromA with basic | special
    · right; left; omega
    · right; right; omega
  have fixed := two_back m z w q b j x y earlier hb hit
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  clear hb
  rcases mid with ⟨hz, hy, hx⟩ | ⟨hz, hy, hx⟩
  · refine one m (z/3) w j fixed ?_ ?_
    · rcases last with h | h
      · left; omega
      · right; omega
    · rw [show 3*(z/3)+1 = z by omega]
      exact earlier
  · refine two m (z/3) w j fixed ?_ ?_
    · rcases last with h | h
      · left; omega
      · right; omega
    · rw [show 3*(z/3)+2 = z by omega]
      exact earlier

end OMA.R_bb25_two_mode_3x_4_R1_H1_R1
