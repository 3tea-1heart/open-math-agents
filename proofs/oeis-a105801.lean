import OMAStatements.S_oeis_a105801
import Mathlib.Data.Nat.ModEq

/-!
Keep 5x+1 and 5y+1 divisible by the same power of three.
Starting at an even x distinct from y, averaging halves the distance
until an odd sum occurs. Two consecutive odd sums raise the power.
-/
open OMA.S_oeis_a105801

private def P (k x : ℕ) := 3^k ∣ 5*x+1
private abbrev u := orbit (1,2)
private def Q (k n : ℕ) := P k (u n).1 ∧ P k (u n).2
private def Good (n : ℕ) := (u n).1 % 2 = 0 ∧ (u n).1 ≠ (u n).2

private lemma up {k x y} (hx : P k x) (hy : P k y) : P (k+1) (3*(x+y)+1) := by
  unfold P
  rw [pow_succ', show 5*(3*(x+y)+1)+1 = 3*((5*x+1)+(5*y+1)) by omega]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_add hx hy)

private lemma down {k x} (h : P (k+1) x) : P k x :=
  Nat.dvd_trans (pow_dvd_pow 3 (Nat.le_succ k)) h

private lemma keep {k n} (h : Q k n) : Q k (n+1) := by
  obtain ⟨hx,hy⟩ := h
  refine ⟨hy, show P k (next (u n).1 (u n).2) from ?_⟩
  unfold next
  split
  · apply (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_right
    convert Nat.dvd_add hx hy using 1
    omega
  · exact down (up hx hy)

private lemma raiseLevel {k n} (hg : Good n) (h : Q k n) :
    ∃ m, Good m ∧ Q (k+1) m := by
  let x := (u n).1
  let y := (u n).2
  obtain ⟨he,hn⟩ := hg
  have e : u (n+1) = (y,next x y) := rfl
  by_cases hxy : (x+y)%2 = 0
  · simp [next, hxy] at e
    exact raiseLevel (n := n+1) (by rw [Good,e]; dsimp; constructor <;> omega) (keep h)
  · let z := 3*(x+y)+1
    have hz : (y+z)%2 ≠ 0 := by omega
    have f : u (n+2) = (z,3*(y+z)+1) := by
      change step (u (n+1)) = _
      rw [e]
      simp only [step, next, if_neg hxy]
      exact congrArg (Prod.mk z) (if_neg hz)
    have h₁ := up h.1 h.2
    refine ⟨n+2, ?_, ?_⟩
    · rw [Good,f]; dsimp; constructor <;> omega
    · rw [Q,f]; exact ⟨h₁,up h.2 (down h₁)⟩
termination_by (u n).1 - (u n).2 + ((u n).2 - (u n).1)
decreasing_by simp only [e, next, if_pos hxy]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a105801.main := by
  intro k _
  have levels (j) : ∃ m, Good m ∧ Q j m := by
    induction j with
    | zero => exact ⟨1, by unfold Good; decide, by simp [Q,P]⟩
    | succ j ih =>
      obtain ⟨m,g,h⟩ := ih
      exact raiseLevel g h
  obtain ⟨m,_,h⟩ := levels k
  refine ⟨m, (u m).1 % 3^k, ?_⟩
  rintro (_ | n) hn
  · omega
  have hn' : m ≤ n := by omega
  have q : Q k n := Nat.le_induction h (fun _ _ ih => keep ih) n hn'
  have zero {x} (p : P k x) := (Nat.modEq_zero_iff_dvd).2 (show 3^k ∣ 5*x+1 from p)
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 5))
    (Nat.ModEq.add_right_cancel' 1 ((zero q.1).trans (zero h.1).symm))
