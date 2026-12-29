import OMAStatements.S_oeis_a110734
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination

/-!
For the number D+1, the original two ones contribute 1+D². The
inserted digits split into two blocks of equal length. Modulo D+1
we have D = -1, and the blocks are too small for any carry.
-/

open Nat

private lemma bound (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    11 * ofDigits 100 l + 1 ≤ 100 ^ l.length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    rw [ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  rintro ⟨N, h⟩
  let r := N+1
  let D := 100^r
  have hd : N+1 < D := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 100) r)
  obtain ⟨l, len, digits, dvd⟩ := h (D+1) (by omega) (by omega)
  have e : D = 10 * 10^(2*N+1) := by
    change (10^2)^r = _
    rw [← pow_mul, ← Nat.pow_succ']
    congr 1
  have repr : Nat.digits 10 (D+1) = 1 :: (List.replicate (2*N+1) 0 ++ [1]) := by
    rw [add_comm, e, digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    simpa using digits_base_pow_mul (k := 2*N+1) (b := 10) (m := 1) (by decide) (by decide)
  rw [repr] at len dvd
  simp at len
  obtain ⟨a,b,rfl,ha,hb⟩ : ∃ a b : List ℕ, l = a ++ b ∧ a.length = r ∧ b.length = r :=
    ⟨l.take r, l.drop r, (List.take_append_drop r l).symm, by simp; omega, by simp; omega⟩
  simp only [List.forall_mem_append] at digits
  have A := bound a digits.1
  have B := bound b digits.2
  rw [ha] at A
  rw [hb] at B
  have sq : 100 * 100^(2*N+1) = D^2 := by
    dsimp [D]
    rw [← pow_mul, ← Nat.pow_succ']
    congr 1
    omega
  simp [ofDigits_cons, ofDigits_append, ha, sq] at dvd
  let L := ofDigits 100 a
  let H := ofDigits 100 b
  obtain ⟨q,hq⟩ := dvd
  have eq : 1+(D:ℤ)^2+10*(L+D*H) = (D+1)*q := by exact_mod_cast hq
  have hm : 10*H ≡ 2+10*L [MOD D+1] := by
    refine modEq_iff_dvd.mpr ⟨(q:ℤ)-(D-1+10*H), ?_⟩
    push_cast
    linear_combination eq
  have := hm.eq_of_lt_of_lt (by omega) (by omega)
  omega
