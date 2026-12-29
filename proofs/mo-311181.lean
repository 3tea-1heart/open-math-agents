-- Upstream: statements/mo-311181.lean (declaration OMA.S_mo_311181.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_311181
import Mathlib

namespace SB311181

open OMA.S_mo_311181

lemma sL {α : Type} (g : α → Int) (xs : List α) : sumList g xs = ∑ i : Fin xs.length, g xs[i] := by
  induction xs <;> simp [sumList, Fin.sum_univ_succ, *]

lemma sR (m : Nat) (h : Nat → Int) : sumRange m h = ∑ r ∈ Finset.range m, h r := by
  induction m <;> simp [sumRange, Finset.sum_range_succ, *]

lemma ptq (s n w : Int) :
    (if s < n + 1 then w else 0) - (if s < n then w else 0) = if s = n then w else 0 := by
  split_ifs <;> omega

lemma pt3 {a b n Q w : Int} (hQ : 0 < Q) :
    (if a + b < n * Q then w else 0) =
      (if a / Q + b / Q < n then w else 0) -
        (if a / Q + b / Q = n - 1 then (if Q ≤ a % Q + b % Q then w else 0) else 0) := by
  simp only [← Int.ediv_lt_iff_lt_mul hQ, Int.add_ediv_of_pos hQ]
  split_ifs <;> omega

lemma tele (c0 : Int) (f g : Sparse) (N : Int) (m : Nat) :
    stepConv c0 f g 1 (N + m) - stepConv c0 f g 1 N = sumRange m (fun r => convEval f g (N + r)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange, ← ih]
    simp only [stepConv, convEval, sL, Nat.cast_add_one, ← add_assoc, mul_one, ← ptq,
      Finset.sum_sub_distrib]
    ring

lemma part1 (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) :
    stepConv c0 f g Q (n + 1) - stepConv c0 f g Q n = blockSum f g Q n := by
  simpa only [stepConv, blockSum, add_mul, one_mul, mul_one] using tele c0 f g (n * Q) Q

lemma part2 (c0 : Int) (f g : Sparse) (Q : Nat) (n0 : Int) (l : Nat) :
    stepConv c0 f g Q (n0 + l) =
      stepConv c0 f g Q n0 + sumRange l (fun t => blockSum f g Q (n0 + t)) := by
  induction l with
  | zero => simp [sumRange]
  | succ l ih =>
    have := part1 c0 f g Q (n0 + l)
    simp only [sumRange, Nat.cast_add_one, ← add_assoc]
    omega

lemma part3a (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    stepConv c0 f g Q n = quotientStepConv c0 f g Q n - carryDefect f g Q (n - 1) := by
  simp only [stepConv, quotientStepConv, carryDefect, sL, add_sub_assoc, ← Finset.sum_sub_distrib,
    pt3 (Int.natCast_pos.2 hQ)]
  rfl

lemma part3b (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    blockSum f g Q n =
      quotientConv f g Q n + carryDefect f g Q (n - 1) - carryDefect f g Q n := by
  have e1 := part1 0 f g Q n
  have e2 := part3a 0 f g Q (n + 1) hQ
  have e3 := part3a 0 f g Q n hQ
  have e4 : quotientStepConv 0 f g Q (n + 1) - quotientStepConv 0 f g Q n =
      quotientConv f g Q n := by
    simp only [quotientStepConv, quotientConv, sL, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, ptq]
  rw [add_sub_cancel_right] at e2
  omega

lemma part4a (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int) (h2 : 2 * M ≤ Q)
    (hw : ∀ r : Nat, M ≤ r → r < Q - M → w r = 1) :
    blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n := by
  obtain ⟨K, rfl⟩ : ∃ K, Q = M + K + M := ⟨Q - 2 * M, by omega⟩
  simp only [blockSum, weightedBlockSum, boundaryError, sR, ← Finset.sum_sub_distrib, ← one_sub_mul]
  simp only [Finset.sum_range_add, Nat.add_sub_cancel]
  rw [Finset.sum_eq_zero (s := Finset.range K), add_zero]
  intro r hr
  rw [Finset.mem_range] at hr
  simp [hw (M + r) (by omega) (by omega)]

end SB311181

theorem OMA.solution : type_of% @OMA.S_mo_311181.main := by
  refine ⟨fun c0 f g Q n _ => SB311181.part1 c0 f g Q n,
    fun c0 f g Q l n0 _ => SB311181.part2 c0 f g Q n0 l,
    fun c0 f g Q n hQ => ⟨SB311181.part3a c0 f g Q n hQ, SB311181.part3b f g Q n hQ⟩,
    fun f g Q M w n h2 hw => ⟨SB311181.part4a f g Q M w n h2 hw, fun h1 h1' => ?_⟩, ?_⟩
  · have e := SB311181.part4a f g Q M w n h2 hw
    simp (disch := intro r hr; simp only [h1 r (Finset.mem_range.1 hr), h1' r (Finset.mem_range.1 hr),
      mul_zero]) only [S_mo_311181.boundaryError, SB311181.sR, Finset.sum_eq_zero] at e
    omega
  · decide
