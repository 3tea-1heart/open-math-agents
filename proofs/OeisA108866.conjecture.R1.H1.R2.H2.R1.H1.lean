import OMAReductions.R_OeisA108866_conjecture_R1_H1_R2_H2_R1
open Nat (beq ble ble_eq)

-- Credit: @mjkang-estrella
-- https://oeis.org/A108866 and the Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/108866.lean
-- https://lefttosolve.com/p/OeisA108866.conjecture.R1.H1.R2.H2.R1.H1
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA108866.conjecture.R1.H1.R2.lean
--
-- For each prime p from 19 to 300 the square already has valuation
-- below three. Compute the weighted harmonic sum multiplied by n = p².
-- Each block represents a fraction, with powers of two starting afresh
-- at the left end. Joining two blocks is exact cross multiplication
-- and a shift. The balanced computation keeps the intermediate products
-- small. The pair (A,B) at the root satisfies A - 2B = B p² R(p²).
-- Thus one noncongruence modulo p^5 suffices, without assuming that the
-- rational is in lowest terms. Python supplied the list of primes, and
-- Lean checks completeness and all the arithmetic.

open Finset OeisA108866

namespace SquareHarmonic

private def merge (t : ℕ) (L R : ℕ × ℕ) : ℕ × ℕ :=
  (L.1 * R.2 + (R.1 * L.2 <<< t), L.2 * R.2)

private def piece (n i : ℕ) : ℕ × ℕ :=
  let g := Nat.gcd n (i+1)
  (2*(n/g),(i+1)/g)

private def pack (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,i => if ble n i then (0,1) else piece n i
  | h+1,i => if ble n i then (0,1) else
    let t := 2^h
    merge t (pack n h i) (pack n h (i+t))

private def check (p : ℕ) : Bool :=
  let ab := pack (p*p) 17 0
  !beq (ab.1 % p^5) ((2*ab.2) % p^5)

private noncomputable def part (n i t : ℕ) : ℚ :=
  ∑ j ∈ range t, if i+j < n then (2:ℚ)^(j+1) * n / (↑(i+j+1 : ℕ) : ℚ) else 0

private lemma zero_part {n i : ℕ} (h : n ≤ i) (t : ℕ) : part n i t = 0 :=
  sum_eq_zero fun j _ => if_neg (by omega)

private lemma add_part (n i t : ℕ) :
    part n i (t+t) = part n i t + (2:ℚ)^t * part n (i+t) t := by
  unfold part
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Nat.add_assoc i t j]
  split
  · rw [Nat.add_assoc t j 1, pow_add]
    ring
  simp

private lemma single_part (n i : ℕ) (h : i < n) :
    ((piece n i).1 : ℚ) = (piece n i).2 * part n i 1 := by
  simp only [piece,part,sum_range_one,Nat.add_zero,if_pos h]
  let g := Nat.gcd n (i+1)
  have h₁ : (↑(n/g) : ℚ) * g = n := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n (i+1))
  have h₂ : (↑((i+1)/g) : ℚ) * g = ↑(i+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n (i+1))
  have h₃ : (↑(i+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc,eq_div_iff h₃]
  push_cast at *
  change 2 * (↑(n/g) : ℚ) * (↑i + 1) = ↑((i+1)/g) * (2 * ↑n)
  linear_combination 2 * (↑((i+1)/g) : ℚ) * h₁ - 2 * (↑(n/g) : ℚ) * h₂

private lemma sound (n h i : ℕ) :
    ((pack n h i).1 : ℚ) = (pack n h i).2 * part n i (2^h) := by
  induction h generalizing i with
  | zero =>
    rw [pack,pow_zero]
    split
    next he => simp [zero_part (ble_eq.mp he)]
    next he => exact single_part n i (lt_of_not_ge (fun v => he (ble_eq.mpr v)))
  | succ h ih =>
    rw [pack]
    split
    next he => simp [zero_part (ble_eq.mp he)]
    simp only [merge,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [ih i,ih (i+2^h),pow_succ,mul_two,add_part]
    ring

private lemma all_part {n t : ℕ} (hn : 0 < n) (h : n ≤ t) :
    part n 0 t = n * ratExpression n + 2 := by
  rw [show t = n + (t-n) by omega]
  unfold part ratExpression
  rw [sum_range_add,if_pos hn,mul_add,mul_sum]
  have hz : (↑n : ℚ) ≠ 0 := by positivity
  have hh : (↑n : ℚ) * (-2 / ↑n) = -2 := by field_simp
  rw [hh,add_right_comm,neg_add_cancel,zero_add]
  have tail : (∑ j ∈ range (t-n), if 0 + (n+j) < n then
      (2:ℚ)^(n+j+1)*n/(↑(0+(n+j)+1:ℕ):ℚ) else 0) = 0 :=
    sum_eq_zero fun _ _ => if_neg (by omega)
  rw [tail, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [Nat.zero_add,if_pos (mem_range.1 hj)]
  push_cast
  ring

private lemma low {p : ℕ} (hp : p.Prime) (hm : p ≤ 300) (hc : check p)
    (hh : 3 ≤ padicValRat p (ratExpression (p^2))) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ab := pack (p*p) 17 0
  let z : ℤ := (ab.1:ℤ) - (↑(2*ab.2 : ℕ) : ℤ)
  have hn : ¬ (↑(p^5 : ℕ) : ℤ) ∣ z := by
    intro hd
    have h : (2*ab.2) ≡ ab.1 [MOD p^5] := Nat.modEq_iff_dvd.2 hd
    have ht := Nat.beq_refl (ab.1 % p^5)
    change (2*ab.2) % p^5 = ab.1 % p^5 at h
    change (!beq (ab.1 % p^5) ((2*ab.2) % p^5)) = true at hc
    rw [h,ht] at hc
    contradiction
  have hz : z ≠ 0 := fun ht => hn (ht.symm ▸ dvd_zero _)
  have he : (z:ℚ) = ((p:ℚ)^2 * ratExpression (p^2)) * ab.2 := by
    have ha := sound (p*p) 17 0
    rw [all_part (Nat.mul_pos hp.pos hp.pos) (by
      have := Nat.mul_le_mul hm hm
      exact this.trans (by decide))] at ha
    change (ab.1 : ℚ) = ab.2 * (↑(p*p : ℕ) * ratExpression (p*p) + 2) at ha
    unfold z
    push_cast at ha ⊢
    rw [ha, pow_two p]
    ring
  have hne : (z:ℚ) ≠ 0 := by exact_mod_cast hz
  rw [he,mul_ne_zero_iff,mul_ne_zero_iff] at hne
  have hval : 5 ≤ padicValRat p (z : ℚ) := by
    rw [he,padicValRat.mul (mul_ne_zero hne.1.1 hne.1.2) hne.2,
      padicValRat.mul hne.1.1 hne.1.2,padicValRat.pow,padicValRat.self hp.one_lt,
      padicValRat.of_nat]
    omega
  rw [padicValRat.of_int] at hval
  change 5 ≤ (↑(padicValNat p z.natAbs) : ℤ) at hval
  exact hn (Int.natCast_dvd.2 ((padicValNat_dvd_iff_le (Int.natAbs_ne_zero.2 hz)).2
    (by omega)))
theorem ckd1 (ν0 : _) (h : check ν0 := by decide +kernel) :
    check ν0 := h

set_option maxHeartbeats 24000000 in
section
private def checked19 := ckd1 19
private def checked23 := ckd1 23
private def checked29 := ckd1 29
private def checked31 := ckd1 31
private def checked37 := ckd1 37
private def checked41 := ckd1 41
private def checked43 := ckd1 43
private def checked47 := ckd1 47
private def checked53 := ckd1 53
private def checked59 := ckd1 59
private def checked61 := ckd1 61
private def checked67 := ckd1 67
private def checked71 := ckd1 71
private def checked73 := ckd1 73
private def checked79 := ckd1 79
private def checked83 := ckd1 83
private def checked89 := ckd1 89
private def checked97 := ckd1 97
private def checked101 := ckd1 101
private def checked103 := ckd1 103
private def checked107 := ckd1 107
private def checked109 := ckd1 109
private def checked113 := ckd1 113
private def checked127 := ckd1 127
private def checked131 := ckd1 131
private def checked137 := ckd1 137
private def checked139 := ckd1 139
private def checked149 := ckd1 149
private def checked151 := ckd1 151
private def checked157 := ckd1 157
private def checked163 := ckd1 163
private def checked167 := ckd1 167
private def checked173 := ckd1 173
private def checked179 := ckd1 179
private def checked181 := ckd1 181
private def checked191 := ckd1 191
private def checked193 := ckd1 193
private def checked197 := ckd1 197
private def checked199 := ckd1 199
private def checked211 := ckd1 211
private def checked223 := ckd1 223
private def checked227 := ckd1 227
private def checked229 := ckd1 229
private def checked233 := ckd1 233
private def checked239 := ckd1 239
private def checked241 := ckd1 241
private def checked251 := ckd1 251
private def checked257 := ckd1 257
private def checked263 := ckd1 263
private def checked269 := ckd1 269
private def checked271 := ckd1 271
private def checked277 := ckd1 277
private def checked281 := ckd1 281
private def checked283 := ckd1 283
private def checked293 := ckd1 293
end

private lemma all_checked (p : ℕ) (hp : p.Prime) (hl : 17 < p) (hu : p ≤ 300) :
    check p := by
  have ht : (List.range 301).all (fun i =>
      decide (i.Prime → 17 < i → i ∈ [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293])) = true := by decide +kernel
  have hm := of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.2 (by omega))) hp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [checked19, checked23, checked29, checked31, checked37, checked41, checked43, checked47, checked53, checked59, checked61, checked67, checked71, checked73, checked79, checked83, checked89, checked97, checked101, checked103, checked107, checked109, checked113, checked127, checked131, checked137, checked139, checked149, checked151, checked157, checked163, checked167, checked173, checked179, checked181, checked191, checked193, checked197, checked199, checked211, checked223, checked227, checked229, checked233, checked239, checked241, checked251, checked257, checked263, checked269, checked271, checked277, checked281, checked283, checked293]

end SquareHarmonic
open SquareHarmonic in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro p e hm hp hl _ hh
  exact (low hp hm (all_checked p hp hl hm) hh).elim
