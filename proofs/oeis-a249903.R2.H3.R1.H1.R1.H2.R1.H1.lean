import OMAReductions.R_oeis_a249903_R2_H3_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.PowModTotient

/-!
# A249903, a kernel certificate through t = 400

Credit: @retiredrats
Source: https://oeis.org/A249903
The moduli build on @HelpfulEngineer's sieve (#301135). The
desk note by @MonMothma1ABY reported an experimental Fermat test.
Here the sieve first reduces the list to four. For these four
we test the plus term at base 2, cubing once per power of 3 in
the exponent. All arithmetic, including sieve coverage, is checked
by the kernel.
-/

namespace RepunitScreen

private def cubes (p : ℕ) : ℕ → ℕ
  | 0 => 4 % p
  | k+1 => (cubes p k)^3 % p

private theorem value (p k : ℕ) : cubes p k = 4^(3^k) % p := by
  induction k with
  | zero => simp [cubes]
  | succ k ih =>
    rw [cubes, ih, pow_succ 3 k, pow_mul, ← Nat.pow_mod]

private theorem obstruction (e : ℕ) (bad : cubes (2*3^e+1) e ≠ 1) :
    ¬ (2*3^e+1).Prime := by
  intro pr
  have pos : 0 < 3^e := Nat.pow_pos (by decide)
  have h : Nat.Coprime 2 (2*3^e+1) :=
    (pr.coprime_iff_not_dvd.mpr (fun d =>
      (not_le_of_gt (show 2 < 2*3^e+1 by omega)) (Nat.le_of_dvd (by decide) d))).symm
  have a := Nat.pow_totient_mod_eq_one pr.one_lt h
  rw [Nat.totient_prime pr, Nat.add_sub_cancel, pow_mul] at a
  rw [value] at bad
  exact bad a

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem last : ¬ (2*3^(30*390)+1).Prime :=
  obstruction _ (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem rest : ¬ (2*3^(30*65)+1).Prime ∧
    ¬ (2*3^(30*117)+1).Prime ∧ ¬ (2*3^(30*170)+1).Prime :=
  ⟨obstruction _ (by decide +kernel), obstruction _ (by decide +kernel),
    obstruction _ (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : OMA.R_oeis_a249903_R2_H3_R1_H1_R1_H2_R1.H1 := by
  let Q := ([17, 23, 43, 47, 59, 83, 89, 107, 113, 127, 137,
      167, 179, 223, 227, 233, 251, 257, 263, 283, 353, 359,
      431, 439, 499, 587, 643, 659, 683, 727, 739, 911, 929,
      953, 971, 977, 1091, 1093, 1193, 1223, 1399, 1579, 1597, 1669,
      1753, 1777, 1871, 1979, 2113, 2657, 2731, 2833, 2999, 3251, 3253,
      3331, 3391, 4217, 4657, 4871, 4933, 5441, 5737, 5843, 6361, 6563,
      6679, 7433, 7451, 8191, 8681, 11243, 12203, 16631, 24407, 27409, 27673,
      34513, 43573, 43777, 50077, 64553, 75407, 76631, 89329, 125201, 131707, 132367,
      171707, 221101, 603901, 627119, 797161, 926657, 2904329, 5155067, 11465483] : List ℕ).prod
  have covered : ∀ i : Fin 401, 37 < i.val →
      let x := 3^(30*i.val)
      ((2*x-1)*(2*x+1)*((3*x-1)/2)).Coprime Q →
        i.val = 65 ∨ i.val = 117 ∨ i.val = 170 ∨ i.val = 390 := by
    decide +kernel
  intro t ht bound x cop
  have four : t = 65 ∨ t = 117 ∨ t = 170 ∨ t = 390 :=
    covered ⟨t, by omega⟩ ht cop
  rcases four with rfl|rfl|rfl|rfl
  · exact rest.1
  · exact rest.2.1
  · exact rest.2.2
  · exact last

end RepunitScreen

theorem OMA.solution : OMA.R_oeis_a249903_R2_H3_R1_H1_R1_H2_R1.H1 :=
  RepunitScreen.checked
