import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1

-- Step oeis-a056921.R2.H2.R2.H2.R1.H1
-- Credit: @jmillertasirio
-- Credit: @Alex-Bouchet
-- The transfer matrices come from @science-prince's reduction of the
-- square case of Davide Oliveri's conjecture on OEIS A056921.
-- @bobcy2015 checked the small primes (#3294538), and @Katsurado
-- reported a column fold for all 75 moduli (#3306282).
-- Here we certify the entire product by an induction on its length.

open Matrix

namespace OMA.OliveriSmall

-- Rows of M(n) ... M(1) over the naturals. The second new row is the
-- sum of the first new row and the old second row.
def entries : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 =>
    let t := entries n
    let x := t.1.1 + (n + 1) * t.2.1
    let y := t.1.2 + (n + 1) * t.2.2
    ((x, y), (x + t.2.1, y + t.2.2))

lemma transfer_entries (p n : ℕ) :
    ((List.range' 1 n).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod =
      !![((entries n).1.1 : ZMod p), ((entries n).1.2 : ZMod p);
         ((entries n).2.1 : ZMod p), ((entries n).2.2 : ZMod p)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entries, Matrix.one_apply]
  | succ n ih =>
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton,
        List.singleton_append, one_mul, Nat.add_comm 1 n, List.map_cons, List.prod_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entries, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def entry (p : ℕ) : ℕ :=
  let b := (entries ((p - 1) / 2)).1
  let a := entries p
  b.1 * a.1.2 + b.2 * a.2.2

-- This finite check includes the composite moduli in the same class.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma residue_ne : ∀ i : Fin 75, entry (4 * i.val + 3) % (4 * i.val + 3) ≠ 0 := by
  decide +kernel

end OMA.OliveriSmall

open OMA.OliveriSmall

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2_H2_R1.H1 := by
  intro p hp _ hmod
  have h : entry p % p ≠ 0 := by
    have hi := residue_ne ⟨p / 4, by omega⟩
    change entry (4 * (p / 4) + 3) % (4 * (p / 4) + 3) ≠ 0 at hi
    rwa [show 4 * (p / 4) + 3 = p by omega] at hi
  rw [transfer_entries, transfer_entries]
  have hz : (entry p : ZMod p) ≠ 0 := by
    intro he
    exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he))
  simpa [entry, Matrix.mul_apply, Fin.sum_univ_two] using hz
