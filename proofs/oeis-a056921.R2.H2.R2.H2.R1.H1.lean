import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Keep only the second column. This gives a two-residue recurrence, with
no need to enumerate matrices, use inverses or assume primality. Verify
nonvanishing for all moduli p ≡ 3 (mod 4) below 1024, composite or not.
-/
namespace PeriodColumn

private abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

private def block (p n : ℕ) : Mat p :=
  ((List.range' 1 n).reverse.map (fun k : ℕ =>
    (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Mat p))).prod

-- Apply the next factor to the two coordinates of a single column.
private def run (p : ℕ) (v : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => v
  | k+1 =>
    let t := run p v k
    let x := t.1 + (k+1)*t.2
    (x % p, (x+t.2) % p)

private theorem column (p n : ℕ) (v : ℕ × ℕ) (C : Mat p)
    (hx : (v.1 : ZMod p) = C 0 1) (hy : (v.2 : ZMod p) = C 1 1) :
    ((run p v n).1 : ZMod p) = (block p n * C) 0 1 ∧
    ((run p v n).2 : ZMod p) = (block p n * C) 1 1 := by
  induction n with
  | zero => simpa [run, block] using And.intro hx hy
  | succ n ih =>
    have inc : block p (n+1) = !![1, ((n+1 : ℕ) : ZMod p); 1, ((n+1 : ℕ) : ZMod p)+1] * block p n := by
      simp only [block, List.range'_concat, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, one_mul, Nat.add_comm 1 n]
    rw [inc, Matrix.mul_assoc]
    simp only [run, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih.1, ih.2]
    constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> (simp; all_goals ring)

private def result (p : ℕ) : ℕ :=
  (run p (run p (0,1) p) ((p-1)/2)).1

private theorem evaluates (p : ℕ) :
    (result p : ZMod p) = (block p ((p-1)/2) * block p p) 0 1 := by
  have h := column p p (0,1) 1 (by simp) (by simp)
  rw [Matrix.mul_one] at h
  exact (column p ((p-1)/2) _ _ h.1 h.2).1

private def good (i : ℕ) : Bool :=
  let p := 4*i+3
  decide (result p % p ≠ 0)

private def Covers (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → good i = true

private theorem glue {a b c : ℕ} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro i lo hi
  exact (lt_or_ge i b).elim (l i lo) (fun h => r i h hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block0 : Covers 0 32 := by
  have t : ∀ j : ℕ, j < 32 → good (0+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-0) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block1 : Covers 32 64 := by
  have t : ∀ j : ℕ, j < 32 → good (32+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-32) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block2 : Covers 64 96 := by
  have t : ∀ j : ℕ, j < 32 → good (64+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-64) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block3 : Covers 96 128 := by
  have t : ∀ j : ℕ, j < 32 → good (96+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-96) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block4 : Covers 128 160 := by
  have t : ∀ j : ℕ, j < 32 → good (128+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-128) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block5 : Covers 160 192 := by
  have t : ∀ j : ℕ, j < 32 → good (160+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-160) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block6 : Covers 192 224 := by
  have t : ∀ j : ℕ, j < 32 → good (192+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-192) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block7 : Covers 224 256 := by
  have t : ∀ j : ℕ, j < 32 → good (224+j) = true := by decide +kernel
  intro k lo hi
  simpa only [Nat.add_sub_of_le lo] using t (k-224) (by omega)

private theorem bounded {p : ℕ} (hi : p < 1024) (hp : p % 4 = 3) :
    (block p ((p-1)/2) * block p p) 0 1 ≠ 0 := by
  have t : Covers 0 256 :=
    glue (glue (glue block0 block1) (glue block2 block3))
      (glue (glue block4 block5) (glue block6 block7))
  have h := t (p/4) (by omega) (by omega)
  have e : 4*(p/4)+3 = p := by omega
  simp only [good, e, decide_eq_true_eq] at h
  rw [← evaluates, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  exact h

end PeriodColumn

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2_H2_R1.H1 := by
  intro p hi _ hp
  exact PeriodColumn.bounded (by omega) hp
