import OMAStatements.S_oeis_a269620
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace A269620Proof

open OMA.S_oeis_a269620

open scoped Classical

abbrev Word (n : ℕ) := Fin 4 → Fin (n + 1)

private def tuple {α : Type*} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem valid_iff {n : ℕ} (w : Word n) :
    valid w ↔ (pair w 0 → pair w 1 → allowed w 0 1) ∧
      (pair w 1 → pair w 2 → allowed w 1 2) ∧
      (pair w 0 → ¬ pair w 1 → pair w 2 → allowed w 0 2) := by
  constructor
  · intro h
    refine ⟨fun h0 h1 => h 0 1 (by decide) h0 h1 ?_,
      fun h1 h2 => h 1 2 (by decide) h1 h2 ?_,
      fun h0 h1 h2 => h 0 2 (by decide) h0 h2 ?_⟩
    · intro k h0 h1
      simp only [Fin.lt_def] at h0 h1
      omega
    · intro k h1 h2
      simp only [Fin.lt_def] at h1 h2
      omega
    · intro k hk1 hk2
      have h : k = 1 := by
        apply Fin.ext
        simp only [Fin.lt_def] at hk1 hk2
        omega
      rwa [h]
  · intro h i j hij hi hj hk
    fin_cases i <;> fin_cases j <;> try (norm_num [Fin.lt_def] at hij)
    · exact h.1 hi hj
    · exact h.2.2 hi (hk 1 (by decide) (by decide)) hj
    · exact h.2.1 hi hj

private noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

private def paired {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 2 = w 3

private def same {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3

private def up2 {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 2 = w 3 ∧ (w 0).val + 2 = (w 2).val

private def down1 {n : ℕ} (w : Word n) : Prop :=
  w 0 = w 1 ∧ w 2 = w 3 ∧ (w 2).val + 1 = (w 0).val

set_option maxHeartbeats 2000000 in
private theorem indicators {n : ℕ} (w : Word n) :
    ind (valid w) = 1 - ind (paired w) + ind (same w) + ind (up2 w) + ind (down1 w) := by
  simp [ind, valid_iff, pair, allowed, paired, same, up2, down1, Fin.ext_iff]
  split_ifs <;> omega

private def translate {n width : ℕ} (x : Fin (n + 1 - width)) (offset : Fin (width + 1)) :
    Fin (n + 1) :=
  ⟨x.val + offset.val, by have hx := x.isLt; have ho := offset.isLt; omega⟩

private theorem paired_card (n : ℕ) :
    Nat.card {w : Word n // paired w} = (n + 1) * (n + 1) := by
  let word : Fin (n + 1) × Fin (n + 1) → Word n := fun t => tuple t.1 t.1 t.2 t.2
  let e : {w : Word n // paired w} ≃ Fin (n + 1) × Fin (n + 1) := {
    toFun := fun w => (w.1 0, w.1 2)
    invFun := fun t => ⟨word t, by simp [word, tuple, paired]⟩
    left_inv := fun w => by
      have h := w.2
      simp [paired, Fin.ext_iff] at h
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [word, tuple, Fin.ext_iff] <;> omega
    right_inv := fun _ => rfl }
  simpa only [Nat.card_fin, Nat.card_prod] using Nat.card_congr e

private theorem same_card (n : ℕ) :
    Nat.card {w : Word n // same w} = (n + 1) := by
  let word : Fin (n + 1) → Word n := fun t => tuple t t t t
  let e : {w : Word n // same w} ≃ Fin (n + 1) := {
    toFun := fun w => w.1 0
    invFun := fun t => ⟨word t, by simp [word, tuple, same]⟩
    left_inv := fun w => by
      have h := w.2
      simp [same, Fin.ext_iff] at h
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [word, tuple, Fin.ext_iff] <;> omega
    right_inv := fun _ => rfl }
  simpa only [Nat.card_fin] using Nat.card_congr e

private theorem up2_card (n : ℕ) :
    Nat.card {w : Word n // up2 w} = (n - 1) := by
  let word : Fin (n - 1) → Word n := fun t => tuple (translate (width := 2) t 0) (translate (width := 2) t 0) (translate (width := 2) t 2) (translate (width := 2) t 2)
  let e : {w : Word n // up2 w} ≃ Fin (n - 1) := {
    toFun := fun w => ⟨(w.1 0).val, by
      have h := w.2
      simp [up2, Fin.ext_iff] at h
      have hb := (w.1 2).isLt
      omega⟩
    invFun := fun t => ⟨word t, by simp [word, tuple, translate, up2]⟩
    left_inv := fun w => by
      have h := w.2
      simp [up2, Fin.ext_iff] at h
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [word, tuple, translate, Fin.ext_iff] <;> omega
    right_inv := fun _ => rfl }
  simpa only [Nat.card_fin] using Nat.card_congr e

private theorem down1_card (n : ℕ) :
    Nat.card {w : Word n // down1 w} = n := by
  let word : Fin n → Word n := fun t => tuple (translate (width := 1) t 1) (translate (width := 1) t 1) (translate (width := 1) t 0) (translate (width := 1) t 0)
  let e : {w : Word n // down1 w} ≃ Fin n := {
    toFun := fun w => ⟨(w.1 2).val, by
      have h := w.2
      simp [down1, Fin.ext_iff] at h
      have hb := (w.1 0).isLt
      omega⟩
    invFun := fun t => ⟨word t, by simp [word, tuple, translate, down1]⟩
    left_inv := fun w => by
      have h := w.2
      simp [down1, Fin.ext_iff] at h
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [word, tuple, translate, Fin.ext_iff] <;> omega
    right_inv := fun _ => rfl }
  simpa only [Nat.card_fin] using Nat.card_congr e

open scoped BigOperators

private theorem sum_ind {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (∑ x, ind (p x)) = (Nat.card {x // p x} : ℤ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.sum_boole p _

private def poly (x : ℤ) : ℤ :=
  x ^ 4 + 4 * x ^ 3 + 5 * x ^ 2 + 5 * x

private theorem a_poly (n : ℕ) (hn : 0 < n) : a n = poly n := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word n))) rfl
    (fun w _ => indicators w)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind,
    paired_card, same_card, up2_card, down1_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin] at h
  rw [a, if_neg (show n ≠ 0 by omega), h]
  push_cast [Int.ofNat_sub (show 1 ≤ n by omega)]
  unfold poly
  ring

end A269620Proof

open A269620Proof OMA.S_oeis_a269620 PowerSeries in
set_option maxHeartbeats 650000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269620.main := by
  have z : a 0 = 0 := by simp [a]
  constructor
  · rw [mul_comm _ (mk _),show ((1-X)^5 : ℤ⟦X⟧) = 1 - 5*X + 10*X^2 - 10*X^3 + 5*X^4 - X^5 by ring]
    ext (_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat C] <;>
      simp (disch := omega) [z,a_poly,poly]
    ring
  · rintro (_|_|_|_|_|_|m) hn <;> try omega
    simp (disch := omega) [Nat.add_assoc,a_poly,poly]
    ring
