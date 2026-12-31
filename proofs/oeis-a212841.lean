import OMAStatements.S_oeis_a212841

/-!
Source: https://oeis.org/A212841 (OEIS Foundation, CC BY-SA 4.0).
R. H. Hardin supplied the sequence and Colin Barker stated both conjectures.
The counting and coefficient arguments adapt @grp06's proof of A212837.
Here a two-state recurrence replaces enumeration of the valid tags.
-/

open Finset PowerSeries OMA.S_oeis_a212841

-- Count continuations after the letter x. Taking x = k+2 allows every first letter.
private abbrev compatible (k x y : ℕ) := ¬ ((x = 0 ∧ y = k+1) ∨ (x = k+1 ∧ y = 0))

private def ok {k m : ℕ} (x : ℕ) (f : Fin m → Fin (k+2)) : Prop :=
  (∀ i : Fin m, i.val = 0 → compatible k x (f i)) ∧
  ∀ i j : Fin m, j.val = i.val+1 → compatible k (f i) (f j)

private instance {k m x : ℕ} : DecidablePred (ok (k := k) (m := m) x) :=
  fun _ => by unfold ok compatible; infer_instance

-- First coordinate counts all continuations and second those after an extreme.
private def pair (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | m+1 => let (a,b) := pair k m; (k*a+2*b, k*a+b)

private theorem count (k m x : ℕ) :
    (univ.filter (ok (k := k) (m := m) x)).card =
    if x = 0 ∨ x = k+1 then (pair k m).2 else (pair k m).1 := by
  induction m generalizing x with
  | zero =>
    have base : ok (k := k) (m := 0) x = fun _ => True := by ext; simp [ok]
    simp [base, pair]
  | succ m ih =>
    let W := univ.filter (ok (k := k) (m := m+1) x)
    have prepend_ok (b : Fin (k+2)) (f : Fin m → Fin (k+2)) :
        ok x (Fin.cons b f) ↔ compatible k x b ∧ ok b f := by
      simp [ok, Fin.forall_fin_succ]
    have fiber (b : Fin (k+2)) :
        (W.filter (fun f => f 0 = b)).card =
        if compatible k x b then (univ.filter (ok (k := k) (m := m) b)).card else 0 := by
      have step (f : Fin (m+1) → Fin (k+2)) := prepend_ok (f 0) (Fin.tail f)
      simp only [Fin.cons_self_tail] at step
      split_ifs with h
      · refine card_nbij' (fun f => Fin.tail f) (fun f => Fin.cons b f) ?_ ?_ ?_ ?_
        · intro f hf
          obtain ⟨hw, hb⟩ := mem_filter.mp hf
          subst b
          exact mem_filter.mpr ⟨mem_univ _, ((step f).mp (mem_filter.mp hw).2).2⟩
        · intro f hf
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            (prepend_ok b f).mpr ⟨h, (mem_filter.mp hf).2⟩⟩, rfl⟩
        · intro f hf
          rw [← (mem_filter.mp hf).2]
          exact Fin.cons_self_tail _
        · intro f _
          exact Fin.tail_cons _ _
      · apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro f hf
        obtain ⟨hw, hb⟩ := mem_filter.mp hf
        subst b
        exact h ((step f).mp (mem_filter.mp hw).2).1
    have split : W.card = ∑ b : Fin (k+2), (W.filter (fun f => f 0 = b)).card := by
      simpa using (sum_card_fiberwise_eq_card_filter W univ (fun f => f 0)).symm
    rw [split]
    simp_rw [fiber, ih]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have mid (b : Fin k) : b.val ≠ k := by omega
    by_cases h : x = 0 <;> by_cases g : x = k+1 <;>
      simp [compatible, h, g, mid, pair] <;> omega

private def p {R : Type*} [Ring R] (x : R) : R :=
  1-8*x+8*x^2+24*x^3-30*x^4-16*x^5+14*x^6+8*x^7+x^8

private theorem closed {R : Type*} [CommRing R] (n : ℕ) (hn : 0 < n) :
    (a n : R) = p (n : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : a (k+1) = (pair k 8).1 := by
    have e : ok (k := k) (m := 8) (k+2) = fun f =>
        ∀ i j : Fin 8, j.val = i.val+1 → ¬ zn (k+1) (f i) (f j) := by ext; simp [ok, zn, compatible]
    simpa [e, a] using count k 8 (k+2)
  rw [h]
  simp [pair, p]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212841.main := by
  constructor
  · rw [show (1-X : ℚ⟦X⟧)^9 =
      1-X^1*9+X^2*36-X^3*84+X^4*126-X^5*126+X^6*84-X^7*36+X^8*9-X^9 by ring]
    rw [show (1375*X : ℚ⟦X⟧) = X^1*1375 by ring]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_ofNat C, mul_one,
      map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X, coeff_mk]
    by_cases hn : n ≤ 9
    · interval_cases n <;> norm_num [closed, p, coeff_X]
    · simp (disch := omega) [closed, p, Nat.cast_sub, if_neg, if_pos]
      ring
  · intro n hn
    simp (disch := omega) [closed, p, Nat.cast_sub]
    ring