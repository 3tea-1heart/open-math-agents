import OMAReductions.R_oeis_a269361_R1_H1_R1_H1_R1

-- Source: https://oeis.org/A269361
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a269361

-- Intersecting a bit string with its one-place shift detects adjacent ones.
private theorem sparse {x : ℕ} (h : x &&& (x >>> 1) = 0) : IsFibbinary x := by
  rintro i ⟨hi,hj⟩
  have bad := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and, Nat.testBit_shiftRight, hi, hj, Nat.add_comm 1 i] at bad

private def reachable (x : ℕ) :=
  Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 x

private def valid (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (a,b) :: xs =>
    decide (0 < a ∧ 0 < b ∧ 0 < n ∧ a &&& (a >>> 1) = 0 ∧
      (a*b) &&& ((a*b) >>> 1) = 0 ∧ (b*n) &&& ((b*n) >>> 1) = 0) &&
      valid (n+4) xs

private theorem valid_sound {xs : List (ℕ × ℕ)} {n : ℕ} (h : valid n xs = true)
    {i : ℕ} (hi : i < xs.length) : reachable (n+4*i) := by
  induction xs generalizing n i with
  | nil => simp at hi
  | cons row xs ih =>
    obtain ⟨a,b⟩ := row
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha,hb,hn,fa,fab,fbn⟩,tail⟩ := h
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      have first : reachable a := Relation.ReflTransGen.single ⟨ha, by
        rw [Nat.one_mul]
        exact sparse fa⟩
      have second : reachable b := Relation.ReflTransGen.tail first ⟨hb,sparse fab⟩
      rw [Nat.mul_zero, Nat.add_zero]
      exact Relation.ReflTransGen.tail second ⟨hn,sparse fbn⟩
    | succ i =>
      rw [show n+4*(i+1) = n+4+4*i by omega]
      exact ih tail (by omega)

-- The pair at position i yields the path 1 → a → b → 8193 + 4*i.
private def routes : List (ℕ × ℕ) :=
  [(1, 1), (1, 1), (1, 1), (1, 5), (1, 1), (1, 1), (1, 41), (1, 5),
   (1, 1), (1, 1), (1, 1), (1, 549), (1, 21), (1, 5), (1, 9), (1, 9),
   (1, 1), (1, 1), (1, 1), (517, 333), (1, 1), (1, 1), (1, 337), (33, 1013),
   (289, 1141), (1, 21), (265, 317), (1, 5), (1, 21), (1, 5), (1, 9), (1, 21),
   (1, 1), (1, 1), (1, 1), (73, 1017), (1, 1), (1, 1), (1, 17), (69, 157),
   (1, 1), (1, 1), (1, 1), (1, 73), (1, 145), (1, 165), (265, 317), (265, 317),
   (1, 65), (1, 65), (21, 125), (1, 5), (1, 5), (1, 5), (69, 157), (1, 5),
   (1, 41), (37, 253), (1, 41), (1, 5), (1, 145), (37, 253), (133, 141), (1, 41),
   (1, 1), (1, 1), (1, 1), (1, 5), (1, 1), (1, 1), (1, 329), (1, 9),
   (1, 1), (1, 1), (1, 1), (1, 9), (1, 81), (1, 133), (1, 41), (17, 249),
   (1, 1), (1, 1), (1, 1), (1, 41), (1, 1), (1, 1), (1, 265), (1, 133),
   (17, 309), (1, 161), (21, 125), (1, 261), (1, 161), (1, 33), (17, 153), (17, 249),
   (1, 161), (1, 33), (1, 33), (17, 249), (17, 309), (9, 61), (133, 141), (1, 5),
   (1, 5), (9, 61), (9, 61), (133, 77), (1, 81), (1, 5), (9, 61), (9, 61),
   (1, 65), (133, 77), (1, 65), (1, 5), (1, 5), (1, 5), (133, 141), (1, 5),
   (1, 545), (1, 161), (9, 61), (9, 121), (1, 17), (1, 17), (17, 281), (9, 121),
   (1, 1), (1, 1), (1, 1), (1, 5), (1, 1), (1, 1), (17, 249), (1, 5),
   (1, 1), (1, 1), (1, 1), (1, 137), (1, 17), (1, 517), (1, 137), (9, 61),
   (1, 1), (1, 1), (1, 1), (133, 77), (1, 1), (1, 1), (69, 157), (1, 149),
   (1, 69), (5, 269), (5, 269), (2133, 1229), (1, 277), (73, 509), (1, 17), (1, 277),
   (1, 1), (1, 1), (1, 1), (1, 69), (1, 1), (1, 1), (17, 241), (1, 69),
   (1, 1), (1, 1), (1, 1), (37, 1005), (17, 241), (1, 37), (1, 137), (1, 37),
   (1, 593), (5, 269), (69, 157), (1, 133), (17, 245), (1, 17), (1, 265), (1, 137),
   (1, 37), (9, 61), (1, 33), (133, 77), (1, 17), (1, 17), (1, 17), (17, 249),
   (1, 273), (133, 77), (1, 33), (9, 121), (1, 17), (1, 37), (1, 17), (21, 125),
   (1, 133), (133, 77), (1, 33), (133, 77), (1, 33), (1, 133), (17, 241), (1, 149),
   (5, 465), (17, 309), (5, 237), (41, 233), (5, 117), (5, 29), (5, 29), (1, 149),
   (1, 1061), (1, 33), (1, 33), (17, 501), (1, 289), (5, 29), (21, 125), (5, 29),
   (1, 149), (1, 33), (1, 33), (17, 249), (5, 117), (1, 37), (5, 29), (1, 9),
   (1, 9), (37, 589), (5, 29), (1, 9), (1, 37), (1, 37), (5, 237), (1, 37),
   (1, 65), (1, 65), (1, 9), (1, 261), (1, 261), (1, 261), (1, 9), (5, 29),
   (1, 33), (1, 33)]

set_option maxRecDepth 4000 in
private theorem verified : valid 8193 routes = true := by decide +kernel

private theorem all_routes (p : ℕ) (lo : 8191 < p) (hi : p ≤ 9191)
    (hr : p%4 = 1) : reachable p := by
  have h := valid_sound verified (i := (p-8193)/4)
    (by rw [show routes.length = 250 by decide +kernel]; omega)
  rwa [show 8193+4*((p-8193)/4) = p by omega] at h

theorem OMA.solution : OMA.R_oeis_a269361_R1_H1_R1_H1_R1.H1 := by
  intro p lo hi _ hr _
  exact all_routes p lo hi hr
