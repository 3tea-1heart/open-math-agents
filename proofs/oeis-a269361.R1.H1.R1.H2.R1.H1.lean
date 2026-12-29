import OMAReductions.R_oeis_a269361_R1_H1_R1_H2_R1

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
      valid (n+12) xs

private theorem valid_sound {xs : List (ℕ × ℕ)} {n : ℕ} (h : valid n xs = true)
    {i : ℕ} (hi : i < xs.length) : reachable (n+12*i) := by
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
      rw [show n+12*(i+1) = n+12+12*i by omega]
      exact ih tail (by omega)

-- The pair at position i yields the path 1 → a → b → 24585 + 12*i.
private def routes : List (ℕ × ℕ) :=
  [(5461, 12289), (21, 397), (85, 389), (21, 197), (43081, 793), (85, 193), (5, 1745), (21, 453),
   (43081, 793), (341, 1541), (681, 385), (5, 213), (5, 109), (5, 53), (5, 53), (673, 393),
   (37, 225), (85, 193), (1, 1353), (5, 53), (5, 109), (85, 3085), (21, 49), (1, 1353),
   (1, 169), (1, 677), (1, 85), (1, 677), (21, 49), (21, 49), (1, 673), (21, 421),
   (337, 441), (341, 769), (41, 425), (661, 1701), (1, 337), (1, 21), (5, 53), (325, 861),
   (161, 105), (5, 221), (1, 21), (85, 773), (649, 841), (165, 1717), (5, 53), (1, 681),
   (5441, 1545), (85, 193), (5, 417), (5, 437), (5, 13), (681, 385), (5, 213), (5, 853),
   (5, 13), (1, 677), (161, 105), (5, 109), (5, 13), (5, 213), (5, 213), (5, 1749),
   (5, 833), (5, 13), (161, 105), (5, 13), (517, 333), (5, 13), (5, 209), (5, 53),
   (81, 217), (341, 1649), (1, 165), (1, 21), (521, 1337), (5, 53), (1, 165), (85, 869),
   (41, 865), (1, 677), (21, 421), (1, 1317), (161, 105), (5, 13), (1, 341), (1, 41),
   (1, 41), (5, 109), (85, 869), (1, 41), (1, 41), (5, 1653), (5, 209), (1, 329),
   (133, 1309), (81, 433), (41, 865), (5, 1653), (5, 205), (1, 21), (1, 21), (681, 409),
   (1, 41), (21, 837), (1, 21), (1, 21), (5, 13), (1, 661), (1, 81), (1, 165),
   (529, 1305), (5, 13), (1, 673), (21, 101), (325, 813), (5, 53), (681, 409), (1, 325),
   (1, 41), (5, 413), (21, 101), (681, 409), (41, 425), (1, 161), (1, 81), (5, 413),
   (325, 813), (1, 321), (1, 645), (21, 421), (521, 1325), (1, 661), (5, 1653), (5, 413),
   (41, 25), (1, 5), (1, 5), (41, 425), (5, 205), (5, 53), (5, 53), (5, 53),
   (273, 2553), (1, 5), (1, 321), (1, 5), (5, 209), (5, 53), (41, 25), (1, 169),
   (85, 797), (1, 5), (1, 5), (1, 5), (21, 397), (5, 13), (85, 401), (329, 201),
   (329, 201), (5, 13), (161, 105), (1, 1349), (41, 25), (5, 13), (1, 21), (1, 21),
   (1, 41), (325, 813), (1, 5), (1, 5), (5, 13), (1, 85), (5, 209), (21, 101),
   (521, 1337), (5, 413), (21, 197), (1, 5), (5257, 1609), (1, 81), (85, 785), (69, 157),
   (5, 13), (21, 49), (1, 81), (265, 313), (69, 2525), (21, 781), (1, 337), (265, 317),
   (265, 317), (1, 337), (1, 649), (329, 201), (5, 205), (1, 21), (21, 49), (1, 21),
   (17, 633), (1, 161), (1, 165), (1, 21), (133, 621), (1, 21), (41, 25), (265, 313),
   (41, 25), (1, 5), (21, 49), (21, 397), (21, 49), (69, 157), (1, 5), (1, 5),
   (1, 41), (21, 49), (169, 97), (1041, 665), (1, 41), (169, 97), (265, 313), (1, 165),
   (85, 193), (21, 197), (1, 5), (2133, 1229), (2593, 809), (681, 385), (681, 385), (325, 1629),
   (133, 77), (33, 625), (673, 393), (1, 41), (1, 1321), (21, 49), (21, 101), (673, 393),
   (133, 621), (133, 77), (1, 325), (8233, 653), (21, 49), (1, 81), (41, 25), (41, 25),
   (265, 317), (1, 81)]

set_option maxRecDepth 4000 in
private theorem verified : valid 24585 routes = true := by decide +kernel

private theorem all_routes (p : ℕ) (lo : 8191 < p) (hi : p ≤ 9191)
    (hr : p%4 = 3) : reachable (3*p) := by
  have h := valid_sound verified (i := (p-8195)/4)
    (by rw [show routes.length = 250 by decide +kernel]; omega)
  rwa [show 24585+12*((p-8195)/4) = (3*p) by omega] at h

theorem OMA.solution : OMA.R_oeis_a269361_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi _ hr _
  exact all_routes p lo hi hr
