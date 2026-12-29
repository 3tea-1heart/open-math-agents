import OMAReductions.R_oeis_a356378_R1_H2_R1

-- Credit: @Alex-Bouchet
-- Source: https://oeis.org/A356378 (RILO diagonal)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a356378.R1.lean

/-!
A356378, finite returns. Certify 299 of the 301 starts and leave two
explicit long computations. H1 and H2 fix both the starting row and the
proposed return time. The proof does not need minimality of those times.

The table contains positive return witnesses. A zero marks an exception
handled separately. Splitting an iteration into blocks of 256 bounds the
depth of each nested natural number recursion.
-/

namespace OMA.R_oeis_a356378_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℕ → ℕ, x 0 = 170 →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (170 + j) + 3)) →
    x 2645951374 = 2645951544

def H2 : Prop :=
  ∀ x : ℕ → ℕ, x 0 = 251 →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (251 + j) + 3)) →
    x 5136020 = 5136271

private theorem certify (n : ℕ) (x : ℕ → ℕ) (h0 : x 0 = n)
    (hs : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3))
    (t : ℕ) (ht : 0 < t)
    (ok : (let block := fun (r z : ℕ) => Nat.rec (motive := fun _ => ℕ) z
               (fun i a => (2 * a + 1) % (2 * (r + i) + 3)) 256
             let y := Nat.rec (motive := fun _ => ℕ) n
               (fun i a => block (n + 256 * i) a) (t / 256)
             Nat.rec (motive := fun _ => ℕ) y
               (fun i a => (2 * a + 1) % (2 * (n + 256 * (t / 256) + i) + 3)) (t % 256)
               = n + t)) :
    ∃ j, 0 < j ∧ x j = n + j := by
  have slice (k m : ℕ) :
      Nat.rec (motive := fun _ => ℕ) (x k)
        (fun i a => (2 * a + 1) % (2 * (n + k + i) + 3)) m = x (k + m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [ih, Nat.add_succ, hs, Nat.add_assoc n k m]
  have blocks (q : ℕ) :
      Nat.rec (motive := fun _ => ℕ) n
        (fun i z => Nat.rec (motive := fun _ => ℕ) z
          (fun j a => (2 * a + 1) % (2 * (n + 256 * i + j) + 3)) 256) q = x (256 * q) := by
    induction q with
    | zero => exact h0.symm
    | succ q ih =>
      simp only [ih, slice, Nat.mul_succ]
  refine ⟨t, ht, ?_⟩
  dsimp only at ok
  rw [blocks, slice, Nat.div_add_mod] at ok
  exact ok

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a356378_R1_H2_R1.H1 := by
  intro long medium n hn x h0 hs
  have table : ∀ i : Fin 301,
      let n := i.val
      let t := ([1, 12, 3, 20, 2, 21, 5, 10, 53, 30, 12, 53, 9, 3, 79, 247,
                 139, 0, 114, 21, 5, 22, 0, 97, 31, 20, 84, 20, 327, 20, 314, 100,
                 4, 2358, 55, 18, 150, 476, 189, 28, 7971, 223, 8, 16, 3161, 347, 60, 10956,
                 142, 72, 21, 440, 77, 236, 1717, 5654, 566, 265, 327, 421, 417, 122, 49, 1813,
                 8, 71, 2538, 0, 145, 1048, 1068, 5, 51, 92, 7751, 437, 689, 30, 160, 19,
                 10, 0, 201, 8, 903, 62, 0, 135, 55, 3326, 3506, 1403, 162, 220, 3517, 2071,
                 52, 1825, 7, 76, 167, 6805, 2105, 91, 362, 216, 174, 396, 9, 334, 268, 167,
                 240, 19844, 160, 94, 618, 673, 200, 438, 197, 440, 63, 50, 28, 32, 164, 64,
                 247, 2768, 608, 6061, 1588, 5232, 190, 476, 26, 3853, 36, 550, 422, 127, 267, 159,
                 818, 365, 603, 1489, 454, 207, 6, 203, 3820, 54, 454, 53, 333, 6076, 838, 617,
                 12190, 508, 18, 2175, 173, 34, 213, 13207, 62, 56, 0, 966, 465, 71, 2804, 121,
                 1156, 6635, 2408, 23, 0, 301, 84, 536, 2165, 109, 141, 278, 597, 325, 687, 80,
                 307, 67, 757, 37, 2197, 68, 17, 184, 12, 1219, 838, 1753, 2098, 436, 2493, 24,
                 9455, 571, 1773, 64, 4619, 0, 418, 654, 0, 512, 601, 287, 7021, 2004, 150, 7594,
                 6804, 1170, 6721, 2045, 756, 66, 1238, 107, 3562, 1035, 1659, 515, 16569, 86, 3330, 60,
                 215, 2044, 58, 0, 0, 364, 19512, 117, 4950, 38, 13, 0, 78, 381, 145, 93,
                 1785, 34, 12974, 34, 201, 607, 12429, 1203, 13, 1116, 8225, 41, 1105, 11373, 1147, 306,
                 86, 386, 434, 0, 155, 1744, 37, 468, 883, 1329, 1046, 3173, 3468, 279, 703, 173,
                 217, 1207, 16744, 44, 0, 129, 0, 408, 35, 29, 2211, 125, 374] : List ℕ).getD n 0
      n = 170 ∨ n = 251 ∨ n = 17 ∨ n = 22 ∨ n = 67 ∨ n = 81 ∨ n = 86 ∨ n = 180 ∨ n = 213 ∨ n = 216 ∨ n = 243 ∨ n = 244 ∨ n = 275 ∨ n = 292 ∨ n = 294 ∨
      (0 < t ∧
          (let block := fun (r z : ℕ) => Nat.rec (motive := fun _ => ℕ) z
               (fun i a => (2 * a + 1) % (2 * (r + i) + 3)) 256
             let y := Nat.rec (motive := fun _ => ℕ) n
               (fun i a => block (n + 256 * i) a) (t / 256)
             Nat.rec (motive := fun _ => ℕ) y
               (fun i a => (2 * a + 1) % (2 * (n + 256 * (t / 256) + i) + 3)) (t % 256)
               = n + t)) := by
    decide +kernel
  have hit := table ⟨n, Nat.lt_succ_of_le hn⟩
  dsimp only at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨ht, hv⟩
  · exact ⟨2645951374, by decide, long x h0 hs⟩
  · exact ⟨5136020, by decide, medium x h0 hs⟩
  · exact certify 17 x h0 hs 44459 (by decide) (by decide +kernel)
  · exact certify 22 x h0 hs 37851 (by decide) (by decide +kernel)
  · exact certify 67 x h0 hs 201016 (by decide) (by decide +kernel)
  · exact certify 81 x h0 hs 89541 (by decide) (by decide +kernel)
  · exact certify 86 x h0 hs 39011 (by decide) (by decide +kernel)
  · exact certify 180 x h0 hs 21238 (by decide) (by decide +kernel)
  · exact certify 213 x h0 hs 82970 (by decide) (by decide +kernel)
  · exact certify 216 x h0 hs 203097 (by decide) (by decide +kernel)
  · exact certify 243 x h0 hs 74095 (by decide) (by decide +kernel)
  · exact certify 244 x h0 hs 194694 (by decide) (by decide +kernel)
  · exact certify 275 x h0 hs 27216 (by decide) (by decide +kernel)
  · exact certify 292 x h0 hs 21948 (by decide) (by decide +kernel)
  · exact certify 294 x h0 hs 471871 (by decide) (by decide +kernel)
  · exact certify n x h0 hs _ ht hv

end OMA.R_oeis_a356378_R1_H2_R1_H1_R1
