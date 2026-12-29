import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1
-- Credit: @asher-lanzone

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro X Y P S d f g p
  dsimp only
  intro hS
  let sx1 : ℚ := ∑ i : Fin 7, X i
  let sx2 : ℚ := ∑ i : Fin 7, X i ^ 2
  let sx3 : ℚ := ∑ i : Fin 7, X i ^ 3
  let sy1 : ℚ := ∑ i : Fin 7, Y i
  let sy2 : ℚ := ∑ i : Fin 7, Y i ^ 2
  let sy3 : ℚ := ∑ i : Fin 7, Y i ^ 3
  let s2 : ℚ := ∑ i : Fin 7, (X i + Y i) ^ 2
  let s3 : ℚ := ∑ i : Fin 7, (X i + Y i) ^ 3
  let sxy : ℚ := (s2 - sx2 - sy2) / 2
  have hy1 : ∀ j : Fin 6, (∑ i : Fin 7, Y (P j i)) = sy1 := fun j =>
    Equiv.sum_comp (P j) Y
  have hy2 : ∀ j : Fin 6, (∑ i : Fin 7, Y (P j i) ^ 2) = sy2 := fun j =>
    Equiv.sum_comp (P j) (fun k => Y k ^ 2)
  have hy3 : ∀ j : Fin 6, (∑ i : Fin 7, Y (P j i) ^ 3) = sy3 := fun j =>
    Equiv.sum_comp (P j) (fun k => Y k ^ 3)
  have hs2 : ∀ j : Fin 6, (∑ i : Fin 7, (X i + Y (P j i)) ^ 2) = s2 := by
    intro j
    calc
      (∑ i : Fin 7, (X i + Y (P j i)) ^ 2)
          = ∑ i : Fin 7, (X (S j i) + Y (S j i)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hS j i]
      _ = s2 := Equiv.sum_comp (S j) (fun k => (X k + Y k) ^ 2)
  have hs3 : ∀ j : Fin 6, (∑ i : Fin 7, (X i + Y (P j i)) ^ 3) = s3 := by
    intro j
    calc
      (∑ i : Fin 7, (X i + Y (P j i)) ^ 3)
          = ∑ i : Fin 7, (X (S j i) + Y (S j i)) ^ 3 :=
            Finset.sum_congr rfl fun i _ => by rw [hS j i]
      _ = s3 := Equiv.sum_comp (S j) (fun k => (X k + Y k) ^ 3)
  have hxy : ∀ j : Fin 6, (∑ i : Fin 7, X i * Y (P j i)) = sxy := by
    intro j
    have hexp : (∑ i : Fin 7, (X i + Y (P j i)) ^ 2) =
        sx2 + 2 * (∑ i : Fin 7, X i * Y (P j i)) + (∑ i : Fin 7, Y (P j i) ^ 2) := by
      dsimp only [sx2]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := hs2 j
    have hy := hy2 j
    dsimp only [sxy]
    linarith
  have hxy2 : ∀ j : Fin 6,
      3 * (∑ i : Fin 7, X i * Y (P j i) ^ 2) =
        s3 - sx3 - sy3 - 3 * (∑ i : Fin 7, X i ^ 2 * Y (P j i)) := by
    intro j
    have hexp : (∑ i : Fin 7, (X i + Y (P j i)) ^ 3) =
        sx3 + 3 * (∑ i : Fin 7, X i ^ 2 * Y (P j i)) +
        3 * (∑ i : Fin 7, X i * Y (P j i) ^ 2) + (∑ i : Fin 7, Y (P j i) ^ 3) := by
      dsimp only [sx3]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := hs3 j
    have hy := hy3 j
    linarith
  refine ⟨d ^ 2 * g * sx2 + 2 * d ^ 2 * f * sxy + 2 * d * f * g * sx1 + d * f ^ 2 * sy1 + 7 * (f ^ 2 * g),
    d ^ 3 * g * sx3 + 3 * d ^ 2 * f * g * sx2 + 3 * d ^ 2 * f ^ 2 * sxy + 3 * d * f ^ 2 * g * sx1 + d * f ^ 3 * sy1 + 7 * (f ^ 3 * g),
    -d ^ 3 * g * (s3 - sx3 - sy3) - 3 * d ^ 2 * g ^ 2 * sxy - d * g ^ 3 * sx1 - d ^ 3 * f * sy3 - 3 * d ^ 2 * f * g * sy2 - 3 * d * f * g ^ 2 * sy1 - 7 * (f * g ^ 3),
    ?_⟩
  intro j
  have hsum7 : ∀ c : ℚ, (∑ _i : Fin 7, c) = 7 * c := fun c => by
    simp
  refine ⟨?_, ?_, ?_⟩
  · have hre : (∑ i : Fin 7, (d * X (p i) + f) ^ 2 * (d * Y (p (p.symm (P j (p i)))) + g)) =
        ∑ i : Fin 7, (d * X i + f) ^ 2 * (d * Y (P j i) + g) := by
      trans (∑ i : Fin 7, (d * X (p i) + f) ^ 2 * (d * Y (P j (p i)) + g))
      · exact Finset.sum_congr rfl fun i _ => by rw [p.apply_symm_apply]
      · exact Equiv.sum_comp p (fun k => (d * X k + f) ^ 2 * (d * Y (P j k) + g))
    rw [hre]
    have hexp : (∑ i : Fin 7, (d * X i + f) ^ 2 * (d * Y (P j i) + g)) =
        d ^ 3 * (∑ i : Fin 7, X i ^ 2 * Y (P j i)) +
        d ^ 2 * g * (∑ i : Fin 7, X i ^ 2) +
        2 * d ^ 2 * f * (∑ i : Fin 7, X i * Y (P j i)) +
        2 * d * f * g * (∑ i : Fin 7, X i) +
        d * f ^ 2 * (∑ i : Fin 7, Y (P j i)) +
        (∑ _i : Fin 7, f ^ 2 * g) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hxy j, hy1 j, hsum7]
    dsimp only [sx1, sx2]
    ring
  · have hre : (∑ i : Fin 7, (d * X (p i) + f) ^ 3 * (d * Y (p (p.symm (P j (p i)))) + g)) =
        ∑ i : Fin 7, (d * X i + f) ^ 3 * (d * Y (P j i) + g) := by
      trans (∑ i : Fin 7, (d * X (p i) + f) ^ 3 * (d * Y (P j (p i)) + g))
      · exact Finset.sum_congr rfl fun i _ => by rw [p.apply_symm_apply]
      · exact Equiv.sum_comp p (fun k => (d * X k + f) ^ 3 * (d * Y (P j k) + g))
    rw [hre]
    have hexp : (∑ i : Fin 7, (d * X i + f) ^ 3 * (d * Y (P j i) + g)) =
        d ^ 4 * (∑ i : Fin 7, X i ^ 3 * Y (P j i)) +
        d ^ 3 * g * (∑ i : Fin 7, X i ^ 3) +
        3 * d ^ 3 * f * (∑ i : Fin 7, X i ^ 2 * Y (P j i)) +
        3 * d ^ 2 * f * g * (∑ i : Fin 7, X i ^ 2) +
        3 * d ^ 2 * f ^ 2 * (∑ i : Fin 7, X i * Y (P j i)) +
        3 * d * f ^ 2 * g * (∑ i : Fin 7, X i) +
        d * f ^ 3 * (∑ i : Fin 7, Y (P j i)) +
        (∑ _i : Fin 7, f ^ 3 * g) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hxy j, hy1 j, hsum7]
    dsimp only [sx1, sx2, sx3]
    ring
  · have hre : (∑ i : Fin 7, -(d * X (p i) + f) * (d * Y (p (p.symm (P j (p i)))) + g) ^ 3) =
        ∑ i : Fin 7, -(d * X i + f) * (d * Y (P j i) + g) ^ 3 := by
      trans (∑ i : Fin 7, -(d * X (p i) + f) * (d * Y (P j (p i)) + g) ^ 3)
      · exact Finset.sum_congr rfl fun i _ => by rw [p.apply_symm_apply]
      · exact Equiv.sum_comp p (fun k => -(d * X k + f) * (d * Y (P j k) + g) ^ 3)
    rw [hre]
    have hexp : (∑ i : Fin 7, -(d * X i + f) * (d * Y (P j i) + g) ^ 3) =
        d ^ 4 * (∑ i : Fin 7, -X i * Y (P j i) ^ 3) +
        (-d ^ 3 * g) * (3 * (∑ i : Fin 7, X i * Y (P j i) ^ 2)) +
        (-3 * d ^ 2 * g ^ 2) * (∑ i : Fin 7, X i * Y (P j i)) +
        (-d * g ^ 3) * (∑ i : Fin 7, X i) +
        (-d ^ 3 * f) * (∑ i : Fin 7, Y (P j i) ^ 3) +
        (-3 * d ^ 2 * f * g) * (∑ i : Fin 7, Y (P j i) ^ 2) +
        (-3 * d * f * g ^ 2) * (∑ i : Fin 7, Y (P j i)) +
        (∑ _i : Fin 7, -(f * g ^ 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hxy2 j, hxy j, hy1 j, hy2 j, hy3 j, hsum7]
    dsimp only [sx1]
    ring
