import OMAStatements.S_mo_315851

open OMA.S_mo_315851

theorem OMA.solution : type_of% @OMA.S_mo_315851.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r0Sq t
    unfold sphereRadiusSq
    rw [Int.mul_add, Int.mul_one]
    omega
  · intro n k
    unfold sphereRadiusSq
    omega
  · intro n r0Sq t1 t2 hn ht
    unfold sphereRadiusSq
    have hmul : 2 * n * t1 < 2 * n * t2 := Int.mul_lt_mul_of_pos_left ht (by omega)
    omega
  · intro n lamSq r0Sq t
    unfold parabolicRescale sphereRadiusSq
    rw [Int.mul_sub]
    have h : 2 * n * (lamSq * t) = lamSq * (2 * n * t) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * n) lamSq, Int.mul_assoc]
    rw [h]
