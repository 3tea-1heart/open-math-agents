import OMAReductions.R_mo_296422_R1_H2_R1


theorem OMA.solution : OMA.R_mo_296422_R1_H2_R1.H1 := by
  intro G _ hinf hexp hcard
  have hinv : ∀ g : G, g⁻¹ = g := fun g =>
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp g)
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv a, hinv b]
  exact (OMA.R_mo_296422_R1.tarski_special_case G 2 Nat.prime_two hinf hexp hcard).1 hcomm
