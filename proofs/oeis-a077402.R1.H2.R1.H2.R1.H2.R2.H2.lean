import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2

/-
# Leading carry: every input pair consists of equal extreme digits
Credit: @retiredrats, following @wzwzwz9394's desk note of 2026-12-12.
Source: https://oeis.org/A077402
-/

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro L s c d left right last bit cap mirror recu pal bound
  have edge : ∀ i < L, s i = 4*c (i+1) ∧ c (i+1) = c (L-i) := by
    intro i lt
    induction i with
    | zero =>
      have x := recu 0 lt
      have y := recu (L-1) (by omega)
      have z := mirror 0 lt
      have q := pal 0 lt
      have v := bit (L-1)
      have b := cap 0 lt
      rw [Nat.sub_zero] at z q ⊢
      rw [Nat.sub_add_cancel lt] at y
      omega
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have x := recu (i+1) lt
      have y := recu (L-1-i) (by omega)
      have z := recu (L-1-(i+1)) (by omega)
      rw [← mirror i (by omega),show L-1-i+1=L-i by omega] at y
      rw [← mirror (i+1) lt,show L-1-(i+1)+1=L-1-i by omega] at z
      have p := pal (i+1) lt
      have u := bit (L-1-(i+1))
      have v := bit (L-1-i)
      have r := bound (L-1-(i+1)) (by omega)
      have h := bit (i+1+1)
      rw [show L-(i+1)=L-1-i by omega] at p ⊢
      omega
  intro i lt
  have h := (edge i lt).1
  have e := bit (i+1)
  omega
