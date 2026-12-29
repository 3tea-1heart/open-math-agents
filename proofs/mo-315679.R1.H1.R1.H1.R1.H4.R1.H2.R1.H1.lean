import OMAReductions.R_mo_315679_R1_H1_R1_H1_R1_H4_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.2 h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P n → n % 3 = 1 → p ≤ n ∧ 7 < p ∧ P p ∧ p % 3 = 1 ∧ P (n*p-2)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (16151+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
section
set_option maxHeartbeats 4000000 in
section
private theorem block0 : Covered 0 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block1 : Covered 1 := ⟨0x00000000000000000000000000000000000000000000001300000000000000000000002b0000000000000000000000000000, by decide +kernel⟩
private theorem block2 : Covered 2 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block3 : Covered 3 := ⟨0x0000001f00000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000, by decide +kernel⟩
private theorem block4 : Covered 4 := ⟨0x00000000001f00000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block5 : Covered 5 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block6 : Covered 6 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block7 : Covered 7 := ⟨0x0000000000000000000000000000000000000000000000130000000000000000000000250000000000000000000000000000, by decide +kernel⟩
private theorem block8 : Covered 8 := ⟨0x00000000000000000000000000130000000000000000000000a3000000000000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block9 : Covered 9 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000001300000000000000000000, by decide +kernel⟩
private theorem block10 : Covered 10 := ⟨0x00000000000000000000000000000000006d0000000000000000000000130000000000000000000000000000000000000000, by decide +kernel⟩
private theorem block11 : Covered 11 := ⟨0x000000000000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
end
end

private theorem cover (k : ℕ) (hk : k < 12) : Covered k := by
  interval_cases k
  exacts [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11]

theorem OMA.solution : OMA.R_mo_315679_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu hp h3
  obtain ⟨r,f⟩ := cover ((n-16151)/25) (by omega)
  have h := f ⟨(n-16151)%25,by omega⟩
  dsimp only at h
  rw [show 16151+25*((n-16151)/25)+(n-16151)%25 = n by omega] at h
  obtain ⟨ha,hb,hc,hd,he⟩ := h (Nat.prime_def_minFac.1 hp) h3
  exact ⟨_,ha,hb,ok _ hc,hd,ok _ he⟩
