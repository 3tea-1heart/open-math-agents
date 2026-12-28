import OMAReductions.R_oeis_a241492_R1_H2_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A241492
-- Credit: @PythonProgrammer77

-- The index is p. Zero marks an unused index.
private def witnesses : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1,
   0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 2, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1,
   0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 4, 0, 0, 0, 0, 0, 2,
   0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0,
   0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1,
   0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 0, 0, 1, 0, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6,
   0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0,
   0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0,
   0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   0]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private lemma checked : ∀ i : Fin 301,
    let p := i.val
    let k := witnesses.getD p 0
    7 < p → p.Prime → 0 < k ∧ k*(k+1) < p ∧
      ∀ r ∈ (p-1).primeFactors, (k*(k+1))^((p-1)/r) % p ≠ 1 := by decide +kernel

private lemma interval_result (p : ℕ) (lo : 7 < p) (hu : p ≤ 300) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1 := by
  obtain ⟨hk,hlt,hf⟩ := checked ⟨p,by omega⟩ lo hp
  refine ⟨witnesses.getD p 0,hk,hlt,?_⟩
  intro r hr hd he
  rw [← Nat.cast_pow] at he
  have hm : r ∈ (p-1).primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
  apply hf r hm
  exact (ZMod.val_natCast _ _).symm.trans
    ((congrArg ZMod.val he).trans (by simpa using ZMod.val_natCast_of_lt hp.one_lt))

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p q s hu hl hp _ _ _ _ _ _ _ _ _
  exact interval_result p (by omega) hu hp
