import OMAReductions.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1

/-!
Five sets of square residues suffice. For each n one of these sets
omits 4*n!+1. The kernel checks every mark, so primality of the
moduli and the method used to choose them are immaterial.
-/

private def circle (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => circle m k ||| (1 <<< (k*k%m))

private theorem square_marked (m x k : ℕ) (lt : x < k) :
    (circle m k).testBit (x*x%m) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [circle,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : x=k
    · right; subst k
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
      simp
    · exact Or.inl (ih (by omega))

private def misses (m v : ℕ) : Bool := !(circle m m).testBit (v%m)

private theorem obstruct {m v : ℕ} (hm : 0 < m) (h : misses m v = true)
    (x : ℕ) : x*x ≠ v := by
  rintro rfl
  have p := square_marked m (x%m) m (Nat.mod_lt _ hm)
  rw [← Nat.mul_mod] at p
  simp [misses,p] at h

private def bad (n : ℕ) : Bool :=
  let v := 4*n.factorial+1
  misses 1291 v || misses 911 v || misses 971 v || misses 829 v || misses 653 v

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem all_bad : ∀ n : Fin 601, 300 < n.val → bad n.val = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n a lo hi _ _ eq
  have hit : bad n = true := all_bad ⟨n,by omega⟩ lo
  have e : (2*a+1)*(2*a+1) = 4*n.factorial+1 := by rw [← eq]; ring
  simp only [bad,Bool.or_eq_true] at hit
  rcases hit with (((h|h)|h)|h)|h <;> exact obstruct (by decide) h _ e
