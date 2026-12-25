import OMAReductions.R_mo_497324_R1_H2_R1

-- Step mo-497324.R1.H2.R1.H1: q = 683 works for every N <= 300: 683 % 24 = 11, 3 = 37^2 mod 683, ord(2) = 22 and ord(3) = 31 are coprime.

private theorem ord_eq {p : ℕ} (a : ZMod p) (k : ℕ) (hk : 0 < k) (h1 : a ^ k = 1)
    (h2 : ∀ m, m < k → 0 < m → a ^ m ≠ 1) : orderOf a = k :=
  (orderOf_eq_iff hk).2 ⟨h1, fun m hm hm0 => h2 m hm hm0⟩

theorem OMA.solution : OMA.R_mo_497324_R1_H2_R1.H1 := by
  intro N hN _
  have o2 : orderOf (2 : ZMod 683) = 22 :=
    ord_eq _ 22 (by norm_num) (by decide +kernel) (by decide +kernel)
  have o3 : orderOf (3 : ZMod 683) = 31 :=
    ord_eq _ 31 (by norm_num) (by decide +kernel) (by decide +kernel)
  refine ⟨683, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inr ⟨37, by decide +kernel⟩, ?_⟩
  rw [o2, o3]
  norm_num
