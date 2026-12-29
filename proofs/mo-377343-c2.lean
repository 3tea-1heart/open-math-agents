import OMAStatements.S_mo_377343_c2

namespace OMA.P_mo_377343_c2
open OMA.S_mo_377343_c2

theorem no_rule {n : ℕ} (a y : Fin n → ℚ) (r : ℚ) (hy : ∀ j, 0 < y j ∧ y j < 1)
    (h : ∑ j, a j * y j = r) : ¬ RuleApplies a r := by
  have key : ∀ b : Fin n → ℚ, b ≠ 0 → ∑ j, b j * y j < ∑ j with 0 < b j, b j := by
    intro b hb
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hb
    rw [Finset.sum_filter]
    have hle : ∀ j, b j * y j ≤ if 0 < b j then b j else 0 := by
      intro j
      obtain ⟨h0, h1⟩ := hy j
      split_ifs with hp
      · nlinarith
      · nlinarith
    refine Finset.sum_lt_sum (fun j _ => hle j) ⟨j0, Finset.mem_univ _, ?_⟩
    obtain ⟨h0, h1⟩ := hy j0
    have hj0' : b j0 ≠ 0 := hj0
    split_ifs with hp
    · nlinarith
    · have : b j0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hj0'
      nlinarith
  have ha0 : a = 0 → r = 0 := by
    rintro rfl
    simp [← h]
  have kneg : a ≠ 0 → ∑ j with a j < 0, a j < r := by
    intro ha
    have := key (-a) (neg_ne_zero.mpr ha)
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, h, Left.neg_pos_iff] at this
    linarith
  rintro (⟨hr, h1 | h1⟩ | ⟨hr, ha, h1 | h1⟩)
  · have := key a (fun e => hr (ha0 e))
    linarith
  · have := kneg (fun e => hr (ha0 e))
    linarith
  · have := kneg ha
    rw [Finset.sum_filter, Finset.sum_eq_zero] at this
    · linarith
    · intro j _
      rw [if_neg (not_lt.mpr (h1 j))]
  · have := key a ha
    rw [h, Finset.sum_filter, Finset.sum_eq_zero] at this
    · linarith
    · intro j _
      rw [if_neg (not_lt.mpr (h1 j))]

/-- The witness. -/
def B : Position 3 4 where
  mines := {(0, 1), (1, 3), (2, 0)}
  opened := {(0, 0), (0, 3), (1, 1), (1, 2), (2, 1), (2, 3)}
  safe := by decide

noncomputable def eU : Fin 6 ≃ {p : Square 3 4 // p ∈ B.opened} :=
  Equiv.ofBijective ![⟨(0, 0), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 1), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(2, 1), by decide⟩, ⟨(2, 3), by decide⟩] (by decide)

noncomputable def eV : Fin 6 ≃ B.Unknown :=
  Equiv.ofBijective ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 0), by decide⟩,
    ⟨(1, 3), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 2), by decide⟩] (by decide)

def M : Fin 6 → Fin 6 → Bool :=
  ![![true, false, true, false, false, false], ![false, true, false, true, false, false],
    ![true, true, true, false, true, true], ![true, true, false, true, false, true],
    ![false, false, true, false, true, true], ![false, false, false, true, false, true]]

theorem touch_iff : ∀ i j, Touches (eU i).1 (eV j).1 ↔ M i j = true := by decide

theorem num_eq : ∀ i, B.number (eU i).1 = ![1, 1, 2, 2, 1, 1] i := by decide

/-- The equations of the position, written out. -/
theorem eqs_iff (x : B.Unknown → ℚ) :
    (∀ p ∈ B.opened, ∑ q : B.Unknown, (if Touches p q.1 then x q else 0) = (B.number p : ℚ)) ↔
    (x (eV 0) + x (eV 2) = 1 ∧ x (eV 1) + x (eV 3) = 1 ∧
      x (eV 0) + x (eV 1) + x (eV 2) + x (eV 4) + x (eV 5) = 2 ∧
      x (eV 0) + x (eV 1) + x (eV 3) + x (eV 5) = 2 ∧
      x (eV 2) + x (eV 4) + x (eV 5) = 1 ∧ x (eV 3) + x (eV 5) = 1) := by
  have h1 : (∀ p ∈ B.opened,
      ∑ q : B.Unknown, (if Touches p q.1 then x q else 0) = (B.number p : ℚ)) ↔
      ∀ i : Fin 6, ∑ j : Fin 6, (if M i j = true then x (eV j) else 0)
        = ((![1, 1, 2, 2, 1, 1] i : ℕ) : ℚ) := by
    constructor
    · intro h i
      have := h (eU i).1 (eU i).2
      rw [← Equiv.sum_comp eV, num_eq] at this
      simpa only [touch_iff] using this
    · intro h p hp
      obtain ⟨i, hi⟩ := eU.surjective ⟨p, hp⟩
      have hp' : p = (eU i).1 := by rw [hi]
      rw [hp', ← Equiv.sum_comp eV, num_eq]
      simpa only [touch_iff] using h i
  rw [h1]
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, M, add_assoc]

theorem unknown_cases (q : B.Unknown) : ∃ j, q = eV j := by
  obtain ⟨j, hj⟩ := eV.surjective q
  exact ⟨j, hj.symm⟩

/-- A fractional solution, strictly between 0 and 1. -/
noncomputable def y (q : B.Unknown) : ℚ := ![2/3, 1/3, 1/3, 2/3, 1/3, 1/3] (eV.symm q)

noncomputable def sol (q : B.Unknown) : ℚ := ![1, 0, 0, 1, 1, 0] (eV.symm q)

theorem y_mem (q : B.Unknown) : 0 < y q ∧ y q < 1 := by
  unfold y
  generalize eV.symm q = j
  fin_cases j <;> norm_num

theorem y_eqs : ∀ p ∈ B.opened,
    ∑ q : B.Unknown, (if Touches p q.1 then y q else 0) = (B.number p : ℚ) := by
  rw [eqs_iff]
  simp only [y, Equiv.symm_apply_apply]
  decide +kernel

def RR : Matrix (Fin 5) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 1, 1; 0, 1, 0, 0, 0, -1, 0; 0, 0, 1, 0, 0, -1, 0; 0, 0, 0, 1, 0, 1, 1;
     0, 0, 0, 0, 1, 2, 1]

def AA : Matrix (Fin 6) (Fin 7) ℚ :=
  !![1, 0, 1, 0, 0, 0, 1; 0, 1, 0, 1, 0, 0, 1; 1, 1, 1, 0, 1, 1, 2; 1, 1, 0, 1, 0, 1, 2;
     0, 0, 1, 0, 1, 1, 1; 0, 0, 0, 1, 0, 1, 1]

theorem AA_eq : B.augmented eU eV = AA := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Position.augmented, Fin.snoc_last, num_eq]
    fin_cases i <;> simp [AA, Fin.last]
  · simp only [Position.augmented, Fin.snoc_castSucc, touch_iff]
    revert i j
    decide +kernel

theorem span_le_of_mul {m k n : ℕ} (R : Matrix (Fin m) (Fin n) ℚ) (A : Matrix (Fin k) (Fin n) ℚ)
    (C : Matrix (Fin m) (Fin k) ℚ) (h : C * A = R) :
    Submodule.span ℚ (Set.range fun i => R i) ≤ Submodule.span ℚ (Set.range fun i => A i) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have : R i = ∑ l, C i l • A l := by
    ext j
    rw [← h, Matrix.mul_apply, Finset.sum_apply]
    rfl
  simp only [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem RR_red : RR.IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;> decide +kernel
  eq_one := by
    intro i
    fin_cases i <;> decide +kernel
  eq_zero := by
    intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;> decide +kernel

end OMA.P_mo_377343_c2

open OMA.S_mo_377343_c2 OMA.P_mo_377343_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_377343_c2.main := by
  refine ⟨3, 4, B, ⟨sol, ⟨?_, ?_⟩, ?_⟩, ?_, 6, 6, 5, eU, eV, RR, RR_red, ?_⟩
  · intro q
    unfold sol
    generalize eV.symm q = j
    fin_cases j <;> simp
  · rw [eqs_iff]
    simp only [sol, Equiv.symm_apply_apply]
    decide +kernel
  · rintro x ⟨h01, hx⟩
    rw [eqs_iff] at hx
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hx
    have h5 : x (eV 5) = 0 := by
      rcases h01 (eV 5) with h | h
      · exact h
      · rcases h01 (eV 4) with h' | h' <;> linarith
    funext q
    obtain ⟨j, rfl⟩ := unknown_cases q
    simp only [sol, Equiv.symm_apply_apply]
    fin_cases j <;> simp <;> linarith
  · rintro k n m u v R ⟨-, hR⟩ i
    apply no_rule _ (fun j => y (v j)) _ (fun j => y_mem _)
    have hi : R i ∈ Submodule.span ℚ (Set.range fun i => B.augmented u v i) := by
      rw [← hR]
      exact Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun a _ => ∑ j : Fin n, a j.castSucc * y (v j) = a (Fin.last n)) ?_ ?_ ?_ ?_ hi
    · rintro _ ⟨l, rfl⟩
      have := y_eqs (u l).1 (u l).2
      rw [← Equiv.sum_comp v] at this
      simpa [Position.augmented] using this
    · simp
    · intro a b _ _ ha hb
      simp [add_mul, Finset.sum_add_distrib, ha, hb]
    · intro c a _ ha
      simp [mul_assoc, ← Finset.mul_sum, ha]
  · rw [AA_eq]
    apply le_antisymm
    · exact span_le_of_mul RR AA
        !![0, -1, 0, 1, 0, 0; 0, 1, 0, 0, 0, -1; 1, 1, 0, -1, 0, 0; 0, 0, 0, 0, 0, 1;
          -1, -1, 0, 1, 1, 0]
        (by decide +kernel)
    · exact span_le_of_mul AA RR
        !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0; 1, 1, 1, 0, 1; 1, 1, 0, 1, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, 0]
        (by decide +kernel)
