import OMAReductions.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @benfavre

namespace OMA.PermH1

open Matrix Finset


theorem key : ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (r : Fin n),
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0) →
    ∃ d : Fin n → F, (∀ i, d i ≠ 0) ∧
      ∀ T : Finset (Fin n), T.Nonempty → r ∉ T →
        ∃ i ∉ T, ∃ j ∈ T, A i j * d j = d i := by
  classical
  intro F _ n A r hA
  set P : Finset (Fin n) → Prop := fun U => r ∈ U ∧ ∃ (d : Fin n → F) (f : Fin n → ℕ),
      (∀ i, d i ≠ 0) ∧ ∀ j ∈ U, j ≠ r → ∃ i ∈ U, f i < f j ∧ A i j * d j = d i with hP
  have hbase : P {r} := by
    refine ⟨Finset.mem_singleton_self r, fun _ => 1, fun _ => 0, fun i => one_ne_zero, ?_⟩
    intro j hj hjr
    rw [Finset.mem_singleton] at hj
    exact absurd hj hjr
  have hSne : (Finset.univ.filter P).Nonempty :=
    ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase⟩⟩
  obtain ⟨U, hUS, hmax⟩ := (Finset.univ.filter P).exists_max_image Finset.card hSne
  obtain ⟨hrU, d, f, hd, hinv⟩ := (Finset.mem_filter.mp hUS).2
  have hU : U = univ := by
    by_contra hne
    obtain ⟨i, hiU, j, hjU, hij⟩ := hA U ⟨r, hrU⟩ hne
    have hij2 : i ≠ j := fun h => hjU (h ▸ hiU)
    have hP' : P (insert j U) := by
      refine ⟨Finset.mem_insert_of_mem hrU, fun k => if k = j then d i / A i j else d k,
        fun k => if k = j then U.sup f + 1 else f k, ?_, ?_⟩
      · intro k
        by_cases hk : k = j
        · simp only [if_pos hk]
          exact div_ne_zero (hd i) hij
        · simp only [if_neg hk]
          exact hd k
      · intro k hk hkr
        rcases Finset.mem_insert.mp hk with rfl | hkU
        · refine ⟨i, Finset.mem_insert_of_mem hiU, ?_, ?_⟩
          · simp only [if_neg hij2, if_true, eq_self_iff_true]
            exact Nat.lt_succ_of_le (Finset.le_sup hiU)
          · simp only [if_neg hij2, if_true, eq_self_iff_true]
            field_simp
        · have hkj : k ≠ j := fun h => hjU (h ▸ hkU)
          obtain ⟨i', hi'U, hlt, heq⟩ := hinv k hkU hkr
          have hi'j : i' ≠ j := fun h => hjU (h ▸ hi'U)
          refine ⟨i', Finset.mem_insert_of_mem hi'U, ?_, ?_⟩
          · simp only [if_neg hkj, if_neg hi'j]
            exact hlt
          · simp only [if_neg hkj, if_neg hi'j]
            exact heq
    have hcard := hmax (insert j U) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩)
    rw [Finset.card_insert_of_notMem hjU] at hcard
    omega
  refine ⟨d, hd, ?_⟩
  intro T hT hrT
  obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image f hT
  have hjr : j ≠ r := fun h => hrT (h ▸ hjT)
  obtain ⟨i, _, hlt, heq⟩ := hinv j (hU ▸ Finset.mem_univ j) hjr
  refine ⟨i, ?_, j, hjT, heq⟩
  intro hiT
  have := hjmin i hiT
  omega


end OMA.PermH1

theorem OMA.solution : OMA.R_opg_the_permanent_conjecture_R1_H1_R1_H1_R1.H1 := OMA.PermH1.key
