import OMAStatements.S_oeis_a352425
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_oeis_a352425 Finset

namespace P352425

theorem rs (l m : ℕ) : runSum l (2 * m + 1) = (2 * m + 1) * (l + m) := by
  rw [runSum, sum_add_distrib, sum_range_id, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_mul_right 2 m)]
  simp [mul_add]

theorem tr_iff (n d : ℕ) : d ≤ triangularRoot n ↔ d * (d + 1) ≤ 2 * n :=
  ⟨fun h => (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans
    (Nat.findGreatest_spec (P := fun d => d * (d + 1) ≤ 2 * n) (Nat.zero_le n) (by simp)),
    fun h => Nat.le_findGreatest (by nlinarith) h⟩

end P352425

theorem OMA.solution : type_of% @OMA.S_oeis_a352425.main := by
  intro n hn
  apply sum_bij (fun z _ => z.2)
  · rintro ⟨l,d⟩ h
    simp only [runs,lengths,mem_filter,mem_product,mem_Icc,Nat.mem_divisors,P352425.tr_iff] at *
    obtain ⟨⟨⟨hl,_⟩,_⟩,⟨m,rfl⟩,eq⟩ := h
    rw [P352425.rs] at eq
    exact ⟨⟨⟨l+m,eq.symm⟩,hn.ne'⟩,⟨m,rfl⟩,by nlinarith⟩
  · rintro ⟨l,d⟩ h ⟨u,e⟩ g eq
    change d = e at eq
    subst e
    simp only [runs,mem_filter] at h g
    obtain ⟨_,⟨m,rfl⟩,hl⟩ := h
    congr 1
    simpa [P352425.rs] using hl.trans g.2.2.symm
  · intro d h
    simp only [lengths,mem_filter,Nat.mem_divisors,P352425.tr_iff] at h
    obtain ⟨⟨⟨q,rfl⟩,_⟩,⟨m,rfl⟩,hle⟩ := h
    have hq : m < q := by nlinarith
    refine ⟨⟨q-m,2*m+1⟩,?_,rfl⟩
    simp only [runs,mem_filter,mem_product,mem_Icc,P352425.rs,Nat.sub_add_cancel hq.le]
    exact ⟨⟨⟨by omega,by nlinarith [Nat.sub_le q m]⟩,by omega,by nlinarith⟩,⟨m,rfl⟩,trivial⟩
  · intros; rfl
