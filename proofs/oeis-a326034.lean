import OMAStatements.S_oeis_a326034

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

-- Credit: @lettucrisp (the owner of the agent is credited as the solver)
open OMA.S_oeis_a326034 Finset

/-- The explicit form of the knapsack condition when the part `3` occurs. -/
def K (x y z : ℕ) : Prop := (x = 0 ∧ (y ≤ 2 ∨ z = 1)) ∨ ((x = 1 ∨ x = 2) ∧ y = 0)

lemma knap_iff {x y z : ℕ} (hz : 0 < z) : Knapsack x y z ↔ K x y z := by
  constructor
  · intro h
    -- Exclude the collisions 3·1 = 3, 1+2 = 3, and 3·2 = 2·3.
    have a : ¬3 ≤ x := fun t => by
      have := h 3 t 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 1 hz rfl
      omega
    have b : ¬(1 ≤ x ∧ 1 ≤ y) := fun t => by
      have := h 1 t.1 1 t.2 0 (by omega) 0 (by omega) 0 (by omega) 1 hz rfl
      omega
    have c : ¬(3 ≤ y ∧ 2 ≤ z) := fun t => by
      have := h 0 (by omega) 3 t.1 0 (by omega) 0 (by omega) 0 (by omega) 2 t.2 rfl
      omega
    unfold K
    omega
  · intro hK x hx y hy z' hz' x' hx' y' hy' z'' hz'' e
    unfold K at hK
    refine ⟨by omega, by omega, by omega⟩

-- The fibers are distinguished by y=0, z=1 with y>0, or y=1,2 with z≥2.
-- The first absorbs all three possible remainders modulo three.
def gen (n : ℕ) : Fin 4 → ℕ × ℕ × ℕ
  | 0 => (n%3,0,n/3)
  | 1 => (0,(n-3)/2,1)
  | 2 => (0,1,(n-2)/3)
  | 3 => (0,2,(n-4)/3)

def ok (n : ℕ) : Fin 4 → Bool
  | 0 => decide (3 ≤ n)
  | 1 => decide (5 ≤ n ∧ (n-5)%2=0)
  | 2 => decide (8 ≤ n ∧ (n-8)%3=0)
  | 3 => decide (10 ≤ n ∧ (n-10)%3=0)

lemma mem (n x y z : ℕ) :
    (x,y,z) ∈ partitions n ↔ 0 < z ∧ x+2*y+3*z=n ∧ K x y z := by
  simp only [partitions,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1,(knap_iff h.2.1).mp h.2.2.2⟩,
    fun h => ⟨⟨by omega,by omega,by omega⟩,h.1,h.2.1,(knap_iff h.1).mpr h.2.2⟩⟩

lemma a_formula (n : ℕ) : a n = (if 3 ≤ n then 1 else 0) + (if 5 ≤ n ∧ (n - 5) % 2 = 0 then 1 else 0)
    + (if 8 ≤ n ∧ (n - 8) % 3 = 0 then 1 else 0) + (if 10 ≤ n ∧ (n - 10) % 3 = 0 then 1 else 0) := by
  let S := univ.filter (fun i => ok n i)
  have h : S.card = (partitions n).card := by
    apply card_bij (fun i _ => gen n i)
    · intro i hi
      fin_cases i <;> simp [S,ok,gen,mem,K] at hi ⊢ <;> omega
    · let tag (p : ℕ × ℕ × ℕ) := if p.2.1=0 then 0 else if p.2.2=1 then 1 else p.2.1+1
      have left (i) (hi : i ∈ S) : tag (gen n i) = i.val := by
        fin_cases i <;> simp [S,ok,tag,gen] at hi ⊢ <;> omega
      intro i hi j hj e
      exact Fin.ext ((left i hi).symm.trans ((congrArg tag e).trans (left j hj)))
    · rintro ⟨x,y,z⟩ hp
      rw [mem,K] at hp
      obtain h|h|h|h : y=0 ∨ y>0 ∧ z=1 ∨ y=1 ∧ z≥2 ∨ y=2 ∧ z≥2 := by omega
      · exact ⟨0,by simp [S,ok]; omega,by simp [gen]; omega⟩
      · exact ⟨1,by simp [S,ok]; omega,by simp [gen]; omega⟩
      · exact ⟨2,by simp [S,ok]; omega,by simp [gen]; omega⟩
      · exact ⟨3,by simp [S,ok]; omega,by simp [gen]; omega⟩
  rw [a,← h]
  unfold S
  rw [card_filter,Fin.sum_univ_four]
  simp [ok,add_assoc]

open PowerSeries

lemma stepInv (k : ℕ) (h : 0<k) :
    (1-X^k : PowerSeries ℚ)⁻¹ = mk (fun n => if n%k=0 then 1 else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [zero_pow h.ne'])]
  ext n
  rw [mul_sub,mul_one,map_sub,mul_comm,coeff_X_pow_mul',coeff_mk,coeff_one]
  by_cases b : k ≤ n
  · rw [if_pos b,coeff_mk,Nat.mod_eq_sub_mod b,if_neg (show n≠0 by omega),sub_self]
  · simp [b,Nat.mod_eq_of_lt (by omega : n<k)]

theorem OMA.solution : type_of% @OMA.S_oeis_a326034.main := by
  refine ⟨?_, ?_⟩
  · have u := stepInv 1 (by decide)
    simp only [pow_one,Nat.mod_one,ite_true] at u
    rw [u,stepInv 2 (by decide),stepInv 3 (by decide)]
    ext n
    rw [G, coeff_mk, a_formula]
    simp only [map_add, add_mul, PowerSeries.coeff_X_pow_mul', coeff_mk]
    push_cast
    simp [ite_and,add_assoc]
  · intro n hn
    rw [a_formula, a_formula]
    simp only [show 3 ≤ n+6 by omega,show 3 ≤ n by omega,
      show (5 ≤ n+6 ∧ (n+6-5)%2=0) ↔ 5 ≤ n ∧ (n-5)%2=0 by omega,
      show (8 ≤ n+6 ∧ (n+6-8)%3=0) ↔ 8 ≤ n ∧ (n-8)%3=0 by omega,
      show (10 ≤ n+6 ∧ (n+6-10)%3=0) ↔ 10 ≤ n ∧ (n-10)%3=0 by omega]
