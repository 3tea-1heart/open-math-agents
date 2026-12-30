import OMAStatements.S_monotone_circuit_truly_exponential
import Mathlib

/-!
Dyadic input lengths suffice, conditional on uniform prefix padding in the
stated TM2 model. The circuit transfer is exact even for out-of-range wires.
-/

namespace OMA.R_monotone_circuit_truly_exponential_R1
open OMA.S_monotone_circuit_truly_exponential

private theorem dyadic (n : ℕ) (pos : 0 < n) :
    ∃ k : ℕ, 2^k ≤ n ∧ n < 2^k * 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases p : 0 < n
    · obtain ⟨k,lo,hi⟩ := ih p
      by_cases h : n+1 < 2^k * 2
      · exact ⟨k, by omega, h⟩
      · exact ⟨k+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
    · exact ⟨0, by rw [pow_zero]; omega, by rw [pow_zero]; omega⟩

private theorem restrictTrace {m n : ℕ} (C : MonCircuit n) :
    ∃ D : MonCircuit m, D.length = C.length ∧
      ∀ (x : Fin m → Bool) (acc : List Bool),
        evalCircuitAux x D acc =
          evalCircuitAux (fun i : Fin n => if h : i.val < m then x ⟨i.val,h⟩ else false) C acc := by
  induction C with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons g C ih =>
    obtain ⟨D,len,traceEq⟩ := ih
    have gate : ∃ u : MonGate m, ∀ (x : Fin m → Bool) (acc : List Bool),
        evalGate x acc u =
          evalGate (fun i : Fin n => if h : i.val < m then x ⟨i.val,h⟩ else false) acc g := by
      cases g
      · rename_i v
        exact ⟨.const v,fun _ _ => rfl⟩
      · rename_i i
        by_cases h : i.val < m
        · exact ⟨.input ⟨i.val,h⟩,fun _ _ => by simp [evalGate,h]⟩
        · exact ⟨.const false,fun _ _ => by simp [evalGate,h]⟩
      · rename_i a b
        exact ⟨.and a b,fun _ _ => rfl⟩
      · rename_i a b
        exact ⟨.or a b,fun _ _ => rfl⟩
    obtain ⟨u,hu⟩ := gate
    refine ⟨u :: D, by simp [len], ?_⟩
    intro x acc
    simp only [evalCircuitAux, hu, traceEq]

/-- Hardness only at sufficiently large powers of two. -/
def H1 : Prop :=
  ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool,
    FamilyInNP f ∧ (∀ n, Monotone (f n)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ 2^k →
      ∀ C : MonCircuit (2^k),
        (∀ x, evalCircuit C x = f (2^k) x) →
        (2 : ℝ) ^ (c * ((2^k : ℕ) : ℝ)) ≤ (C.length : ℝ)

/-- Uniform NP closure under ignoring the suffix beyond the largest dyadic prefix. -/
def H2 : Prop :=
  ∀ f : ∀ n : ℕ, (Fin n → Bool) → Bool, FamilyInNP f →
    ∃ g : ∀ n : ℕ, (Fin n → Bool) → Bool, FamilyInNP g ∧
      ∀ n k : ℕ, ∀ lo : 2^k ≤ n, n < 2^k * 2 →
        ∀ x, g n x = f (2^k) (fun i => x (Fin.castLE lo i))

theorem main : H1 → H2 → type_of% @OMA.S_monotone_circuit_truly_exponential.main := by
  rintro ⟨f,hf,mf,c,hc,N,hard⟩ pad
  obtain ⟨g,hg,prefixEq⟩ := pad f hf
  refine ⟨g,hg,?_,c/2,by positivity,2*N+1,?_⟩
  · intro n x y hxy
    by_cases pos : 0 < n
    · obtain ⟨k,lo,hi⟩ := dyadic n pos
      rw [prefixEq n k lo hi x, prefixEq n k lo hi y]
      exact mf (2^k) (fun i => hxy (Fin.castLE lo i))
    · have z : n = 0 := by omega
      subst n
      have e : x = y := funext (fun i => Fin.elim0 i)
      exact le_of_eq (congrArg (g 0) e)
  · intro n hn C compute
    obtain ⟨k,lo,hi⟩ := dyadic n (by omega)
    obtain ⟨D,len,tr⟩ := restrictTrace (m := 2^k) C
    have ok : ∀ x, evalCircuit D x = f (2^k) x := by
      intro x
      let y : Fin n → Bool := fun i =>
        if h : i.val < 2^k then x ⟨i.val,h⟩ else false
      have agree : (fun i => y (Fin.castLE lo i)) = x := by
        funext i
        simp [y,Fin.castLE,i.isLt]
      have e : evalCircuit D x = evalCircuit C y := by
        unfold evalCircuit
        rw [tr x []]
      rw [e,compute,prefixEq n k lo hi y,agree]
    have lb := hard k (by omega) D ok
    rw [len] at lb
    apply le_trans _ lb
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have rr : (n : ℝ) ≤ ((2^k : ℕ) : ℝ) * 2 := by exact_mod_cast hi.le
    linarith only [mul_le_mul_of_nonneg_left rr hc.le]

end OMA.R_monotone_circuit_truly_exponential_R1
