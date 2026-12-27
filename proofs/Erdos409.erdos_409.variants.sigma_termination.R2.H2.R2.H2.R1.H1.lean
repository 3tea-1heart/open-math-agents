import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R2.H2.R1
-- Credit: @SeokhunEom
-- H1 := ∀ x : ℕ → ℕ, x 0 ≤ 300 → StrictMono x → (∀ i, 1 < x i) →     (∀ i, x (i+1)+1 = σ 1 (x i)) → (∀ i, ¬ IsPrimePow (x i)) →     (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧       (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →     ∃ k : ℕ, ∀ L E N : ℕ, 0 < E → ∃ n ≥ N, ∃ P : Finset ℕ, P.card = k ∧       (∀ p ∈ P, Nat.Prime p) ∧ ∀ j ∈ Finset.Icc n (n+L),         ∀ p ∈ (x j).primeFactors \ P, (p ^ (x j).factorization p) ^ E ≤ x j

-- Source: https://github.com/SeokhunEom/open-math-agents/blob/5c1d9381dab6a2d1c25619e08cbd5a2449e0a4fd/proofs/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R2.H1.R1.H1.lean

/-!
# One step precludes every admissible start up to 300

Both the initial term and its successor must be congruent to a square
modulo twelve times that square. Enumerate the first term via its square
part and quotient, and check the second term using this congruence.
-/

namespace SigmaShortOrbit

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- A nontrivial square part remains after removing the distinguished
prime power, which is one modulo twelve. -/
lemma shape {n : ℕ} (lo : 1 < n) (np : ¬ IsPrimePow n)
    (h : IsSquare n ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ n = p^e * u^2) :
    ∃ j u : ℕ, 2 ≤ u ∧ n = (12 * j + 1) * u ^ 2 := by
  rcases h with ⟨u,rfl⟩ | ⟨p,e,u,prime,hp,he,_,rfl⟩
  · exact ⟨0,u,by nlinarith,by simp [sq]⟩
  have hu : 2 ≤ u := by
    by_contra! b
    interval_cases u
    · simp at lo
    · exact np ((isPrimePow_nat_iff _).mpr ⟨p,e,prime,by omega,by simp⟩)
  have r : p ^ e % 12 = 1 := by rw [Nat.pow_mod, hp, one_pow]; decide
  exact ⟨p ^ e / 12,u,hu,congrArg (· * u ^ 2) (by omega)⟩

def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total n k + if n % (k+1) = 0 then k+1 else 0

lemma calc_sum (n : ℕ) : σ 1 n = total n n := by
  rw [sigma_one_apply, Nat.divisors, sum_filter]
  simp only [Nat.dvd_iff_mod_eq_zero]
  suffices s : ∀ k : ℕ, (∑ d ∈ Ico 1 (k+1), if n % d = 0 then d else 0) = total n k from s n
  intro k
  induction k with
  | zero => simp [total]
  | succ k ih => rw [sum_Ico_succ_top (by omega : 1 ≤ k+1), ih, total]

/- Only 22 distinct inputs meet the bound. The remainder test rules
out every allowed square part of their images at once. -/
set_option maxHeartbeats 1600000 in
lemma table : ∀ j : Fin 7, ∀ v : Fin 16,
    let n := (12 * j.val + 1) * (v.val + 2) ^ 2
    n ≤ 300 →
      let m := total n n - 1
      m < 23 ^ 2 ∧ ∀ w : Fin 23, 2 ≤ w.val → m % (12 * w.val ^ 2) ≠ w.val ^ 2 := by
  decide +kernel

end SigmaShortOrbit

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R2_H2_R1.H1 := by
  intro x bound _ lo step np typ
  obtain ⟨j,u,hu,eq⟩ := SigmaShortOrbit.shape (lo 0) (np 0) (typ 0)
  obtain ⟨k,w,hw,out⟩ := SigmaShortOrbit.shape (lo 1) (np 1) (typ 1)
  have uj : u < 18 ∧ j < 7 := by
    have b := Nat.mul_le_mul_left (12*j+1) (Nat.pow_le_pow_left hu 2)
    have c := Nat.le_mul_of_pos_left (u^2) (by omega : 0 < 12*j+1)
    constructor
    · by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    · omega
  have t := SigmaShortOrbit.table ⟨j,uj.2⟩ ⟨u-2,by omega⟩
  dsimp only at t
  rw [Nat.sub_add_cancel hu, ← eq] at t
  have a := step 0
  rw [SigmaShortOrbit.calc_sum] at a
  rw [← a, Nat.add_sub_cancel] at t
  obtain ⟨b,f⟩ := t bound
  have h : w < 23 := by
    by_contra! h
    exact b.not_ge ((Nat.pow_le_pow_left h 2).trans
      (out.symm ▸ Nat.le_mul_of_pos_left (w^2) (by omega : 0 < 12*k+1)))
  exfalso
  apply f ⟨w,h⟩ hw
  change x 1 % (12*w^2) = w^2
  rw [out, show (12*k+1)*w^2 = w^2 + 12*w^2*k by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by nlinarith : w^2 < 12*w^2)]
