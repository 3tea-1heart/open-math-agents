import OMAReductions.R_tau_conjecture_R1

-- Credit: @iKzN
namespace OMA.R_tau_conjecture_R1_H2_R1

open Polynomial OMA.S_tau_conjecture

/-- Compile all wires simultaneously. Choose the sign of the input once.
Every wire becomes the difference of two wires in a single monotone program. -/
def H1 : Prop :=
  ∀ p : List Instr, Valid p → ∀ flip : Bool,
    ∃ q : List Instr, Valid q ∧ (∀ a ∈ q, a.op ≠ .sub) ∧
      q.length ≤ 6 * p.length + 2 ∧
      ∀ f ∈ run p, ∃ g ∈ run q, ∃ h ∈ run q,
        ∀ x : ℤ, eval x g - eval x h = eval (if flip then -x else x) f

/-- Count coincidences on the nonnegative integer axis for two distinct
output polynomials of one program using only addition and multiplication. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ q : List Instr, Valid q → (∀ a ∈ q, a.op ≠ .sub) →
    ∀ g ∈ run q, ∀ h ∈ run q, g ≠ h → ∀ s : Finset ℤ,
      (∀ x ∈ s, 0 ≤ x ∧ eval x g = eval x h) → s.card ≤ (2 + q.length) ^ C

theorem main : H1 → H2 → OMA.R_tau_conjecture_R1.H2 := by
  rintro sim ⟨C, bound⟩
  refine ⟨4 * C + 1, ?_⟩
  rintro p f hf ⟨hp, hmem⟩
  by_cases he : p = []
  · subst p
    have d : f.natDegree ≤ 1 := by
      change f ∈ ([1, X] : List ℤ[X]) at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp
    simpa using (Multiset.toFinset_card_le _).trans ((card_roots' f).trans d)
  have hn : 2 ≤ 1 + p.length := by
    have := List.length_pos_of_ne_nil he
    omega
  have side (flip : Bool) (s : Finset ℤ)
      (hs : ∀ x ∈ s, 0 ≤ x ∧ eval (if flip then -x else x) f = 0) :
      s.card ≤ (1 + p.length) ^ (4 * C) := by
    obtain ⟨q, hq, mono, size, wires⟩ := sim p hp flip
    obtain ⟨g, hg, h, hh, eq⟩ := wires f hmem
    have ne : g ≠ h := by
      rintro rfl
      apply hf
      apply Polynomial.funext
      intro x
      have e := eq (if flip then -x else x)
      cases flip <;> simpa [eq_comm] using e
    have hsize : 2 + q.length ≤ (1 + p.length) ^ 4 := by
      calc
        _ ≤ 8 * (1 + p.length) := by omega
        _ ≤ (1 + p.length) ^ 3 * (1 + p.length) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
        _ = _ := (pow_succ _ 3).symm
    rw [pow_mul]
    refine (bound q hq mono g hg h hh ne s ?_).trans (Nat.pow_le_pow_left hsize C)
    intro x hx
    obtain ⟨hx0, root⟩ := hs x hx
    exact ⟨hx0, sub_eq_zero.mp ((eq x).trans root)⟩
  let r := f.roots.toFinset
  have root (x : ℤ) (hx : x ∈ r) : eval x f = 0 :=
    (mem_roots hf).mp (Multiset.mem_toFinset.mp hx)
  have pos := side false (r.filter fun x => 0 ≤ x) fun x hx => by
    obtain ⟨hr, hx0⟩ := Finset.mem_filter.mp hx
    exact ⟨hx0, root x hr⟩
  have neg := side true ((r.filter fun x => ¬0 ≤ x).image Neg.neg) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hr, hx0⟩ := Finset.mem_filter.mp hx
    exact ⟨by omega, by simpa using root x hr⟩
  rw [Finset.card_image_of_injective _ neg_injective] at neg
  rw [pow_succ, ← Finset.card_filter_add_card_filter_not (s := r) (fun x => 0 ≤ x)]
  refine (Nat.add_le_add pos neg).trans ?_
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ hn

end OMA.R_tau_conjecture_R1_H2_R1
