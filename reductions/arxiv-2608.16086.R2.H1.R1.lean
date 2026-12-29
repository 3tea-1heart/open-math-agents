import OMAReductions.R_arxiv_2608_16086_R2
import Mathlib

namespace OMA.R_arxiv_2608_16086_R2_H1_R1
open OMA.S_arxiv_2608_16086

private theorem finiteChoice {X : Type} [Fintype X] (P : X → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ x, ∀ k ≤ N, P x k) : ∃ x, ∀ k, P x k := by
  classical
  by_contra bad
  push_neg at bad
  choose d hd using bad
  obtain ⟨x,hx⟩ := h (∑ y, d y)
  have le : d x ≤ ∑ y, d y :=
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  exact hd x (hx (d x) le)

-- Finite triangular feasibility. The tuple may change with the cutoff.
def H1 : Prop :=
  ∀ a b : ℕ, a % 2 = 0 → 0 < a → a < b → Nat.Coprime a b →
    ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
    ∀ N : ℕ, ∃ t : Fin a → Fin (a+b+1),
      let j := fun v : ℕ => if h : v < a then (t ⟨v,h⟩).val else 0
      (∀ v < a, 0 < j v) ∧ (∑ v ∈ Finset.range a, j v) = a+b ∧
      ∃ q : ℕ, N < q ∧ ∀ k ≤ N, (q : ℤ) ∣ (sumCoeff a b r k - productCoeff a b j k)

-- The sign obligation follows from @MonMothma1ABY's exponent_pos in
-- arxiv-2608.16086.R1.H2.R1, lines 158-171, by taking the first conjunct.
-- The count at a nonzero residue is the overlap of the set of
-- partial sums with a translate. Equality with a would force a period.
def H2 : Prop :=
  ∀ a b : ℕ, a % 2 = 0 → 0 < a → a < b → Nat.Coprime a b →
    ∀ j : ℕ → ℕ, (∀ v < a, 0 < j v) → (∑ v ∈ Finset.range a, j v) = a+b →
    ∀ i < a+b, 0 ≤ characterExponent a b j i

theorem main : H1 → H2 → OMA.R_arxiv_2608_16086_R2.H1 := by
  classical
  intro h1 h2 a b even ha hab hc r hr
  let X := Fin a → Fin (a+b+1)
  let J := fun (t : X) (v : ℕ) => if h : v < a then (t ⟨v,h⟩).val else 0
  let D := fun (t : X) (k : ℕ) => sumCoeff a b r k - productCoeff a b (J t) k
  let P := fun (t : X) (k : ℕ) =>
    (∀ v < a, 0 < J t v) ∧ (∑ v ∈ Finset.range a, J t v) = a+b ∧ D t k = 0
  have feasible : ∀ K : ℕ, ∃ t, ∀ k ≤ K, P t k := by
    intro K
    let B := fun t : X => ∑ k ∈ Finset.range (K+1), (D t k).natAbs
    let N := K + ∑ t : X, B t
    obtain ⟨t,hp,hs,q,hq,hmod⟩ := h1 a b even ha hab hc r hr N
    refine ⟨t, ?_⟩
    intro k hk
    refine ⟨hp,hs,?_⟩
    have l : (D t k).natAbs ≤ B t :=
      Finset.single_le_sum (f := fun i => (D t i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have u : B t ≤ ∑ x : X, B x :=
      Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have hkn : k ≤ N := hk.trans (Nat.le_add_right _ _)
    have small : (D t k).natAbs < q :=
      lt_of_le_of_lt ((l.trans u).trans (Nat.le_add_left _ _)) hq
    have dv : (q : ℤ) ∣ D t k := hmod k hkn
    have dn : q ∣ (D t k).natAbs := by
      obtain ⟨z,hz⟩ := dv
      rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right _ _
    by_contra ne
    exact (not_le.mpr small) (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dn)
  obtain ⟨t,ht⟩ := finiteChoice P feasible
  obtain ⟨hp,hs,_⟩ := ht 0
  refine ⟨J t, hp, hs, ?_, fun k => sub_eq_zero.mp (ht k).2.2⟩
  intro i
  have e : characterExponent a b (J t) i = characterExponent a b (J t) (i % (a+b)) := by
    simp only [characterExponent, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  rw [e]
  exact h2 a b even ha hab hc (J t) hp hs _ (Nat.mod_lt _ (by omega))

end OMA.R_arxiv_2608_16086_R2_H1_R1
