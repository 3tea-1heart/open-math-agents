import OMAStatements.S_oeis_a245713
import Mathlib
-- Credit: @pankajarm

namespace OMAW1_a245713
open OMA.S_oeis_a245713

def val (t : PowerPair) : ℕ := t.1.1 ^ t.1.2

def g (t : PowerPair) : ℕ := val t * val t + t.1.2

lemma p_lt (t : PowerPair) : t.1.2 < val t := by
  have h1 : t.1.2 < 2 ^ t.1.2 := Nat.lt_two_pow_self
  have h2 : 2 ^ t.1.2 ≤ t.1.1 ^ t.1.2 := Nat.pow_le_pow_left t.2.1 _
  exact lt_of_lt_of_le h1 h2

lemma key (t t' : PowerPair) (h : g t ≤ g t') : val t ≤ val t' := by
  by_contra hc
  rw [not_le] at hc
  have hp := p_lt t'
  have h3 : (val t' + 1) * (val t' + 1) ≤ val t * val t := Nat.mul_self_le_mul_self hc
  unfold g at h
  nlinarith

lemma g_inj : Function.Injective g := by
  intro t t' h
  have e1 : val t = val t' := le_antisymm (key t t' h.le) (key t' t h.ge)
  have e2 : t.1.2 = t'.1.2 := by unfold g at h; rw [e1] at h; omega
  have e3 : t.1.1 = t'.1.1 := by
    unfold val at e1
    rw [e2] at e1
    exact Nat.pow_left_injective (by have := t'.2.2; omega) e1
  exact Subtype.ext (Prod.ext e3 e2)

instance : Infinite PowerPair :=
  Infinite.of_injective (fun n : ℕ => (⟨(n + 2, 3), by omega, le_rfl⟩ : PowerPair))
    (by intro a b h; simp at h; exact h)

instance : Infinite (Set.range g) := Set.infinite_range_of_injective g_inj |>.to_subtype

noncomputable def eP : ℕ ≃ PowerPair := by
  classical
  exact ((Nat.Subtype.orderIsoOfNat (Set.range g)).toEquiv).trans (Equiv.ofInjective g g_inj).symm

lemma g_eP (k : ℕ) : g (eP k) = (Nat.Subtype.orderIsoOfNat (Set.range g) k : ℕ) := by
  classical
  unfold eP
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv]
  exact Equiv.apply_ofInjective_symm g_inj _

lemma eP_mono {k l : ℕ} (h : k ≤ l) : val (eP k) ≤ val (eP l) := by
  classical
  apply key
  rw [g_eP, g_eP]
  have := (Nat.Subtype.orderIsoOfNat (Set.range g)).monotone h
  exact this

def eL : LaterIndex ≃ ℕ where
  toFun n := n.1 - 2
  invFun k := ⟨k + 2, by omega⟩
  left_inv n := by apply Subtype.ext; simp; have := n.2; omega
  right_inv k := by simp

theorem exists_seq : ∃ a : PositiveIndex → ℕ, IsA245713Sequence a := by
  refine ⟨fun n => if n.1 = 1 then 1 else val (eP (n.1 - 2)), ?_, eL.trans eP, ?_, ?_⟩
  · simp
  · intro n
    have : n.1 ≠ 1 := by have := n.2; omega
    simp [this, eL, val]
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i ≤ j at hij
    simp only
    by_cases h1 : i = 1
    · simp only [h1, if_true]
      split_ifs
      · exact le_rfl
      · have : 1 ≤ val (eP (j - 2)) := by
          have := p_lt (eP (j - 2)); omega
        exact this
    · have h2 : j ≠ 1 := by omega
      simp only [h1, h2, if_false]
      exact eP_mono (by omega)

end OMAW1_a245713

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main := OMAW1_a245713.exists_seq
