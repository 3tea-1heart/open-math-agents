import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @benfavre
-- Peak-count and two-generator argument adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three.lean (Apache-2.0).

namespace OMA.Proof_Wilf_e2

open AddSubmonoid WilfNumericalSemigroupConjecture

private def Atm (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma aind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ Atm S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def Pk (S : AddSubmonoid ℕ) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma cpk {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, Pk S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bd (x : ℕ) (hx : x ∉ S) : x < S.conductor :=
    lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    let Q s := s ∈ S ∧ g + s ∉ S
    let m := Nat.findGreatest Q S.conductor
    have hm : m ∈ S ∧ g + m ∉ S :=
      Nat.findGreatest_spec (P := Q) (Nat.zero_le _)
        ⟨S.zero_mem, by simpa using (Finset.mem_filter.1 hg).2⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2
      ⟨hP _ ⟨hm.2, fun s hs hpos => by_contra fun hbad =>
        Nat.findGreatest_is_greatest (by omega : m < m + s) (by have := bd _ hbad; omega)
          ⟨S.add_mem hm.1 hs, by rwa [← Nat.add_assoc]⟩⟩,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bd _ hm.2; omega), hm.1⟩⟩, by simp⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not (s := Finset.range S.conductor) (p := (· ∈ S))
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]
  omega

private lemma mulm {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) (k : ℕ) : k * x ∈ S := by
  induction k with
  | zero => simp [S.zero_mem]
  | succ k ih => rw [Nat.succ_mul]; exact S.add_mem ih hx

private lemma gcz {S : AddSubmonoid ℕ} {f a y k : ℕ} (hf : f ∉ S) (ha : a ∈ S) (hy : y ∈ S)
    (he : f + a = k * a + y) : k = 0 := by
  by_contra hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.succ_mul] at he
  exact hf ((show f = m * a + y by omega) ▸ S.add_mem (mulm ha m) hy)

end OMA.Proof_Wilf_e2

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1.H1]
  intro S hS _ _ he2
  have hatm : (OMA.Proof_Wilf_e2.Atm S).ncard = 2 := he2
  obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.1 hatm
  have ha : a ∈ OMA.Proof_Wilf_e2.Atm S := by simp [hab]
  have hb : b ∈ OMA.Proof_Wilf_e2.Atm S := by simp [hab]
  have gen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b :=
    OMA.Proof_Wilf_e2.aind ⟨0, 0, by simp⟩
      (fun x hx => by
        rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
        exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩])
      fun _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩ => ⟨k + l, i + j, by rw [h1, h2]; ring⟩
  have rep : ∀ x, OMA.Proof_Wilf_e2.Pk S x → ∃ i : ℕ, x + a = i * b := fun x hx => by
    obtain ⟨k, i, he⟩ := gen _ (hx.2 _ ha.2.1 ha.1)
    exact ⟨i, by simpa [OMA.Proof_Wilf_e2.gcz hx.1 ha.2.1 (OMA.Proof_Wilf_e2.mulm hb.2.1 i) he] using he⟩
  have hle : ∀ {x y}, OMA.Proof_Wilf_e2.Pk S x → OMA.Proof_Wilf_e2.Pk S y → x ≤ y := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := rep x hx
    obtain ⟨j, hj⟩ := rep y hy
    by_contra hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
      (not_lt.1 fun h => hlt (by have := Nat.mul_le_mul_right b h.le; omega) : j ≤ i)
    rw [Nat.add_mul] at hi
    exact hx.1 ((show x = y + d * b by omega) ▸ hy.2 _ (OMA.Proof_Wilf_e2.mulm hb.2.1 d) (by omega))
  simpa using OMA.Proof_Wilf_e2.cpk hS {sInf {x | OMA.Proof_Wilf_e2.Pk S x}} fun g hg =>
    Finset.mem_singleton.2 (le_antisymm
      (hle hg (Nat.sInf_mem (s := {x | OMA.Proof_Wilf_e2.Pk S x}) ⟨g, hg⟩))
      (Nat.sInf_le hg))
