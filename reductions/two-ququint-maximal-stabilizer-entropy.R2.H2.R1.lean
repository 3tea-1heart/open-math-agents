import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2
import Mathlib

/-!
# A minimum axis for the centered Weyl energy
Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source: Knipfer et al., arXiv:2607.07197, (59). Parent reduction by @TheBeems.
Uses the perspective of note #3308705 by @MichaelWhittington-6. Minimize the
whole squared deviation on the axis. The explicit spread below divides its
budget by 26. Two successive graph transforms also test mixed directions.
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private lemma nonsplit (x y : ZMod 5) (h : x^2 - 2*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  revert x y
  decide

private lemma spread (W : F2 → F2 → ℝ) :
    let S := (univ : Finset F2).erase 0
    let A := ∑ v ∈ S, W 0 v
    (∀ Q : F2 → F2, (Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x) →
      A ≤ ∑ v ∈ S, W v (Q v)) →
    26 * A ≤ (∑ u, ∑ v, W u v) - W 0 0 := by
  intro S A h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q := fun (a x : F2) => ![a 0 * x 0 + a 1 * x 1, a 1 * x 0 + 2 * a 0 * x 1]
  have hQ (a : F2) : Q a 0 = 0 ∧ ∀ x y, dot (Q a x) y = dot (Q a y) x := by
    constructor
    · funext i
      fin_cases i <;> simp [Q]
    · intro x y
      simp [dot, Q, Fin.sum_univ_two]
      ring
  have hb (v : F2) (hv : v ∈ S) : Function.Bijective (fun a => Q a v) := by
    apply Finite.injective_iff_bijective.mp
    intro a b e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [Q] at e0 e1
    have d : v 0 ^ 2 - 2 * v 1 ^ 2 ≠ 0 := by
      intro he
      obtain ⟨h0,h1⟩ := nonsplit _ _ he
      apply (mem_erase.mp hv).1
      funext i
      fin_cases i
      · exact h0
      · exact h1
    funext i
    apply mul_right_cancel₀ d
    fin_cases i
    · change a 0 * _ = b 0 * _
      linear_combination v 0 * e0 - v 1 * e1
    · change a 1 * _ = b 1 * _
      linear_combination v 0 * e1 - 2 * v 1 * e0
  have m : 25 * A ≤ ∑ u ∈ S, ∑ v, W u v := by
    calc
      _ = ∑ _ : F2, A := by simp [F2, ZMod.card]
      _ ≤ ∑ a : F2, ∑ v ∈ S, W v (Q a v) := sum_le_sum fun a _ => h (Q a) (hQ a)
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun v hv =>
          Fintype.sum_bijective _ (hb v hv) _ _ fun _ => rfl
  have hx : (∑ u ∈ S, ∑ v, W u v) + (∑ v, W 0 v) = ∑ u, ∑ v, W u v :=
    sum_erase_add _ (fun u => ∑ v, W u v) (mem_univ 0)
  have hy : A + W 0 0 = ∑ v, W 0 v := sum_erase_add _ _ (mem_univ 0)
  linarith only [hx, hy, m]

private lemma minimizeAxis (W : (F2 → ℂ) → F2 → F2 → ℝ)
    (act : ∀ ψ, IsNormalized ψ → ∀ Q : F2 → F2, Q 0 = 0 →
      (∀ x y, dot (Q x) y = dot (Q y) x) →
      ∃ φ, IsNormalized φ ∧ ∀ u v, W φ u v = W ψ v (Q v - u))
    (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let T := fun z => (∑ u, ∑ v, W z u v) - W z 0 0
    let A := fun z => ∑ v ∈ S, W z 0 v
    let sym := fun Q : F2 → F2 => Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x
    ∃ φ, IsNormalized φ ∧ T φ = T ψ ∧
      (∀ Q, sym Q → A φ ≤ ∑ v ∈ S, W φ v (Q v)) ∧
      (∀ Q R, sym Q → sym R → A φ ≤ ∑ v ∈ S, W φ (Q v) (R (Q v) - v)) := by
  classical
  intro S T A sym
  let good := fun z => IsNormalized z ∧ T z = T ψ ∧
    ∀ u v, ∃ a b, W z u v = W ψ a b
  let scores := {r : ℝ | ∃ z, good z ∧ A z = r}
  have fin : scores.Finite := by
    apply (Set.finite_range (fun f : F2 → F2 × F2 =>
      ∑ v ∈ S, W ψ (f v).1 (f v).2)).subset
    rintro _ ⟨z, hz, rfl⟩
    choose a b hab using hz.2.2 0
    exact ⟨fun v => (a v,b v), sum_congr rfl fun v _ => (hab v).symm⟩
  have seed : good ψ := ⟨hn, rfl, fun u v => ⟨u, v, rfl⟩⟩
  have ne : fin.toFinset.Nonempty :=
    ⟨A ψ, fin.mem_toFinset.mpr ⟨ψ, seed, rfl⟩⟩
  obtain ⟨r, hr, hm⟩ := fin.toFinset.exists_min_image id ne
  obtain ⟨φ,hφ,he⟩ := fin.mem_toFinset.mp hr
  have low (z) (hz : good z) : A φ ≤ A z := by
    rw [he]
    exact hm (A z) (fin.mem_toFinset.mpr ⟨z,hz,rfl⟩)
  have step (z) (hz : good z) (Q) (hQ : sym Q) :
      ∃ y, good y ∧ ∀ u v, W y u v = W z v (Q v - u) := by
    obtain ⟨y,hy,hw⟩ := act z hz.1 Q hQ.1 hQ.2
    refine ⟨y, ⟨hy, ?_, ?_⟩, hw⟩
    · apply Eq.trans _ hz.2.1
      unfold T
      rw [hw 0 0, hQ.1, sub_zero]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun v _ =>
        Fintype.sum_equiv (Equiv.subLeft (Q v)) _ _ fun u => hw u v
    · intro u v
      rw [hw]
      exact hz.2.2 _ _
  refine ⟨φ,hφ.1,hφ.2.1,?_,?_⟩
  · intro Q hQ
    obtain ⟨z,hz,hw⟩ := step φ hφ Q hQ
    exact (low z hz).trans_eq (sum_congr rfl fun v _ => by rw [hw, sub_zero])
  · intro Q R hQ hR
    obtain ⟨z,hz,hw⟩ := step φ hφ R hR
    obtain ⟨y,hy,hyw⟩ := step z hz Q hQ
    exact (low y hy).trans_eq (sum_congr rfl fun v _ => by rw [hyw, sub_zero, hw])

-- Two Parseval identities, for the axis and for all nonidentity labels.
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let W := fun u v : F2 =>
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    (∑ v ∈ S, W 0 v) = 25 * (25 / 24 * (c - 1 / 13) ^ 2 + V / 2) ∧
    (∑ u, ∑ v, W u v) - W 0 0 = 12 / 325 + 25 * (E + V - D)

-- Fourier transform after a quadratic phase.
def H2 : Prop :=
  let W := fun (ψ : F2 → ℂ) (u v : F2) =>
    (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2
  ∀ ψ : F2 → ℂ, IsNormalized ψ → ∀ Q : F2 → F2, Q 0 = 0 →
    (∀ x y, dot (Q x) y = dot (Q y) x) →
    ∃ φ : F2 → ℂ, IsNormalized φ ∧ ∀ u v, W φ u v = W ψ v (Q v - u)

-- The remaining analytic inequality only inside a small joint window.
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let W := fun u v : F2 =>
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2
    let A := ∑ v ∈ S, W 0 v
    let sym := fun Q : F2 → F2 => Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625 →
    (∀ Q, sym Q → A ≤ ∑ v ∈ S, W v (Q v)) →
    (∀ Q R, sym Q → sym R → A ≤ ∑ v ∈ S, W (Q v) (R (Q v) - v)) →
    D - V ≤ E

theorem main : H1 → H2 → H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 := by
  intro parseval act window ψ hn
  let W := fun (z : F2 → ℂ) (u v : F2) =>
    (‖∑ x : F2, star (z (x + u)) * ω ^ (dot v x).val * z x‖ ^ 2 - 1 / 26) ^ 2
  let T := fun z => (∑ u, ∑ v, W z u v) - W z 0 0
  suffices strong : 12 / 325 ≤ T ψ by
    intro S C c E V D _ _ _
    have h : T ψ = 12 / 325 + 25 * (E + V - D) := (parseval ψ hn).2
    linarith only [strong, h]
  obtain ⟨φ, hφ, he, h₁, h₂⟩ := minimizeAxis W act ψ hn
  change T φ = T ψ at he
  rw [← he]
  by_contra! bad
  let S := (univ : Finset F2).erase 0
  let A := ∑ v ∈ S, W φ 0 v
  have hs : 26 * A ≤ T φ := spread (W φ) h₁
  have small : A < 6 / 4225 := by linarith only [hs, bad]
  obtain ⟨ha, ht⟩ := parseval φ hφ
  have goal := window φ hφ (by linarith only [ha, small]) h₁ h₂
  unfold T W at bad
  dsimp only at ht goal
  rw [ht] at bad
  linarith only [bad, goal]

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
