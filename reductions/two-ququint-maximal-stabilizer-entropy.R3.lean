import OMAStatements.S_two_ququint_maximal_stabilizer_entropy
import Mathlib

/-!
# A bound on the three directions x = 0, y = 0 and x = y
Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source: Knipfer et al., arXiv:2607.07197 (59).
Uses #3308705 for the basis selection idea and #3317411 for the minimum
squared deviation. See also @TheBeems and @longvvy on R2 and R2.H1.

H1 is the minimum-axis estimate from the 26-plane spread with Parseval.
H2 is an open sufficient inequality on only twelve nonzero shifts, or
300 of the 624 nonidentity Weyl labels. The two centers 1/26 and 1/25
play different roles. The map (x,y) ↦ (x+y,2x−y) takes the selected
directions to their complement while preserving the axis constraint.
The proof gives an additional nonnegative vertical remainder.
-/
namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R3
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private lemma splitDirections (r : (F2 → ℂ) → F2 → F2 → ℝ)
    (q : ∀ ψ u v, r ψ u v =
      ‖∑ x, star (ψ (x+u)) * ω ^ (dot v x).val * ψ x‖^2)
    (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
    let H := fun z => ∑ u ∈ A, ∑ v, (r z u v - 1/25)^2
    ∃ φ, IsNormalized φ ∧
      (∑ v ∈ S, (r φ 0 v - 1/26)^2) = (∑ v ∈ S, (r ψ 0 v - 1/26)^2) ∧
      H ψ + H φ = ∑ u ∈ S, ∑ v, (r ψ u v - 1/25)^2 := by
  intro S A H
  let X := fun x : F2 => ![x 0 + x 1, 2*x 0 - x 1]
  let V := fun x : F2 => ![2*x 0 + 4*x 1, 2*x 0 - 2*x 1]
  have add (x y) : X (x+y) = X x + X y := by
    funext i
    fin_cases i <;> simp [X] <;> ring
  have z : (5 : ZMod 5) = 0 := by decide
  have dual (x v) : dot (V v) (X x) = dot v x := by
    simp [dot,X,V,Fin.sum_univ_two]
    linear_combination (v 0*x 0+v 1*x 1)*z
  have bx : Function.Bijective X := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    have a := congrFun h 0
    have b := congrFun h 1
    simp [X] at a b
    funext i
    fin_cases i
    · change x 0 = y 0
      linear_combination 2*a+2*b-(x 0-y 0)*z
    · change x 1 = y 1
      linear_combination 4*a-2*b-(x 1-y 1)*z
  have bv : Function.Bijective V := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    have a := congrFun h 0
    have b := congrFun h 1
    simp [V] at a b
    funext i
    fin_cases i
    · change x 0 = y 0
      linear_combination a+2*b-(x 0-y 0)*z
    · change x 1 = y 1
      linear_combination a-b-(x 1-y 1)*z
  have x0 : X 0 = 0 := by funext i; fin_cases i <;> simp [X]
  have v0 : V 0 = 0 := by funext i; fin_cases i <;> simp [V]
  have tr (u v) : r (ψ ∘ X) u v = r ψ (X u) (V v) := by
    rw [q,q]
    congr 2
    refine Fintype.sum_bijective _ bx _ _ fun x => ?_
    simp only [Function.comp_apply,add,dual]
  have perm (f : F2 → ℝ) (g : F2 → F2) (b : Function.Bijective g) (h0 : g 0 = 0) :
      (∑ u ∈ S, f (g u)) = ∑ u ∈ S, f u := by
    unfold S
    rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),h0]
    exact congrArg (fun x => x - f 0) (Fintype.sum_bijective _ b _ _ fun _ => rfl)
  refine ⟨ψ ∘ X,?_,?_,?_⟩
  · exact (Fintype.sum_bijective _ bx (fun x => ‖(ψ ∘ X) x‖^2) (fun x => ‖ψ x‖^2)
      fun _ => rfl).trans hn
  · simp_rw [tr,x0]
    exact perm (fun x => (r ψ 0 x - 1/26)^2) V bv v0
  let pick := fun x : F2 => x 0 = 0 ∨ x 1 = 0 ∨ x 0 = x 1
  let row := fun u => ∑ v, (r ψ u v - 1/25)^2
  have ex : H ψ = ∑ u ∈ S, if pick (X u) then row (X u) else 0 := by
    rw [perm (fun v => if pick v then row v else 0) X bx x0, ← sum_filter]
  have ey : H (ψ ∘ X) = ∑ u ∈ S, if pick u then row (X u) else 0 := by
    rw [← sum_filter]
    refine sum_congr rfl fun u _ => ?_
    refine Fintype.sum_bijective _ bv _ _ fun v => ?_
    rw [tr]
  rw [ex,ey,← sum_add_distrib,← perm row X bx x0]
  refine sum_congr rfl fun u hu => ?_
  have swap : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      ((a+b = 0 ∨ 2*a-b = 0 ∨ a+b = 2*a-b) ↔ ¬(a=0 ∨ b=0 ∨ a=b)) := by decide
  have hab : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! h
    apply (mem_erase.mp hu).1
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h : pick (X u) ↔ ¬pick u := swap _ _ hab
  by_cases ha : pick u
  · rw [if_pos ha,if_neg (fun e => (h.mp e) ha),zero_add]
  · rw [if_neg ha,if_pos (h.mpr ha),add_zero]

def H1 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x‖^2
  ∀ ψ, IsNormalized ψ → ∃ φ, IsNormalized φ ∧ purity φ = purity ψ ∧
    (∑ u, ∑ v, r φ u v) = 25 ∧
    (∑ v ∈ (univ : Finset F2).erase 0, (r φ 0 v - 1/26)^2) ≤
      25/26 * (purity ψ - 1/13)

def H2 : Prop :=
  let r := fun (z : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x‖^2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  ∀ ψ, IsNormalized ψ → (∑ v ∈ S, (r ψ 0 v - 1/26)^2) < 6/4225 →
    12/625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2

theorem main : H1 → H2 → type_of% @OMA.S_two_ququint_maximal_stabilizer_entropy.main := by
  intro select bound z hz
  by_contra! bad
  let r := fun (y : F2 → ℂ) (u v : F2) =>
    ‖∑ x, star (y (x+u)) * ω ^ (dot v x).val * y x‖^2
  let S := (univ : Finset F2).erase 0
  let A := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let row := fun (y : F2 → ℂ) u => ∑ v, (r y u v - 1/25)^2
  obtain ⟨ψ,hn,he,hm,ha⟩ := select z hz
  obtain ⟨φ,hφ,hax,hs⟩ := splitDirections r (fun _ _ _ => rfl) ψ hn
  have small : (∑ v ∈ S, (r ψ 0 v - 1/26)^2) < 6/4225 := by linarith only [bad,ha]
  have small' : (∑ v ∈ S, (r φ 0 v - 1/26)^2) < 6/4225 := hax.trans_lt small
  have half : 24/625 ≤ ∑ u ∈ S, row ψ u := by
    rw [← show (∑ u ∈ A, row ψ u) + (∑ u ∈ A, row φ u) = ∑ u ∈ S, row ψ u from hs]
    exact (show (24:ℝ)/625 = 12/625+12/625 by norm_num).trans_le
      (add_le_add (bound ψ hn small) (bound φ hφ small'))
  have v0 : r ψ 0 0 = 1 := by
    have hx (x : F2) : star (ψ (x+0)) * ω ^ (dot 0 x).val * ψ x =
        ((‖ψ x‖^2 : ℝ) : ℂ) := by
      simp only [dot,Pi.zero_apply,zero_mul,sum_const_zero,ZMod.val_zero,pow_zero,mul_one,add_zero]
      rw [mul_comm,Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
    unfold r
    simp_rw [hx]
    rw [← Complex.ofReal_sum,show ∑ x, ‖ψ x‖^2 = 1 from hn]
    simp
  have h0 : (1-1/25:ℝ)^2 ≤ row ψ 0 := by
    unfold row
    nth_rw 1 [← v0]
    exact single_le_sum (f := fun v => (r ψ 0 v-1/25)^2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  have pp : purity ψ = (1/25) * ∑ u, ∑ v, r ψ u v ^ 2 := by
    unfold purity r
    simp_rw [← pow_mul]
  have total : (∑ u, row ψ u) = 25*purity ψ - 1 := by
    have e (u v) : (r ψ u v - 1/25)^2 =
        r ψ u v ^ 2 - (2/25)*r ψ u v + 1/625 := by ring
    unfold row
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [show (∑ u, ∑ v, r ψ u v) = 25 from hm,pp]
    simp only [sum_const,card_univ,show Fintype.card F2 = 25 by simp [F2,ZMod.card], nsmul_eq_mul]
    ring
  have split : row ψ 0 + (∑ u ∈ S, row ψ u) = ∑ u, row ψ u :=
    add_sum_erase _ _ (mem_univ _)
  linarith only [split,total,h0,half,he,bad]
end OMA.R_two_ququint_maximal_stabilizer_entropy_R3
