import OMAReductions.R_oeis_a370305_R1
import Mathlib

/-!
# Cyclic decorrelation for prime-midpoint counts
Credit: @Zihanbubu. Source: https://oeis.org/A370305.
The heuristic constant is also mentioned by @meishijin10086 in note
3070432. Neither moment hypothesis is asserted here.
-/
namespace OMA.R_oeis_a370305_R1_H1_R1
open Finset Filter OMA.S_oeis_a370305
open scoped Topology

def H1 : Prop :=
  let X (j : ℕ) : ℝ :=
    ((count inSequence (2^(j+1)):ℝ) - count inSequence (2^j)) - 2*Real.log 2
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, X i.val ^ 2) ≤ C*n

def H2 : Prop :=
  let X (j : ℕ) : ℝ :=
    ((count inSequence (2^(j+1)):ℝ) - count inSequence (2^j)) - 2*Real.log 2
  ∀ H : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ a b : ℕ, a < H → b < H → a ≠ b →
    (∑ i : Fin n, X (((finRotate n)^a) i).val * X (((finRotate n)^b) i).val) ≤ η*n

theorem main : H1 → H2 → OMA.R_oeis_a370305_R1.H1 := by
  rintro ⟨C,hC,moment⟩ corr
  let X (j : ℕ) : ℝ :=
    ((count inSequence (2^(j+1)):ℝ) - count inSequence (2^j)) - 2*Real.log 2
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*Real.log 2, by positivity, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let η := ε^2/2
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (C/η)
  have lp : (0:ℝ) < H := (div_nonneg hC hp.le).trans_lt hH
  have budget := (div_lt_iff₀ hp).mp hH
  filter_upwards [moment,corr H η hp,eventually_gt_atTop 0] with n m c hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let f (a : ℕ) (i : Fin n) := X (((finRotate n)^a) i).val
  let S := (count inSequence (2^n):ℝ) - n*(2*Real.log 2)
  have same (a : ℕ) : ∑ i : Fin n, f a i = S := by
    unfold f
    rw [Equiv.sum_comp ((finRotate n)^a) (fun i : Fin n => X i.val)]
    rw [Fin.sum_univ_eq_sum_range X]
    have init : count inSequence 1 = 0 := by
      classical
      simp [count,inSequence,show 1+1=2 by rfl, show range 2={0,1} by decide]
    unfold X S
    rw [sum_sub_distrib, sum_range_sub (fun j => (count inSequence (2^j):ℝ))]
    simp [init]
  have row (a : ℕ) (ha : a ∈ range H) :
      (∑ b ∈ range H, ∑ i : Fin n, f a i * f b i) ≤ C*n+H*(η*n) := by
    have e : ∀ b ∈ range H, (∑ i : Fin n, f a i * f b i) ≤
        (if b=a then C*n else 0) + η*n := by
      intro b hb
      split_ifs with eq
      · subst b
        simp_rw [← sq]
        unfold f
        rw [Equiv.sum_comp ((finRotate n)^a) (fun i : Fin n => X i.val^2)]
        exact m.trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]
        exact c a b (mem_range.mp ha) (mem_range.mp hb) (Ne.symm eq)
    refine (sum_le_sum e).trans ?_
    rw [sum_add_distrib]
    simp [ha]
  let F (i : Fin n) := ∑ a ∈ range H, f a i
  have total : ∑ i : Fin n, F i = H*S := by
    unfold F
    rw [sum_comm]
    simp_rw [same]
    simp
  have bound : (∑ i : Fin n, F i^2) ≤ H*(C*n+H*(η*n)) := by
    unfold F
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ) (t:=range H)]
    simpa [mul_add] using sum_le_sum row
  have cs : (∑ i : Fin n, F i)^2 ≤ (univ : Finset (Fin n)).card *
      ∑ i : Fin n, F i^2 := sq_sum_le_card_mul_sum_sq
  rw [total,card_univ,Fintype.card_fin] at cs
  have small : S^2 < (ε*n)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (H:ℝ))
    rw [← mul_pow]
    refine cs.trans_lt ((mul_le_mul_of_nonneg_left bound np.le).trans_lt ?_)
    have z := mul_lt_mul_of_pos_left budget (show 0 < (H:ℝ)*n^2 by positivity)
    unfold η at *
    nlinarith
  have e : (count inSequence (2^n):ℝ)/n-2*Real.log 2 = S/n := by
    unfold S
    field_simp
  rw [Real.dist_eq,e,abs_div,abs_of_pos np,div_lt_iff₀ np]
  by_contra! big
  have rev := pow_le_pow_left₀ (show 0 ≤ ε*n by positivity) big 2
  rw [sq_abs] at rev
  exact (not_le_of_gt small) rev

end OMA.R_oeis_a370305_R1_H1_R1
