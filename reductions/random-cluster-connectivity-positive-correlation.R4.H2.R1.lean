import OMAReductions.R_random_cluster_connectivity_positive_correlation_R4
import Mathlib

-- Reduction random-cluster-connectivity-positive-correlation.R4.H2.R1 of step random-cluster-connectivity-positive-correlation.R4.H2
-- Credit: @Magicalliuning, AI-assisted with OpenAI Codex (GPT-6).
-- Parent derivative reduction by @TheBeems, statement by @rongou.
-- Based on the entropy duality proof in
-- https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/8ce66446c73e115b4f6e99c7301d6ce524828cb6/increments/rc/entropy
/-!
Ordered pairs of actual configurations, S = 10 x 01 and T = 11 x 00.
K counts components in both copies. P is Shannon entropy and F is P minus
the expectation of K. Each transfer matches the total expected incidences
of all edges (test L against arbitrary additive prices). No q or activity
variable occurs in either problem. The output laws may differ.

H1 asks to improve P and F simultaneously, enough when -log q is in [0,1].
H2 asks to improve F and reduce expected K, enough for -log q above 1.
Only strictly positive input laws need to be tested. The entropy variational
bound proves the entire sign for fixed activities, hence also at every R4
stationary point. The hypotheses are open.
-/
namespace OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1

open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a b c d : Fin n),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let E := Finset (Sym2 (Fin n))
    let X := connectivityEvent a b
    let Y := connectivityEvent c d
    let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
    let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
    let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
    let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
    let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
      (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
    let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
    let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
    let F := fun U p => P U p - C U p
    ∀ p : E × E → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
      ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
        (∀ w, ∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
        F S p ≤ F T r ∧ P S p ≤ P T r

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a b c d : Fin n),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let E := Finset (Sym2 (Fin n))
    let X := connectivityEvent a b
    let Y := connectivityEvent c d
    let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
    let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
    let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
    let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
    let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
      (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
    let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
    let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
    let F := fun U p => P U p - C U p
    ∀ p : E × E → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
      ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
        (∀ w, ∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
        F S p ≤ F T r ∧ C T r ≤ C S p

section Variational
variable {α : Type} (S T : Finset α) (u : α → ℝ)

lemma tangent {x : ℝ} (hx : 0 ≤ x) (v : ℝ) :
    negMulLog x + x*v ≤ exp v - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, (exp_pos v).le]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v - log x)) hx
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at he
  rw [negMulLog_def]
  linarith

lemma variational
    (transfer : ∀ p : α → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
      ∃ r : α → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
        (∑ i ∈ S, negMulLog (p i)) + (∑ i ∈ S, p i * u i) ≤
        (∑ i ∈ T, negMulLog (r i)) + (∑ i ∈ T, r i * u i)) :
    ∑ i ∈ S, exp (u i) ≤ ∑ i ∈ T, exp (u i) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact sum_nonneg fun _ _ => (exp_pos _).le
  let Z := ∑ i ∈ S, exp (u i)
  have hz : 0 < Z := sum_pos (fun _ _ => exp_pos _) h
  let p := fun i => exp (u i) / Z
  have hp : ∑ i ∈ S, p i = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hz.ne'
  obtain ⟨r,hr,hr1,hv⟩ := transfer p (fun i _ => div_pos (exp_pos _) hz) hp
  have eq : (∑ i ∈ S, negMulLog (p i)) + (∑ i ∈ S, p i * u i) = log Z := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ S, p i * log Z := by
        refine sum_congr rfl fun i _ => ?_
        simp only [negMulLog_def, show log (p i) = u i - log Z by
          unfold p; rw [log_div (exp_pos _).ne' hz.ne', log_exp]]
        ring
      _ = _ := by rw [← sum_mul,hp,one_mul]
  have hle := sum_le_sum (s := T) fun i hi => tangent (hr i hi) (u i - log Z)
  simp only [mul_sub, exp_sub, exp_log hz, sum_add_distrib, sum_sub_distrib,
    div_eq_mul_inv, ← sum_mul, hr1, one_mul] at hle
  have hh : 1 ≤ (∑ i ∈ T, exp (u i)) / Z := by rw [div_eq_mul_inv]; linarith only [eq,hv,hle]
  simpa only [one_mul] using (le_div_iff₀ hz).mp hh

lemma energy_score (p L K : α → ℝ) (b : ℝ) :
    (∑ i ∈ S, p i * (L i - b * K i)) =
      (∑ i ∈ S, p i * L i) - b * ∑ i ∈ S, p i * K i := by
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm b]

lemma interpolate {Ps Pt Cs Ct b : ℝ} (hb : 0 ≤ b)
    (hf : Ps - Cs ≤ Pt - Ct)
    (hs : b ≤ 1 → Ps ≤ Pt) (ht : 1 < b → Ct ≤ Cs) :
    Ps - b * Cs ≤ Pt - b * Ct := by
  rcases le_or_gt b 1 with h|h
  · linarith only [mul_le_mul_of_nonneg_left hf hb,
      mul_le_mul_of_nonneg_left (hs h) (sub_nonneg.mpr h)]
  · linarith only [hf, mul_le_mul_of_nonneg_left (ht h) (sub_nonneg.mpr h.le)]

end Variational

section Cells
variable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (P Q : Finset (Sym2 (Fin n)) → Prop)

lemma split_mass :
    partitionSum G q z P = partitionSum G q z (fun x => P x ∧ Q x) +
      partitionSum G q z (fun x => P x ∧ ¬ Q x) := by
  unfold partitionSum
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> by_cases hy : Q x <;> simp [hx,hy]

lemma determinant :
    let Z := partitionSum G q z
    Z (fun x => P x ∧ Q x) * Z (fun _ => True) - Z P * Z Q =
    Z (fun x => P x ∧ Q x) * Z (fun x => ¬ P x ∧ ¬ Q x) -
      Z (fun x => P x ∧ ¬ Q x) * Z (fun x => Q x ∧ ¬ P x) := by
  dsimp only
  have ht := split_mass G q z (fun _ => True) P
  have hn := split_mass G q z (fun x => ¬ P x) Q
  have hq := split_mass G q z Q P
  simp only [true_and] at ht
  rw [show (fun x => ¬ P x ∧ Q x) = (fun x => Q x ∧ ¬ P x) by ext; exact and_comm] at hn
  rw [show (fun x => Q x ∧ P x) = (fun x => P x ∧ Q x) by ext; exact and_comm] at hq
  rw [ht, hn, hq, split_mass G q z P Q]
  ring

lemma pair_sum (hq : 0 < q) (hz : ∀ e ∈ G.edgeSet, 0 < z e) :
    let M := fun F : Finset (Sym2 (Fin n)) → Prop => G.edgeFinset.powerset.filter F
    ∑ i ∈ M P ×ˢ M Q, exp (((∑ e ∈ i.1, log (z e)) + ∑ e ∈ i.2, log (z e)) -
      (-log q) * ((componentCount i.1 : ℝ) + componentCount i.2)) =
      partitionSum G q z P * partitionSum G q z Q := by
  have hw (A : Finset (Sym2 (Fin n))) (ha : A ⊆ G.edgeFinset) :
      exp ((∑ e ∈ A, log (z e)) + componentCount A * log q) = weight q z A := by
    rw [exp_add, Real.exp_sum, Real.exp_nat_mul, exp_log hq, weight, mul_comm]
    exact congrArg _ (prod_congr rfl fun e he => exp_log (hz e (SimpleGraph.mem_edgeFinset.mp (ha he))))
  unfold partitionSum
  dsimp only
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [← hw _ (mem_powerset.mp (mem_filter.mp ha).1),
      ← hw _ (mem_powerset.mp (mem_filter.mp hb).1), ← exp_add]
  congr 1
  ring

end Cells

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R4.H2 := by
  intro warm cold n G z a b c d hz ab ac ad bc bd cd
  let E := Finset (Sym2 (Fin n))
  let X := connectivityEvent a b
  let Y := connectivityEvent c d
  let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
  let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
  let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
  let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
  let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
    (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
  let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
  let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
  let F := fun U p => P U p - C U p
  intro _Z _A _B _C _T _D _M _L q hq hq1 _
  change 0 ≤ partitionSum G q z (fun i => X i ∧ Y i) * partitionSum G q z (fun _ => True) -
    partitionSum G q z X * partitionSum G q z Y
  rw [determinant G q z X Y]
  apply sub_nonneg.mpr
  rw [← pair_sum _ _ _ _ _ hq hz, ← pair_sum _ _ _ _ _ hq hz]
  let w := fun e => log (z e)
  let β := -log q
  have hβ : 0 ≤ β := (neg_pos.mpr (Real.log_neg hq hq1)).le
  apply variational S T (fun i => L w i - β * K i)
  intro p hp hp1
  have tr : ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
      (∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
      F S p ≤ F T r ∧ (β ≤ 1 → P S p ≤ P T r) ∧ (1 < β → C T r ≤ C S p) := by
    rcases le_or_gt β 1 with h|h
    · obtain ⟨r,hr,hr1,he,hf,hs⟩ := warm n G a b c d ab ac ad bc bd cd p hp hp1
      exact ⟨r,hr,hr1,he w,hf,fun _ => hs,fun h' => False.elim (h.not_gt h')⟩
    · obtain ⟨r,hr,hr1,he,hf,ht⟩ := cold n G a b c d ab ac ad bc bd cd p hp hp1
      exact ⟨r,hr,hr1,he w,hf,fun h' => False.elim (h.not_ge h'),fun _ => ht⟩
  obtain ⟨r,hr,hr1,he,hf,hs,ht⟩ := tr
  refine ⟨r,hr,hr1,?_⟩
  rw [energy_score, energy_score, he]
  change P S p + (_ - β * C S p) ≤ P T r + (_ - β * C T r)
  linarith only [interpolate hβ hf hs ht]

end OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1
