import OMAReductions.R_Erdos32_erdos_32_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H1
open Finset
open scoped Classical

/-- For each target, at most one shift per exceptional value can fail. -/
private theorem thin (U E : Finset ℕ) (D q : ℕ) (hd : 0 < D)
    (lo : ∀ n ∈ U, 2 * D ≤ n) (small : q * E.card ≤ D) :
    ∃ u ∈ range D, q * (U.filter (fun n => n - (D + u) ∈ E)).card ≤ U.card := by
  have few (n : ℕ) (hn : n ∈ U) :
      ((range D).filter (fun u => n - (D + u) ∈ E)).card ≤ E.card := by
    apply le_trans _ (card_image_le (f := fun e => n - (D + e)) (s := E))
    apply card_le_card
    intro u hu
    obtain ⟨hu, he⟩ := mem_filter.mp hu
    have := lo n hn
    have := mem_range.mp hu
    exact mem_image.mpr ⟨_, he, by omega⟩
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hd.ne')
  rw [← Finset.mul_sum]
  have swap : (∑ u ∈ range D, (U.filter (fun n => n - (D + u) ∈ E)).card) =
      ∑ n ∈ U, ((range D).filter (fun u => n - (D + u) ∈ E)).card := by
    simp only [card_filter]
    rw [sum_comm]
  rw [swap, Finset.mul_sum]
  calc
    _ ≤ ∑ _n ∈ U, D := sum_le_sum fun n hn => (Nat.mul_le_mul_left _ (few n hn)).trans small
    _ = _ := by simp [mul_comm]

private theorem amplify (D q X : ℕ) (B E : Finset ℕ) (hd : 0 < D)
    (small : q * E.card ≤ D)
    (cover : ∀ n < X, n ∈ E ∨ ∃ a ∈ B, a ≤ n ∧ (n - a).Prime)
    (k : ℕ) (U : Finset ℕ) (bound : U.card < q ^ k)
    (valid : ∀ n ∈ U, 2 * D ≤ n ∧ n < X) :
    ∃ T : Finset ℕ, T.card ≤ k * B.card ∧ (∀ a ∈ T, D ≤ a) ∧
      ∀ n ∈ U, ∃ a ∈ T, a ≤ n ∧ (n - a).Prime := by
  induction k generalizing U with
  | zero =>
    have : U = ∅ := card_eq_zero.mp (by rw [pow_zero] at bound; omega)
    exact ⟨∅, by simp, by simp, by simp [this]⟩
  | succ k ih =>
    obtain ⟨u, hu, hthin⟩ := thin U E D q hd (fun n hn => (valid n hn).1) small
    let V := U.filter (fun n => n - (D + u) ∈ E)
    have hv : V.card < q ^ k := by
      rw [pow_succ'] at bound
      exact lt_of_mul_lt_mul_left (hthin.trans_lt bound) (Nat.zero_le _)
    obtain ⟨T, ht, hmin, hcov⟩ := ih V hv (fun n hn => valid n (mem_filter.mp hn).1)
    refine ⟨T ∪ B.image (fun a => D + u + a), ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add ht card_image_le)
    · intro a ha
      rcases mem_union.mp ha with h | h
      · exact hmin a h
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      omega
    · intro n hn
      obtain ⟨hlo, hhi⟩ := valid n hn
      rcases cover (n - (D + u)) (by omega) with he | ⟨a, ha, hle, hp⟩
      · obtain ⟨b, hb, hgood⟩ := hcov n (mem_filter.mpr ⟨hn, he⟩)
        exact ⟨b, mem_union_left _ hb, hgood⟩
      have := mem_range.mp hu
      refine ⟨D + u + a, mem_union_right _ (mem_image_of_mem _ ha), by omega, ?_⟩
      rwa [← Nat.sub_sub]

theorem result : OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1.H1 := by
  intro r i hr B E he hc
  let X := 2 ^ ((r + 1) * i)
  let D := 2 ^ (r * i)
  have hs : 2 ^ i * E.card ≤ D := by
    apply le_trans (Nat.mul_le_mul_left _ he)
    rw [← pow_add, show i + (r - 1) * i = r * i by rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left i hr; omega]
  have hb : (Ico (2 * D) X).card < (2 ^ i) ^ (r + 1) := by
    rw [Nat.card_Ico, ← pow_mul, mul_comm i]
    change X - 2 * D < X
    exact Nat.sub_lt (by unfold X; positivity) (by unfold D; positivity)
  obtain ⟨T, ht, hmin, hall⟩ := amplify D (2 ^ i) X B E (by unfold D; positivity) hs hc
    (r + 1) (Ico (2 * D) X) hb (fun _ h => mem_Ico.mp h)
  refine ⟨T, ht, hmin, fun n hn hx => hall n (mem_Ico.mpr ⟨?_, hx⟩)⟩
  rwa [pow_succ'] at hn

end OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R2_H2_R1.H1 :=
  OMA.P_Erdos32_erdos_32_R2_H2_R2_H2_R1_H1.result
