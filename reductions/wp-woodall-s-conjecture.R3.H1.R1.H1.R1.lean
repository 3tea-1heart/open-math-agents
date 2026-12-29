import OMAReductions.R_wp_woodall_s_conjecture_R3_H1_R1

/-! A rationally dependent tight cut introduces no new coloring constraint. -/
namespace OMA.R_wp_woodall_s_conjecture_R3_H1_R1_H1_R1
open OMA.S_wp_woodall_s_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    k = 2 → k % 2 = 0 →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
      (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ dicutEdges E S = D) →
      (∀ D ∈ F, ∃ e ∈ D, ∃ f ∈ D,
        (∃ A ∈ F.erase D, e ∈ A ∧ f ∉ A) ∧ (∃ B ∈ F.erase D, f ∈ B ∧ e ∉ B)) →
      (∀ D ∈ F, ∃ c : V × V → Fin k, ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c) →
      (∀ D ∈ F, D.card = k) →
      (∀ D ∈ F, ¬ ∃ w : Finset (V × V) → ℚ, ∀ e : V × V,
        (if e ∈ D then (1 : ℚ) else 0) = ∑ A ∈ F.erase D, if e ∈ A then w A else 0) →
      ∃ c : V × V → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ),
    4 ≤ k → k % 2 = 0 →
    (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
    ∀ F : Finset (Finset (V × V)),
      (∀ D ∈ F, ∃ S, IsDicutSet E S ∧ dicutEdges E S = D) →
      (∀ D ∈ F, ∃ e ∈ D, ∃ f ∈ D,
        (∃ A ∈ F.erase D, e ∈ A ∧ f ∉ A) ∧ (∃ B ∈ F.erase D, f ∈ B ∧ e ∉ B)) →
      (∀ D ∈ F, ∃ c : V × V → Fin k, ∀ A ∈ F.erase D, ∀ i, i ∈ A.image c) →
      (∀ D ∈ F, D.card = k) →
      (∀ D ∈ F, ¬ ∃ w : Finset (V × V) → ℚ, ∀ e : V × V,
        (if e ∈ D then (1 : ℚ) else 0) = ∑ A ∈ F.erase D, if e ∈ A then w A else 0) →
      ∃ c : V × V → Fin k, ∀ A ∈ F, ∀ i, i ∈ A.image c

theorem main : H1 → H2 → OMA.R_wp_woodall_s_conjecture_R3_H1_R1.H1 := by
  classical
  intro two many V _ _ E k pos even lower F cuts tr rest tight
  by_cases dep : ∃ D ∈ F, ∃ w : Finset (V × V) → ℚ, ∀ e : V × V,
      (if e ∈ D then (1 : ℚ) else 0) = ∑ A ∈ F.erase D, if e ∈ A then w A else 0
  · obtain ⟨D, hd, w, row⟩ := dep
    obtain ⟨c, hc⟩ := rest D hd
    let hit := fun (i : Fin k) (e : V × V) => if c e = i then (1 : ℚ) else 0
    have once (A) (ha : A ∈ F.erase D) (i) : ∑ e ∈ A, hit i e = 1 := by
      have full : A.image c = Finset.univ :=
        Finset.eq_univ_of_forall (hc A ha)
      have inj : Set.InjOn c (A : Set (V × V)) := by
        apply Finset.card_image_iff.mp
        rw [full, Finset.card_univ, Fintype.card_fin, tight A (Finset.mem_of_mem_erase ha)]
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (hc A ha i)
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp [hit, hxi]
      · intro y hy ne
        unfold hit
        exact if_neg (fun heq => ne (inj hy hx (heq.trans hxi.symm)))
    have total (i) : ∑ e ∈ D, hit i e = ∑ A ∈ F.erase D, w A := by
      calc
        _ = ∑ e : V × V, (if e ∈ D then (1 : ℚ) else 0) * hit i e := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem_eq]
        _ = ∑ A ∈ F.erase D, ∑ e : V × V, (if e ∈ A then w A else 0) * hit i e := by
          simp_rw [row, Finset.sum_mul]
          rw [Finset.sum_comm]
        _ = _ := by
          refine Finset.sum_congr rfl fun A ha => ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem_eq, ← Finset.mul_sum,
            once A ha i, mul_one]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < D.card by rw [tight D hd]; exact pos)
    have nz : 0 < ∑ e ∈ D, hit (c x) e := by
      apply Finset.sum_pos'
      · intro y _
        unfold hit
        split <;> norm_num
      · exact ⟨x, hx, by simp [hit]⟩
    refine ⟨c, fun A ha i => ?_⟩
    by_cases eq : A = D
    · subst A
      by_contra miss
      have zero : ∑ e ∈ D, hit i e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        unfold hit
        exact if_neg (fun h => miss (Finset.mem_image.mpr ⟨e, he, h⟩))
      rw [total, ← total i, zero] at nz
      exact lt_irrefl _ nz
    · exact hc A (Finset.mem_erase.mpr ⟨eq, ha⟩) i
  · have free := not_exists.mp dep
    by_cases h : k = 2
    · exact two V E k h even lower F cuts tr rest tight
        (fun D hd w => free D ⟨hd, w⟩)
    · exact many V E k (by omega) even lower F cuts tr rest tight
        (fun D hd w => free D ⟨hd, w⟩)

end OMA.R_wp_woodall_s_conjecture_R3_H1_R1_H1_R1
