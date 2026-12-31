import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1
import Mathlib

open OMA.S_atsp_subtour_factor_two Finset

namespace OMA.SolAtspH2

lemma idx {N : ℕ} (hN : 0 < N + 2) (i : Fin (N+2)) :
    (⟨(i.val + 1) % (N+2), Nat.mod_lt _ hN⟩ : Fin (N+2)) = i + 1 := by
  ext; rw [Fin.val_add, Fin.val_one]

lemma cyc_eq {N : ℕ} (hN : 0 < N + 2) (d : Fin (N+2) → Fin (N+2) → ℝ)
    (p : Equiv.Perm (Fin (N+2))) :
    cycleCost hN d p = ∑ i, d (p i) (p (i+1)) := by
  unfold cycleCost
  exact Finset.sum_congr rfl (fun i _ => by rw [idx hN i])

lemma cyc_rot {N : ℕ} (hN : 0 < N + 2) (d : Fin (N+2) → Fin (N+2) → ℝ)
    (p : Equiv.Perm (Fin (N+2))) (s : Fin (N+2)) :
    cycleCost hN d ((Equiv.addRight s).trans p) = cycleCost hN d p := by
  rw [cyc_eq, cyc_eq]
  simp only [Equiv.trans_apply, Equiv.coe_addRight]
  have h : ∀ i : Fin (N+2), i + 1 + s = (i + s) + 1 := fun i => by abel
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight s) (fun i => d (p i) (p (i+1)))

end OMA.SolAtspH2

open OMA.SolAtspH2 in
theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro E F r hEr hFr hEF x c hx hab hc hcyc y hy d
  have hyd : ∀ i j, y i j = x (F (some i)) (E (some j)) := fun _ _ => rfl
  have hdd : ∀ i j, d i j = if i = j then 0 else
      c (F (some i)) (E (some j)) + c (E (some j)) (F (some j)) := fun _ _ => rfl
  clear_value y d
  obtain ⟨c0, cnn, ctri⟩ := hc
  have hEF' : ∀ i, i ≠ r → E (some i) = F (some i) := fun i hi => (hEF i hi).symm
  have hint : ∀ j, c (E (some j)) (F (some j)) = if j = r then c (F none) (E none) else 0 := by
    intro j
    split_ifs with hj
    · subst hj; rw [hEr, hFr]
    · rw [hEF' j hj, c0]
  have hintsum : ∑ j, c (E (some j)) (F (some j)) = c (F none) (E none) := by
    simp only [hint]; simp
  have dnn : ∀ i j, 0 ≤ d i j := by
    intro i j; rw [hdd]; split_ifs
    · exact le_rfl
    · exact add_nonneg (cnn _ _) (cnn _ _)
  refine ⟨⟨?_, dnn, ?_⟩, ?_, ?_⟩
  · intro u; rw [hdd]; simp
  · intro u v w
    by_cases huw : u = w
    · subst huw; rw [hdd u u, if_pos rfl]; linarith [dnn u v, dnn v u]
    by_cases huv : u = v
    · subst huv; rw [hdd u u, if_pos rfl]; simp
    by_cases hvw : v = w
    · subst hvw; rw [hdd v v, if_pos rfl]; simp
    rw [hdd, hdd, hdd, if_neg huw, if_neg huv, if_neg hvw]
    linarith [ctri (F (some u)) (E (some v)) (E (some w)),
      ctri (E (some v)) (F (some v)) (E (some w))]
  · have key : ∀ p : Equiv.Perm (Fin (m+2)), p (Fin.last (m+1)) = r →
        1 ≤ cycleCost (by omega : 0 < m + 2) d p := by
      intro p hp
      let q : Equiv.Perm (Fin (m+2+1)) := (finSuccEquivLast.trans (Equiv.optionCongr p)).trans E
      have hq1 : ∀ j : Fin (m+2), q (Fin.castSucc j) = E (some (p j)) := by
        intro j; simp [q, finSuccEquivLast_castSucc]
      have hq2 : q (Fin.last (m+2)) = E none := by simp [q]
      have hq0 : q 0 = E (some (p 0)) := by
        have := hq1 0; rwa [Fin.castSucc_zero] at this
      have h1 := hcyc q
      refine h1.trans (le_of_eq ?_)
      rw [cyc_eq (N := m+1), cyc_eq]
      have L : ∑ i : Fin (m+2+1), c (q i) (q (i+1)) =
          ∑ k : Fin (m+1), c (E (some (p (Fin.castSucc k)))) (E (some (p k.succ)))
            + c (F none) (E none) + c (E none) (E (some (p 0))) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coeSucc_eq_succ, Fin.last_add_one, hq2, hq0]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.succ_castSucc, Fin.succ_last, hq1, hq2, hp, hEr]
      have R : ∑ i, d (p i) (p (i+1)) =
          ∑ k : Fin (m+1), d (p (Fin.castSucc k)) (p k.succ) + d r (p 0) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coeSucc_eq_succ, Fin.last_add_one, hp]
      have hd1 : ∀ k : Fin (m+1), d (p (Fin.castSucc k)) (p k.succ) =
          c (E (some (p (Fin.castSucc k)))) (E (some (p k.succ)))
            + c (E (some (p k.succ))) (F (some (p k.succ))) := by
        intro k
        have hne : p (Fin.castSucc k) ≠ p k.succ :=
          fun h => (show Fin.castSucc k < k.succ from Fin.castSucc_lt_succ).ne (p.injective h)
        have hnr : p (Fin.castSucc k) ≠ r :=
          fun h => (Fin.castSucc_lt_last k).ne (p.injective (h.trans hp.symm))
        rw [hdd, if_neg hne, hEF' _ hnr]
      have h0 : p 0 ≠ r := fun h =>
        (show (0 : Fin (m+2)) ≠ Fin.last (m+1) by simp [Fin.ext_iff])
          (p.injective (h.trans hp.symm))
      have hd2 : d r (p 0) = c (E none) (E (some (p 0)))
          + c (E (some (p 0))) (F (some (p 0))) := by
        rw [hdd, if_neg (Ne.symm h0), hFr]
      have hsum : ∑ k : Fin (m+1), c (E (some (p k.succ))) (F (some (p k.succ)))
          + c (E (some (p 0))) (F (some (p 0))) = c (F none) (E none) := by
        rw [← hintsum, ← Equiv.sum_comp p (fun j => c (E (some j)) (F (some j))),
          Fin.sum_univ_succ (f := fun j => c (E (some (p j))) (F (some (p j))))]
        ring
      rw [L, R]
      simp only [hd1, hd2, Finset.sum_add_distrib]
      linarith [hsum]
    intro p
    rw [← cyc_rot _ d p (p.symm r - Fin.last (m+1))]
    apply key
    simp
  · unfold flowCost
    have hrow : ∀ v, v ≠ E none → x (F none) v = 0 := fun v hv =>
      OMA.R_atsp_subtour_factor_two_R1_H2_R1.only_unit (x (F none)) (fun j => hx.1 _ j)
        (hx.2.2.1 _) (E none) hab v hv
    have hcol : ∀ u, u ≠ F none → x u (E none) = 0 := fun u hu =>
      OMA.R_atsp_subtour_factor_two_R1_H2_R1.only_unit (fun i => x i (E none))
        (fun i => hx.1 i _) (hx.2.2.2.1 _) (F none) hab u hu
    have rhs : ∑ u, ∑ v, c u v * x u v = c (F none) (E none) +
        ∑ i, ∑ j, c (F (some i)) (E (some j)) * x (F (some i)) (E (some j)) := by
      rw [OMA.R_atsp_subtour_factor_two_R1_H2_R1.split_sum F]
      congr 1
      · rw [OMA.R_atsp_subtour_factor_two_R1_H2_R1.split_sum E, hab, mul_one]
        have : ∀ j, x (F none) (E (some j)) = 0 :=
          fun j => hrow _ (fun h => by simpa using E.injective h)
        simp [this]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [OMA.R_atsp_subtour_factor_two_R1_H2_R1.split_sum E,
          hcol _ (fun h => by simpa using F.injective h)]
        simp
    rw [rhs]
    have lhs1 : ∀ i j, d i j * y i j = c (F (some i)) (E (some j)) * x (F (some i)) (E (some j))
        + c (E (some j)) (F (some j)) * y i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have : y i i = 0 := hy.2.1 i
        rw [this, ← hyd i i, this]; simp
      · rw [hdd, if_neg hij, hyd]; ring
    simp only [lhs1, Finset.sum_add_distrib]
    have hB : ∑ i, ∑ j, c (E (some j)) (F (some j)) * y i j = c (F none) (E none) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hy.2.2.2.1, mul_one]
      exact hintsum
    linarith [hB]
