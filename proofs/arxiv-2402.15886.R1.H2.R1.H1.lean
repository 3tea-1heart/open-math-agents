import OMAReductions.R_arxiv_2402_15886_R1_H2_R1

/-!
Proof of `OMA.R_arxiv_2402_15886_R1_H2_R1.H1`:
Shifted Gaussian polynomial coefficientwise dominance.

For all 0 <= m, r <= L and e >= 0 with r * (L - r) + e <= m * (L - m),
  (X ^ e * gaussian L r).coeff d <= (gaussian L m).coeff d.

Induction on L. The Gaussian polynomials satisfy both q-Pascal recurrences,
are symmetric in r and are palindromic (`reflect`). By symmetry reduce to
2 * m, 2 * r <= L, then chain through adjacent indices. An adjacent step
follows from the recurrence and induction, or for the largest shift from the
unshifted step by reflection.
-/

namespace OMA.P_arxiv_2402_15886_R1_H2_R1_H1

open OMA.S_arxiv_2402_15886 Polynomial

@[simp] lemma g0 (n : ℕ) : gaussian n 0 = 1 := by cases n <;> rfl

lemma gz : ∀ n r : ℕ, n < r → gaussian n r = 0
  | 0, _ + 1, _ => rfl
  | n + 1, r + 1, h => by simp [gaussian, gz n r (by omega), gz n (r + 1) (by omega)]

lemma gs : ∀ n : ℕ, gaussian n n = 1
  | 0 => rfl
  | n + 1 => by simp [gaussian, gz n, gs n]

lemma g1 : ∀ n : ℕ, gaussian n 1 = ∑ i ∈ Finset.range n, X ^ i
  | 0 => rfl
  | n + 1 => by simp [gaussian, g1 n, Finset.sum_range_succ]

lemma du : ∀ n r : ℕ, gaussian (n + 1) (r + 1) = X ^ (r + 1) * gaussian n (r + 1) + gaussian n r
  | n, 0 => by rw [g0, g1, g1, geom_sum_succ, pow_one]
  | 0, r + 1 => by simp [gaussian]
  | n + 1, r + 1 => by
    have h : X ^ (n - r) * X ^ (r + 1) * gaussian n (r + 1) =
        X ^ (r + 2) * X ^ (n - (r + 1)) * gaussian n (r + 1) := by
      rcases le_or_gt n r with h | h
      · simp [gz n (r + 1) (by omega)]
      · rw [← pow_add, ← pow_add]; congr 2; omega
    rw [gaussian, Nat.succ_sub_succ]
    linear_combination du n (r + 1) - X ^ (r + 2) * gaussian.eq_4 n (r + 1) +
      X ^ (n - r) * du n r - gaussian.eq_4 n r + h

lemma sy : ∀ n r : ℕ, r ≤ n → gaussian n (n - r) = gaussian n r
  | n, 0, _ => by simp [gs]
  | n + 1, r + 1, h => by
    rcases (Nat.le_of_succ_le_succ h).eq_or_lt with rfl | h
    · simp [gs]
    · have e : n - (r + 1) + 1 = n - r := by omega
      rw [Nat.succ_sub_succ, ← e, du, e, sy n r h.le, sy n (r + 1) h, gaussian, add_comm]

lemma dg : ∀ n r : ℕ, (gaussian n r).natDegree ≤ r * (n - r)
  | n, 0 => by simp
  | 0, r + 1 => by simp [gaussian]
  | n + 1, r + 1 => by
    rw [gaussian, Nat.succ_sub_succ]
    refine natDegree_add_le_of_degree_le ((dg n (r + 1)).trans (Nat.mul_le_mul_left _ (by omega)))
      (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, add_one_mul, add_comm]
    exact Nat.add_le_add_right (dg n r) _

lemma sh (p : ℤ[X]) (k : ℕ) {D : ℕ} (h : p.natDegree ≤ D) :
    reflect (k + D) p = X ^ k * reflect D p := by
  rw [← reflect_one, ← reflect_mul 1 p (natDegree_one.trans_le k.zero_le) h, one_mul]

lemma pl : ∀ n r : ℕ, reflect (r * (n - r)) (gaussian n r) = gaussian n r
  | n, 0 => by simp
  | 0, r + 1 => by simp [gaussian]
  | n + 1, r + 1 => by
    have a : reflect ((r + 1) * (n - r)) (gaussian n (r + 1)) = X ^ (r + 1) * gaussian n (r + 1) := by
      rcases le_or_gt n r with h | h
      · simp [gz n (r + 1) (by omega)]
      · rw [show (r + 1) * (n - r) = r + 1 + (r + 1) * (n - (r + 1)) by
          rw [show n - r = n - (r + 1) + 1 by omega]; ring, sh _ _ (dg _ _), pl]
    rw [Nat.succ_sub_succ]
    nth_rw 1 [gaussian]
    rw [reflect_add, a, add_one_mul, add_comm (r * (n - r)),
      reflect_mul _ _ (natDegree_X_pow_le _) (dg _ _), pl, du]
    simp

lemma mn {p q : ℤ[X]} (h : ∀ d, p.coeff d ≤ q.coeff d) (k d : ℕ) :
    (X ^ k * p).coeff d ≤ (X ^ k * q).coeff d := by
  simp only [coeff_X_pow_mul']; split_ifs; exacts [h _, le_rfl]

lemma st {L m : ℕ} (h : 2 * m + 1 ≤ L) :
    (m + 1) * (L - (m + 1)) = m * (L - m) + (L - (2 * m + 1)) := by
  zify [show m + 1 ≤ L by omega, show m ≤ L by omega, h]; ring

lemma dm : ∀ L m r e d : ℕ, m ≤ L → r ≤ L → r * (L - r) + e ≤ m * (L - m) →
    (X ^ e * gaussian L r).coeff d ≤ (gaussian L m).coeff d
  | 0, m, r, e, d, hm, hr, h => by simp_all
  | L + 1, m, r, e, d, hm, hr, h => by
    have adj : ∀ a, 2 * a + 2 ≤ L + 1 → ∀ e ≤ L - 2 * a, ∀ d,
        (X ^ e * gaussian (L + 1) a).coeff d ≤ (gaussian (L + 1) (a + 1)).coeff d := by
      rintro (_ | b) ha e he d
      · simp [g1, coeff_X_pow]
        split_ifs <;> omega
      have gen : ∀ e, e + 2 * b + 3 ≤ L → ∀ d,
          (X ^ e * gaussian (L + 1) (b + 1)).coeff d ≤ (gaussian (L + 1) (b + 1 + 1)).coeff d := by
        intro e he d
        have h1 := st (L := L) (m := b + 1) (by omega)
        have h2 := st (L := L) (m := b) (by omega)
        rw [gaussian, gaussian, mul_add, coeff_add, coeff_add, ← mul_assoc, ← pow_add,
          show e + (L - b) = L - (b + 1) + (e + 1) by omega, pow_add, mul_assoc]
        exact add_le_add (dm L _ _ _ _ (by omega) (by omega) (by omega))
          (mn (fun d => dm L _ _ _ d (by omega) (by omega) (by omega)) _ _)
      rcases (show e + 2 * b + 3 ≤ L ∨ e = L - 2 * b - 2 by omega) with h | rfl
      · exact gen e h d
      have := st (L := L + 1) (m := b + 1) (by omega)
      rw [← pl (L + 1) (b + 1), ← sh _ _ (dg _ _), ← pl (L + 1) (b + 1 + 1),
        show (b + 1 + 1) * (L + 1 - (b + 1 + 1)) = L - 2 * b - 2 + (b + 1) * (L + 1 - (b + 1)) by
          omega, coeff_reflect, coeff_reflect]
      simpa using gen 0 (by omega) _
    have chain : ∀ r m, r ≤ m → 2 * m ≤ L + 1 → ∀ e d, r * (L + 1 - r) + e ≤ m * (L + 1 - m) →
        (X ^ e * gaussian (L + 1) r).coeff d ≤ (gaussian (L + 1) m).coeff d := by
      intro r m hrm
      induction m, hrm using Nat.le_induction with
      | base =>
        intro _ e d h
        obtain rfl : e = 0 := by omega
        simp
      | succ m hrm ih =>
        intro h2 e d h
        have := st (L := L + 1) (m := m) (by omega)
        have : r * (L + 1 - r) ≤ m * (L + 1 - m) := by
          zify [show r ≤ L + 1 by omega, show m ≤ L + 1 by omega]; nlinarith
        obtain ⟨x, y, rfl, hx, hy⟩ : ∃ x y, e = x + y ∧ x ≤ L - 2 * m ∧
            r * (L + 1 - r) + y ≤ m * (L + 1 - m) :=
          ⟨min e (L - 2 * m), e - (L - 2 * m), by omega, by omega, by omega⟩
        rw [pow_add, mul_assoc]
        exact (mn (fun d => ih (by omega) y d hy) x d).trans (adj m (by omega) x hx d)
    have key : ∀ m ≤ L + 1, ∃ k, 2 * k ≤ L + 1 ∧ gaussian (L + 1) k = gaussian (L + 1) m ∧
        k * (L + 1 - k) = m * (L + 1 - m) := fun m hm => by
      rcases le_total (2 * m) (L + 1) with h | h
      · exact ⟨m, h, rfl, rfl⟩
      · exact ⟨L + 1 - m, by omega, sy _ _ hm, by rw [Nat.sub_sub_self hm, mul_comm]⟩
    obtain ⟨a, ha, ga, pa⟩ := key m hm
    obtain ⟨c, hc, gc, pc⟩ := key r hr
    rw [← ga, ← gc]
    rw [← pa, ← pc] at h
    refine chain c a ?_ ha e d h
    by_contra! hac
    zify [show a ≤ L + 1 by omega, show c ≤ L + 1 by omega] at h hac hc
    nlinarith

end OMA.P_arxiv_2402_15886_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1_H2_R1.H1 := by
  intro L m r e d hm hr hrL h
  lift r to ℕ using hr
  have : r ≤ L := by omega
  simp [OMA.S_arxiv_2402_15886.gaussianAt]
  exact OMA.P_arxiv_2402_15886_R1_H2_R1_H1.dm L m r e d hm this (by zify [hm, this]; exact h)
