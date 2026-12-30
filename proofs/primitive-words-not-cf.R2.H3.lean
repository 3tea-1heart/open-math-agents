import OMAReductions.R_primitive_words_not_cf_R2
import Mathlib

namespace OMA.PrimitiveUUV

theorem per_of_rep (x : List Bool) (k p : ℕ) (hk : 1 ≤ k) (hx : x.length = p) (w : List Bool)
    (hw : w = (List.replicate k x).flatten) :
    ∀ j, j + p < w.length → w[j + p]? = w[j]? := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : w = x ++ (List.replicate k' x).flatten := by
    rw [hw, List.replicate_succ, List.flatten_cons]
  have h2 : w = (List.replicate k' x).flatten ++ x := by
    rw [hw, List.replicate_succ', List.flatten_append]
    simp
  intro j hj
  have hlen : w.length = x.length + (List.replicate k' x).flatten.length := by
    rw [h1, List.length_append]
  have e1 : w[j + p]? = (List.replicate k' x).flatten[j]? := by
    rw [h1, List.getElem?_append_right, hx, Nat.add_sub_cancel]
    omega
  have e2 : w[j]? = (List.replicate k' x).flatten[j]? := by
    rw [h2, List.getElem?_append_left]
    omega
  rw [e1, e2]

theorem per_iter (w : List Bool) (p : ℕ) (hp : ∀ j, j + p < w.length → w[j + p]? = w[j]?) :
    ∀ q j, j + p * q < w.length → w[j + p * q]? = w[j]? := by
  intro q
  induction q with
  | zero => intro j _; simp
  | succ q ih =>
    intro j hj
    have hm : p * (q + 1) = p * q + p := Nat.mul_succ p q
    have e : j + p * (q + 1) = (j + p * q) + p := by omega
    rw [e, hp _ (by omega), ih j (by omega)]

end OMA.PrimitiveUUV

open OMA.PrimitiveUUV in
theorem OMA.solution : OMA.R_primitive_words_not_cf_R2.H3 := by
  intro u v huv hne
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_nil] at hl
    apply hne
    rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show v.length = 0 by omega)]
  · rintro ⟨x, k, hk, hw⟩
    apply hne
    generalize hW : u ++ u ++ v = w at hw
    obtain ⟨n, hn⟩ : ∃ n, u.length = n := ⟨_, rfl⟩
    obtain ⟨p, hpx⟩ : ∃ p, x.length = p := ⟨_, rfl⟩
    have hwlen : w.length = 3 * n := by
      rw [← hW]
      simp only [List.length_append]
      omega
    have hkx : w.length = k * p := by
      rw [hw, ← hpx]
      simp [List.length_flatten, List.sum_replicate]
    have hper := per_of_rep x k p (by omega) hpx w hw
    have hit := per_iter w p hper
    have hu1 : ∀ i, i < n → w[i]? = u[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_left, List.getElem?_append_left]
      all_goals first | omega | (simp only [List.length_append]; omega)
    have hu2 : ∀ i, i < n → w[i + n]? = u[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_left, List.getElem?_append_right, hn, Nat.add_sub_cancel]
      all_goals first | omega | (simp only [List.length_append]; omega)
    have hv : ∀ i, i < n → w[i + 2 * n]? = v[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_right]
      · have e : i + 2 * n - (u ++ u).length = i := by
          simp only [List.length_append]
          omega
        rw [e]
      · simp only [List.length_append]
        omega
    have huu : ∀ i, i < n → w[i + n]? = w[i]? := by
      intro i hi
      rw [hu1 i hi, hu2 i hi]
    have key : ∀ i, i < n → w[i + n]? = w[i + 2 * n]? := by
      intro i hi
      have hp : 0 < p := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · subst h0
          rw [Nat.mul_zero] at hkx
          omega
        · exact h0
      by_cases hk3 : 3 ≤ k
      · have hpn : p ≤ n := by
          have := Nat.mul_le_mul_right p hk3
          omega
        obtain ⟨r, q, hdiv, hr⟩ : ∃ r q, r + p * q = i + n ∧ r < p :=
          ⟨_, _, Nat.mod_add_div (i + n) p, Nat.mod_lt _ hp⟩
        have e1 : w[i + n]? = w[r]? := by
          rw [← hdiv]
          exact hit q r (by omega)
        have e2 : w[i + 2 * n]? = w[r + n]? := by
          have e : i + 2 * n = (r + n) + p * q := by omega
          rw [e]
          exact hit q (r + n) (by omega)
        rw [e1, e2, huu r (by omega)]
      · have hk2 : k = 2 := by omega
        subst hk2
        have f2 : w[i + 2 * n]? = w[p - n + i]? := by
          have e : i + 2 * n = (p - n + i) + p := by omega
          rw [e]
          exact hper _ (by omega)
        by_cases hih : i < p - n
        · have f1 : w[i + n]? = w[i]? := huu i hi
          have f3 : w[p - n + i]? = w[i]? := by
            have h3 := huu (p - n + i) (by omega)
            have e : p - n + i + n = i + p := by omega
            rw [e, hper i (by omega)] at h3
            exact h3.symm
          rw [f1, f2, f3]
        · have f1 : w[i + n]? = w[i - (p - n)]? := by
            have e : i + n = (i - (p - n)) + p := by omega
            rw [e]
            exact hper _ (by omega)
          have f3 : w[i - (p - n)]? = w[p - n + i]? := by
            have h3 := huu (i - (p - n)) (by omega)
            have e : i - (p - n) + n = p - n + i := by omega
            rw [e] at h3
            exact h3.symm
          rw [f1, f2, f3]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [← hu2 i hi, ← hv i hi, key i hi]
    · rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]
