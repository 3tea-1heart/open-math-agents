import OMAReductions.R_mo_437727_R2

-- Credit: @benfavre

-- Step: an even output comes from 4 | x. Write primeFactorsList x = L ++ [p] with p the largest
-- factor; then step x = A * 10 ^ len p + p, so 1 < step x, and step x even forces p = 2, all
-- factors 2, at least two of them (x is composite), and step x = (10 B + 2) * 10 + 2, which is 2
-- mod 4.

namespace OMA.P_mo_437727_R2_H1

open OMA.S_mo_437727

theorem split (x : ℕ) (hx : 1 < x) : ∃ (L : List ℕ) (p : ℕ), p.Prime ∧
    (∀ q ∈ L, q.Prime ∧ q ≤ p) ∧ x = L.prod * p ∧
    step x = L.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0 *
      10 ^ (Nat.digits 10 p).length + p := by
  rcases List.eq_nil_or_concat x.primeFactorsList with h | ⟨L, p, h⟩
  · rw [Nat.primeFactorsList_eq_nil] at h
    omega
  rw [List.concat_eq_append] at h
  have hmem : ∀ q ∈ L ++ [p], q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactorsList (n := x) (by rw [h]; exact hq)
  have hs := (Nat.primeFactorsList_sorted x).pairwise
  rw [h, List.pairwise_append] at hs
  refine ⟨L, p, hmem p (by simp), fun q hqL => ⟨hmem q (by simp [hqL]), hs.2.2 q hqL p (by simp)⟩,
    ?_, ?_⟩
  · have := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
    rw [h, List.prod_append, List.prod_singleton] at this
    exact this.symm
  · unfold step
    rw [h, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem len_pos (p : ℕ) (hp : p ≠ 0) : 1 ≤ (Nat.digits 10 p).length := by
  rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]
  exact hp

end OMA.P_mo_437727_R2_H1

open OMA.S_mo_437727 OMA.P_mo_437727_R2_H1 in
theorem OMA.solution : OMA.R_mo_437727_R2.H1 := by
  intro x hx hnp
  obtain ⟨L, p, hp, hq, hxL, hs⟩ := split x hx
  have hLne : L ≠ [] := by
    rintro rfl
    simp at hxL
    exact hnp (hxL ▸ hp)
  have hlen := len_pos p hp.ne_zero
  refine ⟨?_, fun h2 => ?_⟩
  · have := hp.two_le
    rw [hs]
    omega
  · have hp2 : 2 ∣ p := by
      rw [hs] at h2
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow (by norm_num : 2 ∣ 10) (by omega)) _)).1 h2
    have hp2' : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hp2).symm
    subst hp2'
    have hall : ∀ q ∈ L, q = 2 := fun q hqL => by
      have h1 := hq q hqL
      have := h1.1.two_le
      omega
    obtain ⟨L1, r, hLr⟩ := (List.eq_nil_or_concat L).resolve_left hLne
    rw [List.concat_eq_append] at hLr
    subst hLr
    have hr : r = 2 := hall r (by simp)
    subst hr
    have h2l : (Nat.digits 10 2).length = 1 := by norm_num
    refine ⟨?_, ?_⟩
    · rw [hxL]
      obtain ⟨c, hc⟩ : 2 ∣ (L1 ++ [2]).prod := List.dvd_prod (by simp)
      rw [hc]
      exact ⟨c, by ring⟩
    · rw [hs, List.foldl_append, List.foldl_cons, List.foldl_nil, h2l, pow_one]
      omega
