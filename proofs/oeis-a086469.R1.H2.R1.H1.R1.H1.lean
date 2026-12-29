import OMAReductions.R_oeis_a086469_R1_H2_R1_H1_R1

-- Step oeis-a086469.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a086469.R1.H2.R1.H1.R1
-- Credit: @ErwinTxp

open OMA.S_oeis_a086469 Finset

namespace Signature108

/-- The two specified prime powers already account for at least 108. -/
private theorem reduce_m (m : ℕ) (hi : m ≤ 300) (lo : 1 < m)
    (hp2 : 2 ≤ m.factorization m.minFac)
    (h : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ m.factorization m.minFac < m.factorization r) :
    m = 108 := by
  obtain ⟨r, hr, hd, he⟩ := h
  have hp := Nat.minFac_prime (n := m) (by omega)
  have hne : m.minFac ≠ r := by
    intro hpr
    rw [hpr] at he
    exact lt_irrefl _ he
  have hpmin := hp.two_le
  have hpr := Nat.minFac_le_of_dvd hr.two_le hd
  have hcop := (Nat.coprime_primes hp hr).mpr hne
  have hm : m ≠ 0 := by omega
  have hdiv : m.minFac ^ 2 * r ^ 3 ∣ m :=
    (hcop.pow 2 3).mul_dvd_of_dvd_of_dvd
      ((hp.pow_dvd_iff_le_factorization hm).mpr hp2)
      ((hr.pow_dvd_iff_le_factorization hm).mpr (by omega))
  have hr5 : r < 5 := by
    by_contra! h5
    have hl : 2 ^ 2 * 5 ^ 3 ≤ m :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left hpmin 2)
        (Nat.pow_le_pow_left h5 3)).trans (Nat.le_of_dvd (by omega) hdiv)
    omega
  have hr3 : r = 3 := by have := hr.eq_two_or_odd; omega
  have hp22 : m.minFac = 2 := by omega
  rw [hp22, hr3] at he hdiv
  have : 108 ∣ m := hdiv
  have hcases : m = 108 ∨ m = 216 := by omega
  rcases hcases with h108 | h216
  · exact h108
  · rw [h216] at he
    exact absurd he (by decide +kernel)

/-- A list of representatives computes the sum when every retained signature
has a representative and each representative is minimal in its class. -/
private theorem representatives (n : ℕ) (D : Finset ℕ)
    (keep : Multiset ℕ → Prop) [DecidablePred keep]
    (good : ∀ d ∈ D, d ∈ n.divisors ∧ keep (primeSignature d) ∧
      ∀ e ∈ n.divisors, primeSignature e = primeSignature d → d ≤ e)
    (cover : ∀ e ∈ n.divisors, keep (primeSignature e) →
      ∃ d ∈ D, primeSignature d = primeSignature e) :
    (∑ s ∈ (n.divisors.image primeSignature).filter keep,
      sInf {e : ℕ | e ∈ n.divisors ∧ primeSignature e = s}) = ∑ d ∈ D, d := by
  symm
  refine sum_bij (fun d _ => primeSignature d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨mem_image_of_mem _ (good d hd).1, (good d hd).2.1⟩
  · intro d hd e he h
    exact le_antisymm ((good d hd).2.2 e (good e he).1 h.symm)
      ((good e he).2.2 d (good d hd).1 h)
  · intro s hs
    obtain ⟨hi, hk⟩ := mem_filter.mp hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨d, hd, h⟩ := cover e he hk
    exact ⟨d, hd, h⟩
  · intro d hd
    have hm : d ∈ {e : ℕ | e ∈ n.divisors ∧ primeSignature e = primeSignature d} :=
      ⟨(good d hd).1, rfl⟩
    have hmin := Nat.sInf_mem (Set.nonempty_of_mem hm)
    exact le_antisymm ((good d hd).2.2 _ hmin.1 hmin.2) (Nat.sInf_le hm)

private theorem full : psigma 108 = 250 := by
  let D : Finset ℕ := {1, 2, 4, 6, 12, 27, 36, 54, 108}
  have h := representatives 108 D (fun _ => True)
    (by decide +kernel) (by decide +kernel)
  simp only [filter_true] at h
  exact h.trans (by decide +kernel)

private theorem double :
    (∑ s ∈ ((108 : ℕ).divisors.image primeSignature).filter (fun s => s.card = 2),
      sInf {d : ℕ | d ∈ (108 : ℕ).divisors ∧ primeSignature d = s}) = 216 := by
  let D : Finset ℕ := {6, 12, 36, 54, 108}
  exact (representatives 108 D (fun s => s.card = 2)
    (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

end Signature108

theorem OMA.solution : OMA.R_oeis_a086469_R1_H2_R1_H1_R1.H1 := by
  intro m P hi lo hc hp2 hr _ _
  have hm := Signature108.reduce_m m hi lo hp2 hr
  rw [hc, hm, Signature108.full, Signature108.double]
  norm_num
