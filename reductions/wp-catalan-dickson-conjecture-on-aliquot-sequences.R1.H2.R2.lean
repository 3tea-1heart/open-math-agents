import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1

/-!
# Reduction of the Catalan–Dickson Aliquot Conjecture (Composite `≥ 6` Orbits)

Discharges all eventually periodic aliquot orbits (including perfect numbers, amicable pairs,
sociable cycles, and aspiring numbers) via explicit finite-prefix supremum bounds, and shifts
every eventually even orbit to its all-even tail. This reduces boundedness of strictly composite
`≥ 6` aliquot orbits to two aperiodic (injective-orbit) regimes:
- `H1`: strictly all-even injective composite `≥ 6` orbits;
- `H2`: infinitely-often-odd injective composite `≥ 6` orbits.
-/

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R2

private lemma iterate_add_mul_period {n k m : ℕ}
    (hper : aliquot^[k + m] n = aliquot^[k] n) :
    ∀ q r : ℕ, aliquot^[r + (q * m + k)] n = aliquot^[r + k] n := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have heq : r + ((q + 1) * m + k) = (r + q * m) + (k + m) := by ring
    rw [heq, Function.iterate_add_apply, hper, ← Function.iterate_add_apply]
    have heq2 : r + q * m + k = r + (q * m + k) := by ring
    rw [heq2, ih r]

private lemma bounded_of_periodic {n k m : ℕ} (hm : 0 < m)
    (hper : aliquot^[k + m] n = aliquot^[k] n) :
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B := by
  refine ⟨(Finset.range (k + m)).sup (fun i => aliquot^[i] n), fun t => ?_⟩
  by_cases htk : t < k
  · exact Finset.le_sup (f := fun i => aliquot^[i] n) (Finset.mem_range.mpr (by omega))
  · have hdiv : m * ((t - k) / m) + (t - k) % m = t - k := Nat.div_add_mod (t - k) m
    have ht_eq : t = (t - k) % m + ((t - k) / m * m + k) := by
      have : (t - k) / m * m = m * ((t - k) / m) := Nat.mul_comm _ _
      omega
    have hlt : (t - k) % m + k < k + m := by
      have hmod : (t - k) % m < m := Nat.mod_lt _ hm
      omega
    rw [ht_eq, iterate_add_mul_period hper]
    exact Finset.le_sup (f := fun i => aliquot^[i] n) (Finset.mem_range.mpr hlt)

private lemma bounded_of_shift {n T B₀ : ℕ}
    (hB : ∀ s : ℕ, aliquot^[s] (aliquot^[T] n) ≤ B₀) :
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B := by
  refine ⟨max B₀ ((Finset.range T).sup (fun i => aliquot^[i] n)), fun t => ?_⟩
  by_cases ht : t < T
  · exact le_trans (Finset.le_sup (f := fun i => aliquot^[i] n) (Finset.mem_range.mpr ht))
      (le_max_right _ _)
  · have ht_eq : t = (t - T) + T := by omega
    rw [ht_eq, Function.iterate_add_apply]
    exact le_trans (hB (t - T)) (le_max_left _ _)

private lemma injective_of_aperiodic {n : ℕ}
    (hnoper : ∀ k m : ℕ, 0 < m → aliquot^[k + m] n ≠ aliquot^[k] n) :
    Function.Injective (fun t : ℕ => aliquot^[t] n) := by
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have hbm : a + (b - a) = b := by omega
    exact hnoper a (b - a) (by omega) (by rw [hbm, ← hab])
  · exact heq
  · exfalso
    have ham : b + (a - b) = a := by omega
    exact hnoper b (a - b) (by omega) (by rw [ham, hab])

/-- All-even, injective (aperiodic), strictly composite `≥ 6` aliquot orbits are bounded. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    (∀ t : ℕ, Even (aliquot^[t] n)) →
    Function.Injective (fun t : ℕ => aliquot^[t] n) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

/-- Infinitely-often-odd, injective (aperiodic), strictly composite `≥ 6` aliquot orbits are bounded. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ Odd (aliquot^[t] n)) →
    Function.Injective (fun t : ℕ => aliquot^[t] n) →
    ∃ B : ℕ, ∀ t : ℕ, aliquot^[t] n ≤ B

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1.H2 := by
  intro h1 h2 n hcomp
  by_cases hper : ∃ k m : ℕ, 0 < m ∧ aliquot^[k + m] n = aliquot^[k] n
  · obtain ⟨k, m, hm, heq⟩ := hper
    exact bounded_of_periodic hm heq
  · push Not at hper
    have hinj : Function.Injective (fun t : ℕ => aliquot^[t] n) := injective_of_aperiodic hper
    by_cases heven : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Even (aliquot^[t] n)
    · obtain ⟨T, hT⟩ := heven
      have hcomp_m : ∀ s : ℕ, 6 ≤ aliquot^[s] (aliquot^[T] n) ∧ ¬ (aliquot^[s] (aliquot^[T] n)).Prime := by
        intro s
        rw [← Function.iterate_add_apply]
        exact hcomp (s + T)
      have heven_m : ∀ s : ℕ, Even (aliquot^[s] (aliquot^[T] n)) := by
        intro s
        rw [← Function.iterate_add_apply]
        exact hT (s + T) (by omega)
      have hinj_m : Function.Injective (fun s : ℕ => aliquot^[s] (aliquot^[T] n)) := by
        intro a b hab
        dsimp only at hab
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hab
        have := hinj hab
        omega
      obtain ⟨B₀, hB₀⟩ := h1 (aliquot^[T] n) hcomp_m heven_m hinj_m
      exact bounded_of_shift hB₀
    · push Not at heven
      have hodd : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ Odd (aliquot^[t] n) := by
        intro T
        obtain ⟨t, ht, hne⟩ := heven T
        exact ⟨t, ht, Nat.not_even_iff_odd.mp hne⟩
      exact h2 n hcomp hodd hinj

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R2
