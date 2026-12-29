import FormalConjectures.Wikipedia.Grimm
import Mathlib

/-
# Grimm's conjecture: Hall's Marriage Theorem, large-prime stripping, and smooth-number reduction

Grimm's conjecture (1969) states that if $n, n + 1, \dots, n + k - 1$ are all composite, then
there exist $k$ distinct primes $p_0, \dots, p_{k-1}$ with $p_i \mid (n + i)$.

Distinct from `R1` (which left $k \le 3$ unproved as `H1`) and `R2` (distance-lcm reductions), in
the glue of `R3` we prove three structural theorems completely:
1. **Hall's Marriage reduction** (`grimm_of_hall`): via Mathlib's Hall's Marriage Theorem
   (`Finset.all_card_le_biUnion_card_iff_exists_injective`), Grimm's conjecture for $(n, k)$ is
   equivalent to $|S| \le |\bigcup_{i \in S} \text{primeFactors}(n + i)|$ for every
   $S \subseteq \text{Fin } k$.
2. **Large-prime stripping theorem** (`hall_of_smooth_hall`): any prime $p \ge k$ divides at most
   one integer in $\{n, \dots, n + k - 1\}$, so elements with a prime factor $\ge k$ each
   contribute a unique exclusive prime factor disjoint from all primes $< k$. Consequently, Hall's
   condition for all $S \subseteq \text{Fin } k$ reduces to Hall's condition **solely on
   $(k - 1)$-smooth subsets** $S$ (where every prime factor of $n + i$ is strictly less than $k$).
3. **Complete proof of $k \le 3$** (`grimm_le_three`): for $k \le 3$, any $(k - 1)$-smooth
   composite integer is a power of $2$ that is $\ge 4$; since two distinct powers of $2$ at least
   $4$ differ by at least $4 > 2$, at most one element of $\{n, \dots, n + k - 1\}$ is
   $(k - 1)$-smooth, so Hall's smooth condition holds automatically.

We then split the remaining $(k - 1)$-smooth Hall condition for $k \ge 4$ at the classical
Grimm (1969) / Erdős–Selfridge boundary:
- `H1`: $4 \le k \le 10$ (settled in the literature by Grimm 1969 and Erdős–Selfridge 1971;
  Laishram–Shorey 2006 extended this to $k \le 19$),
- `H2`: $11 \le k$ (the open core, stated purely for $(k - 1)$-smooth composite subsets).
-/

namespace OMA.R_Grimm_grimm_conjecture_R3

open scoped Classical

/-- **Small-block smooth Hall condition ($4 \le k \le 10$):** for any run of $4 \le k \le 10$
consecutive composite integers $n, \dots, n + k - 1$ and any subset $S \subseteq \text{Fin } k$
of $(k - 1)$-smooth terms (every prime factor of $n + i$ is $< k$), the number of distinct prime
factors of $\{n + i : i \in S\}$ is at least $|S|$.

This regime is known in the literature (Grimm 1969, Erdős–Selfridge 1971, Laishram–Shorey 2006)
via Størmer-type bounds on consecutive smooth numbers. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 4 ≤ k → k ≤ 10 →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card

/-- **Large-block smooth Hall condition ($11 \le k$):** for any run of $k \ge 11$ consecutive
composite integers $n, \dots, n + k - 1$ and any subset $S \subseteq \text{Fin } k$ of
$(k - 1)$-smooth terms, the number of distinct prime factors of $\{n + i : i \in S\}$ is at least
$|S|$.

By the large-prime stripping theorem and Hall's Marriage Theorem proved in the glue, this is the
open core of Grimm's conjecture. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 11 ≤ k →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card

/- ### 1. Hall's Marriage reduction and large-prime stripping -/

lemma grimm_of_hall {n k : ℕ}
    (hHall : ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ (n + i) := by
  obtain ⟨f, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun i : Fin k => (n + i).primeFactors)).mp hHall
  refine ⟨⟨f, hinj⟩, fun i => ?_⟩
  have hmi := Nat.mem_primeFactors.mp (hmem i)
  exact ⟨hmi.1, hmi.2.1⟩

lemma large_prime_unique {n k p : ℕ} (hp : k ≤ p) {i j : Fin k}
    (hi : p ∣ n + i) (hj : p ∣ n + j) : i = j := by
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : p ∣ (n + j) - (n + i) := Nat.dvd_sub hj hi
    have hsub : (n + j) - (n + i) = j.1 - i.1 := by omega
    rw [hsub] at hdiff
    have hle : p ≤ j.1 - i.1 := Nat.le_of_dvd (by omega) hdiff
    have := j.2
    omega
  · have hdiff : p ∣ (n + i) - (n + j) := Nat.dvd_sub hi hj
    have hsub : (n + i) - (n + j) = i.1 - j.1 := by omega
    rw [hsub] at hdiff
    have hle : p ≤ i.1 - j.1 := Nat.le_of_dvd (by omega) hdiff
    have := i.2
    omega

/-- Large-prime stripping: Hall's condition for all `S : Finset (Fin k)` follows from Hall's
condition restricted to `(k - 1)`-smooth subsets. -/
lemma hall_of_smooth_hall {n k : ℕ}
    (hSmooth : ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card) :
    ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card := by
  intro S
  let S_sm : Finset (Fin k) := S.filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
  let S_lg : Finset (Fin k) := S.filter (fun i => ¬ ∀ p ∈ (n + i).primeFactors, p < k)
  have hS_card : S.card = S_sm.card + S_lg.card := by
    have hdisjS : Disjoint S_sm S_lg := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    have hunionS : S = S_sm ∪ S_lg := by
      ext i
      simp only [S_sm, S_lg, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunionS, Finset.card_union_of_disjoint hdisjS]
  -- Smooth part satisfies Hall by assumption
  have hsm_le : S_sm.card ≤ (S_sm.biUnion (fun i : Fin k => (n + i).primeFactors)).card :=
    hSmooth S_sm (fun i hi => (Finset.mem_filter.mp hi).2)
  -- For each i ∈ S_lg, choose a prime factor ≥ k
  have hex_lg : ∀ i ∈ S_lg, ∃ p ∈ (n + i).primeFactors, k ≤ p := by
    intro i hi
    have hnot := (Finset.mem_filter.mp hi).2
    push Not at hnot
    exact hnot
  let P_sm : Finset ℕ := S_sm.biUnion (fun i : Fin k => (n + i).primeFactors)
  let P_lg : Finset ℕ := (S.biUnion (fun i : Fin k => (n + i).primeFactors)).filter (fun p => k ≤ p)
  -- S_lg injects into P_lg
  have hlg_le : S_lg.card ≤ P_lg.card := by
    let f : Fin k → ℕ := fun i =>
      if hi : i ∈ S_lg then Classical.choose (hex_lg i hi) else 0
    have hf : ∀ i (hi : i ∈ S_lg), f i ∈ (n + i).primeFactors ∧ k ≤ f i := by
      intro i hi
      simp only [f, dif_pos hi]
      exact Classical.choose_spec (hex_lg i hi)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe] at hi ⊢
      obtain ⟨hmem, hge⟩ := hf i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, hmem⟩, hge⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe] at hi₁ hi₂
      obtain ⟨hm₁, hg₁⟩ := hf i₁ hi₁
      obtain ⟨hm₂, _⟩ := hf i₂ hi₂
      have hd₁ : f i₁ ∣ n + i₁ := (Nat.mem_primeFactors.mp hm₁).2.1
      have hd₂ : f i₁ ∣ n + i₂ := heq ▸ (Nat.mem_primeFactors.mp hm₂).2.1
      exact large_prime_unique hg₁ hd₁ hd₂
  -- P_sm and P_lg are disjoint subsets of S.biUnion primeFactors
  have hdisj : Disjoint P_sm P_lg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_sm, Finset.mem_biUnion] at hp1
    obtain ⟨i, hi, hpi⟩ := hp1
    have hlt : p < k := (Finset.mem_filter.mp hi).2 p hpi
    have hge : k ≤ p := (Finset.mem_filter.mp hp2).2
    omega
  have hsub : P_sm ∪ P_lg ⊆ S.biUnion (fun i : Fin k => (n + i).primeFactors) := by
    refine Finset.union_subset ?_ (Finset.filter_subset _ _)
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
  calc S.card = S_sm.card + S_lg.card := hS_card
    _ ≤ P_sm.card + P_lg.card := Nat.add_le_add hsm_le hlg_le
    _ = (P_sm ∪ P_lg).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card := Finset.card_le_card hsub

/- ### 2. Complete proof of Grimm's conjecture for k ≤ 3 -/

lemma composite_ge_four {m : ℕ} (hm : m.Composite) : 4 ≤ m := by
  have hne0 : m ≠ 0 := by intro h; subst h; exact absurd hm (by decide)
  have hne1 : m ≠ 1 := by intro h; subst h; exact absurd hm (by decide)
  have hne2 : m ≠ 2 := by intro h; subst h; exact absurd hm (by decide)
  have hne3 : m ≠ 3 := by intro h; subst h; exact absurd hm (by decide)
  omega

lemma two_smooth_eq_pow_two {m : ℕ} (hm : 1 ≤ m) (h2 : ∀ p ∈ m.primeFactors, p < 3) :
    ∃ a : ℕ, m = 2 ^ a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hmem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
      have hlt3 : m.minFac < 3 := h2 m.minFac hmem
      have hp2 : m.minFac = 2 := by have := hp.two_le; omega
      have h2dvd : 2 ∣ m := hp2 ▸ Nat.minFac_dvd m
      obtain ⟨q, rfl⟩ := h2dvd
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < 2 * q := by omega
      have hq2 : ∀ p ∈ q.primeFactors, p < 3 := fun p hpq => by
        apply h2 p
        have hpm := Nat.mem_primeFactors.mp hpq
        exact Nat.mem_primeFactors.mpr ⟨hpm.1, dvd_mul_of_dvd_right hpm.2.1 2, by omega⟩
      obtain ⟨a, ha⟩ := ih q hq_lt hq_pos hq2
      exact ⟨a + 1, by rw [ha, pow_succ']⟩

lemma smooth_hall_le_three {n k : ℕ} (hk3 : k ≤ 3)
    (h : ∀ i : Fin k, (n + i).Composite) :
    ∀ S : Finset (Fin k),
      (∀ i ∈ S, ∀ p ∈ (n + i).primeFactors, p < k) →
      S.card ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card := by
  intro S hS
  by_cases hne : S.Nonempty
  · -- Any two elements of S are powers of 2 that are ≥ 4, so they must be equal!
    have hcard1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      have hi4 : 4 ≤ n + i := composite_ge_four (h i)
      have hj4 : 4 ≤ n + j := composite_ge_four (h j)
      obtain ⟨a, ha⟩ := two_smooth_eq_pow_two (by omega)
        (fun p hp => lt_of_lt_of_le (hS i hi p hp) hk3)
      obtain ⟨b, hb⟩ := two_smooth_eq_pow_two (by omega)
        (fun p hp => lt_of_lt_of_le (hS j hj p hp) hk3)
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hb2 : 2 ≤ b := by
        by_contra hlt
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hab : a = b := by
        by_contra hne_ab
        rcases lt_or_gt_of_ne hne_ab with hlt | hgt
        · have hstep : 2 ^ a + 4 ≤ 2 ^ b := by
            have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hlt
            have h2 : 4 ≤ 2 ^ a := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
            rw [pow_succ] at h1
            omega
          have := i.2; have := j.2
          omega
        · have hstep : 2 ^ b + 4 ≤ 2 ^ a := by
            have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
            have h2 : 4 ≤ 2 ^ b := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
            rw [pow_succ] at h1
            omega
          have := i.2; have := j.2
          omega
      rw [hab] at ha
      apply Fin.ext
      omega
    obtain ⟨i, hi⟩ := hne
    have hi4 : 4 ≤ n + i := composite_ge_four (h i)
    have hpf_ne : (n + i).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p, hp⟩ := hpf_ne
    have h1le : 1 ≤ (S.biUnion (fun i : Fin k => (n + i).primeFactors)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, hi, hp⟩⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/- ### 3. Main reduction -/

theorem main : H1 → H2 → type_of% @Grimm.grimm_conjecture := by
  intro h1 h2 n k hn hk h
  apply grimm_of_hall
  apply hall_of_smooth_hall
  by_cases hk3 : k ≤ 3
  · exact smooth_hall_le_three hk3 h
  by_cases hk10 : k ≤ 10
  · exact h1 n k hn (by omega) hk10 h
  · exact h2 n k hn (by omega) h

end OMA.R_Grimm_grimm_conjecture_R3
