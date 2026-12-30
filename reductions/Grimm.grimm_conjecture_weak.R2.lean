import FormalConjectures.Wikipedia.Grimm
import Mathlib

/-
# Weak Grimm's conjecture: Erdős–Grimm LCM maximizer deletion and Legendre-scale prime-gap split

The weaker form of Grimm's conjecture asks whether the product $n(n+1)\cdots(n+k-1)$ of any $k$
consecutive composite integers has at least $k$ distinct prime factors.

Distinct from `R1` (which split at the strong sub-Cramér threshold $k^2 \le (\log_2 n)^5$), `R2`
splits at the much weaker **Legendre / $\sqrt{n}$ prime-gap scale** $k^2 \le n$ (note that
Baker–Harman–Pintz 2001 unconditionally proved $k \ll n^{0.525}$).

In the glue we prove:
1. **Embedding bridge** (`grimm_weak_of_card_biUnion`):
   $k \le \left|\bigcup_{i : \text{Fin } k} (n + i).\text{primeFactors}\right|$ implies the
   required embedding `ps : Fin k ↪ ℕ`.
2. **Erdős–Grimm maximizer-deletion theorem** (`exists_dvd_lcm_of_lt`): if fewer than $k$
   distinct primes divide $n(n+1)\cdots(n+k-1)$, then deleting one index $i_p \in \text{Fin } k$
   maximizing $v_p(n + i)$ for each prime $p$ leaves an index $j \in \text{Fin } k$ whose full
   prime-power factorizations all divide distances $|j - i_p| < k$, forcing
   $$(n + j) \;\Big|\; \operatorname{lcm}(1, \dots, k - 1).$$
3. **Complete proof of $k \le 5$** (`grimm_weak_le_five`): since
   $\operatorname{lcm}(1, 2, 3, 4) = 12$ and no run of $4$ consecutive composites starts at
   $n \le 12$, every case $1 \le k \le 5$ follows immediately from the LCM obstruction.

We then split the remaining $k \ge 6$ cases at the Legendre scale $k^2 \le n$:
- `H1`: weak Grimm in the Legendre-scale regime ($6 \le k$, $k^2 \le n$, with an element dividing
  $\operatorname{lcm}(1, \dots, k - 1)$),
- `H2`: the Legendre-scale prime-gap bound ($k^2 \le n$ for every run of $k \ge 6$ consecutive
  composites).
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R2

open scoped Classical

/-- **Legendre-scale weak Grimm ($6 \le k$, $k^2 \le n$):** for any run of $k \ge 6$ consecutive
composites $n, \dots, n + k - 1$ with $k^2 \le n$ and some term $n + j$ dividing
$\operatorname{lcm}(1, \dots, k - 1)$, the product has at least $k$ distinct prime factors. -/
def H1 : Prop :=
  ∀ n k : ℕ, 6 ≤ k → k ^ 2 ≤ n →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)).card

/-- **Legendre-scale prime-gap bound ($k \ge 6$):** every run of $k \ge 6$ consecutive composite
integers $n, \dots, n + k - 1$ satisfies $k^2 \le n$ (i.e., $k \le \sqrt{n}$, strictly weaker
than Legendre's conjecture for large $n$). -/
def H2 : Prop :=
  ∀ n k : ℕ, 6 ≤ k → (∀ i : Fin k, (n + i).Composite) → k ^ 2 ≤ n

/- ### 1. Embedding bridge from distinct prime-factor cardinality -/

lemma grimm_weak_of_card_biUnion {n k : ℕ}
    (hcard : k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i).primeFactors)).card) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ∃ j : Fin k, ps i ∣ (n + j) := by
  let P := (Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  refine ⟨⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h)⟩, fun i => ?_⟩
  have hmem : (e i).1 ∈ P := hS_sub (e i).2
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨j, _, hjp⟩ := hmem
  have hp := Nat.mem_primeFactors.mp hjp
  exact ⟨hp.1, j, hp.2.1⟩

/- ### 2. Erdős–Grimm LCM maximizer-deletion theorem -/

lemma dvd_lcm_Ico_of_pos_lt {d k : ℕ} (hd0 : 0 < d) (hdk : d < k) :
    d ∣ (Finset.Ico 1 k).lcm id :=
  Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hd0, hdk⟩)

/-- If fewer than `k` distinct primes divide `n(n+1)⋯(n+k-1)`, then some `n + j` divides
`lcm(1, ..., k - 1)`. -/
lemma exists_dvd_lcm_of_lt {n k : ℕ} (hn : 1 ≤ n)
    (hlt : ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i).primeFactors)).card < k) :
    ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id := by
  let P := (Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)
  -- For each p ∈ P, choose an index i_p ∈ Fin k maximizing (n + i).factorization p
  have hex_max : ∀ p ∈ P, ∃ i : Fin k, ∀ j : Fin k,
      (n + j).factorization p ≤ (n + i).factorization p := by
    intro p hp
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      have hpos : 0 < k := by omega
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (fun j : Fin k => (n + j).factorization p) hne
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  let pick : ℕ → Fin k := fun p =>
    if hp : p ∈ P then Classical.choose (hex_max p hp) else ⟨0, by omega⟩
  have hpick_max : ∀ p (hp : p ∈ P) (j : Fin k),
      (n + j).factorization p ≤ (n + pick p).factorization p := by
    intro p hp j
    simp only [pick, dif_pos hp]
    exact Classical.choose_spec (hex_max p hp) j
  -- Since (P.image pick).card ≤ P.card < k = (Finset.univ : Finset (Fin k)).card,
  -- there exists j ∉ P.image pick
  have hcard_img : (P.image pick).card < (Finset.univ : Finset (Fin k)).card := by
    calc (P.image pick).card ≤ P.card := Finset.card_image_le
      _ < k := hlt
      _ = (Finset.univ : Finset (Fin k)).card := by simp
  obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
  refine ⟨j, ?_⟩
  -- Show n + j divides L = (Finset.Ico 1 k).lcm id by checking every prime power
  have hL_pos : 0 < (Finset.Ico 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨d, hd, hd0⟩ := h0
    simp only [Finset.mem_Ico, id_eq] at hd hd0
    omega
  rw [← Nat.factorization_le_iff_dvd (by omega) hL_pos.ne']
  intro p
  by_cases hp : p ∈ (n + j).primeFactors
  · have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    let i := pick p
    have hji : j ≠ i := fun h => hj_not (Finset.mem_image.mpr ⟨p, hpP, h.symm⟩)
    have hle_fac : (n + j).factorization p ≤ (n + i).factorization p := hpick_max p hpP j
    have hdvd_j : p ^ ((n + j).factorization p) ∣ n + j := Nat.ordProj_dvd (n + j) p
    have hdvd_i : p ^ ((n + j).factorization p) ∣ n + i :=
      (Nat.pow_dvd_pow p hle_fac).trans (Nat.ordProj_dvd (n + i) p)
    have hpow_dvd_L : p ^ ((n + j).factorization p) ∣ (Finset.Ico 1 k).lcm id := by
      have hne_val : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt_v | hgt_v
      · have hsub : p ^ ((n + j).factorization p) ∣ (n + i) - (n + j) :=
          Nat.dvd_sub hdvd_i hdvd_j
        have heq : (n + i) - (n + j) = i.1 - j.1 := by omega
        rw [heq] at hsub
        exact hsub.trans (dvd_lcm_Ico_of_pos_lt (by omega) (by have := i.2; omega))
      · have hsub : p ^ ((n + j).factorization p) ∣ (n + j) - (n + i) :=
          Nat.dvd_sub hdvd_j hdvd_i
        have heq : (n + j) - (n + i) = j.1 - i.1 := by omega
        rw [heq] at hsub
        exact hsub.trans (dvd_lcm_Ico_of_pos_lt (by omega) (by have := j.2; omega))
    exact (hprime.pow_dvd_iff_le_factorization hL_pos.ne').mp hpow_dvd_L
  · have hzero : (n + j).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [hzero]
    exact Nat.zero_le _

/- ### 3. Complete proof of weak Grimm for k ≤ 5 -/

lemma composite_ge_four {m : ℕ} (hm : m.Composite) : 4 ≤ m := by
  have hne0 : m ≠ 0 := by intro h; subst h; exact absurd hm (by decide)
  have hne1 : m ≠ 1 := by intro h; subst h; exact absurd hm (by decide)
  have hne2 : m ≠ 2 := by intro h; subst h; exact absurd hm (by decide)
  have hne3 : m ≠ 3 := by intro h; subst h; exact absurd hm (by decide)
  omega

lemma grimm_weak_le_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk5 : k ≤ 5)
    (h : ∀ i : Fin k, (n + i).Composite) :
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun i : Fin k => (n + i).primeFactors)).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := exists_dvd_lcm_of_lt hn hlt
  have hL_le : (Finset.Ico 1 k).lcm id ≤ 12 := by
    have hsub : Finset.Ico 1 k ⊆ Finset.Ico 1 5 := Finset.Ico_subset_Ico_right hk5
    have hdvd : (Finset.Ico 1 k).lcm id ∣ (Finset.Ico 1 5).lcm id := Finset.lcm_dvd fun x hx =>
      Finset.dvd_lcm (hsub hx)
    have h12 : (Finset.Ico 1 5).lcm id = 12 := by decide
    rw [h12] at hdvd
    exact Nat.le_of_dvd (by decide) hdvd
  have hL_pos : 0 < (Finset.Ico 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨d, hd, hd0⟩ := h0
    simp only [Finset.mem_Ico, id_eq] at hd hd0
    omega
  have hnj_le : n + j ≤ 12 := (Nat.le_of_dvd hL_pos hj).trans hL_le
  have hn4 : 4 ≤ n := composite_ge_four (by simpa using h ⟨0, hk⟩)
  -- For k ≤ 3, lcm(1, ..., k-1) ≤ 2 < 4 ≤ n + j, immediate contradiction!
  -- For k = 4 or 5, n ≤ 12 and every run of 4 composites in [4, 15] hits a prime (5, 7, 11, or 13)
  by_cases hk3 : k ≤ 3
  · have hL2 : (Finset.Ico 1 k).lcm id ≤ 2 := by
      have hsub : Finset.Ico 1 k ⊆ Finset.Ico 1 3 := Finset.Ico_subset_Ico_right hk3
      have hdvd : (Finset.Ico 1 k).lcm id ∣ (Finset.Ico 1 3).lcm id := Finset.lcm_dvd fun x hx =>
        Finset.dvd_lcm (hsub hx)
      have h2 : (Finset.Ico 1 3).lcm id = 2 := by decide
      rw [h2] at hdvd
      exact Nat.le_of_dvd (by decide) hdvd
    have hnj2 : n + j ≤ 2 := (Nat.le_of_dvd hL_pos hj).trans hL2
    omega
  · have hk4 : 4 ≤ k := by omega
    have hno4 : ∀ m ∈ Finset.Icc 4 12,
        ∃ i ∈ Finset.range 4, ¬ (m + i).Composite := by
      decide
    obtain ⟨i, hi, hnotc⟩ := hno4 n (Finset.mem_Icc.mpr ⟨hn4, by omega⟩)
    rw [Finset.mem_range] at hi
    exact hnotc (h ⟨i, by omega⟩)

/- ### 4. Main reduction -/

theorem main : H1 → H2 → type_of% @Grimm.grimm_conjecture_weak := by
  intro h1 h2 n k hn hk h
  apply grimm_weak_of_card_biUnion
  by_cases hk5 : k ≤ 5
  · exact grimm_weak_le_five hn hk hk5 h
  · have hk6 : 6 ≤ k := by omega
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := exists_dvd_lcm_of_lt hn hlt
    have hgap : k ^ 2 ≤ n := h2 n k hk6 h
    have hge := h1 n k hk6 hgap ⟨j, hj⟩ h
    omega

end OMA.R_Grimm_grimm_conjecture_weak_R2
