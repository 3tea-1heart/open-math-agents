import OMAReductions.R_oeis_a073117_R2
import Mathlib

-- Reduction oeis-a073117.R2.H1.R1 of step oeis-a073117.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a073117_R2_H1_R1

open OMA.S_oeis_a073117 Finset
open scoped Classical

-- Source: https://oeis.org/A073117
-- Source: https://github.com/Kodaxadev/cloitre-recurrence/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384568
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/82cc8fc168edc745f7cd53656959bfb725b73e91/proofs/oeis-a073117.R2.H2.lean
-- Credit: @Dugongue (statement), @Air-crypto (R2), @huangxp12 (R2.H2).
-- Credit: @ryanoberleitner7-alt for the error recurrence in A094405 note 2798991.
-- Credit: @pankajarm for the tail criterion in A117846 note 2917153.
-- R2.H2 previously promoted a logarithmic lower bound to eventual
-- quadratic growth by sparse binary words and rational approximation.
-- We obtain a finite implication with numerical constants by taking
-- slopes of equal signed blocks. The two counts may use different times.

theorem strict_barrier (M : ℕ) (s : ℕ → ℕ) (h : ∀ i ≥ M, s (i+1) = s i + s i % i)
    {c N : ℕ} (hMN : M ≤ N) (hN : 2*c < N) (high : c*(N+1) < s N) :
    ∀ i ≥ N, c*(i+1) < s i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact high
  | succ i hi ih =>
    rw [h i (by omega)]
    by_cases large : (c+1)*i ≤ s i
    · nlinarith [Nat.zero_le (s i % i)]
    · have hdiv : s i / i < c+1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (lt_of_not_ge large)
      have bound := Nat.mul_le_mul_left i (Nat.le_of_lt_succ hdiv)
      nlinarith only [ih, bound, Nat.div_add_mod (s i) i]

theorem sparse_count (S : Finset ℕ) (c : ℕ → ℤ) (u : ℕ) (unit : ∀ i, |c i| ≤ 1)
    (sparse : ∀ k ∈ S, 64 * ((range (4*u)).filter fun j => c (k+j) ≠ 0).card ≤ 4*u) :
    (S.image fun k => fun j : Fin (4*u) => c (k+j.val)).card ≤ 2^u := by
  let A : Finset ℤ := {-1, 0, 1}
  let w (a : ℤ) : ℕ := if a = 0 then 32 else 1
  let W := S.image fun k => fun j : Fin (4*u) => c (k+j.val)
  let allWords := Fintype.piFinset (fun _ : Fin (4*u) => A)
  have sub : W ⊆ allWords := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro j
    have hj := abs_le.mp (unit (k+j.val))
    simp only [A, mem_insert, mem_singleton]
    omega
  have total : (∑ x ∈ allWords, ∏ j, w (x j)) = 34^(4*u) := by
    have sum : (∑ a ∈ A, w a) = 34 := by decide
    exact (sum_pow' A w (4*u)).symm.trans (by rw [sum])
  have weight (x : Fin (4*u) → ℤ) (hx : x ∈ W) :
      34^(4*u) ≤ 2^u * ∏ j, w (x j) := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    let z := ((range (4*u)).filter fun j => c (k+j) = 0).card
    have zeros : 31*u ≤ z*8 := by
      have count := card_filter_add_card_filter_not (s := range (4*u))
        (fun j => c (k+j) = 0)
      rw [card_range] at count
      have := sparse k hk
      simp only [Ne] at this
      unfold z
      omega
    have wt : (∏ j : Fin (4*u), w (c (k+j.val))) = 32^z := by
      rw [Fin.prod_univ_eq_prod_range (fun j => w (c (k+j))) (4*u)]
      unfold w
      rw [← prod_filter (fun j => c (k+j) = 0) (fun _ => (32:ℕ)), prod_const]
    rw [wt]
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    calc
      (34^(4*u))^8 = (34^32)^u := by
        rw [← pow_mul, ← pow_mul, show 4*u*8 = 32*u by omega]
      _ ≤ (2^8*32^31)^u := Nat.pow_le_pow_left (by decide) u
      _ = (2^u)^8 * 32^(31*u) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 8 u]
      _ ≤ (2^u)^8 * 32^(z*8) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) zeros)
      _ = (2^u * 32^z)^8 := by rw [mul_pow, pow_mul]
  change W.card ≤ 2^u
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 34^(4*u) by positivity)
  calc
    W.card * 34^(4*u) = ∑ _x ∈ W, 34^(4*u) := by simp
    _ ≤ ∑ x ∈ W, 2^u * ∏ j, w (x j) := sum_le_sum weight
    _ = 2^u * ∑ x ∈ W, ∏ j, w (x j) := by rw [mul_sum]
    _ ≤ 2^u * ∑ x ∈ allWords, ∏ j, w (x j) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)
    _ = _ := by rw [total]

theorem bad_count (S : Finset ℕ) (c : ℕ → ℤ) (B : Finset ℕ)
    (bad : ∀ k ∈ S, ∃ t, (∀ j < t, c (k+j) ≠ 0 → k+j ∈ B) ∧
      t < 64 * ((range t).filter fun j => c (k+j) ≠ 0).card) :
    S.card ≤ 64*B.card := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · simp [h]
    let k := S.min' hs
    have hk : k ∈ S := S.min'_mem hs
    obtain ⟨t, cover, dense⟩ := bad k hk
    have ht : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega] at dense
      simp at dense
    let early (i : ℕ) := i < k+t
    have left : (S.filter early).card ≤ t := by
      conv_rhs => rw [← card_range t]
      apply card_le_card_of_injOn (fun i => i-k)
      · intro i hi
        have h : i < k+t := (mem_filter.mp hi).2
        exact mem_range.mpr (show i-k < t by omega)
      · intro i hi j hj eq
        change i-k = j-k at eq
        have h₁ : k ≤ i := S.min'_le i (mem_filter.mp hi).1
        have h₂ : k ≤ j := S.min'_le j (mem_filter.mp hj).1
        omega
    have count :
        ((range t).filter fun j => c (k+j) ≠ 0).card ≤ (B.filter early).card := by
      apply card_le_card_of_injOn (fun j => k+j)
      · intro j hj
        have h := mem_filter.mp hj
        have lt := mem_range.mp h.1
        exact mem_filter.mpr ⟨cover j lt h.2, Nat.add_lt_add_left lt k⟩
      · intro i _ j _ eq
        exact Nat.add_left_cancel eq
    have sub : S.filter (fun i => ¬ early i) ⊂ S := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.mp (h hk)).2 (show k < k+t by omega)
    have right : (S.filter (fun i => ¬ early i)).card ≤
        64*(B.filter (fun i => ¬ early i)).card := by
      apply ih _ sub
      intro i hi
      obtain ⟨w, cov, d⟩ := bad i (mem_filter.mp hi).1
      refine ⟨w, ?_, d⟩
      intro j hj nz
      have h : ¬ i < k+t := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨cov j hj nz, show ¬ i+j < k+t by omega⟩
    have allS := card_filter_add_card_filter_not (s := S) early
    have allB := card_filter_add_card_filter_not (s := B) early
    omega

theorem many_good (N L d : ℕ) (c : ℕ → ℤ) (size : L+2 ≤ N)
    (few : ((Ico N (2*N-2)).filter fun i => c i ≠ 0).card ≤ 3*d) :
    ∃ S : Finset ℕ, (∀ k ∈ S, k ∈ Icc N (2*N-L-2)) ∧
      (∀ k ∈ S, ∀ t ≤ L, 64 * ((range t).filter fun j => c (k+j) ≠ 0).card ≤ t) ∧
      N ≤ S.card + 192*d + L + 1 := by
  let A := Icc N (2*N-L-2)
  let B := (Ico N (2*N-2)).filter fun i => c i ≠ 0
  let good (k : ℕ) := ∀ t ≤ L, 64 * ((range t).filter fun j => c (k+j) ≠ 0).card ≤ t
  refine ⟨A.filter good, fun _ hk => (mem_filter.mp hk).1,
    fun _ hk => (mem_filter.mp hk).2, ?_⟩
  have bad : (A.filter fun k => ¬ good k).card ≤ 64*B.card := by
    apply bad_count _ c
    intro k hk
    obtain ⟨ha, ng⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Icc.mp ha
    unfold good at ng
    push Not at ng
    obtain ⟨t, ht, dense⟩ := ng
    refine ⟨t, ?_, dense⟩
    intro j hj nz
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, nz⟩
  have part := card_filter_add_card_filter_not (s := A) good
  have len : A.card = 2*N-L-2+1-N := Nat.card_Icc _ _
  change B.card ≤ 3*d at few
  omega

theorem many_pairs (S : Finset ℕ) (c : ℕ → ℤ) (u : ℕ) (unit : ∀ i, |c i| ≤ 1)
    (sparse : ∀ k ∈ S, 64 * ((range (4*u)).filter fun j => c (k+j) ≠ 0).card ≤ 4*u) :
    ∃ R : Finset ℕ, R ⊆ S ∧ S.card ≤ R.card + 2^u ∧
      ∀ k ∈ R, ∃ l ∈ S, k ≠ l ∧ ∀ j < 4*u, c (k+j) = c (l+j) := by
  let word (k : ℕ) (j : Fin (4*u)) := c (k+j.val)
  let repeated (k : ℕ) := ∃ l ∈ S, k ≠ l ∧ word k = word l
  refine ⟨S.filter repeated, filter_subset _ _, ?_, ?_⟩
  · have singles : (S.filter fun k => ¬ repeated k).card ≤ (S.image word).card := by
      apply card_le_card_of_injOn word
      · intro k hk
        exact mem_image_of_mem word (mem_filter.mp hk).1
      · intro k hk l hl eq
        by_contra ne
        exact (mem_filter.mp hk).2 ⟨l, (mem_filter.mp hl).1, ne, eq⟩
    have le : (S.image word).card ≤ 2^u := sparse_count S c u unit sparse
    have part := card_filter_add_card_filter_not (s := S) repeated
    omega
  · intro k hk
    obtain ⟨l, hl, ne, eq⟩ := (mem_filter.mp hk).2
    exact ⟨l, hl, ne, fun j hj => congrFun eq ⟨j, hj⟩⟩

theorem bin_bound (S : Finset ℕ) (c : ℕ → ℤ) (V : ℕ → ℕ) (N L : ℕ)
    (unit : ∀ i, |c i| ≤ 1) (domain : ∀ k ∈ S, N ≤ k ∧ k ≤ 2*N)
    (sparse : ∀ k ∈ S, ∀ t ≤ L,
      64 * ((range t).filter fun j => c (k+j) ≠ 0).card ≤ t)
    (bins : ∀ k ∈ S, 10 ≤ V k ∧ 2^(2*V k) ≤ N ∧ 4*(V k+2) ≤ L)
    (sep : ∀ k ∈ S, ∀ l ∈ S, V k = V l →
      (∀ j < 4*(V k+2), c (k+j) = c (l+j)) → k < l → k + 2^(2*V k) ≤ l) :
    32*S.card ≤ N := by
  have layer (v : ℕ) : 2^v * (S.filter fun k => V k = v).card ≤ 8*N := by
    let D := S.filter fun k => V k = v
    change 2^v * D.card ≤ 8*N
    rcases D.eq_empty_or_nonempty with hD | ⟨a, ha⟩
    · simp [hD]
    obtain ⟨haS, hav⟩ := mem_filter.mp ha
    let P := 2^(2*v)
    have hP : 0 < P := by unfold P; positivity
    have bound : P ≤ N := by
      unfold P
      exact hav ▸ (bins a haS).2.1
    have len : 4*(v+2) ≤ L := hav ▸ (bins a haS).2.2
    let word (k : ℕ) := fun j : Fin (4*(v+2)) => c (k+j.val)
    have words : (D.image word).card ≤ 2^(v+2) :=
      sparse_count D c (v+2) unit (fun k hk =>
        sparse k (mem_filter.mp hk).1 _ len)
    let f (k : ℕ) := (word k, (k-N)/P)
    have ordered (k l : ℕ) (hk : k ∈ D) (hl : l ∈ D) (eq : f k = f l) : l ≤ k := by
      by_contra! hkl
      obtain ⟨hkS, hkv⟩ := mem_filter.mp hk
      obtain ⟨hlS, hlv⟩ := mem_filter.mp hl
      have hw : word k = word l := congrArg Prod.fst eq
      have hq : (k-N)/P = (l-N)/P := congrArg Prod.snd eq
      have gap := sep k hkS l hlS (hkv.trans hlv.symm)
        (fun j hj => congrFun hw ⟨j, by rwa [hkv] at hj⟩) hkl
      rw [hkv] at gap
      change k + P ≤ l at gap
      have low := (domain k hkS).1
      have left := Nat.div_add_mod (k-N) P
      have right := Nat.div_add_mod (l-N) P
      rw [hq] at left
      have rem := Nat.mod_lt (l-N) hP
      omega
    have fits : D.card ≤ (D.image word ×ˢ range (N/P+1)).card := by
      apply card_le_card_of_injOn f
      · intro k hk
        have high := (domain k (mem_filter.mp hk).1).2
        have small : (k-N)/P ≤ N/P := Nat.div_le_div_right (by omega)
        exact mem_product.mpr ⟨mem_image_of_mem word hk, mem_range.mpr (Nat.lt_succ_iff.mpr small)⟩
      · intro k hk l hl eq
        exact le_antisymm (ordered l k hl hk eq.symm) (ordered k l hk hl eq)
    rw [card_product, card_range] at fits
    calc
      2^v * D.card ≤ 2^v * (2^(v+2) * (N/P+1)) :=
        Nat.mul_le_mul_left _ (fits.trans (Nat.mul_le_mul_right _ words))
      _ = 4 * (P * (N/P+1)) := by
        have fac : 2^v * 2^(v+2) = 4*P := by
          unfold P
          rw [← pow_add, show v+(v+2) = 2+2*v by omega, pow_add]
          rfl
        rw [← Nat.mul_assoc, fac, Nat.mul_assoc]
      _ ≤ 8*N := by
        have := Nat.div_add_mod N P
        rw [Nat.mul_add, Nat.mul_one]
        omega
  have tail (m v : ℕ) (upper : ∀ k ∈ S, V k < v+m) :
      2^v * (S.filter fun k => v ≤ V k).card ≤ 16*N := by
    induction m generalizing v with
    | zero =>
      have empty : (S.filter fun k => v ≤ V k) = ∅ :=
        filter_false_of_mem (fun k hk => by have := upper k hk; omega)
      simp [empty]
    | succ m ih =>
      have next := ih (v+1) (fun k hk => by have := upper k hk; omega)
      rw [pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at next
      have cover : (S.filter fun k => v ≤ V k) ⊆
          (S.filter fun k => V k = v) ∪ (S.filter fun k => v+1 ≤ V k) := by
        intro k hk
        obtain ⟨h, le⟩ := mem_filter.mp hk
        rcases le.eq_or_lt with he | gt
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h, he.symm⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h, gt⟩))
      apply (Nat.mul_le_mul_left (2^v) ((card_le_card cover).trans (card_union_le _ _))).trans
      rw [Nat.mul_add]
      have := layer v
      omega
  have result := tail (S.sup V) 10 (fun k hk => by
    have le : V k ≤ S.sup V := Finset.le_sup hk
    omega)
  rw [filter_true_of_mem (fun k hk => (bins k hk).1)] at result
  norm_num at result
  omega

/-- Count a downward change together with the two following upward changes.
The final two indices are left free so every counted decrease has both successors. -/
private lemma changes_count (d N : ℕ) (q c : ℕ → ℤ)
    (bounds : ∀ i, N ≤ i → i ≤ 2*N → 0 ≤ q i ∧ q i ≤ d)
    (inc : ∀ i, N ≤ i → i < 2*N → q (i+1) = q i + c i)
    (down : ∀ i, N ≤ i → i < 2*N-2 → c i < 0 →
        c i = -1 ∧ c (i+1) = 1 ∧ c (i+2) = 1) :
    ((Ico N (2*N-2)).filter fun i => c i ≠ 0).card ≤ 3*d := by
  let A (i : ℕ) := (Ico i (2*N-2)).filter fun j => c j ≠ 0
  have trim (i k : ℕ) : (A i).card ≤ k + (A (i+k)).card := by
    have sub : A i ⊆ Ico i (i+k) ∪ A (i+k) := by
      intro j hj
      obtain ⟨ji, hj'⟩ := mem_filter.mp hj
      obtain ⟨ij, ju⟩ := mem_Ico.mp ji
      by_cases hjk : j < i+k
      · exact mem_union_left _ (mem_Ico.mpr ⟨ij, hjk⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt hjk, ju⟩, hj'⟩)
    simpa [Nat.card_Ico] using (card_le_card sub).trans (card_union_le _ _)
  have tail (t i : ℕ) (hi : N ≤ i) (hit : i + t = 2*N) :
      ((A i).card : ℤ) + 3*q i ≤ 3*d := by
    induction t using Nat.strong_induction_on generalizing i with
    | h t ih =>
      by_cases stop : 2*N-2 ≤ i
      · have empty : A i = ∅ := by simp [A, Ico_eq_empty_of_le stop]
        have := bounds i hi (by omega)
        rw [empty, card_empty]
        omega
      have step := inc i hi (by omega)
      by_cases neg : c i < 0
      · obtain ⟨a, b, e⟩ := down i hi (by omega) neg
        have st₁ := inc (i+1) (by omega) (by omega)
        have st₂ := inc (i+2) (by omega) (by omega)
        rw [show i+1+1 = i+2 by omega] at st₁
        rw [show i+2+1 = i+3 by omega] at st₂
        have later := ih (t-3) (by omega) (i+3) (by omega) (by omega)
        have := trim i 3
        omega
      have later := ih (t-1) (by omega) (i+1) (by omega) (by omega)
      by_cases zero : c i = 0
      · have sub : A i ⊆ A (i+1) := by
          intro j hj
          obtain ⟨ji, hj'⟩ := mem_filter.mp hj
          have ne : j ≠ i := by rintro rfl; contradiction
          obtain ⟨ij, ju⟩ := mem_Ico.mp ji
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ju⟩, hj'⟩
        have := card_le_card sub
        omega
      have := trim i 1
      omega
  change (A N).card ≤ 3*d
  have := tail N N le_rfl (by omega)
  have := (bounds N le_rfl (by omega)).1
  omega

/-- On a capped interval the quotient changes sparsely and its centered
remainder evolves by doubling, with a correction at each change. -/
theorem changes (M : ℕ) (s : ℕ → ℕ) (h : ∀ i ≥ M, s (i+1) = s i + s i % i)
    (d N : ℕ) (hMN : M ≤ N) (big : 8*d+8 ≤ N) (cap : ∀ i ∈ Icc N (2*N), s i ≤ d*(i+1)) :
    ∃ c e : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧
      ((Ico N (2*N-2)).filter fun i => c i ≠ 0).card ≤ 3*d ∧
      (∀ i ∈ Icc N (2*N), |e i| ≤ 2*(N:ℤ)) ∧
      (∀ i ∈ Ico N (2*N), e (i+1) = 2*e i - ((i:ℤ)+2)*c i) ∧
      (∀ i ∈ Icc N (2*N), e i = 0 → ∃ a : ℕ, a < i ∧ s i = a*(i+1)) := by
  let q (i : ℕ) : ℤ := ↑(s i / i)
  let r (i : ℕ) : ℤ := ↑(s i % i)
  let c (i : ℕ) := if N ≤ i ∧ i < 2*N then q (i+1) - q i else 0
  let e (i : ℕ) := r i - q i
  have bounds (i : ℕ) (hi : N ≤ i) (hu : i ≤ 2*N) : 0 ≤ q i ∧ q i ≤ d := by
    have bound : s i / i ≤ d := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr
      exact (cap i (mem_Icc.mpr ⟨hi, hu⟩)).trans_lt (by nlinarith only [show d < i by omega])
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr bound⟩
  have rem (i : ℕ) (hi : N ≤ i) : 0 ≤ r i ∧ r i < i := by
    dsimp [r]
    have := Nat.mod_lt (s i) (show 0 < i by omega)
    omega
  have inc (i : ℕ) (hi : N ≤ i) (hu : i < 2*N) : q (i+1) = q i + c i := by
    simp [c, hi, hu]
  have step (i : ℕ) (hi : N ≤ i) (hu : i < 2*N) :
      r (i+1) = 2*r i - q i - ((i:ℤ)+1)*c i := by
    have decomp (j : ℕ) : r j + (j:ℤ)*q j = s j := by
      dsimp [q, r]
      exact_mod_cast Nat.mod_add_div (s j) j
    have next := decomp (i+1)
    rw [inc i hi hu, h i (by omega)] at next
    push_cast at next
    change r (i+1) + ((i:ℤ)+1)*(q i+c i) = (s i : ℤ) + r i at next
    linarith only [next, decomp i]
  have unit (i : ℕ) : |c i| ≤ 1 := by
    by_cases inside : N ≤ i ∧ i < 2*N
    · obtain ⟨hi, hu⟩ := inside
      have rs := rem i hi
      have rt := rem (i+1) (by omega)
      have qs := bounds i hi hu.le
      have eq := step i hi hu
      rw [abs_le]
      constructor
      · by_contra! hneg
        have := mul_le_mul_of_nonneg_left (show c i ≤ -2 by omega) (show (0:ℤ) ≤ i+1 by omega)
        omega
      · by_contra! hpos
        have := mul_le_mul_of_nonneg_left (show 2 ≤ c i by omega) (show (0:ℤ) ≤ i+1 by omega)
        omega
    · simp [c, inside]
  have force (j : ℕ) (hj : N ≤ j) (hu : j < 2*N)
      (large : (j:ℤ)-3*d-1 ≤ r j) : c j = 1 := by
    have eq := step j hj hu
    have rt := rem (j+1) (by omega)
    have qs := bounds j hj hu.le
    have up := (abs_le.mp (unit j)).2
    by_contra ne
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ j+1 by omega) (show c j ≤ 0 by omega)
    omega
  have down (i : ℕ) (hi : N ≤ i) (hu : i < 2*N-2) (neg : c i < 0) :
      c i = -1 ∧ c (i+1) = 1 ∧ c (i+2) = 1 := by
    have low := (abs_le.mp (unit i)).1
    have a : c i = -1 := by omega
    have eq := step i hi (by omega)
    rw [a, mul_neg_one] at eq
    have qs := bounds i hi (by omega)
    have rs := rem i hi
    have b := force (i+1) (by omega) (by omega) (by omega)
    have eq' := step (i+1) (by omega) (by omega)
    rw [b, mul_one, show i+1+1 = i+2 by omega] at eq'
    have qt := inc i hi (by omega)
    exact ⟨a, b, force (i+2) (by omega) (by omega) (by omega)⟩
  refine ⟨c, e, unit, changes_count d N q c bounds inc down, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    have := rem i hl
    have := bounds i hl hu
    rw [abs_le]
    dsimp [e]
    omega
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    dsimp [e]
    rw [step i hl hu, inc i hl hu]
    ring
  · intro i hi he
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    have eq := sub_eq_zero.mp he
    have hrem : s i % i = s i / i := Int.ofNat_inj.mp eq
    have bo := (bounds i hl hu).2
    dsimp [q] at bo
    refine ⟨s i / i, by omega, ?_⟩
    have := Nat.mod_add_div (s i) i
    rw [hrem] at this
    nlinarith only [this]

theorem digits (N L : ℕ) (hN : 0 < N) (c e : ℕ → ℤ) (unit : ∀ i, |c i| ≤ 1)
    (step : ∀ i ∈ Ico N (2*N), e (i+1) = 2*e i - ((i:ℤ)+2)*c i) :
    ∃ X Y : ℕ → ℚ,
      (∀ k ∈ Icc N (2*N-L-2), (e k:ℚ) =
        ((k:ℚ)+2)*X k + Y k + (e (k+L):ℚ)/2^L) ∧
      (∀ t ≤ L, ∀ k : ℕ, (∀ j < t, c (k+j)=0) →
        |X k| ≤ 1/(2:ℚ)^t ∧ |Y k| ≤ ((t:ℚ)+1)/2^t) ∧
      (∀ t ≤ L, ∀ k l : ℕ, (∀ j < t, c (k+j)=c (l+j)) →
        |X k-X l| ≤ 2/(2:ℚ)^t ∧ |Y k-Y l| ≤ 2*((t:ℚ)+1)/2^t) ∧
      (∀ k l : ℕ, (∀ j < L, c (k+j)=c (l+j)) → X k=X l ∧ Y k=Y l) := by
  -- Adding a common first digit halves the difference in X. For Y it
  -- also shifts the index of every remaining digit by one.
  have mean {x y A B : ℚ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      |(x+y)/2| ≤ (A+B)/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le x y).trans (add_le_add hx hy)) (by norm_num)
  have tail (t : ℕ) (r : ℚ) {x y : ℚ} (hx : |x| ≤ r/2^t) (hy : |y| ≤ r*((t:ℚ)+1)/2^t) :
      |x/2| ≤ r/2^(t+1) ∧ |(x+y)/2| ≤ r*(((t+1:ℕ):ℚ)+1)/2^(t+1) := by
    rw [Nat.cast_succ, pow_succ]
    constructor
    · calc
        _ ≤ (r/2^t)/2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0:ℚ) < 2)]
          exact div_le_div_of_nonneg_right hx (by norm_num)
        _ = _ := by ring
    · exact (mean hx hy).trans_eq (by ring)
  induction L with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro t ht k _
      obtain rfl : t = 0 := by omega
      norm_num
    · intro t ht k l _
      obtain rfl : t = 0 := by omega
      norm_num
    · simp
  | succ L ih =>
    obtain ⟨X,Y,decode,zeroes,agree,full⟩ := ih
    let U (k : ℕ) := ((c k:ℚ)+X (k+1))/2
    let V (k : ℕ) := (X (k+1)+Y (k+1))/2
    have size (k : ℕ) : |U k| ≤ 1 ∧ |V k| ≤ 1 := by
      have z := zeroes 0 (Nat.zero_le _) (k+1) (by simp)
      norm_num at z
      have hc : |(c k:ℚ)| ≤ 1 := by exact_mod_cast unit k
      exact ⟨(mean hc z.1).trans_eq (by norm_num), (mean z.1 z.2).trans_eq (by norm_num)⟩
    refine ⟨U, V, ?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
      have hs := congrArg (Int.cast : ℤ → ℚ) (step k (mem_Ico.mpr ⟨hlo, by omega⟩))
      have ht := decode (k+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      push_cast at hs ht
      dsimp only [U,V]
      rw [show k+(L+1)=k+1+L by omega, pow_succ]
      linear_combination ht/2 - hs/2
    · intro t ht k hz
      cases t with
      | zero => simpa using size k
      | succ t =>
        have head : c k = 0 := by simpa using hz 0 (by omega)
        have z := zeroes t (by omega) (k+1) (by
          intro j hj
          rw [show k+1+j=k+(j+1) by omega]
          exact hz (j+1) (by omega))
        simpa [U,V,head] using tail t 1 z.1 (y := Y (k+1)) (by simpa using z.2)
    · intro t ht k l he
      cases t with
      | zero =>
        have dif {x y : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x-y| ≤ 2 := by
          rw [sub_eq_add_neg]
          have neg : |-y| ≤ 1 := by simpa using hy
          exact (abs_add_le _ _).trans ((add_le_add hx neg).trans_eq (by norm_num))
        simpa using And.intro (dif (size k).1 (size l).1) (dif (size k).2 (size l).2)
      | succ t =>
        have head : c k = c l := by simpa using he 0 (by omega)
        have h := agree t (by omega) (k+1) (l+1) (by
          intro j hj
          rw [show k+1+j=k+(j+1) by omega, show l+1+j=l+(j+1) by omega]
          exact he (j+1) (by omega))
        rw [show U k-U l=(X (k+1)-X (l+1))/2 by dsimp [U]; rw [head]; ring,
          show V k-V l=((X (k+1)-X (l+1))+(Y (k+1)-Y (l+1)))/2 by dsimp [V]; ring]
        exact tail t 2 h.1 h.2
    · intro k l he
      have head : c k = c l := by simpa using he 0 (by omega)
      obtain ⟨hx,hy⟩ := full (k+1) (l+1) (by
        intro j hj
        rw [show k+1+j=k+(j+1) by omega, show l+1+j=l+(j+1) by omega]
        exact he (j+1) (by omega))
      simp only [U,V,head,hx,hy,and_self]

theorem grid_denom (p : ℤ) (q : ℕ) (hq : 0 < q) : ((p:ℚ)/(q:ℚ)).den ≤ q := by
  apply Nat.le_of_dvd hq
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd p q)

theorem grid_gap (a b : ℚ) (ne : a ≠ b) : 1 ≤ |a-b| * a.den * b.den := by
  have hn := Int.one_le_abs (Rat.num_ne_zero.mpr (sub_ne_zero.mpr ne))
  have hd := Nat.le_of_dvd (Nat.mul_pos a.pos b.pos) (Rat.sub_den_dvd a b)
  calc
    1 ≤ |((a-b).num : ℚ)| := by exact_mod_cast hn
    _ = |a-b| * (a-b).den := by rw [← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
    _ ≤ |a-b| * a.den * b.den := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (abs_nonneg _)

theorem grid_intercept (r : ℚ) (a b : ℤ) (k l : ℕ) (hlt : k < l)
    (hclose : |((a:ℚ) - ((k:ℚ)+2)*r) - ((b:ℚ) - ((l:ℚ)+2)*r)| * r.den < 1) :
    k + r.den ≤ l := by
  let x : ℚ := ((l-k : ℕ) : ℚ) * r
  let z : ℚ := ((b-a : ℤ) : ℚ)
  have diff : ((a:ℚ) - ((k:ℚ)+2)*r) - ((b:ℚ) - ((l:ℚ)+2)*r) = x-z := by
    dsimp [x, z]
    rw [Nat.cast_sub hlt.le, Int.cast_sub]
    ring
  rw [diff] at hclose
  have eq : x = z := by
    by_contra ne
    have div : x.den ∣ r.den := by
      simpa [x] using Rat.mul_den_dvd ((l-k : ℕ) : ℚ) r
    have le : (x.den : ℚ) ≤ r.den := Nat.cast_le.mpr (Nat.le_of_dvd r.pos div)
    have gap := grid_gap x z ne
    rw [show z.den = 1 by simp [z], Nat.cast_one, mul_one] at gap
    exact hclose.not_ge (gap.trans (mul_le_mul_of_nonneg_left le (abs_nonneg _)))
  have pos := Nat.sub_pos_of_lt hlt
  have frac : z / ((l-k : ℕ) : ℚ) = r :=
    (div_eq_iff (Nat.cast_ne_zero.mpr pos.ne')).mpr (eq.symm.trans (mul_comm _ _))
  have hd := grid_denom (b-a) (l-k) pos
  rw [frac] at hd
  omega

theorem prefixgap (u N : ℕ) (h : 10 ≤ u) (hu : 2^(2*u) ≤ N) (a b x y : ℚ)
    (ax : |a-x| ≤ 1/(64*(N:ℚ)^2)) (byy : |b-y| ≤ 1/(64*(N:ℚ)^2))
    (xy : |x-y| ≤ 2/(2:ℚ)^(4*(u+2))) (A B X Y : ℚ)
    (AX : |A-X| ≤ 1/(16*(N:ℚ))) (BY : |B-Y| ≤ 1/(16*(N:ℚ)))
    (XY : |X-Y| ≤ 2*((↑(4*(u+2):ℕ):ℚ)+1)/2^(4*(u+2))) :
    |a-b| * ((2:ℚ)^(2*(u+1))) * ((2:ℚ)^(2*(u+1))) < 1 ∧
    |A-B| * ((2:ℚ)^(2*(u+1))) < 1 := by
  let H := (2:ℚ)^(2*u)
  have hH : 0 < H := by unfold H; positivity
  have hN : H ≤ (N:ℚ) := by unfold H; exact_mod_cast hu
  have hn := hH.trans_le hN
  have denom : (2:ℚ)^(2*(u+1)) = 4*H := by
    rw [show 2*(u+1) = 2*u+2 by omega, pow_add]
    unfold H
    ring
  have scale : (2:ℚ)^(4*(u+2)) = 256*H^2 := by
    rw [show 4*(u+2) = 8+2*u*2 by omega, pow_add, pow_mul]
    norm_num [H]
  have size : (↑(4*(u+2):ℕ):ℚ)+1 ≤ 9*H := by
    unfold H
    have est : 4*(u+2)+1 ≤ 9*2^(2*u) := by
      have := Nat.lt_two_pow_self (n := 2*u)
      omega
    exact_mod_cast est
  have scaled {a x z M t : ℚ} (hz : 0 < z) (hm : 0 < M) (ht : t ≤ M)
      (err : |a-x| ≤ 1/(z*M)) : |a-x| * t ≤ 1/z := by
    apply (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
    rw [le_div_iff₀ hz]
    linarith only [(le_div_iff₀ (mul_pos hz hm)).mp err]
  have tri (a b x y : ℚ) : |a-b| ≤ |a-x| + |x-y| + |b-y| := by
    rw [abs_sub_comm b y]
    exact (abs_sub_le a y b).trans (add_le_add_left (abs_sub_le a x y) _)
  rw [scale] at xy XY
  rw [denom]
  have pos : 0 < 256*H^2 := by positivity
  constructor
  · have hs : H^2 ≤ (N:ℚ)^2 := by gcongr
    have hx := scaled (by norm_num) (pow_pos hn 2) hs ax
    have hy := scaled (by norm_num) (pow_pos hn 2) hs byy
    linarith only [mul_le_mul_of_nonneg_right (tri a b x y) (sq_nonneg H),
      hx, hy, (le_div_iff₀ pos).mp xy]
  · have hx := scaled (by norm_num) hn hN AX
    have hy := scaled (by norm_num) hn hN BY
    have mid : |X-Y| * H ≤ 18/256 := by
      apply le_of_mul_le_mul_right _ hH
      linarith only [(le_div_iff₀ pos).mp XY, size]
    linarith only [mul_le_mul_of_nonneg_right (tri A B X Y) hH.le, hx, hy, mid]

theorem from_pair (E F K J X Y A B n D : ℚ)
    (hn : 1 ≤ n) (length : 256*n^3 ≤ D)
    (big : |A| ≤ 2*n) (big' : |B| ≤ 2*n) (dist : 1 ≤ |K-J|)
    (hK : |K+2| ≤ 2*n) (eq : E = (K+2)*X + Y + A/D)
    (eq' : F = (J+2)*X + Y + B/D) :
    |(E-F)/(K-J) - X| ≤ 1/(64*n^2) ∧
    |E-(K+2)*((E-F)/(K-J)) - Y| ≤ 1/(16*n) := by
  have pn : 0 < n := by linarith
  have pD : 0 < D := lt_of_lt_of_le (by positivity) length
  have z : K-J ≠ 0 := abs_pos.mp (by linarith)
  have slope : |(E-F)/(K-J)-X| ≤ 1/(64*n^2) := by
    rw [eq,eq',show ((K+2)*X + Y + A/D - ((J+2)*X + Y + B/D))/(K-J) - X =
        ((A-B)/D)/(K-J) by field_simp; ring, abs_div, abs_div, abs_of_pos pD]
    have hb : |A-B| ≤ 4*n := le_trans (abs_sub _ _) (by linarith)
    refine le_trans (div_le_self (by positivity) dist) ?_
    rw [div_le_div_iff₀ pD (by positivity)]
    nlinarith only [length, mul_le_mul_of_nonneg_right hb (show 0 ≤ 64*n^2 by positivity)]
  let R := (E-F)/(K-J)
  have error : |E-(K+2)*R-Y| ≤ 1/(16*n) := by
    rw [show E-(K+2)*R-Y = A/D - (K+2)*(R-X) by rw [eq]; ring]
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos pD, abs_mul]
    have first : |A|/D ≤ 1/(32*n) := by
      rw [div_le_div_iff₀ pD (by positivity)]
      nlinarith only [length, mul_le_mul_of_nonneg_right big (show 0 ≤ 32*n by positivity),
        mul_le_mul_of_nonneg_right hn (show 0 ≤ n^2 by positivity), sq_nonneg n]
    have second : |K+2| * |R-X| ≤ 1/(32*n) := by
      apply le_trans (mul_le_mul hK slope (abs_nonneg _) (by positivity))
      field_simp
      norm_num
    exact (add_le_add first second).trans (by field_simp; norm_num)
  exact ⟨slope,error⟩

theorem pair_bounds (n L k l : ℕ) (X Y : ℕ → ℚ) (e : ℕ → ℤ)
    (hn : 1 ≤ n) (length : 256*n^3 ≤ 2^L)
    (hk : k ∈ Icc n (2*n-L-2)) (hl : l ∈ Icc n (2*n-L-2)) (ne : k ≠ l)
    (bound : ∀ i ∈ Icc n (2*n), |e i| ≤ 2*(n:ℤ))
    (eq : ∀ i ∈ Icc n (2*n-L-2), (e i:ℚ) =
      ((i:ℚ)+2)*X i + Y i + (e (i+L):ℚ)/2^L)
    (same : X k = X l ∧ Y k = Y l) :
    |((e k:ℚ)-e l)/((k:ℚ)-l) - X k| ≤ 1/(64*(n:ℚ)^2) ∧
    |(e k:ℚ)-((k:ℚ)+2)*(((e k:ℚ)-e l)/((k:ℚ)-l)) - Y k| ≤ 1/(16*(n:ℚ)) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  obtain ⟨u,v⟩ := mem_Icc.mp hl
  have bg (i : ℕ) (h : i ∈ Icc n (2*n)) : |(e i:ℚ)| ≤ 2*(n:ℚ) := by
    exact_mod_cast bound i h
  apply from_pair _ _ _ _ _ _ (e (k+L)) (e (l+L)) _ ((2:ℚ)^L)
    (by exact_mod_cast hn) (by exact_mod_cast length)
    (bg _ (mem_Icc.mpr ⟨by omega,by omega⟩)) (bg _ (mem_Icc.mpr ⟨by omega,by omega⟩))
  · rcases lt_or_gt_of_ne ne with h|h
    · have hp : (k:ℚ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      linarith [neg_le_abs ((k:ℚ)-l)]
    · have hp : (l:ℚ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      linarith [le_abs_self ((k:ℚ)-l)]
  · rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℚ)+2)]
    exact_mod_cast (show k+2 ≤ 2*n by omega)
  · exact eq k hk
  · rw [same.1, same.2]
    exact eq l hl

theorem initial_zeros (c : ℕ → ℤ) (k : ℕ)
    (good : 64 * ((range 32).filter fun j => c (k+j) ≠ 0).card ≤ 32) :
    ∀ j < 32, c (k+j) = 0 := by
  intro j hj
  by_contra h
  have hp := card_pos.mpr (show ((range 32).filter fun j => c (k+j) ≠ 0).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h⟩⟩)
  omega

theorem slope_denom (k l n : ℕ) (hk : k ∈ Icc n (2*n)) (hl : l ∈ Icc n (2*n))
    (ne : k ≠ l) (a b : ℤ) :
    (((a:ℚ)-b)/((k:ℚ)-l)).den ≤ n := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  obtain ⟨_,_⟩ := mem_Icc.mp hl
  rcases ne.lt_or_gt with h|h
  · have g := grid_denom (b-a) (l-k) (by omega)
    rw [Int.cast_sub, Nat.cast_sub h.le, ← neg_sub (a:ℚ) b,
      ← neg_sub (k:ℚ) l, neg_div_neg_eq] at g
    exact g.trans (by omega)
  · have g := grid_denom (a-b) (k-l) (by omega)
    rw [Int.cast_sub, Nat.cast_sub h.le] at g
    exact g.trans (by omega)

theorem big_denom (n k : ℕ) (a : ℤ) (x y r : ℚ) (hn : 2^27 ≤ n) (ha : a ≠ 0)
    (hx : |x| ≤ 1/(2:ℚ)^32) (hy : |y| ≤ ((32:ℕ)+1 : ℚ)/2^32)
    (hr : |r-x| ≤ 1/(64*(n:ℚ)^2)) (ht : |(a:ℚ)-((k:ℚ)+2)*r-y| ≤ 1/(16*(n:ℚ))) :
    2^20 ≤ r.den := by
  have b : (2:ℚ)^27 ≤ n := by exact_mod_cast hn
  have pn : (1:ℚ) ≤ n := by linarith
  have nonzero : r ≠ 0 := by
    rintro rfl
    simp only [mul_zero, sub_zero] at ht
    have low : (1:ℚ) ≤ |(a:ℚ)| := by exact_mod_cast Int.one_le_abs ha
    have hsmall : 1/(16*(n:ℚ)) ≤ 1/16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have val := abs_sub_le (a:ℚ) y 0
    rw [sub_zero, sub_zero] at val
    norm_num at hy
    linarith
  have val := abs_sub_le r x 0
  rw [sub_zero, sub_zero] at val
  have hsmall : 1/(64*(n:ℚ)^2) ≤ 1/(2:ℚ)^32 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have size : |r| < 1/(2:ℚ)^20 := by linarith
  have lower := grid_gap r 0 nonzero
  norm_num at lower
  by_contra! h
  have hd : (r.den:ℚ) < 2^20 := by exact_mod_cast h
  nlinarith [abs_nonneg r]

theorem length_bounds (n : ℕ) (hn : 2^27 ≤ n) :
    let m := Nat.log 2 n
    let u := m-4
    27 ≤ m ∧ 32 ≤ 4*u ∧ 16*(4*u+2) ≤ n ∧ 16*2^u ≤ n ∧ 256*n^3 ≤ 2^(4*u) := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  let m := Nat.log 2 n
  let u := m-4
  have hu : 23 ≤ u := by unfold u m; omega
  have next : m = u+4 := by unfold u m; omega
  have small : 16*2^u ≤ n := by
    have a : 2^m ≤ n := Nat.pow_log_le_self _ (by omega)
    rw [next, pow_add, mul_comm] at a
    exact a
  have len (u : ℕ) (hu : 23 ≤ u) : 4*u+2 ≤ 2^u := by
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ i bound ih => rw [pow_succ]; omega
  refine ⟨hl,by change 32 ≤ 4*u; omega, (Nat.mul_le_mul_left 16 (len u hu)).trans small, small, ?_⟩
  have more : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  apply (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left more 3)).trans
  change 2^8*(2^(m+1))^3 ≤ (2:ℕ)^(4*u)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem denominator_bin (n h : ℕ) (hn : 2^27 ≤ n) (low : 2^20 ≤ h) (high : h ≤ n) :
    let v := Nat.log 2 h / 2
    10 ≤ v ∧ 2^(2*v) ≤ h ∧ h < 2^(2*(v+1)) ∧ 4*(v+2) ≤ 4*(Nat.log 2 n-4) := by
  have ll := Nat.le_log_of_pow_le (by decide : 1 < 2) low
  have nl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_log_le_self 2 (show h ≠ 0 by omega)).trans high)
  dsimp only
  exact ⟨by omega, Nat.pow_le_of_le_log (by omega) (by omega),
    Nat.lt_pow_of_log_lt (by decide) (by omega), by omega⟩

theorem separated_starts (n k l v : ℕ) (a b : ℤ) (r s x y X Y : ℚ) (hk : k < l)
    (hv : 10 ≤ v) (hvN : 2^(2*v) ≤ n)
    (lo : 2^(2*v) ≤ r.den) (hi : r.den < 2^(2*(v+1))) (his : s.den < 2^(2*(v+1)))
    (ax : |r-x| ≤ 1/(64*(n:ℚ)^2)) (byy : |s-y| ≤ 1/(64*(n:ℚ)^2))
    (xy : |x-y| ≤ 2/(2:ℚ)^(4*(v+2)))
    (AX : |(a:ℚ) - ((k:ℚ)+2)*r - X| ≤ 1/(16*(n:ℚ)))
    (BY : |(b:ℚ) - ((l:ℚ)+2)*s - Y| ≤ 1/(16*(n:ℚ)))
    (XY : |X-Y| ≤ 2*((↑(4*(v+2):ℕ):ℚ)+1)/2^(4*(v+2))) :
    k + 2^(2*v) ≤ l := by
  obtain ⟨step,closer⟩ := prefixgap v n hv hvN r s x y ax byy xy _ _ X Y AX BY XY
  have hr : (r.den:ℚ) ≤ 2^(2*(v+1)) := by exact_mod_cast hi.le
  have hs : (s.den:ℚ) ≤ 2^(2*(v+1)) := by exact_mod_cast his.le
  have same : r = s := by
    by_contra h
    apply step.not_ge
    apply (grid_gap r s h).trans
    gcongr
  subst s
  refine (Nat.add_le_add_left lo k).trans (grid_intercept r a b k l hk ?_)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) closer

/-- For large N, a trajectory with sufficiently few changes has a zero error.
The prefix can be longer than the entire group of forced initial zeros.
Repeated occurrences therefore need a separate count. -/
theorem last_range (N d : ℕ) (c e : ℕ → ℤ)
    (big : 256*d ≤ N) (large : 2^27 ≤ N) (unit : ∀ i, |c i| ≤ 1)
    (few : ((Ico N (2*N-2)).filter fun i => c i ≠ 0).card ≤ 3*d)
    (bound : ∀ i ∈ Icc N (2*N), |e i| ≤ 2*(N:ℤ))
    (step : ∀ i ∈ Ico N (2*N), e (i+1) = 2*e i - ((i:ℤ)+2)*c i) :
    ∃ k ∈ Icc N (2*N), e k = 0 := by
  by_contra! no
  let u := Nat.log 2 N - 4
  let L := 4*u
  obtain ⟨_,lz,short,cost,exp⟩ := length_bounds N large
  change 32 ≤ L at lz
  change 16*(L+2) ≤ N at short
  change 16*2^u ≤ N at cost
  change 256*N^3 ≤ 2^L at exp
  obtain ⟨S,hs,sparse,count⟩ := many_good N L d c (by omega) few
  obtain ⟨R,sub,pairs,rep⟩ := many_pairs S c u unit (fun k h => sparse k h L le_rfl)
  obtain ⟨X,Y,eq,zeros,approx,exactWord⟩ := digits N L (by omega) c e unit step
  have domain (k : ℕ) (hk : k ∈ S) : k ∈ Icc N (2*N) := by
    have := mem_Icc.mp (hs k hk)
    exact mem_Icc.mpr ⟨this.1,by omega⟩
  have slopes : ∀ k ∈ R, ∃ r : ℚ, 2^20 ≤ r.den ∧ r.den ≤ N ∧
      |r-X k| ≤ 1/(64*(N:ℚ)^2) ∧ |(e k:ℚ)-((k:ℚ)+2)*r-Y k| ≤ 1/(16*(N:ℚ)) := by
    intro k hk
    have h := sub hk
    obtain ⟨l,hl,ne,word⟩ := rep k hk
    have matchXY := exactWord k l word
    obtain ⟨a,b⟩ := pair_bounds N L k l X Y e (by omega) exp (hs k h) (hs l hl)
      ne bound eq matchXY
    obtain ⟨x,y⟩ := zeros 32 lz k (initial_zeros c k (sparse k h 32 lz))
    exact ⟨_,big_denom N k _ _ _ _ large (no k (domain k h)) x y a b,
      slope_denom k l N (domain k h) (domain l hl) ne (e k) (e l),a,b⟩
  choose! r lower upper ax ay using slopes
  let V (k : ℕ) := Nat.log 2 (r k).den / 2
  have bins (k : ℕ) (hk : k ∈ R) :
      10 ≤ V k ∧ 2^(2*V k) ≤ (r k).den ∧ (r k).den < 2^(2*(V k+1)) ∧ 4*(V k+2) ≤ L :=
    denominator_bin N _ large (lower k hk) (upper k hk)
  have cut : 32*R.card ≤ N := by
    apply bin_bound R c V N L unit (fun k hk => mem_Icc.mp (domain k (sub hk)))
      (fun k hk => sparse k (sub hk))
    · intro k hk
      obtain ⟨a,b,_,g⟩ := bins k hk
      exact ⟨a,b.trans (upper k hk),g⟩
    · intro k hk l hl same common lt
      obtain ⟨a,b,g,m⟩ := bins k hk
      have g' := (bins l hl).2.2.1
      rw [← same] at g'
      obtain ⟨x,y⟩ := approx _ m k l common
      exact separated_starts N k l (V k) (e k) (e l) _ _ _ _ _ _ lt a
        (b.trans (upper k hk)) b g g' (ax k hk) (ax l hl) x (ay k hk) (ay l hl) y
  omega

theorem first_range (N d : ℕ) (c e : ℕ → ℤ) (hd : 1 ≤ d) (big : 256*d ≤ N)
    (small : N < 2^27)
    (few : ((Ico N (2*N-2)).filter fun i => c i ≠ 0).card ≤ 3*d)
    (bound : ∀ i ∈ Icc N (2*N), |e i| ≤ 2*(N:ℤ))
    (step : ∀ i ∈ Ico N (2*N), e (i+1) = 2*e i - ((i:ℤ)+2)*c i) :
    ∃ k ∈ Icc N (2*N), e k = 0 := by
  obtain ⟨S, inside, good, count⟩ := many_good N 32 d c (by omega) few
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨lo, hi⟩ := mem_Icc.mp (inside k hk)
  have zero := initial_zeros c k (good k hk 32 le_rfl)
  have power (j : ℕ) (hj : j ≤ 32) : e (k+j) = (2:ℤ)^j * e k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have mem : k+j ∈ Ico N (2*N) := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Nat.add_succ, step _ mem, zero j hj, ih (by omega), pow_succ]
      ring
  refine ⟨k, mem_Icc.mpr ⟨lo, by omega⟩, ?_⟩
  have far := abs_le.mp (bound (k+32) (mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [power 32 le_rfl] at far
  norm_num at far small
  omega

/-- If a trajectory is still below the d-line at 2N, with N ≥ 256d, it has
already entered an exact arithmetic tail. -/
theorem linear_envelope (M : ℕ) (s : ℕ → ℕ) (h : ∀ i ≥ M, s (i+1) = s i + s i % i)
    (d N : ℕ) (hd : 1 ≤ d) (big : 256*d ≤ N) (hs : s (2*N) ≤ d*(2*N+1)) (hMN : M ≤ N) :
    ∃ k ∈ Icc N (2*N), ∃ a : ℕ, a < k ∧ s k = a*(k+1) := by
  have cap (i : ℕ) (hi : i ∈ Icc N (2*N)) : s i ≤ d*(i+1) := by
    have := mem_Icc.mp hi
    by_contra! high
    exact hs.not_gt (strict_barrier M s h (by omega : M ≤ i) (by omega : 2*d < i) high _ this.2)
  obtain ⟨c,e,unit,few,bound,step,hit⟩ := changes M s h d N hMN (by omega) cap
  have hz : ∃ k ∈ Icc N (2*N), e k = 0 := by
    rcases lt_or_ge N (2^27) with small|large
    · exact first_range N d c e hd big small few bound step
    · exact last_range N d c e big large unit few bound step
  obtain ⟨k,hk,hz⟩ := hz
  exact ⟨k,hk,hit k hk hz⟩

theorem low_line (K : ℕ) (s : ℕ → ℕ)
    (h : ∀ i ≥ K, s (i+1) = s i + s i % i) (hK : 256 ≤ K)
    (T : ℕ) (hT : K ≤ T) (small : s (2*T) ≤ (T/256)*(2*T+1)) :
    ∃ a ≤ T/256, ∀ i ≥ 2*T, s i = a*(i+1) := by
  obtain ⟨k,hk,a,ha,hit⟩ :=
    linear_envelope K s h (T/256) T (by omega) (by omega) small hT
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have line (i : ℕ) (hi : k ≤ i) : s i = a*(i+1) := by
    induction i, hi using Nat.le_induction with
    | base => exact hit
    | succ i bound ih =>
      have rem : s i % i = a := by
        rw [ih, show a*(i+1) = a+i*a by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : a < i)]
      rw [h i (by omega), rem, ih, Nat.mul_succ a (i+1)]
  refine ⟨a,?_,fun i hi' => line i (hi.trans hi')⟩
  rw [line _ hi] at small
  exact Nat.le_of_mul_le_mul_right small (by omega)

theorem agree (K : ℕ) (s t : ℕ → ℕ) (hs : ∀ i ≥ K, s (i+1) = s i + s i % i)
    (ht : ∀ i ≥ K, t (i+1) = t i + t i % i)
    (T : ℕ) (hT : K ≤ T) (U : ℕ) (hU : T ≤ U) (same : s (2*T) = t (2*T)) :
    s (2*U) = t (2*U) := by
  suffices hh : ∀ i ≥ 2*T, s i = t i from hh _ (by omega)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact same
  | succ i bound ih =>
    rw [hs i (by omega), ht i (by omega), ih]

theorem below_later (K : ℕ) (s : ℕ → ℕ) (hs : ∀ i ≥ K, s (i+1) = s i + s i % i)
    (hK : 256 ≤ K) (T : ℕ) (hT : K ≤ T) (U : ℕ) (hU : T ≤ U)
    (low : s (2*T) ≤ (T/256)*(2*T+1)) : s (2*U) ≤ (U/256)*(2*U+1) := by
  obtain ⟨a,ha,line⟩ := low_line K s hs hK T hT low
  rw [line _ (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem counts (K : ℕ) (f : ℕ → ℕ → ℕ)
    (sticky : ∀ u v : ℕ, ∀ T ≥ K, ∀ U ≥ T, f u T = f v T → f u U = f v U)
    (low : ∀ u : ℕ, ∀ T ≥ K, ∀ U ≥ T,
      f u T ≤ (T/256)*(2*T+1) → f u U ≤ (U/256)*(2*U+1))
    (few : ∃ T ≥ K,
      ((range (K^2+1)).filter fun u => (T/256)*(2*T+1) < f u T).card ≤ K)
    (many : ∃ U ≥ K, ∀ u ≤ K^2, (U/256)*(2*U+1) < f u U →
      K < ((range (K^2+1)).filter fun v => f v U = f u U).card) :
    ∃ V ≥ K, ∀ u ≤ K^2, f u V ≤ (V/256)*(2*V+1) := by
  obtain ⟨T, hT, small⟩ := few
  obtain ⟨U, hU, large⟩ := many
  let V := max T U
  have tV : T ≤ V := le_max_left _ _
  have uV : U ≤ V := le_max_right _ _
  refine ⟨V, hT.trans tV, ?_⟩
  intro u hu
  by_contra high
  have highU : (U/256)*(2*U+1) < f u U :=
    lt_of_not_ge fun h => high (low u U hU V uV h)
  have sub : ((range (K^2+1)).filter fun v => f v U = f u U) ⊆
      ((range (K^2+1)).filter fun v => (T/256)*(2*T+1) < f v T) := by
    intro v hv
    obtain ⟨mem, eq⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem, lt_of_not_ge fun h => high ?_⟩
    rw [← sticky v u U hU V uV eq]
    exact low v T hT V tV h
  exact (large u hu highU).not_ge ((card_le_card sub).trans small)

theorem offset_bound (a u : ℤ) (ha : 0 ≤ a) :
    ∃ B : ℕ, 256 ≤ B ∧ ∀ i ≥ B, 0 ≤ b a u (i-a.toNat) ∧
      b a u (i-a.toNat) ≤ (i:ℤ)^2 := by
  have step (i : ℕ) (hi : a.toNat+1 ≤ i) :
      b a u (i+1-a.toNat) = b a u (i-a.toNat) + b a u (i-a.toNat) % (i:ℤ) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, i-a.toNat = n+1 := ⟨i-a.toNat-1, by omega⟩
    rw [show i+1-a.toNat = n+1+1 by omega, hn, b]
    rw [show ((n+1 : ℕ) : ℤ) + a = (i:ℤ) by omega]
    omega
  have bounds (i : ℕ) (hi : a.toNat+1 ≤ i) :
      u ≤ b a u (i-a.toNat) ∧ 2*b a u (i-a.toNat) ≤ 2*u + (i:ℤ)^2 := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [show a.toNat+1-a.toNat = 1 by omega, b]
      exact ⟨le_rfl, le_add_of_nonneg_right (sq_nonneg _)⟩
    | succ i hi ih =>
      have ip : 0 < (i:ℤ) := by omega
      have lo := Int.emod_nonneg (b a u (i-a.toNat)) ip.ne'
      have lt := Int.emod_lt_of_pos (b a u (i-a.toNat)) ip
      rw [step i hi, Nat.cast_succ]
      exact ⟨by omega, by nlinarith only [ih.2, lt]⟩
  refine ⟨256+a.toNat+2*u.natAbs, by omega, ?_⟩
  intro i hi
  constructor
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
    have hj : a.toNat+1 ≤ j := by omega
    have low := (bounds j hj).1
    rw [step j hj]
    by_cases hn : b a u (j-a.toNat) < 0
    · have hmod : (b a u (j-a.toNat) + (j:ℤ)) % j = b a u (j-a.toNat) + j :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod] at hmod
      omega
    · have := Int.emod_nonneg (b a u (j-a.toNat)) (by omega : (j:ℤ) ≠ 0)
      omega
  · have upper := (bounds i (by omega)).2
    have abs : 2*u ≤ (i:ℤ) := by omega
    have le : 1 ≤ (i:ℤ) := by omega
    nlinarith only [upper, abs, le]

lemma shifted_step (a z : ℤ) (m i : ℕ) (hm : 1 ≤ m) (hi : (m:ℤ)+a = i) :
    b a z (m+1) = b a z m + b a z m % i := by
  rw [← hi]
  cases m with
  | zero => omega
  | succ m =>
    rw [b]
    omega

lemma shifted_next (K : ℕ) (z : ℤ) (i : ℕ) (hi : K ≤ i) :
    b ((K:ℤ)-1) z (i+1+1-K) =
      b ((K:ℤ)-1) z (i+1-K) + b ((K:ℤ)-1) z (i+1-K) % i := by
  rw [show i+1+1-K = (i+1-K)+1 by omega]
  exact shifted_step _ _ _ _ (by omega) (by omega)

theorem shift (a u : ℤ) (ha : 0 ≤ a) (K : ℕ) (hK : a.toNat < K)
    (hn : 0 ≤ b a u (K-a.toNat)) :
    (∀ i ≥ K, b a u (i-a.toNat) = b ((K:ℤ)-1) (b a u (K-a.toNat)) (i+1-K)) ∧
    (∀ i ≥ K, 0 ≤ b a u (i-a.toNat)) := by
  have pair : ∀ i ≥ K, b a u (i-a.toNat) = b ((K:ℤ)-1) (b a u (K-a.toNat)) (i+1-K) ∧
      0 ≤ b a u (i-a.toNat) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      rw [show K+1-K = 1 by omega]
      exact ⟨rfl, hn⟩
    | succ i hi ih =>
      rw [show i+1-a.toNat = (i-a.toNat)+1 by omega,
        shifted_step a u (i-a.toNat) i (by omega) (by omega),
        shifted_next K _ i hi]
      exact ⟨by rw [ih.1], add_nonneg ih.2 (Int.emod_nonneg _ (by omega))⟩
  exact ⟨fun i hi => (pair i hi).1, fun i hi => (pair i hi).2⟩

theorem restarted (K z : ℕ) (hK : 1 ≤ K) :
    ∀ i ≥ K, (b ((K:ℤ)-1) (z:ℤ) (i+1+1-K)).toNat =
      (b ((K:ℤ)-1) (z:ℤ) (i+1-K)).toNat + (b ((K:ℤ)-1) (z:ℤ) (i+1-K)).toNat % i := by
  intro i hi
  have hn : 0 ≤ b ((K:ℤ)-1) (z:ℤ) (i+1-K) := by
    rw [show i+1-K = i-((K:ℤ)-1).toNat by omega]
    apply (shift ((K:ℤ)-1) z (by omega) K (by omega) ?_).2 i hi
    rw [show K-((K:ℤ)-1).toNat = 1 by omega, b]
    exact Int.natCast_nonneg _
  rw [shifted_next K z i hi]
  conv_lhs => rw [← Int.toNat_of_nonneg hn, ← Int.natCast_emod, ← Int.natCast_add,
    Int.toNat_natCast]

-- At modulus K start all values from 0 to K². Sample at modulus 2T.
-- A survivor is a start still strictly above the line of slope floor(T/256).
-- First estimate: reduce the number of survivors from K²+1 to at most K.
def H1 : Prop :=
  ∀ K : ℕ, 256 ≤ K → ∃ T ≥ K,
    ((range (K^2+1)).filter fun (u : ℕ) =>
      (T/256)*(2*T+1) < (b ((K:ℤ)-1) (u:ℤ) (2*T+1-K)).toNat).card ≤ K

-- Second estimate: for arbitrarily large K, every value that is still
-- above the line at a suitable sample has more than K initial states.
def H2 : Prop :=
  ∀ B : ℕ, ∃ K ≥ B, ∃ U ≥ K, ∀ u : ℕ, u ≤ K^2 →
    (U/256)*(2*U+1) < (b ((K:ℤ)-1) (u:ℤ) (2*U+1-K)).toNat →
    K < ((range (K^2+1)).filter fun (v : ℕ) =>
      (b ((K:ℤ)-1) (v:ℤ) (2*U+1-K)).toNat =
      (b ((K:ℤ)-1) (u:ℤ) (2*U+1-K)).toNat).card

theorem joint (few : H1) (many : H2) (B : ℕ) (hB : 256 ≤ B) :
    ∃ K ≥ B, ∃ V ≥ K, ∀ u : ℕ, u ≤ K^2 →
      (b ((K:ℤ)-1) (u:ℤ) (2*V+1-K)).toNat ≤ (V/256)*(2*V+1) := by
  obtain ⟨K,hK,heavy⟩ := many B
  let s (u i : ℕ) := (b ((K:ℤ)-1) (u:ℤ) (i+1-K)).toNat
  have step (u : ℕ) : ∀ i ≥ K, s u (i+1) = s u i + s u i % i := restarted K u (by omega)
  exact ⟨K,hK,counts K (fun u T => s u (2*T))
    (fun u v => agree K (s u) (s v) (step u) (step v))
    (fun u => below_later K (s u) (step u) (by omega)) (few K (by omega)) heavy⟩

theorem eventual_line (few : H1) (many : H2) (a u : ℤ) (ha : 0 ≤ a) :
    ∃ d J : ℕ, ∀ n ≥ J, b a u n = (d:ℤ)*(n+a+1) := by
  obtain ⟨B,hB,start⟩ := offset_bound a u ha
  obtain ⟨K,hK,V,hV,all⟩ := joint few many (B+a.toNat+1) (by omega)
  obtain ⟨hn,hs⟩ := start K (by omega)
  let z := (b a u (K-a.toNat)).toNat
  have cast : (z:ℤ) = b a u (K-a.toNat) := Int.toNat_of_nonneg hn
  have cap : z ≤ K^2 := by
    rw [← cast] at hs
    exact_mod_cast hs
  let s (i : ℕ) := (b ((K:ℤ)-1) (z:ℤ) (i+1-K)).toNat
  obtain ⟨d,_,tail⟩ := low_line K s (restarted K z (by omega)) (by omega) V hV (all z cap)
  obtain ⟨eq,nonneg⟩ := shift a u ha K (by omega) hn
  refine ⟨d,2*V,?_⟩
  intro n hn'
  let j := n+a.toNat
  have hj : 2*V ≤ j := by omega
  have step : b a u n = (s j:ℤ) := by
    have line := eq j (by omega)
    rw [show j-a.toNat = n by omega] at line
    have pos := nonneg j (by omega)
    rw [show j-a.toNat = n by omega] at pos
    dsimp only [s]
    rw [cast, ← line, Int.toNat_of_nonneg pos]
  rw [step,tail j hj,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  omega

theorem main : H1 → H2 → OMA.R_oeis_a073117_R2.H1 := by
  intro few many a u ha C N hC
  obtain ⟨d,J,line⟩ := eventual_line few many a u ha
  let n := N + J + a.toNat + 2*C*d + 1
  refine ⟨n,by omega,?_⟩
  rw [line n (by omega)]
  have large : 2*(C:ℤ)*d < n := by exact_mod_cast (show 2*C*d < n by omega)
  have short : (n:ℤ)+a+1 ≤ 2*n := by omega
  calc
    _ ≤ (C:ℤ)*(d*(2*(n:ℤ))) := by gcongr
    _ = (2*(C:ℤ)*d)*n := by ring
    _ < (n:ℤ)*n := mul_lt_mul_of_pos_right large (by omega)
    _ = _ := (sq _).symm

end OMA.R_oeis_a073117_R2_H1_R1
