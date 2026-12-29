import OMAStatements.S_oeis_a243700_c2

-- Reduction oeis-a243700-c2.R1
-- Credit: @minimumnz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a243700.R2.lean (via LTS Wiki)

/-!
# A243700. Prefix obstructions for the corrected limit-point question

Source: https://oeis.org/A243700
Credit: @Dugongue (statement), @perturbedmuffin (R1 and note 596848),
@bouchetcyril-commits (R2 on the *old* statement).

We adapt the prefix extension, counting and normalized mean estimates of the
old R2 below. The combined extension lemma now covers forced steps too.
We do not assume the old upper bound. Attainment and exclusion are separate
issues here, since a subsequence escaping to infinity is harmless.

Given H1, write S(n) for the prefix sum and call n good when n divides S(n).
At a large good index the integer part of a(n)/n is the jump in S(i)/i since
the previous good index. The fractional part approaches one of two
offsets. This follows from split_step. At every large index a(n) > n.

The new counting step uses every missing value and the images of two types
of unit jump. See telescope, pack and two_scales. The three low slopes have
positive lower density in every fixed neighbourhood (linear_counts,
low_slopes). For example the adjacent-good unit jumps have lower density
at least 1/10. The proof does not estimate how large a later jump can be.

The two remaining tests use only the prefix strictly before the index.
At a forced n look along the required progression above n. Count the
occupied positions up to the first vacant one. If the previous index
was good the positive count 1 must recur. If it was missed the counts
1 and 2 must recur. Each other fixed positive count for the same type
must be transient. Under H1, exact_criterion proves both directions.
-/

namespace A243700C2Greedy

open OMA.S_oeis_a243700_c2

/-- Complete the prefix after choosing any fresh locally admissible value.
Only obligations below n and at n need to be checked. -/
theorem competitor {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (htpos : 1 ≤ t)
    (htgood : t < n → t ∣ ∑ k ∈ Finset.Icc 1 t, a k)
    (hcheck : ((∀ k, 1 ≤ k → k < n → a k ≠ n) ∧ t ≠ n) ∨
        n ∣ (∑ k ∈ Finset.Icc 1 (n - 1), a k) + t)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  classical
  rcases ha.1 with ⟨ha0, ha1, hapos, hainj, hadiv⟩
  let c : ℕ → ℕ := fun k => if k < n then a k else t
  let S : ℕ := ∑ k ∈ Finset.Icc 1 n, c k
  let D : ℕ := S + 1
  let b : ℕ → ℕ := fun k =>
    if k ≤ n then c k else
    if k = n + 1 then n * D + 1 else (2 * k - n - 1) * D
  have hD : D = S + 1 := rfl
  have hDpos : 0 < D := by omega
  have hcpos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ c k := by
    dsimp [c]
    split
    · exact hapos k hk
    · omega
  have hcS {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : c k ≤ S := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j))
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  have htS : t ≤ S := by
    simpa [c] using hcS (k := n) (by omega) le_rfl
  have hnS : n ≤ S := by
    calc
      n = ∑ _k ∈ Finset.Icc 1 n, (1 : ℕ) := by simp
      _ ≤ S := Finset.sum_le_sum (fun k hk => hcpos (Finset.mem_Icc.mp hk).1)
  have hbsmall {k : ℕ} (hk : k ≤ n) : b k = c k := by simp [b, hk]
  have hback {k : ℕ} (hk : k < n) : b k = a k := by
    simp [b, hk.le, c, hk]
  have hbnt : b n = t := by simp [b, c]
  have hbfirst : b (n + 1) = n * D + 1 := by simp [b]
  have hbnext {k : ℕ} (hk : n + 1 < k) : b k = (2 * k - n - 1) * D := by
    simp [b, show ¬k ≤ n by omega, show k ≠ n + 1 by omega]
  have hblarge {k : ℕ} (hk : n < k) : S < b k := by
    by_cases hfirst : k = n + 1
    · rw [hfirst, hbfirst]
      have hmul := Nat.mul_le_mul_right D (show 1 ≤ n by omega)
      simp only [one_mul] at hmul
      omega
    · rw [hbnext (by omega)]
      have hcoeff : 1 ≤ 2 * k - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      simp only [one_mul] at hmul
      omega
  have hbtail {i j : ℕ} (hi : n < i) (hij : i < j) : b i < b j := by
    by_cases hfirst : i = n + 1
    · rw [hfirst, hbfirst, hbnext (by omega)]
      have hcoeff : n + 3 ≤ 2 * j - n - 1 := by omega
      have hmul := Nat.mul_le_mul_right D hcoeff
      nlinarith
    · rw [hbnext (by omega), hbnext (by omega)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hDpos
  have hcinj {i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (hi : i ≤ n) (hj : j ≤ n) (heq : c i = c j) : i = j := by
    by_cases hil : i < n
    · by_cases hjl : j < n
      · exact hainj i j hi1 hj1 (by simpa [c, hil, hjl] using heq)
      · have hjn : j = n := by omega
        subst j
        exact False.elim (htfree i hi1 hil (by simpa [c, hil] using heq))
    · have hin : i = n := by omega
      subst i
      by_cases hjl : j < n
      · exact False.elim (htfree j hj1 hjl (by simpa [c, hjl] using heq.symm))
      · omega
  have hbpos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ b k := by
    by_cases hkn : k ≤ n
    · rw [hbsmall hkn]
      exact hcpos hk
    · have := hblarge (show n < k by omega)
      omega
  have hbinj (i j : ℕ) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
      (heq : b i = b j) : i = j := by
    by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · exact hcinj hi1 hj1 hi hj (by simpa only [hbsmall hi, hbsmall hj] using heq)
      · have his := hcS hi1 hi
        have hjs := hblarge (show n < j by omega)
        rw [hbsmall hi] at heq
        omega
    · by_cases hj : j ≤ n
      · have hjs := hcS hj1 hj
        have his := hblarge (show n < i by omega)
        rw [hbsmall hj] at heq
        omega
      · rcases lt_trichotomy i j with hij | hij | hij
        · have := hbtail (show n < i by omega) hij
          omega
        · exact hij
        · have := hbtail (show n < j by omega) hij
          omega
  have hprefix : (∑ k ∈ Finset.Icc 1 n, b k) = S := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hbsmall (Finset.mem_Icc.mp hk).2
  have hsum : ∀ j, n + 1 ≤ j →
      (∑ k ∈ Finset.Icc 1 j, b k) = j * (j - n) * D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hprefix, hbfirst]
        rw [show n + 1 - n = 1 by omega]
        dsimp [D]
        ring
    | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih, hbnext (by omega)]
        rw [show j + 1 - n = (j - n) + 1 by omega,
          show 2 * (j + 1) - n - 1 = j + (j - n) + 1 by omega]
        ring
  have hdivtail (j : ℕ) (hj : n < j) : j ∣ ∑ k ∈ Finset.Icc 1 j, b k := by
    rw [hsum j (by omega)]
    exact ⟨(j - n) * D, by ring⟩
  have at_n (h : n ∣ (∑ k ∈ Finset.Icc 1 (n - 1), a k) + t) :
      n ∣ ∑ k ∈ Finset.Icc 1 n, b k := by
    have hh := Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1) b
    rw [show n - 1 + 1 = n by omega, hbnt] at hh
    have hp : (∑ k ∈ Finset.Icc 1 (n-1), b k) =
        ∑ k ∈ Finset.Icc 1 (n-1), a k :=
      Finset.sum_congr rfl (fun _ hj => hback (by have := Finset.mem_Icc.mp hj; omega))
    rw [hh, hp]
    exact h
  have hbvalid : IsValidA243700 b := by
    refine ⟨?_, ?_, hbpos, hbinj, ?_⟩
    · rw [hback (by omega : 0 < n)]
      exact ha0
    · rw [hback (by omega : 1 < n)]
      exact ha1
    · intro k hk
      by_cases hlarge : n < b k
      · exact hdivtail (b k) hlarge
      · have hkn : k ≤ n := by
          by_contra h
          have := hblarge (show n < k by omega)
          omega
        by_cases he : k = n
        · subst k
          rw [hbnt]
          by_cases htn : t = n
          · rw [htn]
            exact at_n (hcheck.resolve_left (fun hf => hf.2 htn))
          have ht : t < n := by rw [hbnt] at hlarge; omega
          have heq : (∑ j ∈ Finset.Icc 1 t, b j) = ∑ j ∈ Finset.Icc 1 t, a j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 ht)
          rw [heq]
          exact htgood ht
        · have hklt : k < n := by omega
          by_cases hak : a k = n
          · rw [hback hklt, hak]
            exact at_n (hcheck.resolve_left (fun hf => hf.1 k hk hklt hak))
          have haklt : a k < n := by
            rw [hback hklt] at hlarge
            omega
          have heq : (∑ j ∈ Finset.Icc 1 (a k), b j) =
              ∑ j ∈ Finset.Icc 1 (a k), a j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hback (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 haklt)
          rw [hback hklt, heq]
          exact hadiv k hk
  by_contra hnot
  have hta : t < a n := by omega
  rcases ha.2 b hbvalid with heq | ⟨m, hm, hprev, hlt⟩
  · have := congrFun heq n
    rw [hbnt] at this
    omega
  · by_cases hmn : m < n
    · rw [hback hmn] at hlt
      exact (lt_irrefl _ hlt)
    · by_cases he : m = n
      · subst m
        rw [hbnt] at hlt
        omega
      · have heq := hprev n (by omega) (by omega)
        rw [hbnt] at heq
        omega

/-- At an index not already used as a value, every fresh larger value is
an admissible competitor for the lexicographically least valid sequence. -/
lemma le_of_fresh_large {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (ht : n < t)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  exact competitor ha hn (by omega) (by omega) (.inl ⟨hnfree, by omega⟩) htfree

end A243700C2Greedy

namespace A243700C2GoodImage

open OMA.S_oeis_a243700_c2

lemma le_of_fresh_good {a : ℕ → ℕ} (ha : IsA243700 a) {n t : ℕ}
    (hn : 2 ≤ n)
    (hnfree : ∀ k, 1 ≤ k → k < n → a k ≠ n)
    (htpos : 1 ≤ t) (ht : t < n)
    (htgood : t ∣ ∑ k ∈ Finset.Icc 1 t, a k)
    (htfree : ∀ k, 1 ≤ k → k < n → a k ≠ t) :
    a n ≤ t := by
  exact A243700C2Greedy.competitor ha hn htpos (fun _ => htgood)
    (.inl ⟨hnfree, by omega⟩) htfree

end A243700C2GoodImage

namespace A243700C2Counting

open Filter

/-- A finite stock, with entries charged to a departure either now or on the preceding
bad day, cannot support infinitely many successive pairs of bad days. -/
lemma eventually_no_adjacent_bad
    (stock birth death : ℕ → ℕ) (bad : ℕ → Prop) (N : ℕ)
    (hbalance : ∀ n, N ≤ n →
      stock (n + 1) + death (n + 1) = stock n + birth (n + 1))
    (hbirth : ∀ n, N ≤ n → birth (n + 1) ≤ 1)
    (hbad : ∀ n, N ≤ n → bad (n + 1) → birth (n + 1) = 0)
    (hprev : ∀ n, N ≤ n → birth (n + 1) = 1 → death (n + 1) = 0 →
      bad n ∧ death n = 1)
    (hpair : ∀ n, N ≤ n → bad n → bad (n + 1) → death n = 1) :
    ∀ᶠ n : ℕ in atTop, ¬ (bad n ∧ bad (n + 1)) := by
  classical
  let P (n : ℕ) : ℕ := stock n + if bad n then death n else 0
  have hle (n : ℕ) (hn : N ≤ n) : P (n + 1) ≤ P n := by
    have hbal := hbalance n hn
    have hb := hbirth n hn
    dsimp [P]
    by_cases hnext : bad (n + 1)
    · have hb0 := hbad n hn hnext
      simp only [if_pos hnext]
      split_ifs <;> omega
    · simp only [if_neg hnext, add_zero]
      by_cases hbd : birth (n + 1) ≤ death (n + 1)
      · split_ifs <;> omega
      · have hb1 : birth (n + 1) = 1 := by omega
        have hd0 : death (n + 1) = 0 := by omega
        obtain ⟨hcur, hd1⟩ := hprev n hn hb1 hd0
        simp only [if_pos hcur]
        omega
  have hstrict (n : ℕ) (hn : N ≤ n) (hcur : bad n) (hnext : bad (n + 1)) :
      P (n + 1) < P n := by
    have hbal := hbalance n hn
    have hb0 := hbad n hn hnext
    have hd1 := hpair n hn hcur hnext
    dsimp [P]
    rw [if_pos hcur, if_pos hnext]
    omega
  have hanti : AntitoneOn P (Set.Ici N) := antitoneOn_nat_Ici_of_succ_le hle
  have hex : ∃ v : ℕ, ∃ n : ℕ, N ≤ n ∧ P n = v := ⟨P N, N, le_rfl, rfl⟩
  obtain ⟨k, hk, hmin⟩ := Nat.find_spec hex
  refine eventually_atTop.2 ⟨k, ?_⟩
  intro n hkn hpairn
  have hn : N ≤ n := hk.trans hkn
  have hlow : P k ≤ P (n + 1) := by
    rw [hmin]
    exact Nat.find_min' hex ⟨n + 1, by omega, rfl⟩
  have hupp : P n ≤ P k := hanti hk hn hkn
  exact (not_lt_of_ge (hupp.trans hlow)) (hstrict n hn hpairn.1 hpairn.2)

end A243700C2Counting

namespace A243700C2GoodRuns

/-- A real endpoint estimate for an integer quotient that increases by at least
one at every step of a good interval.  -/
lemma length_le_twenty_eta
    (q : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) {c eta : ℝ}
    (hc : c ≤ 4 / 5) (heta : eta ≤ 1 / 20)
    (hstep : ∀ j, u ≤ j → j < v → q j + 1 ≤ q (j + 1))
    (hlower : (c - eta) * u ≤ (q u : ℝ))
    (hupper : (q v : ℝ) ≤ (c + eta) * v) :
    (v : ℝ) - u ≤ 20 * eta * u := by
  have hlin : ∀ k, u ≤ k → k ≤ v → q u + (k - u) ≤ q k := by
    intro k huk
    induction k, huk using Nat.le_induction with
    | base => simp
    | succ k huk ih =>
        intro hkv
        have hprev := ih (by omega)
        have hnext := hstep k huk (by omega)
        omega
  have hcount : (q u : ℝ) + ((v - u : ℕ) : ℝ) ≤ q v := by
    exact_mod_cast hlin v huv le_rfl
  rw [Nat.cast_sub huv] at hcount
  have hnonneg : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hcoeff : (1 / 10 : ℝ) ≤ 1 - c - eta := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
  nlinarith

/-- The coarse lower bound forces a strict increase of consecutive integral
quotients. The recurrence and every inequality are stated over the reals. -/
lemma quotient_increases {j a r s : ℕ} (hj : 0 < j)
    (hlower : (9 / 10 : ℝ) * j ≤ a)
    (hprev : (r : ℝ) ≤ (17 / 20 : ℝ) * ((j : ℝ) - 1))
    (hrec : (a : ℝ) + ((j : ℝ) - 1) * r = (j : ℝ) * s) :
    r + 1 ≤ s := by
  by_contra h
  have hs : s ≤ r := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hmul := mul_le_mul_of_nonneg_left hsr hjr.le
  nlinarith

end A243700C2GoodRuns

namespace A243700C2FreeUpper

open OMA.S_oeis_a243700_c2 Filter Finset
open scoped Topology

theorem free_eventually_upper {a : ℕ → ℕ} (ha : IsA243700 a)
    (hmean : Tendsto
      (fun n : ℕ => ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (1 / 2 + Real.sqrt 3 / 6)))
    (hlower : ∀ᶠ n : ℕ in atTop, (9 / 10 : ℝ) ≤ (a n : ℝ) / n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      (∀ k : ℕ, 1 ≤ k → k < i → a k ≠ i) →
      (a i : ℝ) / i < 1 + ε := by
  classical
  intro ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let q (n : ℕ) : ℕ := S n / n
  let c : ℝ := 1 / 2 + Real.sqrt 3 / 6
  let eta : ℝ := min (1 / 20) (ε / 160)
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta₁ : eta ≤ 1 / 20 := min_le_left _ _
  have heta₂ : eta ≤ ε / 160 := min_le_right _ _
  have hc : c ≤ 4 / 5 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    dsimp [c]
    nlinarith
  have hlim : Tendsto (fun n : ℕ => (S n : ℝ) / (n : ℝ)^2) atTop (𝓝 c) := hmean
  have hclose : ∀ᶠ n : ℕ in atTop, |(S n : ℝ) / (n : ℝ)^2 - c| < eta := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) eta heta
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose.and hlower)
  have quotient_bounds {n : ℕ} (hn : N ≤ n) (hnpos : 0 < n) (hg : n ∣ S n) :
      (c - eta) * n ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ (c + eta) * n := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hnorm : (q n : ℝ) / n = (S n : ℝ) / (n : ℝ)^2 := by
      dsimp [q]
      rw [Nat.cast_div_charZero hg, div_div, pow_two]
    have habs := abs_lt.mp (hN n hn).1
    constructor
    · apply le_of_lt
      apply (lt_div_iff₀ hnreal).mp
      rw [hnorm]
      linarith
    · apply le_of_lt
      apply (div_lt_iff₀ hnreal).mp
      rw [hnorm]
      linarith
  have step {j : ℕ} (hj : N ≤ j) (hjpos : 0 < j)
      (hg : j ∣ S j) (hg' : j + 1 ∣ S (j + 1)) : q j + 1 ≤ q (j + 1) := by
    have he₀ : j * q j = S j := Nat.mul_div_cancel' hg
    have he₁ : (j + 1) * q (j + 1) = S (j + 1) := Nat.mul_div_cancel' hg'
    have hs : S (j + 1) = S j + a (j + 1) := by
      exact sum_Icc_succ_top (by omega) _
    have he : a (j + 1) + j * q j = (j + 1) * q (j + 1) := by omega
    apply A243700C2GoodRuns.quotient_increases (j := j + 1) (a := a (j + 1)) (by omega)
    · exact (le_div_iff₀ (by positivity : (0 : ℝ) < (j + 1 : ℕ))).mp
        (hN (j + 1) (by omega)).2
    · have hq := (quotient_bounds hj hjpos hg).2
      have hmul := mul_le_mul_of_nonneg_right
        (show c + eta ≤ (17 / 20 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) j)
      push_cast
      linarith
    · have heR : (a (j + 1) : ℝ) + (j : ℝ) * (q j : ℝ) =
          ((j : ℝ) + 1) * (q (j + 1) : ℝ) := by exact_mod_cast he
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using heR
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  refine eventually_atTop.2 ⟨max 2 (max N K), ?_⟩
  intro i hi hfree
  have hi₂ : 2 ≤ i := le_trans (le_max_left _ _) hi
  have hiN : N ≤ i := by omega
  have hiK : K ≤ i := by omega
  have hip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
  have hsize : (8 : ℝ) ≤ ε * i := by
    have hiK' : (K : ℝ) ≤ i := by exact_mod_cast hiK
    have hquot : 8 / ε ≤ (i : ℝ) := hK.le.trans hiK'
    have hmul := (div_le_iff₀ hε).mp hquot
    nlinarith
  apply (div_lt_iff₀ hip).2
  let x := a i
  by_cases hsmall : x ≤ i + 1
  · have hx : (a i : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hsmall
    nlinarith
  have hxlarge : i + 2 ≤ x := by omega
  have allgood {t : ℕ} (hit : i < t) (htx : t < x) : t ∣ S t := by
    by_contra hbad
    have htfree : ∀ k : ℕ, 1 ≤ k → k < i → a k ≠ t := by
      intro k hk _ heq
      have hv := ha.1.2.2.2.2 k hk
      exact hbad (heq ▸ hv)
    have hle := A243700C2Greedy.le_of_fresh_large ha hi₂ hfree hit htfree
    dsimp [x] at htx
    omega
  have hgu : i + 1 ∣ S (i + 1) := allgood (by omega) (by omega)
  have hgv : x - 1 ∣ S (x - 1) := allgood (by omega) (by omega)
  have hrun := A243700C2GoodRuns.length_le_twenty_eta q
    (u := i + 1) (v := x - 1) (by omega) hc heta₁
    (fun j hju hjv => step (by omega) (by omega)
      (allgood (by omega) (by omega)) (allgood (by omega) (by omega)))
    (quotient_bounds (by omega) (by omega) hgu).1
    (quotient_bounds (by omega) (by omega) hgv).2
  rw [Nat.cast_sub (by omega : 1 ≤ x)] at hrun
  push_cast at hrun
  have hmul := mul_le_mul_of_nonneg_right
    (show 20 * eta ≤ ε / 8 by linarith) (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
  have hpos := mul_nonneg hε.le (show (0 : ℝ) ≤ (i : ℝ) - 1 by linarith)
  change (x : ℝ) < (1 + ε) * i
  nlinarith

end A243700C2FreeUpper

namespace A243700C2LowerFromWindows

open Filter Finset
open scoped Topology

/-- Endpoint control for an integer quotient increasing on a good interval. -/
private lemma run_bound (q : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v)
    {c eta : ℝ} (hc : c ≤ 4 / 5) (heta : eta ≤ 1 / 20)
    (hstep : ∀ j, u ≤ j → j < v → q j + 1 ≤ q (j + 1))
    (hlower : (c - eta) * u ≤ (q u : ℝ))
    (hupper : (q v : ℝ) ≤ (c + eta) * v) :
    (v : ℝ) - u ≤ 20 * eta * u := by
  have hlin : ∀ k, u ≤ k → k ≤ v → q u + (k - u) ≤ q k := by
    intro k huk
    induction k, huk using Nat.le_induction with
    | base => simp
    | succ k huk ih =>
        intro hkv
        have hprev := ih (by omega)
        have hnext := hstep k huk (by omega)
        omega
  have hcount : (q u : ℝ) + ((v - u : ℕ) : ℝ) ≤ q v := by
    exact_mod_cast hlin v huv le_rfl
  rw [Nat.cast_sub huv] at hcount
  have hnonneg : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hcoeff : (1 / 10 : ℝ) ≤ 1 - c - eta := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hnonneg
  nlinarith

/-- A mean below `4/5` and good exit windows imply the asymptotic lower bound
at every index. The window assumptions are purely local; no global H4 bound
is assumed. The prefix values must be injective only on positive indices. -/
theorem eventually_lower_of_exit_windows {a : ℕ → ℕ}
    (hinj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
    (c : ℝ) (hc : c ≤ 4 / 5)
    (hmean : Tendsto (fun n : ℕ =>
      ((∑ k ∈ Icc 1 n, a k : ℕ) : ℝ) / (n : ℝ)^2) atTop (𝓝 c))
    (hwindow : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, a n < j → j < n →
      j ∣ ∑ k ∈ Icc 1 j, a k ∧ j ≤ a j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - ε < (a n : ℝ) / n := by
  classical
  intro ε hε
  let S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k
  let q (n : ℕ) : ℕ := S n / n
  let eta : ℝ := min (1 / 20) (ε / 40)
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta₁ : eta ≤ 1 / 20 := min_le_left _ _
  have heta₂ : eta ≤ ε / 40 := min_le_right _ _
  have hclose : ∀ᶠ n : ℕ in atTop, |(S n : ℝ) / (n : ℝ)^2 - c| < eta := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hmean) eta heta
  obtain ⟨N, hN⟩ := eventually_atTop.1 hclose
  have quotient_bounds {j : ℕ} (hjN : N ≤ j) (hj : 0 < j) (hg : j ∣ S j) :
      (c - eta) * j ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ (c + eta) * j := by
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have he : (q j : ℝ) / j = (S j : ℝ) / (j : ℝ)^2 := by
      dsimp [q]
      rw [Nat.cast_div_charZero hg, div_div, pow_two]
    have hh := abs_lt.mp (hN j hjN)
    constructor
    · apply le_of_lt
      apply (lt_div_iff₀ hjr).mp
      rw [he]
      linarith
    · apply le_of_lt
      apply (div_lt_iff₀ hjr).mp
      rw [he]
      linarith
  have hi : Function.Injective (fun n : ℕ => a (n + 1)) := by
    intro i j he
    have hh := hinj (i + 1) (j + 1) (by omega) (by omega) he
    omega
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (hi.nat_tendsto_atTop.eventually (eventually_ge_atTop (max N 1)))
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine eventually_atTop.2 ⟨max (L + 1) (max K 1), ?_⟩
  intro n hn
  have hnp : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnp
  have hat : max N 1 ≤ a n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hL (n - 1) (by omega)
  have hlarge : (4 : ℝ) < ε * n := by
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hh := (div_lt_iff₀ hε).mp (hK.trans_le hnK)
    nlinarith
  apply (lt_div_iff₀ hnr).2
  by_cases hshort : n ≤ a n + 2
  · have hh : (n : ℝ) ≤ (a n : ℝ) + 2 := by exact_mod_cast hshort
    nlinarith
  have htpos : 0 < a n := by omega
  have step {j : ℕ} (htj : a n < j) (hjn : j + 1 < n) : q j + 1 ≤ q (j + 1) := by
    obtain ⟨hg, _⟩ := hwindow n (by omega) j htj (by omega)
    obtain ⟨hg', halower⟩ := hwindow n (by omega) (j + 1) (by omega) hjn
    have he₀ : j * q j = S j := Nat.mul_div_cancel' hg
    have he₁ : (j + 1) * q (j + 1) = S (j + 1) := Nat.mul_div_cancel' hg'
    have hs : S (j + 1) = S j + a (j + 1) := sum_Icc_succ_top (by omega) _
    have hq := (quotient_bounds (by omega) (by omega) hg).2
    have hqj : q j < j := by
      have hmul := mul_lt_mul_of_pos_right
        (show c + eta < 1 by linarith) (show (0 : ℝ) < j by exact_mod_cast (show 0 < j by omega))
      simp only [one_mul] at hmul
      exact_mod_cast hq.trans_lt hmul
    by_contra h
    have hsmall : q (j + 1) ≤ q j := by omega
    have hmul := Nat.mul_le_mul_left (j + 1) hsmall
    nlinarith only [hmul, he₀, he₁, hs, halower, hqj]
  have hgu := (hwindow n (by omega) (a n + 1) (by omega) (by omega)).1
  have hgv := (hwindow n (by omega) (n - 1) (by omega) (by omega)).1
  have hrun := run_bound q (u := a n + 1) (v := n - 1) (by omega) hc heta₁
    (fun j hju hjv => step (by omega) (by omega))
    (quotient_bounds (by omega) (by omega) hgu).1
    (quotient_bounds (by omega) (by omega) hgv).2
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at hrun
  push_cast at hrun
  have hmul := mul_le_mul_of_nonneg_right
    (show 20 * eta ≤ ε / 2 by linarith) (show (0 : ℝ) ≤ (a n : ℝ) + 1 by positivity)
  have hatn : (a n : ℝ) + 1 ≤ n := by exact_mod_cast (show a n + 1 ≤ n by omega)
  have hscale := mul_le_mul_of_nonneg_left hatn (show 0 ≤ ε / 2 by positivity)
  nlinarith

end A243700C2LowerFromWindows

namespace OMA.R_oeis_a243700_c2_R1

open OMA.S_oeis_a243700_c2 Filter
open scoped Topology

theorem sum_step (a : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), a k) = (∑ k ∈ Finset.Icc 1 n, a k) + a (n+1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private lemma shiftScale_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => ((n - d : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hscale : Tendsto (fun n : ℕ => 1 - (d : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  refine hscale.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub hn.le]
  field_simp

theorem shiftedMean {S : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => S n / (n : ℝ)^2) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun n : ℕ => S (n - d) / (((n - d : ℕ) : ℝ) * n)) atTop (𝓝 c) := by
  have hshift := h.comp (tendsto_sub_atTop_nat d)
  have hprod : Tendsto
      (fun n : ℕ => (S (n - d) / ((n - d : ℕ) : ℝ)^2) * (((n - d : ℕ) : ℝ) / n))
      atTop (𝓝 c) := by
    simpa only [Function.comp_apply, mul_one] using hshift.mul (shiftScale_tendsto d)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  field_simp

theorem shiftedExceptionalRatios {a : ℕ → ℕ} {Bad : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Bad n → |(a n : ℝ) / n - 1| < ε)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Bad (n - d) → |(a (n - d) : ℝ) / n - 1| < ε := by
  have hhalf : 0 < ε / 2 := by positivity
  have hrat := (tendsto_sub_atTop_nat d).eventually (h _ hhalf)
  have hclose : ∀ᶠ n : ℕ in atTop, |((n - d : ℕ) : ℝ) / n - 1| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (shiftScale_tendsto d)) _ hhalf
  filter_upwards [hrat, hclose, eventually_gt_atTop d] with n hn hc hnd hBad
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd' : ((n - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d ≠ 0)
  let scale : ℝ := ((n - d : ℕ) : ℝ) / n
  let ratio : ℝ := (a (n - d) : ℝ) / ((n - d : ℕ) : ℝ)
  have hfactor : (a (n - d) : ℝ) / n = ratio * scale := by
    dsimp [ratio, scale]
    field_simp
  have hscale : |scale| ≤ 1 := by
    have hnonneg : 0 ≤ scale := by dsimp [scale]; positivity
    rw [abs_of_nonneg hnonneg]
    apply div_le_one_of_le₀
    · exact_mod_cast Nat.sub_le n d
    · positivity
  have hrat' : |ratio - 1| < ε / 2 := hn hBad
  have hc' : |scale - 1| < ε / 2 := hc
  rw [hfactor, show ratio * scale - 1 = (ratio - 1) * scale + (scale - 1) by ring]
  calc
    |(ratio - 1) * scale + (scale - 1)| ≤ |ratio - 1| * |scale| + |scale - 1| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ |ratio - 1| + |scale - 1| :=
      add_le_add (mul_le_of_le_one_right (abs_nonneg _) hscale) le_rfl
    _ < ε := by linarith

theorem sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < (18 / 10 : ℝ) := by
  have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · by_contra! h
    have nonneg : 0 ≤ (17 / 10 - Real.sqrt 3) * (17 / 10 + Real.sqrt 3) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith
  · by_contra! h
    have nonneg : 0 ≤ (Real.sqrt 3 - 18 / 10) * (Real.sqrt 3 + 18 / 10) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith

open Finset

theorem no_adjacent_of_mean
    (h :
    ∀ a : ℕ → ℕ, IsA243700 a →
        Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
          atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))) :
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ n : ℕ in atTop,
      (n-1 ∣ ∑ k ∈ Finset.Icc 1 (n-1), a k) ∨
      (n-2 ∣ ∑ k ∈ Finset.Icc 1 (n-2), a k) := by
  classical
  let psum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k

  let seen (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Icc 1 n).image a

  let good (a : ℕ → ℕ) (n : ℕ) : Prop := n ∣ psum a n

  let stock (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
    ((Icc 1 n).filter (fun k => k ∣ psum a k)) \ seen a n

  have mem_seen {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ seen a n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k = t := by
    simp [seen, and_assoc, and_comm]

  have mem_stock {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ stock a n ↔ 1 ≤ t ∧ t ≤ n ∧ good a t ∧ t ∉ seen a n := by
    simp [stock, good, and_assoc]

  have seen_succ (a : ℕ → ℕ) (n : ℕ) :
      seen a (n+1) = insert (a (n+1)) (seen a n) := by
    ext t
    simp only [mem_insert, mem_seen]
    constructor
    · rintro ⟨k, hk, hkn, rfl⟩
      by_cases h : k = n+1
      · exact Or.inl (congrArg a h)
      · exact Or.inr ⟨k, hk, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, hkn, rfl⟩)
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
      · exact ⟨k, hk, by omega, rfl⟩

  let entry (a : ℕ → ℕ) (n : ℕ) : Prop := good a n ∧ n ∉ seen a n

  have stock_change (a : ℕ → ℕ) (n : ℕ) [Decidable (entry a (n+1))] :
      stock a (n+1) =
        if entry a (n+1) then insert (n+1) ((stock a n).erase (a (n+1)))
        else (stock a n).erase (a (n+1)) := by
    classical
    by_cases he : entry a (n+1) <;> simp only [he, if_true, if_false] <;> ext t
    all_goals
      by_cases ht : t = n+1
      · subst t
        simp only [entry, mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind
      · simp only [mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind

  have stock_balance {a : ℕ → ℕ}
      (pos : ∀ k ≥ 1, 1 ≤ a k)
      (inj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
      (values_good : ∀ k ≥ 1, good a (a k)) (n : ℕ) :
      (stock a (n+1)).card + (if a (n+1) < n+1 then 1 else 0) =
        (stock a n).card + (if @decide (entry a (n+1)) (Classical.propDecidable _) then 1 else 0) := by
    classical
    have hx : a (n+1) ∉ seen a n := by
      rw [mem_seen]
      rintro ⟨k, hk, hkn, h⟩
      have := inj k (n+1) hk (by omega) h
      omega
    have hmem : a (n+1) ∈ stock a n ↔ a (n+1) < n+1 := by
      rw [mem_stock]
      have := pos (n+1) (by omega)
      have := values_good (n+1) (by omega)
      grind
    have hnew : n+1 ∉ (stock a n).erase (a (n+1)) := by
      intro h
      have hh := (mem_stock.mp (mem_of_mem_erase h)).2.1
      omega
    have herase : ((stock a n).erase (a (n+1))).card + (if a (n+1)<n+1 then 1 else 0) = (stock a n).card := by
      by_cases hd : a (n+1)<n+1
      · simp only [if_pos hd, card_erase_of_mem (hmem.mpr hd)]
        have := card_pos.mpr ⟨_, hmem.mpr hd⟩
        omega
      · rw [erase_eq_of_notMem (hmem.not.mpr hd)]
        simp [hd]
    rw [stock_change]
    by_cases he : entry a (n+1)
    · simp only [decide_eq_true_eq, if_pos he, card_insert_of_notMem hnew]
      omega
    · simpa [he] using herase

  have prev_exit {a : ℕ → ℕ}
      (values_good : ∀ k ≥ 1, good a (a k))
      (greedy : ∀ {i t}, 2 ≤ i → i ∉ seen a (i-1) → i < t → t ∉ seen a (i-1) → a i ≤ t)
      {n : ℕ} (hn : 2 ≤ n) (hb : ¬good a n) (hf : n+1 ∉ seen a (n+1)) :
      a n < n := by
    have hfree : n ∉ seen a (n-1) := by
      rw [mem_seen]
      rintro ⟨k, hk, _, rfl⟩
      exact hb (values_good k hk)
    have hex : n+1 ∉ seen a (n-1) := by
      intro h
      obtain ⟨k, hk, hkn, h⟩ := mem_seen.mp h
      exact hf (mem_seen.mpr ⟨k, hk, by omega, h⟩)
    have hle := greedy hn hfree (Nat.lt_succ_self n) hex
    have hne : a n ≠ n := fun h => hb (h ▸ values_good n (by omega))
    have hne' : a n ≠ n+1 := fun h => hf (mem_seen.mpr ⟨n, by omega, by omega, h⟩)
    omega

  have prior_good_rules_out_entry {a : ℕ → ℕ}
      (pos : ∀ k ≥ 1, 1 ≤ a k)
      (inj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
      (first : a 1 = 1)
      (greedy : ∀ {i t}, 2 ≤ i → i ∉ seen a (i-1) → i < t → t ∉ seen a (i-1) → a i ≤ t)
      {n : ℕ} (hn : 2 ≤ n) (hbound : psum a n < (n+1)*n)
      (hp : good a n) (he : entry a (n+1)) (hlarge : n+1 ≤ a (n+1)) : False := by
    classical
    obtain ⟨q, hq⟩ := hp
    have hfree := he.2
    rw [seen_succ, mem_insert] at hfree
    have hfree' : n+1 ∉ seen a n := fun h => hfree (Or.inr h)
    have hsum : psum a (n+1) = psum a n + a (n+1) := by
      exact sum_Icc_succ_top (by omega) _
    have hqsmall : q < n+1 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left n h
      rw [hq] at hbound
      nlinarith
    have hinj : Set.InjOn a (Icc 1 n : Finset ℕ) := by
      intro i hi j hj hij
      exact inj i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij
    have card : (seen a n).card = n := by
      change ((Icc 1 n).image a).card = n
      rw [card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have parts : (∑ z ∈ seen a n, (z-1)) + n = psum a n := by
      calc
        _ = ∑ z ∈ seen a n, ((z-1)+1) := by simp [sum_add_distrib, card]
        _ = ∑ z ∈ seen a n, z := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨k, hk, _, rfl⟩ := mem_seen.mp hz
          have := pos k hk
          omega
        _ = _ := sum_image hinj
    have two : a 2 ∈ seen a n := mem_seen.mpr ⟨2, by omega, hn, rfl⟩
    have htwo : 1 < a 2 := by
      have h := pos 2 (by omega)
      by_contra! hs
      have eq : a 2 = a 1 := by omega
      have := inj 2 1 (by omega) (by omega) eq
      omega
    have singles : a 2-1 ≤ ∑ z ∈ seen a n, (z-1) :=
      single_le_sum (fun z _ => Nat.zero_le (z-1)) two
    have qtwo : 2 ≤ q := by
      by_contra! h
      have qcases : q=0 ∨ q=1 := by omega
      rcases qcases with rfl | rfl <;> simp at hq <;> omega
    have xupper : a (n+1) < (n+1)+q := by
      by_contra! hbig
      have included : Ioo (n+1) (n+1+q) ⊆ seen a n := by
        intro z hz
        by_contra hmissing
        have h := greedy (i:=n+1) (t:=z) (by omega) (by simpa using hfree')
          (mem_Ioo.mp hz).1 (by simpa using hmissing)
        have := (mem_Ioo.mp hz).2
        omega
      have lower : (∑ _z ∈ Ioo (n+1) (n+1+q), (n+1)) ≤ ∑ z ∈ seen a n, (z-1) := by
        calc
          _ ≤ ∑ z ∈ Ioo (n+1) (n+1+q), (z-1) := sum_le_sum (by
            intro z hz
            have := (mem_Ioo.mp hz).1
            omega)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg included (by intros; omega)
      have count : (Ioo (n+1) (n+1+q)).card = q-1 := by rw [Nat.card_Ioo]; omega
      simp only [sum_const, nsmul_eq_mul, count] at lower
      have qq : q-1+1=q := by omega
      rw [hq] at parts
      have hnumbers : (q-1)*(n+1) ≤ ∑ z ∈ seen a n, (z-1) := lower
      generalize hsub : q-1 = u at hnumbers
      have hs : q = u+1 := by omega
      have hu : 1 ≤ u := by omega
      rw [hs] at parts
      nlinarith only [hnumbers, parts, hu]
    obtain ⟨z, hz⟩ := he.1
    rw [hsum, hq] at hz
    have zl : q < z := by
      by_contra! h
      have h' := Nat.mul_le_mul_left (n+1) h
      nlinarith
    have zu : z < q+1 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left (n+1) h
      nlinarith
    omega

  have conditional_no_adjacent{a : ℕ → ℕ} (ha : IsA243700 a)
      {N : ℕ} (hN : 2 ≤ N) (upper : ∀ n ≥ N, psum a n < (n+1)*n) :
      ∀ᶠ n in atTop, ¬ (¬good a n ∧ ¬good a (n+1)) := by
    classical
    obtain ⟨_, first, pos, inj, vg⟩ := ha.1
    have valgood : ∀ k ≥ 1, good a (a k) := vg
    have greedy {i t : ℕ} (hi : 2 ≤ i) (hfree : i ∉ seen a (i-1)) (hti : i<t)
        (htfree : t ∉ seen a (i-1)) : a i ≤ t := by
      refine A243700C2Greedy.le_of_fresh_large ha hi ?_ hti ?_
      · intro k hk hki eq
        exact hfree (mem_seen.mpr ⟨k, hk, by omega, eq⟩)
      · intro k hk hki eq
        exact htfree (mem_seen.mpr ⟨k, hk, by omega, eq⟩)
    let birth (n : ℕ) : ℕ := if entry a n then 1 else 0
    let death (n : ℕ) : ℕ := if a n < n then 1 else 0
    apply A243700C2Counting.eventually_no_adjacent_bad
      (fun n => (stock a n).card) birth death (fun n => ¬good a n) N
    · intro n hn
      simpa [birth, death] using stock_balance pos inj valgood n
    · intro n _
      dsimp [birth]
      split <;> omega
    · intro n _ hb
      have he : ¬entry a (n+1) := fun h => hb h.1
      simp [birth, he]
    · intro n hn hb hd
      have he : entry a (n+1) := by simpa [birth] using hb
      have hl : n+1 ≤ a (n+1) := by simpa [death] using hd
      have hbad : ¬good a n := fun hp =>
        prior_good_rules_out_entry pos inj first greedy (by omega) (upper n hn) hp he hl
      have hx := prev_exit valgood greedy (by omega : 2 ≤ n) hbad he.2
      exact ⟨hbad, by simp [death, hx]⟩
    · intro n hn hp hb
      have hf : n+1 ∉ seen a (n+1) := by
        intro h
        obtain ⟨j,hj,_,hj'⟩ := mem_seen.mp h
        exact hb (hj' ▸ valgood j hj)
      have hx := prev_exit valgood greedy (by omega : 2 ≤ n) hp hf
      simp [death, hx]

  intro a ha
  have hc : Real.sqrt 3 / 6 + 1 / 2 < 1 := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith
  have hlim := h a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hc)
  have bounds (n : ℕ) (hn : max 2 N ≤ n) : psum a n < (n+1)*n := by
    have hnpos : 0 < n := by omega
    have hnn : (0:ℝ) < (n:ℝ)^2 := pow_pos (by exact_mod_cast hnpos) 2
    have hs := (div_lt_one hnn).mp (hN n (by omega))
    have hh : psum a n < n^2 := by exact_mod_cast hs
    nlinarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 (conditional_no_adjacent ha (Nat.le_max_left 2 N) bounds)
  apply eventually_atTop.2 ⟨K+2, ?_⟩
  intro n hn
  have hpair := hK (n-2) (by omega)
  have idx : n-2+1=n-1 := by omega
  rw [idx] at hpair
  change good a (n-1) ∨ good a (n-2)
  tauto

/-- The predicted quadratic growth of the prefix sums. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
        atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

/-- The mean forces the asymptotic lower bound at every index. -/
theorem lower_of_mean (hmean : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 - ε < (a n : ℝ) / n := by
  classical
  let psum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, a k

  let seen (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Icc 1 n).image a

  let good (a : ℕ → ℕ) (n : ℕ) : Prop := n ∣ psum a n

  let stock (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
    ((Icc 1 n).filter (fun k => k ∣ psum a k)) \ seen a n

  have mem_seen {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ seen a n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k = t := by
    simp [seen, and_assoc, and_comm]

  have mem_stock {a : ℕ → ℕ} {n t : ℕ} :
      t ∈ stock a n ↔ 1 ≤ t ∧ t ≤ n ∧ good a t ∧ t ∉ seen a n := by
    simp [stock, good, and_assoc]

  have seen_succ (a : ℕ → ℕ) (n : ℕ) :
      seen a (n+1) = insert (a (n+1)) (seen a n) := by
    ext t
    simp only [mem_insert, mem_seen]
    constructor
    · rintro ⟨k, hk, hkn, rfl⟩
      by_cases h : k = n+1
      · exact Or.inl (congrArg a h)
      · exact Or.inr ⟨k, hk, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, hkn, rfl⟩)
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
      · exact ⟨k, hk, by omega, rfl⟩

  let entry (a : ℕ → ℕ) (n : ℕ) : Prop := good a n ∧ n ∉ seen a n

  have stock_change (a : ℕ → ℕ) (n : ℕ) [Decidable (entry a (n+1))] :
      stock a (n+1) =
        if entry a (n+1) then insert (n+1) ((stock a n).erase (a (n+1)))
        else (stock a n).erase (a (n+1)) := by
    classical
    by_cases he : entry a (n+1) <;> simp only [he, if_true, if_false] <;> ext t
    all_goals
      by_cases ht : t = n+1
      · subst t
        simp only [entry, mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind
      · simp only [mem_stock, mem_insert, mem_erase, seen_succ] at *
        grind

  have stock_balance {a : ℕ → ℕ}
      (pos : ∀ k ≥ 1, 1 ≤ a k)
      (inj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)
      (values_good : ∀ k ≥ 1, good a (a k)) (n : ℕ) :
      (stock a (n+1)).card + (if a (n+1) < n+1 then 1 else 0) =
        (stock a n).card + (if @decide (entry a (n+1)) (Classical.propDecidable _) then 1 else 0) := by
    classical
    have hx : a (n+1) ∉ seen a n := by
      rw [mem_seen]
      rintro ⟨k, hk, hkn, h⟩
      have := inj k (n+1) hk (by omega) h
      omega
    have hmem : a (n+1) ∈ stock a n ↔ a (n+1) < n+1 := by
      rw [mem_stock]
      have := pos (n+1) (by omega)
      have := values_good (n+1) (by omega)
      grind
    have hnew : n+1 ∉ (stock a n).erase (a (n+1)) := by
      intro h
      have hh := (mem_stock.mp (mem_of_mem_erase h)).2.1
      omega
    have herase : ((stock a n).erase (a (n+1))).card + (if a (n+1)<n+1 then 1 else 0) = (stock a n).card := by
      by_cases hd : a (n+1)<n+1
      · simp only [if_pos hd, card_erase_of_mem (hmem.mpr hd)]
        have := card_pos.mpr ⟨_, hmem.mpr hd⟩
        omega
      · rw [erase_eq_of_notMem (hmem.not.mpr hd)]
        simp [hd]
    rw [stock_change]
    by_cases he : entry a (n+1)
    · simp only [decide_eq_true_eq, if_pos he, card_insert_of_notMem hnew]
      omega
    · simpa [he] using herase

  have exit_at_free_of_stock_nonempty {a : ℕ → ℕ} (ha : IsA243700 a)
      (n : ℕ) (hstock : (stock a n).Nonempty)
      (hfree : n + 1 ∉ seen a n) : a (n + 1) < n + 1 := by
    obtain ⟨t, ht⟩ := hstock
    obtain ⟨htpos, htn, htgood, htfresh⟩ := mem_stock.mp ht
    have hfree' : ∀ k, 1 ≤ k → k < n + 1 → a k ≠ n + 1 := by
      intro k hk hkn he
      exact hfree (mem_seen.mpr ⟨k, hk, by omega, he⟩)
    have htfresh' : ∀ k, 1 ≤ k → k < n + 1 → a k ≠ t := by
      intro k hk hkn he
      exact htfresh (mem_seen.mpr ⟨k, hk, by omega, he⟩)
    have hle := A243700C2GoodImage.le_of_fresh_good ha (by omega) hfree'
      htpos (by omega : t < n + 1) htgood htfresh'
    omega

  have stock_card_le_one {a : ℕ → ℕ} (ha : IsA243700 a) (n : ℕ) :
      (stock a n).card ≤ 1 := by
    classical
    induction n with
    | zero => simp [stock, seen]
    | succ n ih =>
        have hb := stock_balance ha.1.2.2.1 ha.1.2.2.2.1 ha.1.2.2.2.2 n
        by_cases he : entry a (n + 1)
        · by_cases hz : (stock a n).card = 0
          · simp only [decide_eq_true_eq, if_pos he] at hb
            omega
          · have hs : (stock a n).Nonempty := Finset.card_pos.mp (by omega)
            have hf : n + 1 ∉ seen a n := by
              intro hm
              exact he.2 (by rw [seen_succ]; exact mem_insert_of_mem hm)
            have hx := exit_at_free_of_stock_nonempty ha n hs hf
            simp only [decide_eq_true_eq, if_pos he, if_pos hx] at hb
            omega
        · simp only [decide_eq_true_eq, if_neg he] at hb
          omega
  have future_value_mem_stock {a : ℕ → ℕ} (ha : IsA243700 a) {n j : ℕ}
      (hn : 1 ≤ n) (hanj : a n ≤ j) (hjn : j < n) :
      a n ∈ stock a j := by
    refine mem_stock.mpr ⟨ha.1.2.2.1 n hn, hanj, ha.1.2.2.2.2 n hn, ?_⟩
    rintro hseen
    obtain ⟨k, hk, hkj, heq⟩ := mem_seen.mp hseen
    have := ha.1.2.2.2.1 k n hk hn heq
    omega

  have exit_window {a : ℕ → ℕ} (ha : IsA243700 a) {n i : ℕ}
      (hn : 1 ≤ n) (hti : a n < i) (hin : i < n) :
      i ≤ a i ∧ ∃ k, 1 ≤ k ∧ k < i ∧ a k = i := by
    classical
    have htpos := ha.1.2.2.1 n hn
    have hi : 2 ≤ i := by omega
    have htstock := future_value_mem_stock ha hn (show a n ≤ i - 1 by omega)
      (show i - 1 < n by omega)
    have hlower : i ≤ a i := by
      by_contra h
      have histock := future_value_mem_stock ha (by omega : 1 ≤ i)
        (show a i ≤ i - 1 by omega) (show i - 1 < i by omega)
      have heq : a i = a n :=
        Finset.card_le_one_iff.mp (stock_card_le_one ha (i - 1))
          histock htstock
      have := ha.1.2.2.2.1 i n (by omega) hn heq
      omega
    refine ⟨hlower, ?_⟩
    by_contra hoccupied
    have hfree : ∀ k, 1 ≤ k → k < i → a k ≠ i := by
      intro k hk hki heq
      exact hoccupied ⟨k, hk, hki, heq⟩
    have htfresh : ∀ k, 1 ≤ k → k < i → a k ≠ a n := by
      intro k hk hki heq
      have := ha.1.2.2.2.1 k n hk hn heq
      omega
    have hle := A243700C2GoodImage.le_of_fresh_good ha hi hfree htpos hti
      (ha.1.2.2.2.2 n hn) htfresh
    omega

  have exit_window_good {a : ℕ → ℕ} (ha : IsA243700 a) {n i : ℕ}
      (hn : 1 ≤ n) (hti : a n < i) (hin : i < n) :
      i ∣ ∑ k ∈ Icc 1 i, a k ∧ i ≤ a i := by
    obtain ⟨hle, k, hk, _, heq⟩ := exit_window ha hn hti hin
    refine ⟨?_, hle⟩
    simpa only [heq] using ha.1.2.2.2.2 k hk
  apply A243700C2LowerFromWindows.eventually_lower_of_exit_windows
    ha.1.2.2.2.1 (1 / 2 + Real.sqrt 3 / 6)
  · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hp := Real.sqrt_nonneg (3 : ℝ)
    nlinarith
  · simpa only [add_comm] using hmean a ha
  · intro n hn j htj hjn
    exact exit_window_good ha hn htj hjn

/-- The former coarse lower bound is now a consequence of H1. -/
theorem coarse_lower_of_mean (hmean : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n : ℕ in atTop, (9 / 10 : ℝ) ≤ (a n : ℝ) / n := by
  filter_upwards [lower_of_mean hmean ha (1 / 10) (by norm_num)] with n hn
  linarith

/-! ### The quotient increment and the two normalized remainders -/

theorem free_diagonal (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∀ k, 1 ≤ k → k < n → a k ≠ n) → |(a n : ℝ) / n - 1| < ε := by
  intro ε hε
  have upper := A243700C2FreeUpper.free_eventually_upper ha
    (by simpa only [add_comm (1 / 2 : ℝ)] using hm a ha) (coarse_lower_of_mean hm ha) ε hε
  filter_upwards [upper, lower_of_mean hm ha ε hε] with n hu hl hf
  rw [abs_lt]
  constructor <;> linarith [hu hf]

theorem missed_diagonal (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (¬ n ∣ ∑ k ∈ Icc 1 n, a k) → |(a n : ℝ) / n - 1| < ε := by
  intro ε hε
  filter_upwards [free_diagonal hm ha ε hε] with n h hbad
  apply h
  intro k hk _ he
  exact hbad (he ▸ ha.1.2.2.2.2 k hk)

/-- If a prefix mean is integral at both endpoints, the quotient increases
by exactly the integer part of the last ratio as soon as the error term
belongs to (0,1). This does not bound the size of the increase. -/
theorem carry {m n s u h x : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hprev : m ∣ s) (hnow : n ∣ u) (hstep : s + h + x = u)
    (hlo : (9 / 10 : ℝ) ≤ (x : ℝ) / n)
    {z : ℝ} (hz : z = ((n : ℝ) - m) * ((s : ℝ) / m / n) - (h : ℝ) / n)
    (hb : 1 / 2 < z ∧ z < 9 / 10) :
    u / n = s / m + x / n ∧ 1 ≤ x / n ∧ 3 * n < 2 * x ∧
    0 < x % n ∧ (x : ℝ) / n = ((x / n : ℕ) : ℝ) + z := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq : (x : ℝ) / n = ((u / n : ℕ) : ℝ) - ((s / m : ℕ) : ℝ) + z := by
    rw [hz, Nat.cast_div_charZero hprev, Nat.cast_div_charZero hnow, ← hstep]
    push_cast
    field_simp
    ring
  have hh : s / m < u / n := by
    exact_mod_cast (show ((s / m : ℕ) : ℝ) < ((u / n : ℕ) : ℝ) by linarith)
  let k := u / n - s / m
  have hpos : 1 ≤ k := by dsimp [k]; omega
  have he : (x : ℝ) / n = (k : ℝ) + z := by
    dsimp [k]
    rw [Nat.cast_sub hh.le]
    exact hq
  have hl : k * n < x := by
    have : (k : ℝ) < (x : ℝ) / n := by linarith
    exact_mod_cast (lt_div_iff₀ hn').mp this
  have hu : x < (k + 1) * n := by
    have : (x : ℝ) / n < (k : ℝ) + 1 := by linarith
    exact_mod_cast (div_lt_iff₀ hn').mp this
  have hd := Nat.div_eq_of_lt_le hl.le hu
  have hr : 0 < x % n := by
    have := Nat.div_add_mod x n
    rw [hd, Nat.mul_comm n] at this
    omega
  have ht : 3 * n < 2 * x := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hj := (lt_div_iff₀ hn').mp (show (3 / 2 : ℝ) < (x : ℝ) / n by linarith)
    exact_mod_cast (show (3 : ℝ) * n < 2 * x by linarith)
  rw [hd]
  exact ⟨by dsimp [k]; omega, hpos, ht, hr, he⟩

theorem root_range : 173 / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs := sqrt_three_bounds
  constructor <;> nlinarith

/-- The fractional part converges to one of two offsets, according as
the previous index was good or missed. Keep the exact integer recurrence. -/
theorem split_step (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a)
    (ε : ℝ) (hε : 0 < ε) :
    let S (i : ℕ) := ∑ k ∈ Icc 1 i, a k
    let g (i : ℕ) := i ∣ S i
    ∀ᶠ n : ℕ in atTop, g n →
      1 ≤ a n / n ∧ 3 * n < 2 * a n ∧ 0 < a n % n ∧
      (if g (n - 1) then
        S n / n = S (n - 1) / (n - 1) + a n / n ∧
        |(a n : ℝ) / n - (((a n / n : ℕ) : ℝ) + (Real.sqrt 3 / 6 + 1 / 2))| < ε
       else
        g (n - 2) ∧ S n / n = S (n - 2) / (n - 2) + a n / n ∧
        |(a n : ℝ) / n - (((a n / n : ℕ) : ℝ) + Real.sqrt 3 / 3)| < ε) := by
  intro S g
  let c : ℝ := Real.sqrt 3 / 6 + 1 / 2
  let δ : ℝ := min ε (1 / 100)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hs : 0 < δ/3 := by positivity
  have e₁ : ∀ᶠ n : ℕ in atTop, |(S (n-1) : ℝ)/((n-1 : ℕ) : ℝ)/n - c| < δ := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hm a ha) 1
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) δ hδ
  have e₂ : ∀ᶠ n : ℕ in atTop, |(S (n-2) : ℝ)/((n-2 : ℕ) : ℝ)/n - c| < δ/3 := by
    have ht := shiftedMean (S := fun n => (S n : ℝ)) (c := c) (hm a ha) 2
    simpa only [Real.dist_eq, div_div] using (Metric.tendsto_nhds.mp ht) (δ/3) hs
  have ef := shiftedExceptionalRatios (Bad := fun n => ¬ n ∣ S n)
    (missed_diagonal hm ha) 1 (δ/3) hs
  have hroot := root_range
  have hδ₁ : δ ≤ ε := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 100 := min_le_right _ _
  filter_upwards [no_adjacent_of_mean hm a ha, coarse_lower_of_mean hm ha, e₁, e₂, ef,
    eventually_gt_atTop (2 : ℕ)] with n hp hl hm₁ hm₂ he hn hg
  have step : S (n-1) + a n = S n := by
    simpa only [show n-1+1=n by omega] using (sum_step a (n-1)).symm
  change g (n-1) ∨ g (n-2) at hp
  split
  · rename_i hv
    have hb := abs_lt.mp hm₁
    dsimp [c] at hb
    obtain ⟨heq, hk, ht, hr, hratio⟩ := carry (m := n-1) (n := n) (s := S (n-1))
      (u := S n) (h := 0) (x := a n) (z := (S (n-1) : ℝ) / ((n-1 : ℕ) : ℝ) / n)
      (by omega) (by omega) hv hg (by simpa using step) hl
      (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring)
      (by constructor <;> linarith)
    exact ⟨hk, ht, hr, heq, by rw [hratio, add_sub_add_left_eq_sub]; exact hm₁.trans_le hδ₁⟩
  · rename_i hv
    have hg' := hp.resolve_left hv
    have h₁ := abs_lt.mp (he hv)
    have h₂ := abs_lt.mp hm₂
    dsimp [c] at h₂
    have step' : S (n-2) + a (n-1) + a n = S n := by
      have eq : S (n-2) + a (n-1) = S (n-1) := by
        simpa only [show n-2+1=n-1 by omega] using (sum_step a (n-2)).symm
      rw [eq, step]
    obtain ⟨heq, hk, ht, hr, hratio⟩ := carry (m := n-2) (n := n) (s := S (n-2))
      (u := S n) (h := a (n-1)) (x := a n)
      (z := 2 * ((S (n-2) : ℝ) / ((n-2 : ℕ) : ℝ) / n) - (a (n-1) : ℝ) / n)
      (by omega) (by omega) hg' hg step' hl
      (by rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring)
      (by constructor <;> linarith)
    refine ⟨hk, ht, hr, hg', heq, ?_⟩
    rw [hratio, add_sub_add_left_eq_sub, abs_lt]
    constructor <;> linarith

/-! ### Recover the ratio label from the prefix alone -/

/-- Eventually every good index has already been used. Thus, conditioning
on the mean also resolves the eventual direction of displacement. -/
theorem forced_iff (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n : ℕ in atTop,
      (∃ i ∈ Ico 1 n, a i = n) ↔ n ∣ ∑ k ∈ Icc 1 n, a k := by
  filter_upwards [split_step hm ha 1 (by norm_num),
    free_diagonal hm ha (1/2) (by norm_num), eventually_gt_atTop (0:ℕ)]
    with n hs hf hn
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact hi' ▸ ha.1.2.2.2.2 i (mem_Ico.mp hi).1
  · intro hg
    by_contra h
    have hd := (abs_lt.mp (hf (fun k hk hkn he => h ⟨k, mem_Ico.mpr ⟨hk, hkn⟩, he⟩))).2
    have hhi := (div_lt_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp
      (show (a n : ℝ) / n < 3 / 2 by linarith)
    have hu : 2 * a n < 3 * n := by
      exact_mod_cast (show 2 * (a n : ℝ) < 3 * n by linarith)
    exact (Nat.not_lt_of_ge hu.le) (hs hg).2.1

theorem eventually_ahead (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ᶠ n : ℕ in atTop, n < a n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (forced_iff hm ha)
  filter_upwards [coarse_lower_of_mean hm ha, eventually_gt_atTop (2*N)] with n h hn
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have haN : N ≤ a n := by
    have h₁ : (2 : ℝ)*N < n := by exact_mod_cast hn
    exact_mod_cast (show (N : ℝ) ≤ a n by linarith [(le_div_iff₀ h₀).mp h])
  have hn' : 1 ≤ n := by omega
  obtain ⟨i, hi, he⟩ := (hN (a n) haN).mpr (ha.1.2.2.2.2 n hn')
  have hi' := mem_Ico.mp hi
  have := ha.1.2.2.2.1 i n hi'.1 hn' he
  omega

/-- The positive residue of the required next term is computed before the choice. -/
theorem residue_formula {n s x : ℕ} (hn : 0 < n) (h : n ∣ s + x) (hx : 0 < x % n) :
    n - s % n = x % n := by
  have h₁ := Nat.mod_lt s hn
  have h₂ := Nat.mod_lt x hn
  have h₃ : (s % n + x % n) % n = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd h
  by_cases hl : s % n + x % n < n
  · rw [Nat.mod_eq_of_lt hl] at h₃
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h₃
    omega

/-- Every smaller admissible lift above n was taken earlier. This certificate
does not require any conjecture about growth. The answer is read off from
the first hole in a single arithmetic progression. -/
theorem first_hole {a : ℕ → ℕ} (ha : IsA243700 a)
    {n : ℕ} (hn : 2 ≤ n) (hg : n ∣ ∑ i ∈ Icc 1 n, a i)
    (hk : 1 ≤ a n / n) (hr : 0 < a n % n) :
    let used (x : ℕ) := ∃ i ∈ Ico 1 n, a i = x
    let r := n - (∑ i ∈ Icc 1 (n-1), a i) % n
    ∀ t : ℕ, (a n / n = t + 1 ↔
      (∀ j < t, used (r + n * (j + 1))) ∧ ¬used (r + n * (t + 1))) := by
  intro used r
  let S := ∑ i ∈ Icc 1 (n-1), a i
  have hstep : n ∣ S + a n := by
    have he := sum_step a (n-1)
    rw [show n-1+1=n by omega] at he
    exact he ▸ hg
  have hr' : r = a n % n := residue_formula (by omega) hstep hr
  have hdecomp : r + n * (a n / n) = a n := by rw [hr', Nat.mod_add_div]
  have hsr : n ∣ S + r := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right n (a n / n))).mpr
    rw [add_assoc, hdecomp]
    exact hstep
  have hused : ∀ j : ℕ, j + 1 < a n / n → used (r + n * (j + 1)) := by
    intro j hj
    by_contra h
    have hlarge : n < r + n * (j + 1) := by rw [Nat.mul_succ]; omega
    have hdiv : n ∣ S + (r + n * (j + 1)) := by
      rw [← add_assoc]
      exact dvd_add hsr (dvd_mul_right _ _)
    have hle := A243700C2Greedy.competitor ha hn (t := r + n * (j + 1))
      (by omega) (by omega) (Or.inr hdiv)
      (fun i hi hin he => h ⟨i, mem_Ico.mpr ⟨hi, hin⟩, he⟩)
    have := Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < n)
    omega
  have hfree : ¬ used (r + n * (a n / n)) := by
    rw [hdecomp]
    rintro ⟨i, hi, he⟩
    have hh := mem_Ico.mp hi
    have := ha.1.2.2.2.1 i n hh.1 (by omega) he
    omega
  intro t
  constructor
  · intro he
    exact ⟨fun j hj => hused j (by omega), by rwa [← he]⟩
  · rintro ⟨hl, hu⟩
    by_contra hh
    by_cases hlt : t + 1 < a n / n
    · exact hu (hused t hlt)
    · have hc := hl (a n / n - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at hc
      exact hfree hc

/-! ### Counting the two smallest increments

The next lemmas are abstract counting arguments for a binary sequence g.
B counts misses, X counts unit jumps after a hit and Y unit jumps after
a miss. q is only used at hits. Constants absorb the initial segment.
-/

theorem count_succ (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    ((Icc 1 (i+1)).filter p).card =
      ((Icc 1 i).filter p).card + (if p (i+1) then 1 else 0) := by
  simp only [card_filter, sum_Icc_succ_top (by omega : 1 ≤ i + 1)]

theorem count_grows (p : ℕ → Prop) [DecidablePred p] :
    Monotone (fun n => ((Icc 1 n).filter p).card) := by
  intro m n h
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

theorem count_increments (p : ℕ → Prop) [DecidablePred p] :
    ∀ m n : ℕ, m ≤ n →
      ((Icc 1 n).filter p).card + m ≤ ((Icc 1 m).filter p).card + n := by
  intro m n h
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => rw [count_succ]; split <;> omega

set_option maxHeartbeats 900000 in
theorem telescope (g : ℕ → Prop) [DecidablePred g] (k q : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, (g n ∨ g (n-1)) ∧
      (g n → 1 ≤ k n ∧ 1000 * q n ≤ 789 * n ∧
        (if g (n-1) then q n = q (n-1) + k n
         else g (n-2) ∧ q n = q (n-2) + k n))) :
    let B (n : ℕ) := ((Icc 1 n).filter (fun i => ¬g i)).card
    let X (n : ℕ) := ((Icc 1 n).filter (fun i => g i ∧ g (i-1) ∧ k i = 1)).card
    let Y (n : ℕ) := ((Icc 1 n).filter (fun i => g i ∧ ¬g (i-1) ∧ k i = 1)).card
    ∃ C : ℕ, ∀ n : ℕ, 2 * B n ≤ n + C ∧ Y n ≤ B n + C ∧
      211 * n ≤ 1000 * Y n + C ∧
      1211 * n ≤ 2000 * B n + 1000 * X n + 1000 * Y n + C := by
  intro B X Y
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have small (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
      ((Icc 1 n).filter p).card ≤ n := by
    simpa using (card_filter_le (Icc 1 n) p)
  have hb (i) : B (i+1) = B i + (if ¬g (i+1) then 1 else 0) :=
    count_succ (fun j => ¬g j) i
  have hx (i) : X (i+1) = X i +
      (if g (i+1) ∧ g i ∧ k (i+1) = 1 then 1 else 0) := by
    simpa only [Nat.add_sub_cancel] using
      count_succ (fun j => g j ∧ g (j-1) ∧ k j = 1) i
  have hy (i) : Y (i+1) = Y i +
      (if g (i+1) ∧ ¬g i ∧ k (i+1) = 1 then 1 else 0) := by
    simpa only [Nat.add_sub_cancel] using
      count_succ (fun j => g j ∧ ¬g (j-1) ∧ k j = 1) i
  let c := 2*(N+2)
  have inv : ∀ n : ℕ, g n → 2 * B n ≤ n + c ∧ Y n ≤ B n + c ∧
      n ≤ q n + Y n + c ∧ 2*n ≤ q n + 2 * B n + X n + Y n + c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : n < N + 2
      · have hb' : B n ≤ n := small _ n
        have hy' : Y n ≤ n := small _ n
        dsimp [c]
        omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨hk, _, hd⟩ := (hN (i+1) (by omega)).2 hn
      simp only [Nat.add_sub_cancel] at hd
      by_cases hi : g i
      · have hprev := ih i (by omega) hi
        rw [if_pos hi] at hd
        rw [hd, hb, hx, hy]
        simp only [hn, hi, not_true, false_and, true_and, if_false]
        simp only [Nat.succ_eq_add_one] at hk ⊢
        split <;> omega
      · rw [if_neg hi] at hd
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [show j+1+1-2 = j by omega] at hd
        have hprev := ih j (by omega) hd.1
        rw [hd.2, hb, hx, hy, hb, hx, hy]
        simp only [hn, hi, not_true, not_false_eq_true, and_false, false_and,
          true_and, if_false, if_true]
        simp only [Nat.succ_eq_add_one] at hk ⊢
        split <;> omega
  refine ⟨3000 * (c+1), ?_⟩
  intro n
  by_cases he : n < N + 2
  · have hb' : B n ≤ n := small _ n
    have hy' : Y n ≤ n := small _ n
    dsimp [c]
    omega
  by_cases hn : g n
  · have hq := ((hN n (by omega)).2 hn).2.1
    have := inv n hn
    omega
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi : g i := by simpa using (hN (i+1) (by omega)).1.resolve_left hn
    have hq := ((hN i (by omega)).2 hi).2.1
    have := inv i hi
    rw [hb, hx, hy]
    simp only [hn, not_false_eq_true, false_and, if_false, if_true]
    omega

/-- Pack the missed values through 19m, their images, and the images of
the two unit-jump types through 12m and 10m into the same interval.
These four sets are disjoint. The window widths allow a strict margin. -/
theorem pack (g p r : ℕ → Prop) [DecidablePred g] [DecidablePred p]
    [DecidablePred r] (a : ℕ → ℕ)
    (ha : IsA243700 a)
    (hg : ∀ i, 1 ≤ i → g (a i)) (hp : ∀ i, p i → g i)
    (hr : ∀ i, r i → g i ∧ ¬p i)
    (h : ∀ᶠ i : ℕ in atTop, (¬g i → 19000 * a i ≤ 19001 * i) ∧
        (p i → 12 * a i ≤ 19 * i) ∧ (r i → 10 * a i ≤ 19 * i)) :
    ∃ C : ℕ, ∀ m : ℕ,
      2000 * ((Icc 1 (19*m)).filter (fun i => ¬g i)).card +
      1000 * ((Icc 1 (12*m)).filter p).card +
      1000 * ((Icc 1 (10*m)).filter r).card ≤ 19001 * m + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let c := ∑ i ∈ Icc 1 N, a i
  refine ⟨1000 * c, ?_⟩
  intro m
  let A := (Icc 1 (19*m)).filter (fun i => ¬g i)
  let D := (Icc 1 (12*m)).filter p
  let E := (Icc 1 (10*m)).filter r
  let T := 19001 * m / 1000 + c
  have am (i) : i ∈ A ↔ (1 ≤ i ∧ i ≤ 19*m) ∧ ¬g i := by simp [A]
  have dm (i) : i ∈ D ↔ (1 ≤ i ∧ i ≤ 12*m) ∧ p i := by simp [D]
  have em (i) : i ∈ E ↔ (1 ≤ i ∧ i ≤ 10*m) ∧ r i := by simp [E]
  have dis : Disjoint A D := by
    rw [disjoint_left]
    intro i hi hi'
    exact ((am i).mp hi).2 (hp i ((dm i).mp hi').2)
  have dis₂ : Disjoint (A ∪ D) E := by
    rw [disjoint_left]
    intro i hi hi'
    have hri := hr i ((em i).mp hi').2
    rw [mem_union, am, dm] at hi
    exact hi.elim (fun h => h.2 hri.1) (fun h => hri.2 h.2)
  have pos (i) (hi : i ∈ A ∪ D ∪ E) : 1 ≤ i := by
    rw [mem_union, mem_union, am, dm, em] at hi
    rcases hi with (ht | ht) | ht <;> exact ht.1.1
  have inj : Set.InjOn a (↑(A ∪ D ∪ E) : Set ℕ) :=
    fun i hi j hj eq => ha.1.2.2.2.1 i j (pos i hi) (pos j hj) eq
  have dis' : Disjoint A ((A ∪ D ∪ E).image a) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi'
    exact ((am _).mp hi).2 (hg j (pos j hj))
  have sub : A ∪ ((A ∪ D ∪ E).image a) ⊆ Icc 1 T := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have ia := (am i).mp hi
      exact mem_Icc.mpr ⟨ia.1.1, by dsimp [T]; omega⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := pos j hj
    refine mem_Icc.mpr ⟨ha.1.2.2.1 j hj', ?_⟩
    by_cases hjN : j ≤ N
    · have he : a j ≤ c := single_le_sum (fun i _ => Nat.zero_le (a i))
        (mem_Icc.mpr ⟨hj', hjN⟩)
      exact he.trans (Nat.le_add_left _ _)
    obtain ⟨hu,hv,hw⟩ := hN j (by omega)
    rw [mem_union, mem_union, am, dm, em] at hj
    dsimp [T]
    rcases hj with (hh | hh) | hh
    · have := hu hh.2
      omega
    · have := hv hh.2
      omega
    · have := hw hh.2
      omega
  have ht := card_le_card sub
  rw [card_union_of_disjoint dis', card_image_of_injOn inj,
      card_union_of_disjoint dis₂, card_union_of_disjoint dis] at ht
  have ht' : A.card + (A.card + D.card + E.card) ≤ T := by simpa using ht
  change 2000 * A.card + 1000 * D.card + 1000 * E.card ≤ 19001 * m + 1000 * c
  dsimp [T] at ht'
  omega

/-- Keep the X count at the contracted scale. The loss from using the
12m column of the telescope is then paid for by X(10m) in the packing
bound, since 12² < 19·10. Dropping this term would weaken the estimate. -/
theorem two_scales (B X Y : ℕ → ℕ) (hx : Monotone X)
    (hstep : ∀ i j, i ≤ j → B j + i ≤ B i + j)
    (zero : B 0 = 0)
    (tel : ∃ C : ℕ, ∀ n : ℕ, 2 * B n ≤ n + C ∧ Y n ≤ B n + C ∧
      211 * n ≤ 1000 * Y n + C ∧
      1211 * n ≤ 2000 * B n + 1000 * X n + 1000 * Y n + C)
    (box : ∃ C : ℕ, ∀ m : ℕ,
      2000 * B (19*m) + 1000 * Y (12*m) + 1000 * X (10*m) ≤ 19001*m + C) :
    ∃ C : ℕ, ∀ n : ℕ,
      n ≤ 10 * X n + C ∧ 211 * n ≤ 1000 * Y n + C ∧
      211 * n ≤ 1000 * B n + C := by
  obtain ⟨A,ht⟩ := tel
  obtain ⟨D,hp⟩ := box
  let N := 40000 + A + D
  let E := 40000 * N
  have upper (n : ℕ) : 2000 * B n ≤
      639 * n + 1000 * X (12 * (n / 19)) + E := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let m := n / 19
      have hl : 19*m ≤ n := by dsimp [m]; omega
      have hu : n < 19*m+19 := by dsimp [m]; omega
      by_cases hb : m < N
      · have hc := hstep 0 n (by omega)
        dsimp [E]
        omega
      have hm : 0 < m := by dsimp [N] at hb; omega
      have i := ih (12*m) (by omega)
      have j := hx (show 12 * (12*m / 19) ≤ 10*m by omega)
      have k := hstep (19*m) n hl
      have b := hp m
      have t := (ht (12*m)).2.2.2
      change 2000 * B n ≤ 639 * n + 1000 * X (12*m) + E
      dsimp [N] at hb
      omega
  refine ⟨3 * E + 2002 * A, ?_⟩
  intro n
  obtain ⟨_,h₁,h₂,h₃⟩ := ht n
  have hu := upper n
  have hle := hx (show 12 * (n/19) ≤ n by omega)
  omega

/-- Under just the quadratic mean hypothesis, the two unit jumps
have lower densities at least 1/10 and 211/1000. So do misses for
the latter bound. All constants here are one-sided. -/
theorem linear_counts (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    let g (n : ℕ) := n ∣ ∑ i ∈ Icc 1 n, a i
    let k (n : ℕ) := a n / n
    let B (n : ℕ) := ((Icc 1 n).filter (fun i => ¬g i)).card
    let X (n : ℕ) := ((Icc 1 n).filter (fun i => g i ∧ g (i-1) ∧ k i = 1)).card
    let Y (n : ℕ) := ((Icc 1 n).filter (fun i => g i ∧ ¬g (i-1) ∧ k i = 1)).card
    ∃ C : ℕ, ∀ n : ℕ, n ≤ 10 * X n + C ∧ 211 * n ≤ 1000 * Y n + C ∧
      211 * n ≤ 1000 * B n + C := by
  intro g k B X Y
  let S (n : ℕ) := ∑ i ∈ Icc 1 n, a i
  let q (n : ℕ) := S n / n
  let p (i : ℕ) := g i ∧ ¬g (i-1) ∧ k i = 1
  let r (i : ℕ) := g i ∧ g (i-1) ∧ k i = 1
  have hroot : Real.sqrt 3 < 1734 / 1000 := by
    have h₀ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hb := root_range
    nlinarith
  have bound : ∀ᶠ n : ℕ in atTop, g n → 1000 * q n ≤ 789 * n := by
    have hhi := (hm a ha).eventually_lt_const
      (show Real.sqrt 3 / 6 + 1 / 2 < 789 / 1000 by linarith)
    filter_upwards [hhi, eventually_gt_atTop (0:ℕ)] with n hh hn hg
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have he : (q n : ℝ) = (S n : ℝ) / n := Nat.cast_div_charZero hg
    change (S n : ℝ) / (n : ℝ)^2 < 789 / 1000 at hh
    rw [sq, ← div_div, ← he] at hh
    exact_mod_cast (show 1000 * (q n : ℝ) ≤ 789 * n by
      linarith [(div_lt_iff₀ hn').mp hh])
  have hs := split_step hm ha (1/1000) (by norm_num)
  apply two_scales B X Y (count_grows r) (count_increments (fun i => ¬g i))
    (by simp [B])
  · apply telescope g k q
    have hpair := (tendsto_add_atTop_nat 1).eventually (no_adjacent_of_mean hm a ha)
    filter_upwards [hs, bound, hpair] with n hh hq hp
    have hpair' : g n ∨ g (n-1) := by
      change g (n+1-1) ∨ g (n+1-2) at hp
      simpa only [Nat.add_sub_cancel, show n+1-2=n-1 by omega] using hp
    refine ⟨hpair', fun hg => ⟨(hh hg).1, hq hg, ?_⟩⟩
    have hu := (hh hg).2.2.2
    split
    · rename_i hv
      rw [if_pos hv] at hu
      exact hu.1
    · rename_i hv
      rw [if_neg hv] at hu
      exact ⟨hu.1,hu.2.1⟩
  · apply pack g p r a ha ha.1.2.2.2.2 (fun _ h => h.1)
      (fun _ h => ⟨h.1, fun t => t.2.1 h.2.1⟩)
    filter_upwards [hs, missed_diagonal hm ha (1 / 19000) (by norm_num),
      eventually_gt_atTop (0:ℕ)] with n hh hf hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      have hu := (div_lt_iff₀ hn').mp
        (show (a n : ℝ)/n < 19001 / 19000 by linarith [(abs_lt.mp (hf hb)).2])
      exact_mod_cast (show 19000 * (a n : ℝ) ≤ 19001 * n by linarith)
    · rintro ⟨hg,hb,hk⟩
      have hu := (hh hg).2.2.2
      rw [if_neg hb] at hu
      have hz := (abs_lt.mp hu.2.2).2
      change a n / n = 1 at hk
      rw [hk, Nat.cast_one] at hz
      have vv := (div_lt_iff₀ hn').mp (show (a n : ℝ)/n < 19 / 12 by linarith)
      exact_mod_cast (show 12 * (a n : ℝ) ≤ 19 * n by linarith)
    · rintro ⟨hg,hb,hk⟩
      have hu := (hh hg).2.2.2
      rw [if_pos hb] at hu
      have hz := (abs_lt.mp hu.2).2
      change a n / n = 1 at hk
      rw [hk, Nat.cast_one] at hz
      have vv := (div_lt_iff₀ hn').mp (show (a n : ℝ)/n < 19 / 10 by linarith)
      exact_mod_cast (show 10 * (a n : ℝ) ≤ 19 * n by linarith)

/-! ### From positive counts to a discrete description of the cluster set -/

theorem recurs_of_count (p : ℕ → Prop) [DecidablePred p]
    (h : ∃ C : ℕ, ∀ n : ℕ, n ≤ 1000 * ((Icc 1 n).filter p).card + C) :
    ∃ᶠ n : ℕ in atTop, p n := by
  obtain ⟨C,hC⟩ := h
  rw [frequently_atTop]
  intro N
  by_contra h
  let n := 1000 * N + C + 1
  have sub : (Icc 1 n).filter p ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨hj,hp⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Icc.mp hj).1, ?_⟩
    by_contra hn
    exact h ⟨i, by omega, hp⟩
  have hle : ((Icc 1 n).filter p).card ≤ N := by simpa using card_le_card sub
  have := hC n
  omega

theorem three_types (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    let g (n : ℕ) := n ∣ ∑ i ∈ Icc 1 n, a i
    (∃ᶠ n : ℕ in atTop, ¬g n) ∧
    (∃ᶠ n : ℕ in atTop, g n ∧ g (n-1) ∧ a n / n = 1) ∧
    (∃ᶠ n : ℕ in atTop, g n ∧ ¬g (n-1) ∧ a n / n = 1) := by
  intro g
  obtain ⟨C,hC⟩ := linear_counts hm ha
  refine ⟨recurs_of_count _ ⟨C, ?_⟩, recurs_of_count _ ⟨C, ?_⟩, recurs_of_count _ ⟨C, ?_⟩⟩
  · intro n
    exact (show n ≤ 211*n by omega).trans (hC n).2.2
  · intro n
    exact (hC n).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 10 ≤ 1000)) C)
  · intro n
    exact (show n ≤ 211*n by omega).trans (hC n).2.1

/-- A vanishing perturbation of a sequence with uniformly separated
values has precisely the infinitely repeated values as finite cluster
points. No compactness assumption on the approximating values. -/
theorem discrete_clusters {f s : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (sep : ∀ i j, |s i - s j| < δ → s i = s j)
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |f n - s n| < ε)
    (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |f n - x| < ε) ↔
      ∃ᶠ n : ℕ in atTop, s n = x := by
  constructor
  · intro h
    have hp : 0 < δ/4 := by positivity
    have hq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |s n - x| < ε := by
      intro ε hε
      have hh : 0 < ε / 2 := by positivity
      apply ((h _ hh).and_eventually (near _ hh)).mono
      intro n hn
      rw [abs_lt]
      constructor <;> linarith [abs_lt.mp hn.1, abs_lt.mp hn.2]
    obtain ⟨i,hi⟩ := (hq _ hp).exists
    have same : ∀ᶠ n : ℕ in atTop, |s n - x| < δ/4 → s n = s i := by
      filter_upwards with n hn
      apply sep
      rw [abs_lt]
      constructor <;> linarith [abs_lt.mp hn, abs_lt.mp hi]
    have hi' : s i = x := by
      by_contra hix
      have hh := lt_min hp (abs_pos.mpr (sub_ne_zero.mpr hix))
      obtain ⟨j,hj,he⟩ := ((hq _ hh).and_eventually same).exists
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hj
      rw [he h₁] at h₂
      exact lt_irrefl _ h₂
    exact ((hq _ hp).and_eventually same).mono fun _ hn => (hn.2 hn.1).trans hi'
  · intro h ε hε
    exact (h.and_eventually (near _ hε)).mono fun n hn => hn.1 ▸ hn.2

theorem offsets_apart (b d : Bool) (t u : ℕ) :
    let value (v : Bool) (k : ℕ) : ℝ :=
      (k : ℝ) + 1 + (if v then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3)
    |value b t - value d u| < 1 / 10 → b = d ∧ t = u := by
  intro value h
  have hb := root_range
  have band (v : Bool) : 1 / 2 <
        (if v then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3) ∧
      (if v then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3) < 4 / 5 := by
    cases v <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith
  have hx := abs_lt.mp h
  dsimp [value] at hx
  have ht : t = u := by
    rcases lt_trichotomy t u with hh | hh | hh
    · have : (t : ℝ) + 1 ≤ u := by exact_mod_cast (show t + 1 ≤ u by omega)
      linarith [band b, band d]
    · exact hh
    · have : (u : ℝ) + 1 ≤ t := by exact_mod_cast (show u + 1 ≤ t by omega)
      linarith [band b, band d]
  refine ⟨?_,ht⟩
  subst u
  cases b <;> cases d <;> first | rfl | (simp at hx; linarith)

/-- Replace a separated sequence of approximants by the labels that
produced them. This works for any alphabet, including infinite ones. -/
theorem label_criterion {α : Type} (code : ℕ → α) (v : α → ℝ) (f : ℕ → ℝ)
    (sep : ∀ u w, |v u - v w| < 1 / 10 → u = w)
    (near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |f n - v (code n)| < ε)
    (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |f n - x| < ε) ↔
      ∃ u, x = v u ∧ ∃ᶠ n : ℕ in atTop, code n = u := by
  rw [discrete_clusters (s := fun n => v (code n)) (δ := 1/10)
    (by norm_num) (fun i j h => congrArg v (sep _ _ h)) near x]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h.exists
    refine ⟨code i, hi.symm, h.mono ?_⟩
    intro j hj
    apply sep
    rw [hj,hi]
    norm_num
  · rintro ⟨u, rfl, h⟩
    exact h.mono (fun _ hh => congrArg v hh)

theorem cluster_profile (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    let g (n : ℕ) := n ∣ ∑ i ∈ Icc 1 n, a i
    let v (b : Bool) (t : ℕ) : ℝ :=
      (t : ℝ) + 1 + (if b then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3)
    ∀ x : ℝ, (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |(a n : ℝ) / n - x| < ε) ↔
      x = 1 ∨ ∃ (b : Bool) (t : ℕ), x = v b t ∧
        ∃ᶠ n : ℕ in atTop, g n ∧ (g (n-1) ↔ b = true) ∧ a n / n = t + 1 := by
  intro g v x
  let code (n : ℕ) : Option (Bool × ℕ) :=
    if g n then some (decide (g (n-1)), a n / n - 1) else none
  let read : Option (Bool × ℕ) → ℝ := fun o => (o.map (fun z => v z.1 z.2)).getD 1
  have lower (b : Bool) (t : ℕ) : 3 / 2 < v b t := by
    have hs := root_range
    have ht : 0 ≤ (t : ℝ) := by positivity
    dsimp [v]
    split <;> linarith
  have sep : ∀ u w, |read u - read w| < 1 / 10 → u = w := by
    rintro (_ | ⟨b,t⟩) (_ | ⟨d,u⟩) h
    · rfl
    · change |1 - v d u| < _ at h
      linarith [lower d u, (abs_lt.mp h).1]
    · change |v b t - 1| < _ at h
      linarith [lower b t, (abs_lt.mp h).2]
    · obtain ⟨rfl,rfl⟩ := offsets_apart b d t u h
      rfl
  have near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |(a n : ℝ)/n - read (code n)| < ε := by
    intro ε hε
    filter_upwards [split_step hm ha ε hε, missed_diagonal hm ha ε hε] with n hs hb
    by_cases hn : g n
    · have hk := (hs hn).1
      have he := (hs hn).2.2.2
      simp only [code, if_pos hn]
      change |(a n : ℝ)/n - v (decide (g (n-1))) (a n / n - 1)| < ε
      have ht : ((a n / n - 1 : ℕ) : ℝ) + 1 = ((a n / n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      dsimp [v]
      rw [ht]
      by_cases hp : g (n-1)
      · rw [if_pos hp] at he
        rw [if_pos (decide_eq_true hp)]
        exact he.2
      · rw [if_neg hp] at he
        rw [if_neg (fun e => hp (of_decide_eq_true e))]
        exact he.2.2
    · simp only [code, if_neg hn]
      exact hb hn
  rw [label_criterion code read (fun n => (a n : ℝ)/n) sep near x]
  have decode (n : ℕ) (h : g n → 1 ≤ a n / n) (b : Bool) (t : ℕ) :
      code n = some (b,t) ↔ g n ∧ (g (n-1) ↔ b = true) ∧ a n / n = t + 1 := by
    by_cases hn : g n
    · have hu := h hn
      have iff : a n / n - 1 = t ↔ a n / n = t + 1 := by omega
      cases b <;> simp [code,hn,iff]
    · simp [code,hn]
  have hk : ∀ᶠ n : ℕ in atTop, g n → 1 ≤ a n / n :=
    (split_step hm ha 1 (by norm_num)).mono fun _ hh hn => (hh hn).1
  constructor
  · rintro ⟨_ | ⟨b,t⟩, he, hf⟩
    · exact Or.inl he
    · exact Or.inr ⟨b,t,he,(hf.and_eventually hk).mono fun n h =>
        (decode n h.2 b t).mp h.1⟩
  · rintro (rfl | ⟨b,t,he,hf⟩)
    · exact ⟨none, rfl, (three_types hm ha).1.mono fun n h => if_neg h⟩
    · exact ⟨some (b,t), he, (hf.and_eventually hk).mono fun n h =>
        (decode n h.2 b t).mpr h.1⟩

/-- The recurrence test only sees earlier values. In particular, no
access to the output being predicted is needed. -/
theorem past_only (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    let S (i : ℕ) := ∑ k ∈ Icc 1 i, a k
    let seen (n x : ℕ) := ∃ i ∈ Ico 1 n, a i = x
    let r (n : ℕ) := n - S (n-1) % n
    let blocked (n : ℕ) (b : Bool) (t : ℕ) :=
      seen n n ∧ (n-1 ∣ S (n-1) ↔ b = true) ∧
      (∀ j < t, seen n (r n + n * (j+1))) ∧ ¬seen n (r n + n * (t+1))
    ∀ (b : Bool) (t : ℕ), (∃ᶠ n : ℕ in atTop, blocked n b t) ↔
      (∃ᶠ n : ℕ in atTop, n ∣ S n ∧ (n-1 ∣ S (n-1) ↔ b = true) ∧ a n / n = t + 1) := by
  intro S seen r blocked b t
  have eqv : ∀ᶠ n : ℕ in atTop, blocked n b t ↔
      n ∣ S n ∧ (n-1 ∣ S (n-1) ↔ b = true) ∧ a n / n = t + 1 := by
    filter_upwards [split_step hm ha 1 (by norm_num), forced_iff hm ha,
      eventually_ge_atTop (2:ℕ)] with n hs hf hn
    constructor
    · rintro ⟨hseen,hprev,hocc⟩
      have hg := hf.mp hseen
      exact ⟨hg,hprev,(first_hole ha hn hg (hs hg).1 (hs hg).2.2.1 t).mpr hocc⟩
    · rintro ⟨hg,hprev,ht⟩
      exact ⟨hf.mpr hg,hprev,(first_hole ha hn hg (hs hg).1 (hs hg).2.2.1 t).mp ht⟩
  exact ⟨fun h => (h.and_eventually eqv).mono fun _ hj => hj.2.mp hj.1,
    fun h => (h.and_eventually eqv).mono fun _ hj => hj.2.mpr hj.1⟩

theorem six_iff :
    let v (b : Bool) (t : ℕ) : ℝ :=
      (t : ℝ) + 1 + (if b then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3)
    ∀ x : ℝ, x ∈ sixSlopes ↔ x = 1 ∨
      ∃ (b : Bool) (t : ℕ), x = v b t ∧ t ≤ (if b then 1 else 2) := by
  intro v x
  simp only [sixSlopes, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨false,0,by norm_num [v]; ring,by decide⟩
    · exact Or.inr ⟨true,0,by norm_num [v]; ring,by decide⟩
    · exact Or.inr ⟨false,1,by norm_num [v]; ring,by decide⟩
    · exact Or.inr ⟨true,1,by norm_num [v]; ring,by decide⟩
    · exact Or.inr ⟨false,2,by norm_num [v]; ring,by decide⟩
  · rintro (rfl | ⟨b,t,rfl,h⟩)
    · exact Or.inl rfl
    cases b <;> norm_num at h <;> interval_cases t
    · exact Or.inr (Or.inl (by norm_num [v]; ring))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [v]; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num [v]; ring)))))
    · exact Or.inr (Or.inr (Or.inl (by norm_num [v]; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [v]; ring)))))

/-- The lowest three slopes are already forced by H1. -/
theorem low_slopes (hm : H1) {a : ℕ → ℕ} (ha : IsA243700 a) :
    ∀ x ∈ ({1, Real.sqrt 3 / 3 + 1, Real.sqrt 3 / 6 + 3 / 2} : Set ℝ),
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |(a n : ℝ)/n - x| < ε := by
  intro x hx
  rw [cluster_profile hm ha x]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ⟨false, 0, by norm_num; ring, ?_⟩
    exact (three_types hm ha).2.2.mono fun n h => ⟨h.1, by simp [h.2.1], h.2.2⟩
  · refine Or.inr ⟨true, 0, by norm_num; ring, ?_⟩
    exact (three_types hm ha).2.1.mono fun n h => ⟨h.1, by simp [h.2.1], h.2.2⟩

/-- Recurrence at the three positive obstruction counts. The event uses
only entries with indices strictly smaller than n. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
    let S (i : ℕ) := ∑ k ∈ Icc 1 i, a k
    let seen (n x : ℕ) := ∃ i ∈ Ico 1 n, a i = x
    let r (n : ℕ) := n - S (n-1) % n
    let blocked (n : ℕ) (b : Bool) (t : ℕ) :=
      seen n n ∧ (n-1 ∣ S (n-1) ↔ b = true) ∧
      (∀ j < t, seen n (r n + n * (j+1))) ∧ ¬seen n (r n + n * (t+1))
    ∀ (b : Bool) (t : ℕ), 0 < t → t ≤ (if b then 1 else 2) →
      ∃ᶠ n : ℕ in atTop, blocked n b t

/-- Each *fixed* larger obstruction count of the indicated type occurs
only finitely often. No uniform last exception is required. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
    let S (i : ℕ) := ∑ k ∈ Icc 1 i, a k
    let seen (n x : ℕ) := ∃ i ∈ Ico 1 n, a i = x
    let r (n : ℕ) := n - S (n-1) % n
    let blocked (n : ℕ) (b : Bool) (t : ℕ) :=
      seen n n ∧ (n-1 ∣ S (n-1) ↔ b = true) ∧
      (∀ j < t, seen n (r n + n * (j+1))) ∧ ¬seen n (r n + n * (t+1))
    ∀ (b : Bool) (t : ℕ), (if b then 1 else 2) < t →
      ∀ᶠ n : ℕ in atTop, ¬blocked n b t

/-- Under H1 the two remaining tests are also *necessary*. The first
asks for three specific patterns to recur. The second excludes recurrence
of any one higher pattern, leaving open the possibility of a divergent
subsequence. -/
theorem exact_criterion (hm : H1) :
    (∀ a : ℕ → ℕ, IsA243700 a → ∀ x : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, |(a n : ℝ) / (n : ℝ) - x| < ε) ↔ x ∈ sixSlopes) ↔ H2 ∧ H3 := by
  constructor
  · intro h
    have crit (a : ℕ → ℕ) (ha : IsA243700 a) (b : Bool) (t : ℕ) :
        let g (i : ℕ) := i ∣ ∑ j ∈ Icc 1 i, a j
        (∃ᶠ n : ℕ in atTop, g n ∧ (g (n-1) ↔ b = true) ∧ a n / n = t + 1) ↔
          t ≤ (if b then 1 else 2) := by
      intro g
      let v (d : Bool) (u : ℕ) : ℝ :=
        (u : ℝ) + 1 + (if d then Real.sqrt 3 / 6 + 1 / 2 else Real.sqrt 3 / 3)
      have hlo : v b t ≠ 1 := by
        have hs := root_range
        have ht : 0 ≤ (t : ℝ) := by positivity
        dsimp [v]
        split <;> linarith
      have hinj (d : Bool) (u : ℕ) (he : v b t = v d u) : b = d ∧ t = u := by
        apply offsets_apart
        change |v b t - v d u| < (1:ℝ)/10
        rw [he]
        norm_num
      have iff := h a ha (v b t)
      rw [cluster_profile hm ha, six_iff] at iff
      constructor
      · intro hf
        rcases iff.mp (Or.inr ⟨b,t,rfl,hf⟩) with he | ⟨d,u,he,hu⟩
        · exact (hlo he).elim
        obtain ⟨rfl,rfl⟩ := hinj d u he
        exact hu
      · intro ht
        rcases iff.mpr (Or.inr ⟨b,t,rfl,ht⟩) with he | ⟨d,u,he,hf⟩
        · exact (hlo he).elim
        obtain ⟨rfl,rfl⟩ := hinj d u he
        exact hf
    constructor
    · intro a ha S seen r blocked b t _ ht
      exact (past_only hm ha b t).mpr ((crit a ha b t).mpr ht)
    · intro a ha S seen r blocked b t ht
      by_contra hf
      have he : ∃ᶠ n : ℕ in atTop, blocked n b t := hf
      exact ht.not_ge ((crit a ha b t).mp ((past_only hm ha b t).mp he))
  · rintro ⟨h₂,h₃⟩ a ha x
    rw [cluster_profile hm ha, six_iff]
    refine or_congr Iff.rfl ?_
    refine exists_congr fun b => exists_congr fun t => and_congr Iff.rfl ?_
    rw [← past_only hm ha b t]
    constructor
    · intro hf
      by_contra! hn
      exact hf (h₃ a ha b t hn)
    · intro hle
      by_cases ht : t = 0
      · subst t
        rw [past_only hm ha]
        cases b
        · exact (three_types hm ha).2.2.mono fun n h => ⟨h.1, by simp [h.2.1], h.2.2⟩
        · exact (three_types hm ha).2.1.mono fun n h => ⟨h.1, by simp [h.2.1], h.2.2⟩
      · exact h₂ a ha b t (by omega) hle

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a243700_c2.main := by
  intro h₁ h₂ h₃
  exact (exact_criterion h₁).mpr ⟨h₂,h₃⟩

end OMA.R_oeis_a243700_c2_R1

