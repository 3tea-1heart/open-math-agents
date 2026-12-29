import OMAReductions.R_g_ip_proximity_delta_minus_1_R1_H2_R1

-- Proof of g-ip-proximity-delta-minus-1.R1.H2.R1.H1 (two-row sharp IP proximity bound Delta - 1)
-- Follows the 1-row-to-2-row lifting framework of S. Kuhlmann and L. Xu (2026) via Sissokho's
-- cyclic pigeonhole bound H * K <= P and unimodular row reduction on a target column.

namespace IPProximityTwoRows

open OMA.S_g_ip_proximity_delta_minus_1

/-! ### Hoisted Definitions -/

private def prefSum (L : List ℕ) (r : ℕ) : ℕ :=
  (L.take r).sum

private noncomputable def listOfCounts {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℕ) : List (Fin n) :=
  (S.toList).flatMap fun i => List.replicate (u i) i

private def countOn {α : Type*} [DecidableEq α] (L : List α)
    (I : Finset (Fin L.length)) (x : α) : ℕ :=
  (I.filter fun idx => L[idx.val]'(idx.isLt) = x).card

private def cRow {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (a0 a1 : ℤ) (i : Fin n) : ℤ :=
  a0 * A 1 i - a1 * A 0 i

private def tCol {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (p q : ℤ) (i : Fin n) : ℤ :=
  p * A 0 i + q * A 1 i

private def tInt {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (p q : ℤ) (j0 : Fin n)
    (y : Fin n → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.erase j0, tCol A p q i * y i

private def tReal {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (p q : ℤ) (j0 : Fin n)
    (y : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j0, (tCol A p q i : ℝ) * y i

/-! ### Part 1: Sissokho-Lambert Cyclic Pigeonhole Bound (`H * K <= P`) -/

private lemma prefSum_zero (L : List ℕ) : prefSum L 0 = 0 := by
  simp [prefSum]

private lemma prefSum_length (L : List ℕ) : prefSum L L.length = L.sum := by
  simp [prefSum]

private lemma prefSum_eq_finset_sum (L : List ℕ) (r : ℕ) (hr : r ≤ L.length) :
    prefSum L r = ∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r),
      L[i.val]'(i.isLt) := by
  induction r with
  | zero =>
    simp [prefSum]
  | succ k ih =>
    have hk : k < L.length := Nat.lt_of_succ_le hr
    have htake : L.take (k + 1) = L.take k ++ [L[k]'hk] := List.take_succ_eq_append_getElem hk
    have hpref : prefSum L (k + 1) = prefSum L k + L[k]'hk := by
      simp only [prefSum, htake, List.sum_append, List.sum_singleton]
    rw [hpref, ih (Nat.le_of_succ_le hr)]
    let fk : Fin L.length := ⟨k, hk⟩
    have hset : (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < k + 1) =
        insert fk ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < k)) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fk, Fin.ext_iff]
      omega
    have hnotmem : fk ∉ (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < k) := by
      simp [fk]
    rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma prefSum_strict_mono (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x)
    {r1 r2 : ℕ} (h12 : r1 < r2) (h2 : r2 ≤ L.length) :
    prefSum L r1 < prefSum L r2 := by
  rw [prefSum_eq_finset_sum L r1 (le_trans (le_of_lt h12) h2),
      prefSum_eq_finset_sum L r2 h2]
  have hsub : (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1) ⊆
      (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r2) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    omega
  let fr1 : Fin L.length := ⟨r1, lt_of_lt_of_le h12 h2⟩
  have hmem2 : fr1 ∈ (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r2) := by
    simp [fr1, h12]
  have hnot1 : fr1 ∉ (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1) := by
    simp [fr1]
  have hpos_r1 : 0 < L[fr1.val]'(fr1.isLt) := hpos _ (List.getElem_mem _)
  have hdiff := Finset.sum_sdiff hsub (f := fun i : Fin L.length => L[i.val]'(i.isLt))
  have hmem_sdiff : fr1 ∈
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r2)) \
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1)) :=
    Finset.mem_sdiff.mpr ⟨hmem2, hnot1⟩
  have hle_sdiff : L[fr1.val]'(fr1.isLt) ≤
      ∑ i ∈ ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r2)) \
        ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1)),
        L[i.val]'(i.isLt) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_sdiff
  omega

private lemma interval_sum_eq_sub (L : List ℕ) {r1 r2 : ℕ} (h12 : r1 ≤ r2) (h2 : r2 ≤ L.length) :
    (∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun idx => r1 ≤ idx.val ∧ idx.val < r2),
      L[i.val]'(i.isLt)) = prefSum L r2 - prefSum L r1 := by
  have h1 := prefSum_eq_finset_sum L r1 (le_trans h12 h2)
  have h2s := prefSum_eq_finset_sum L r2 h2
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1))
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => r1 ≤ idx.val ∧ idx.val < r2)) := by
    rw [Finset.disjoint_filter]
    intro idx _ hA hB
    omega
  have hunion :
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1)) ∪
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => r1 ≤ idx.val ∧ idx.val < r2)) =
      (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r2) := by
    ext idx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hadd := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val]'(i.isLt))
  rw [hunion] at hadd
  omega

private lemma cyclic_comp_sum_eq_sub (L : List ℕ) {r1 r2 : ℕ} (h12 : r1 ≤ r2) (h2 : r2 ≤ L.length) :
    (∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1 ∨ r2 ≤ idx.val),
      L[i.val]'(i.isLt)) = L.sum - (prefSum L r2 - prefSum L r1) := by
  have htot : ∑ i : Fin L.length, L[i.val]'(i.isLt) = L.sum := by
    have h := prefSum_eq_finset_sum L L.length le_rfl
    rw [prefSum_length] at h
    rw [h]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext idx
    simp
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => r1 ≤ idx.val ∧ idx.val < r2))
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1 ∨ r2 ≤ idx.val)) := by
    rw [Finset.disjoint_filter]
    intro idx _ hA hB
    omega
  have hunion :
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => r1 ≤ idx.val ∧ idx.val < r2)) ∪
      ((Finset.univ : Finset (Fin L.length)).filter (fun idx => idx.val < r1 ∨ r2 ≤ idx.val)) =
      Finset.univ := by
    ext idx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hadd := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val]'(i.isLt))
  rw [hunion, htot, interval_sum_eq_sub L h12 h2] at hadd
  omega

private lemma sissokho_multiset_prod_le (L1 L2 : List ℕ)
    (h1 : ∀ x ∈ L1, 0 < x) (h2 : ∀ x ∈ L2, 0 < x)
    (hsum : L1.sum = L2.sum) (hP : 0 < L1.sum)
    (hmin : ∀ (I1 : Finset (Fin L1.length)) (I2 : Finset (Fin L2.length)),
      I1.Nonempty → I1 ≠ Finset.univ →
      (∑ i ∈ I1, L1[i.val]'(i.isLt)) ≠ (∑ j ∈ I2, L2[j.val]'(j.isLt))) :
    L1.length * L2.length ≤ L1.sum := by
  let P := L1.sum
  have hP2 : L2.sum = P := hsum.symm
  have hA_lt : ∀ r : Fin L1.length, prefSum L1 r.val < P := by
    intro r
    have h := prefSum_strict_mono L1 h1 r.isLt le_rfl
    rwa [prefSum_length] at h
  have hB_lt : ∀ s : Fin L2.length, prefSum L2 s.val < P := by
    intro s
    have h := prefSum_strict_mono L2 h2 s.isLt le_rfl
    rwa [prefSum_length, hP2] at h
  let f : Fin L1.length × Fin L2.length → Fin P := fun p =>
    ⟨(prefSum L1 p.1.val + P - prefSum L2 p.2.val) % P, Nat.mod_lt _ hP⟩
  have hstep : ∀ (r1 r2 : Fin L1.length) (s1 s2 : Fin L2.length),
      r1.val < r2.val → f (r1, s1) = f (r2, s2) → False := by
    intro r1 r2 s1 s2 hrlt hfeq
    have hmod : (prefSum L1 r1.val + P - prefSum L2 s1.val) % P =
        (prefSum L1 r2.val + P - prefSum L2 s2.val) % P := congrArg Fin.val hfeq
    have hAr1 : prefSum L1 r1.val < P := hA_lt r1
    have hAr2 : prefSum L1 r2.val < P := hA_lt r2
    have hBs1 : prefSum L2 s1.val < P := hB_lt s1
    have hBs2 : prefSum L2 s2.val < P := hB_lt s2
    have hA_lt12 : prefSum L1 r1.val < prefSum L1 r2.val :=
      prefSum_strict_mono L1 h1 hrlt (le_of_lt r2.isLt)
    let I1 : Finset (Fin L1.length) :=
      Finset.univ.filter (fun idx => r1.val ≤ idx.val ∧ idx.val < r2.val)
    have hI1_ne : I1.Nonempty := ⟨r1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hrlt⟩⟩
    have hI1_prop : I1 ≠ Finset.univ := by
      intro huniv
      have hmem : r2 ∈ I1 := by rw [huniv]; exact Finset.mem_univ r2
      simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    have hI1_sum : ∑ i ∈ I1, L1[i.val]'(i.isLt) = prefSum L1 r2.val - prefSum L1 r1.val :=
      interval_sum_eq_sub L1 (le_of_lt hrlt) (le_of_lt r2.isLt)
    rcases lt_trichotomy s1.val s2.val with hslt | hseq | hsgt
    · have hB_lt12 : prefSum L2 s1.val < prefSum L2 s2.val :=
        prefSum_strict_mono L2 h2 hslt (le_of_lt s2.isLt)
      let I2 : Finset (Fin L2.length) :=
        Finset.univ.filter (fun idx => s1.val ≤ idx.val ∧ idx.val < s2.val)
      have hI2_sum : ∑ j ∈ I2, L2[j.val]'(j.isLt) = prefSum L2 s2.val - prefSum L2 s1.val :=
        interval_sum_eq_sub L2 (le_of_lt hslt) (le_of_lt s2.isLt)
      have heq_sub : prefSum L1 r2.val - prefSum L1 r1.val = prefSum L2 s2.val - prefSum L2 s1.val := by
        have h1z : ((prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val) % P =
            ((prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val) % P := by
          have hm : (((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ)) % (P : ℤ) =
              (((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ)) % (P : ℤ) := by
            exact_mod_cast hmod
          have he1 : ((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ) =
              (prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val := by omega
          have he2 : ((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ) =
              (prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val := by omega
          rwa [he1, he2] at hm
        have hdvd : (P : ℤ) ∣
            ((prefSum L1 r2.val : ℤ) - prefSum L1 r1.val) -
            ((prefSum L2 s2.val : ℤ) - prefSum L2 s1.val) := by
          have h := Int.ModEq.dvd h1z
          convert h using 1
          ring
        obtain ⟨k, hk⟩ := hdvd
        have hdiff_lt : |(prefSum L1 r2.val : ℤ) - prefSum L1 r1.val -
            ((prefSum L2 s2.val : ℤ) - prefSum L2 s1.val)| < P := by
          rw [abs_lt]; omega
        have hk0 : k = 0 := by
          by_contra hkne
          have : (P : ℤ) ≤ |(P : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hP : (0 : ℤ) < P)]
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            nlinarith
          rw [← hk] at this
          omega
        rw [hk0, mul_zero] at hk
        omega
      exact hmin I1 I2 hI1_ne hI1_prop (by rw [hI1_sum, hI2_sum, heq_sub])
    · have hBeq : prefSum L2 s1.val = prefSum L2 s2.val := congrArg (prefSum L2) hseq
      have h1z : ((prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val) % P =
          ((prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val) % P := by
        have hm : (((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ)) % (P : ℤ) =
            (((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ)) % (P : ℤ) := by
          exact_mod_cast hmod
        have he1 : ((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ) =
            (prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val := by omega
        have he2 : ((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ) =
            (prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val := by omega
        rwa [he1, he2] at hm
      have hdvd : (P : ℤ) ∣ (prefSum L1 r2.val : ℤ) - prefSum L1 r1.val := by
        have h := Int.ModEq.dvd h1z
        rw [hBeq] at h
        convert h using 1
        ring
      obtain ⟨k, hk⟩ := hdvd
      have hpos_d : 0 < (prefSum L1 r2.val : ℤ) - prefSum L1 r1.val := by omega
      have hlt_d : (prefSum L1 r2.val : ℤ) - prefSum L1 r1.val < P := by omega
      have hk_pos : 0 < k := by nlinarith
      nlinarith
    · have hB_lt21 : prefSum L2 s2.val < prefSum L2 s1.val :=
        prefSum_strict_mono L2 h2 hsgt (le_of_lt s1.isLt)
      let I2 : Finset (Fin L2.length) :=
        Finset.univ.filter (fun idx => idx.val < s2.val ∨ s1.val ≤ idx.val)
      have hI2_sum : ∑ j ∈ I2, L2[j.val]'(j.isLt) = P - (prefSum L2 s1.val - prefSum L2 s2.val) := by
        rw [cyclic_comp_sum_eq_sub L2 (le_of_lt hsgt) (le_of_lt s1.isLt), hP2]
      have heq_sub : prefSum L1 r2.val - prefSum L1 r1.val =
          P - (prefSum L2 s1.val - prefSum L2 s2.val) := by
        have h1z : ((prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val) % P =
            ((prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val) % P := by
          have hm : (((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ)) % (P : ℤ) =
              (((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ)) % (P : ℤ) := by
            exact_mod_cast hmod
          have he1 : ((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ) =
              (prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val := by omega
          have he2 : ((prefSum L1 r2.val + P - prefSum L2 s2.val : ℕ) : ℤ) =
              (prefSum L1 r2.val : ℤ) + P - prefSum L2 s2.val := by omega
          rwa [he1, he2] at hm
        have hdvd : (P : ℤ) ∣
            ((prefSum L1 r2.val : ℤ) - prefSum L1 r1.val) +
            ((prefSum L2 s1.val : ℤ) - prefSum L2 s2.val) := by
          have h := Int.ModEq.dvd h1z
          convert h using 1
          ring
        obtain ⟨k, hk⟩ := hdvd
        have hpos_s : 0 < ((prefSum L1 r2.val : ℤ) - prefSum L1 r1.val) +
            ((prefSum L2 s1.val : ℤ) - prefSum L2 s2.val) := by omega
        have hlt_2P : ((prefSum L1 r2.val : ℤ) - prefSum L1 r1.val) +
            ((prefSum L2 s1.val : ℤ) - prefSum L2 s2.val) < 2 * (P : ℤ) := by omega
        have hk1 : k = 1 := by
          have : 0 < k := by nlinarith
          have : k < 2 := by nlinarith
          omega
        rw [hk1, mul_one] at hk
        omega
      exact hmin I1 I2 hI1_ne hI1_prop (by rw [hI1_sum, hI2_sum, heq_sub])
  have hinj : Function.Injective f := by
    rintro ⟨r1, s1⟩ ⟨r2, s2⟩ hfeq
    rcases lt_trichotomy r1.val r2.val with hrlt | hreq | hrgt
    · exact (hstep r1 r2 s1 s2 hrlt hfeq).elim
    · have hr : r1 = r2 := Fin.ext hreq
      subst hr
      have hmod : (prefSum L1 r1.val + P - prefSum L2 s1.val) % P =
          (prefSum L1 r1.val + P - prefSum L2 s2.val) % P := congrArg Fin.val hfeq
      have hBs1 : prefSum L2 s1.val < P := hB_lt s1
      have hBs2 : prefSum L2 s2.val < P := hB_lt s2
      have hBeq : prefSum L2 s1.val = prefSum L2 s2.val := by
        have h1z : ((prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val) % P =
            ((prefSum L1 r1.val : ℤ) + P - prefSum L2 s2.val) % P := by
          have hm : (((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ)) % (P : ℤ) =
              (((prefSum L1 r1.val + P - prefSum L2 s2.val : ℕ) : ℤ)) % (P : ℤ) := by
            exact_mod_cast hmod
          have he1 : ((prefSum L1 r1.val + P - prefSum L2 s1.val : ℕ) : ℤ) =
              (prefSum L1 r1.val : ℤ) + P - prefSum L2 s1.val := by omega
          have he2 : ((prefSum L1 r1.val + P - prefSum L2 s2.val : ℕ) : ℤ) =
              (prefSum L1 r1.val : ℤ) + P - prefSum L2 s2.val := by omega
          rwa [he1, he2] at hm
        have hdvd : (P : ℤ) ∣ (prefSum L2 s1.val : ℤ) - prefSum L2 s2.val := by
          have h := Int.ModEq.dvd h1z
          convert h using 1
          ring
        obtain ⟨k, hk⟩ := hdvd
        have hlt : |(prefSum L2 s1.val : ℤ) - prefSum L2 s2.val| < P := by
          rw [abs_lt]; omega
        have hk0 : k = 0 := by
          by_contra hkne
          have : (P : ℤ) ≤ |(P : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hP : (0 : ℤ) < P)]
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
            nlinarith
          rw [← hk] at this
          omega
        rw [hk0, mul_zero] at hk
        omega
      have hs : s1 = s2 := by
        apply Fin.ext
        rcases lt_trichotomy s1.val s2.val with h | h | h
        · exact absurd hBeq (ne_of_lt (prefSum_strict_mono L2 h2 h (le_of_lt s2.isLt)))
        · exact h
        · exact absurd hBeq.symm (ne_of_lt (prefSum_strict_mono L2 h2 h (le_of_lt s1.isLt)))
      subst hs; rfl
    · exact (hstep r2 r1 s2 s1 hrgt hfeq.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

/-! ### Part 2: Multiset Realization and One-Row Bounds -/

private lemma toList_map_sum {α : Type*} (S : Finset α) (f : α → ℕ) :
    (S.toList.map f).sum = ∑ i ∈ S, f i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma listOfCounts_length {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℕ) :
    (listOfCounts S u).length = ∑ i ∈ S, u i := by
  unfold listOfCounts
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact toList_map_sum S u

private lemma listOfCounts_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℕ) {i : Fin n}
    (hi : i ∈ listOfCounts S u) : i ∈ S := by
  unfold listOfCounts at hi
  rw [List.mem_flatMap] at hi
  rcases hi with ⟨x, hx, hrep⟩
  rw [List.mem_replicate] at hrep
  rw [hrep.2]
  exact Finset.mem_toList.mp hx

private lemma listOfCounts_count {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℕ) (i : Fin n) :
    (listOfCounts S u).count i = if i ∈ S then u i else 0 := by
  unfold listOfCounts
  have hnd : S.toList.Nodup := Finset.nodup_toList S
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap fun x => List.replicate (u x) x).count i = if i ∈ l then u i else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro hnd'
      rw [List.nodup_cons] at hnd'
      rw [List.flatMap_cons, List.count_append, ih hnd'.2]
      by_cases hia : i = a
      · rw [hia]
        simp [hnd'.1]
      · have hbeq : (a == i) = false := beq_false_of_ne (Ne.symm hia)
        simp [hia, List.count_replicate, hbeq]
  rw [hgen S.toList hnd]
  simp [Finset.mem_toList]

private lemma listOfCounts_map_sum {n : ℕ} (S : Finset (Fin n)) (u w : Fin n → ℕ) :
    ((listOfCounts S u).map w).sum = ∑ i ∈ S, w i * u i := by
  unfold listOfCounts
  rw [List.map_flatMap, list_sum_flatMap]
  have hfn : (fun i => ((List.replicate (u i) i).map w).sum) = fun i => w i * u i := by
    funext i
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [hfn]
  exact toList_map_sum S (fun i => w i * u i)

private lemma countOn_le_count {α : Type*} [DecidableEq α] (L : List α)
    (I : Finset (Fin L.length)) (x : α) :
    countOn L I x ≤ L.count x := by
  have htot : countOn L Finset.univ x = L.count x := by
    clear I
    unfold countOn
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.count_cons, Finset.card_filter]
      change (∑ idx : Fin (t.length + 1), if (a :: t)[idx.val]'(idx.isLt) = x then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [← Finset.card_filter, ih]
      by_cases hax : a = x
      · simp [hax, add_comm]
      · simp [hax, beq_false_of_ne hax]
  rw [← htot]
  apply Finset.card_le_card
  intro idx hidx
  simp only [Finset.mem_filter] at hidx ⊢
  exact ⟨Finset.mem_univ _, hidx.2⟩

private lemma countOn_eq_zero_of_not_mem {α : Type*} [DecidableEq α] (L : List α)
    (I : Finset (Fin L.length)) {x : α} (hx : x ∉ L) :
    countOn L I x = 0 := by
  have h := countOn_le_count L I x
  have h0 : L.count x = 0 := List.count_eq_zero.mpr hx
  omega

private lemma sum_countOn_eq_card {n : ℕ} (S : Finset (Fin n)) (L : List (Fin n))
    (hmem : ∀ x ∈ L, x ∈ S) (I : Finset (Fin L.length)) :
    ∑ i ∈ S, countOn L I i = I.card := by
  unfold countOn
  rw [← Finset.card_biUnion]
  · congr 1
    ext idx
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hI, _⟩; exact hI
    · intro hI
      exact ⟨L[idx.val]'(idx.isLt), hmem _ (List.getElem_mem _), hI, rfl⟩
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro idx hi hj
    simp only [Finset.mem_filter] at hi hj
    exact hij (hi.2.symm.trans hj.2)

private lemma sum_mul_countOn {n : ℕ} (S : Finset (Fin n)) (L : List (Fin n))
    (hmem : ∀ x ∈ L, x ∈ S) (w : Fin n → ℕ) (I : Finset (Fin L.length)) :
    ∑ i ∈ S, w i * countOn L I i = ∑ idx ∈ I, w (L[idx.val]'(idx.isLt)) := by
  have hstep : ∀ i ∈ S, w i * countOn L I i =
      ∑ idx ∈ I.filter (fun idx => L[idx.val]'(idx.isLt) = i), w (L[idx.val]'(idx.isLt)) := by
    intro i _
    unfold countOn
    rw [Finset.sum_congr rfl (fun idx hidx => by rw [(Finset.mem_filter.mp hidx).2])]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
  · congr 1
    ext idx
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hI, _⟩; exact hI
    · intro hI
      exact ⟨L[idx.val]'(idx.isLt), hmem _ (List.getElem_mem _), hI, rfl⟩
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro idx hi hj
    simp only [Finset.mem_filter] at hi hj
    exact hij (hi.2.symm.trans hj.2)

private lemma hilbert_one_row_hk_le {n : ℕ} (c : Fin n → ℤ) (u : Fin n → ℕ)
    (hne : ∃ i, 0 < u i)
    (hker : ∑ i, c i * (u i : ℤ) = 0)
    (hsupp : ∀ i, 0 < u i → c i ≠ 0)
    (hmin : ∀ w : Fin n → ℕ, (∀ i, w i ≤ u i) → (∑ i, c i * (w i : ℤ) = 0) →
      (∃ i, 0 < w i) → w = u) :
    let Ipos := Finset.univ.filter (fun i : Fin n => 0 < c i)
    let Ineg := Finset.univ.filter (fun i : Fin n => c i < 0)
    (∑ i ∈ Ipos, u i) * (∑ j ∈ Ineg, u j) ≤ ∑ i ∈ Ipos, (c i).natAbs * u i := by
  intro Ipos Ineg
  have hpos_sum_eq :
      (∑ i ∈ Ipos, (c i).natAbs * u i) = ∑ j ∈ Ineg, (c j).natAbs * u j := by
    have hdisj : Disjoint Ipos Ineg := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → c i * (u i : ℤ) = 0 := by
      intro i hi
      simp only [Finset.mem_union, Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have : c i = 0 := by omega
      simp [this]
    have htot := hker
    rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
        Finset.sum_union hdisj] at htot
    have hp : ∑ i ∈ Ipos, c i * (u i : ℤ) = ((∑ i ∈ Ipos, (c i).natAbs * u i : ℕ) : ℤ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_pos (Finset.mem_filter.mp hi).2]
    have hn : ∑ j ∈ Ineg, c j * (u j : ℤ) = -((∑ j ∈ Ineg, (c j).natAbs * u j : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_of_neg (Finset.mem_filter.mp hj).2]; ring
    rw [hp, hn] at htot
    omega
  have hP_pos : 0 < ∑ i ∈ Ipos, (c i).natAbs * u i := by
    obtain ⟨i0, hi0⟩ := hne
    have hci0 : c i0 ≠ 0 := hsupp i0 hi0
    rcases lt_or_gt_of_ne hci0 with hlt | hgt
    · rw [hpos_sum_eq]
      have hmem : i0 ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hterm : 0 < (c i0).natAbs * u i0 := Nat.mul_pos (Int.natAbs_pos.mpr hci0) hi0
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j => (c j).natAbs * u j) (fun _ _ => Nat.zero_le _) hmem)
    · have hmem : i0 ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hterm : 0 < (c i0).natAbs * u i0 := Nat.mul_pos (Int.natAbs_pos.mpr hci0) hi0
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j => (c j).natAbs * u j) (fun _ _ => Nat.zero_le _) hmem)
  let L1idx := listOfCounts Ipos u
  let L2idx := listOfCounts Ineg u
  let L1 := L1idx.map (fun i => (c i).natAbs)
  let L2 := L2idx.map (fun j => (c j).natAbs)
  have hL1_pos : ∀ x ∈ L1, 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hiP := listOfCounts_mem Ipos u hi
    have hci : 0 < c i := (Finset.mem_filter.mp hiP).2
    exact Int.natAbs_pos.mpr (ne_of_gt hci)
  have hL2_pos : ∀ x ∈ L2, 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjN := listOfCounts_mem Ineg u hj
    have hcj : c j < 0 := (Finset.mem_filter.mp hjN).2
    exact Int.natAbs_pos.mpr (ne_of_lt hcj)
  have hL1_sum : L1.sum = ∑ i ∈ Ipos, (c i).natAbs * u i :=
    listOfCounts_map_sum Ipos u (fun i => (c i).natAbs)
  have hL2_sum : L2.sum = ∑ j ∈ Ineg, (c j).natAbs * u j :=
    listOfCounts_map_sum Ineg u (fun j => (c j).natAbs)
  have hL_len1 : L1.length = ∑ i ∈ Ipos, u i := by
    simp [L1, L1idx, listOfCounts_length]
  have hL_len2 : L2.length = ∑ j ∈ Ineg, u j := by
    simp [L2, L2idx, listOfCounts_length]
  have hbound := sissokho_multiset_prod_le L1 L2 hL1_pos hL2_pos (by rw [hL1_sum, hL2_sum, hpos_sum_eq])
    (by rw [hL1_sum]; exact hP_pos) ?_
  · rw [hL_len1, hL_len2, hL1_sum] at hbound
    exact hbound
  · intro I1 I2 hI1_ne hI1_prop heq_s
    let I1' : Finset (Fin L1idx.length) := I1.map ⟨fun k => ⟨k.val, by simpa [L1] using k.isLt⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let I2' : Finset (Fin L2idx.length) := I2.map ⟨fun k => ⟨k.val, by simpa [L2] using k.isLt⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let w : Fin n → ℕ := fun i =>
      if i ∈ Ipos then countOn L1idx I1' i else if i ∈ Ineg then countOn L2idx I2' i else 0
    have hw_le : ∀ i, w i ≤ u i := by
      intro i
      dsimp only [w]
      split_ifs with h1 h2
      · have hle := countOn_le_count L1idx I1' i
        rwa [listOfCounts_count, if_pos h1] at hle
      · have hle := countOn_le_count L2idx I2' i
        rwa [listOfCounts_count, if_pos h2] at hle
      · exact Nat.zero_le _
    have hw_pos_card : ∑ i ∈ Ipos, w i = I1.card := by
      have h1 : ∑ i ∈ Ipos, w i = ∑ i ∈ Ipos, countOn L1idx I1' i :=
        Finset.sum_congr rfl (fun i hi => by simp [w, hi])
      rw [h1, sum_countOn_eq_card Ipos L1idx (fun x hx => listOfCounts_mem Ipos u hx) I1']
      simp [I1']
    have hw_ne : ∃ i, 0 < w i := by
      have hcard_pos : 0 < ∑ i ∈ Ipos, w i := by rw [hw_pos_card]; exact Finset.card_pos.mpr hI1_ne
      by_contra h
      push Not at h
      have h0 : ∑ i ∈ Ipos, w i = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
      omega
    have hw_pos_sum : ∑ i ∈ Ipos, (c i).natAbs * w i = ∑ k ∈ I1, L1[k.val]'(k.isLt) := by
      have h1 : ∑ i ∈ Ipos, (c i).natAbs * w i = ∑ i ∈ Ipos, (c i).natAbs * countOn L1idx I1' i :=
        Finset.sum_congr rfl (fun i hi => by simp [w, hi])
      rw [h1, sum_mul_countOn Ipos L1idx (fun x hx => listOfCounts_mem Ipos u hx)
          (fun i => (c i).natAbs) I1']
      simp only [I1', Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      simp [L1]; rfl
    have hw_neg_sum : ∑ j ∈ Ineg, (c j).natAbs * w j = ∑ k ∈ I2, L2[k.val]'(k.isLt) := by
      have hdisj : ∀ j ∈ Ineg, j ∉ Ipos := by
        intro j hj hjp
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hjp).2
        omega
      have h1 : ∑ j ∈ Ineg, (c j).natAbs * w j = ∑ j ∈ Ineg, (c j).natAbs * countOn L2idx I2' j :=
        Finset.sum_congr rfl (fun j hj => by simp [w, hdisj j hj, hj])
      rw [h1, sum_mul_countOn Ineg L2idx (fun x hx => listOfCounts_mem Ineg u hx)
          (fun j => (c j).natAbs) I2']
      simp only [I2', Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      simp [L2]; rfl
    have hw_ker : ∑ i, c i * (w i : ℤ) = 0 := by
      have hdisj : Disjoint Ipos Ineg := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → c i * (w i : ℤ) = 0 := by
        intro i hi
        simp only [Finset.mem_union, not_or] at hi
        simp [w, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
          Finset.sum_union hdisj]
      have hp : ∑ i ∈ Ipos, c i * (w i : ℤ) = ((∑ i ∈ Ipos, (c i).natAbs * w i : ℕ) : ℤ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_pos (Finset.mem_filter.mp hi).2]
      have hn : ∑ j ∈ Ineg, c j * (w j : ℤ) = -((∑ j ∈ Ineg, (c j).natAbs * w j : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_of_neg (Finset.mem_filter.mp hj).2]; ring
      rw [hp, hn, hw_pos_sum, hw_neg_sum, heq_s]
      ring
    have hw_eq := hmin w hw_le hw_ker hw_ne
    have hcard_lt : I1.card < L1.length := by
      have hsub : I1 ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hI1_prop⟩
      have := Finset.card_lt_card hsub
      simpa using this
    have hsum_eq : ∑ i ∈ Ipos, w i = ∑ i ∈ Ipos, u i := by rw [hw_eq]
    rw [hw_pos_card, ← hL_len1] at hsum_eq
    omega

private lemma one_row_algebra (D a1 r H M P : ℕ)
    (hr1 : 1 ≤ r) (hra : r < a1) (haD : a1 ≤ D)
    (h1 : H * (M + 1) ≤ P)
    (h2 : (H + 1) * (M + 1) ≤ P + (a1 - r))
    (h4 : P ≤ D * M + r) :
    D * H * (M * a1 + r) ≤ (D - 1) * P * a1 := by
  let u := a1 - r
  have hu : 1 ≤ u := by omega
  have ha1_eq : a1 = r + u := by omega
  have hH_lt : H < D := by
    have hP_lt : P < D * (M + 1) := by
      rw [mul_add, mul_one]
      omega
    have : H * (M + 1) < D * (M + 1) := lt_of_le_of_lt h1 hP_lt
    exact Nat.lt_of_mul_lt_mul_right this
  have hH_le : H ≤ D - 1 := by omega
  by_cases hcase : a1 * (M + 1) ≤ D * u
  · have hstep1 : D * H * (M * a1 + r) + H * (a1 * (M + 1)) ≤ D * H * (M * a1 + r) + H * (D * u) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left H hcase) _
    have hstep2 : D * H * (M * a1 + r) + H * (D * u) = D * a1 * (H * (M + 1)) := by
      zify [ha1_eq]
      ring
    have hstep3 : (D - 1) * a1 * (H * (M + 1)) + H * (a1 * (M + 1)) = D * a1 * (H * (M + 1)) := by
      have hD1 : 1 ≤ D := by omega
      zify [hD1]
      ring
    have hstep4 : D * H * (M * a1 + r) ≤ (D - 1) * a1 * (H * (M + 1)) := by omega
    have hstep5 : (D - 1) * a1 * (H * (M + 1)) ≤ (D - 1) * a1 * P :=
      Nat.mul_le_mul_left _ h1
    have hcomm : (D - 1) * a1 * P = (D - 1) * P * a1 := by ring
    omega
  · push Not at hcase
    have hge : D * u ≤ a1 * (M + 1) := le_of_lt hcase
    have hD1 : 1 ≤ D := by omega
    have h2u : (H + 1) * (M + 1) ≤ P + u := h2
    zify [hD1, hH_le, ha1_eq] at h1 h2u hge ⊢
    have h2' : (H : ℤ) * ((M : ℤ) + 1) + ((M : ℤ) + 1) - (u : ℤ) ≤ (P : ℤ) := by linarith
    have hterm1 : 0 ≤ ((D : ℤ) - 1 - (H : ℤ)) * (((r : ℤ) + (u : ℤ)) * ((M : ℤ) + 1) - (D : ℤ) * (u : ℤ)) :=
      mul_nonneg (by omega) (by linarith)
    have hterm2 : 0 ≤ ((D : ℤ) - 1) * ((D : ℤ) - ((r : ℤ) + (u : ℤ))) * (u : ℤ) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hid : ((D : ℤ) - 1) * ((H : ℤ) * ((M : ℤ) + 1) + ((M : ℤ) + 1) - (u : ℤ)) * ((r : ℤ) + (u : ℤ)) -
        (D : ℤ) * (H : ℤ) * ((M : ℤ) * ((r : ℤ) + (u : ℤ)) + (r : ℤ)) =
        ((D : ℤ) - 1 - (H : ℤ)) * (((r : ℤ) + (u : ℤ)) * ((M : ℤ) + 1) - (D : ℤ) * (u : ℤ)) +
        ((D : ℤ) - 1) * ((D : ℤ) - ((r : ℤ) + (u : ℤ))) * (u : ℤ) := by
      ring
    have hmono : ((D : ℤ) - 1) * ((H : ℤ) * ((M : ℤ) + 1) + ((M : ℤ) + 1) - (u : ℤ)) * ((r : ℤ) + (u : ℤ)) ≤
        ((D : ℤ) - 1) * (P : ℤ) * ((r : ℤ) + (u : ℤ)) := by
      have hfac : 0 ≤ ((D : ℤ) - 1) * ((r : ℤ) + (u : ℤ)) := mul_nonneg (by omega) (by omega)
      nlinarith
    linarith

private lemma prox_one_row_bound {n : ℕ} (c : Fin n → ℤ) (D : ℕ)
    (hcD : ∀ i, |c i| ≤ D)
    (j1 : Fin n) (hc1 : 0 < c j1)
    (z : Fin n → ℝ) (hz0 : ∀ i, 0 ≤ z i)
    (hz_int : ∀ i, i ≠ j1 → ∃ k : ℕ, z i = (k : ℝ))
    (hz_frac : ¬ ∃ k : ℕ, z j1 = (k : ℝ))
    (hker : ∑ i, (c i : ℝ) * z i = 0)
    (_hsupp : ∀ i, 0 < z i → c i ≠ 0)
    (hiso : ∀ w : Fin n → ℕ, (∑ i, c i * (w i : ℤ) = 0) →
      (∀ i, (w i : ℤ) ≤ ⌈z i⌉) → w = 0) :
    let Ipos := Finset.univ.filter (fun i : Fin n => 0 < c i)
    let Ineg := Finset.univ.filter (fun i : Fin n => c i < 0)
    (D : ℝ) * (∑ i ∈ Ipos, z i) * (∑ j ∈ Ineg, z j) ≤
      ((D : ℝ) - 1) * (∑ i ∈ Ipos, (c i : ℝ) * z i) := by
  classical
  intro Ipos Ineg
  have hj1_pos : j1 ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
  let a1 : ℕ := (c j1).toNat
  have ha1_eq : (a1 : ℤ) = c j1 := Int.toNat_of_nonneg hc1.le
  have ha1_pos : 0 < a1 := by omega
  have ha1_le_D : a1 ≤ D := by
    have h := hcD j1
    rw [abs_of_pos hc1] at h
    omega
  let u : Fin n → ℕ := fun i => ⌊z i⌋.toNat
  have hu_eq : ∀ i, i ≠ j1 → (u i : ℝ) = z i := by
    intro i hi
    obtain ⟨k, hk⟩ := hz_int i hi
    have hfl : ⌊z i⌋ = (k : ℤ) := by rw [hk, Int.floor_natCast]
    simp [u, hk]
  have hceil_other : ∀ i, i ≠ j1 → ⌈z i⌉ = (u i : ℤ) := by
    intro i hi
    have hz := hu_eq i hi
    rw [← hz, Int.ceil_natCast]
  let ell : ℕ := u j1
  have hell_eq : (ell : ℤ) = ⌊z j1⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hz0 j1))
  have hell_lt : (ell : ℝ) < z j1 := by
    have hle : (ell : ℝ) ≤ z j1 := by
      have h1 : (ell : ℝ) = (⌊z j1⌋ : ℝ) := by exact_mod_cast hell_eq
      rw [h1]
      exact Int.floor_le (z j1)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact (hz_frac ⟨ell, heq.symm⟩).elim
  have hz1_lt : z j1 < (ell : ℝ) + 1 := by
    have h := Int.lt_floor_add_one (z j1)
    have : (ell : ℝ) = (⌊z j1⌋ : ℝ) := by exact_mod_cast hell_eq
    linarith
  have hceil_j1 : ⌈z j1⌉ = (ell : ℤ) + 1 := by
    have h1 : (ell : ℤ) < ⌈z j1⌉ := Int.lt_ceil.mpr (by exact_mod_cast hell_lt)
    have h2 : ⌈z j1⌉ ≤ (ell : ℤ) + 1 := Int.ceil_le.mpr (by push_cast; linarith)
    omega
  -- Show a1 * z j1 is a natural number
  have ha1z1_int : ∃ N : ℕ, (a1 : ℝ) * z j1 = (N : ℝ) := by
    have hsum_j1 : (c j1 : ℝ) * z j1 = -∑ i ∈ Finset.univ.erase j1, (c i : ℝ) * z i := by
      have hsp := Finset.add_sum_erase Finset.univ (fun i => (c i : ℝ) * z i) (Finset.mem_univ j1)
      linarith
    have hInt : (c j1 : ℝ) * z j1 = ((-∑ i ∈ Finset.univ.erase j1, c i * (u i : ℤ) : ℤ) : ℝ) := by
      rw [hsum_j1]
      push_cast
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_eq i (Finset.ne_of_mem_erase hi)]
    have hnn : 0 ≤ (c j1 : ℝ) * z j1 := mul_nonneg (by exact_mod_cast hc1.le) (hz0 j1)
    let Z : ℤ := -∑ i ∈ Finset.univ.erase j1, c i * (u i : ℤ)
    have hZnn : 0 ≤ Z := by
      have : (0 : ℝ) ≤ (Z : ℝ) := by rw [← hInt]; exact hnn
      exact_mod_cast this
    refine ⟨Z.toNat, ?_⟩
    have ha1R : (a1 : ℝ) = (c j1 : ℝ) := by exact_mod_cast ha1_eq
    rw [ha1R, hInt]
    exact_mod_cast (Int.toNat_of_nonneg hZnn).symm
  obtain ⟨N, hN_eq⟩ := ha1z1_int
  have hN_gt : a1 * ell < N := by
    have h1 : ((a1 * ell : ℕ) : ℝ) < (N : ℝ) := by
      rw [← hN_eq]; push_cast
      exact mul_lt_mul_of_pos_left hell_lt (by exact_mod_cast ha1_pos)
    exact_mod_cast h1
  have hN_lt : N < a1 * (ell + 1) := by
    have h1 : (N : ℝ) < ((a1 * (ell + 1) : ℕ) : ℝ) := by
      rw [← hN_eq]; push_cast
      have : (a1 : ℝ) * z j1 < (a1 : ℝ) * ((ell : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hz1_lt (by exact_mod_cast ha1_pos)
      linarith
    exact_mod_cast h1
  let r : ℕ := N - a1 * ell
  have hN_lt' : N < a1 * ell + a1 := by rw [mul_add, mul_one] at hN_lt; exact hN_lt
  have hr1 : 1 ≤ r := by omega
  have hra : r < a1 := by omega
  have hz1_val : (a1 : ℝ) * z j1 = (a1 : ℝ) * (ell : ℝ) + (r : ℝ) := by
    rw [hN_eq]
    have : N = a1 * ell + r := by omega
    rw [this]; push_cast; ring
  let Ipos' := Ipos.erase j1
  let K : ℕ := ∑ i ∈ Ipos', u i
  let H : ℕ := ∑ j ∈ Ineg, u j
  let M : ℕ := K + ell
  let P : ℕ := (∑ i ∈ Ipos', (c i).natAbs * u i) + a1 * ell + r
  have hP_pos_real : ∑ i ∈ Ipos, (c i : ℝ) * z i = (P : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hj1_pos]
    have h1 : (c j1 : ℝ) * z j1 = (a1 : ℝ) * (ell : ℝ) + (r : ℝ) := by
      have ha1R : (c j1 : ℝ) = (a1 : ℝ) := by exact_mod_cast ha1_eq.symm
      rw [ha1R, hz1_val]
    have h2 : ∑ i ∈ Ipos', (c i : ℝ) * z i = ((∑ i ∈ Ipos', (c i).natAbs * u i : ℕ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have hci : 0 < c i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have habs : ((c i).natAbs : ℝ) = (c i : ℝ) := by
        have h1 : ((c i).natAbs : ℤ) = c i := Int.natAbs_of_nonneg hci.le
        rw [← Int.cast_natCast (R := ℝ), h1]
      rw [habs, hu_eq i (Finset.ne_of_mem_erase hi)]
    rw [h1, h2]
    simp only [P]
    push_cast
    ring
  have hP_neg : P = ∑ j ∈ Ineg, (c j).natAbs * u j := by
    have hdisj : Disjoint Ipos Ineg := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → (c i : ℝ) * z i = 0 := by
      intro i hi
      simp only [Finset.mem_union, Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have : c i = 0 := by omega
      simp [this]
    have htot := hker
    rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
        Finset.sum_union hdisj, hP_pos_real] at htot
    have hn : ∑ j ∈ Ineg, (c j : ℝ) * z j = -((∑ j ∈ Ineg, (c j).natAbs * u j : ℕ) : ℝ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hcj : c j < 0 := (Finset.mem_filter.mp hj).2
      have hjne : j ≠ j1 := by intro heq; rw [heq] at hcj; omega
      have habs : ((c j).natAbs : ℝ) = -(c j : ℝ) := by
        have h1 : ((c j).natAbs : ℤ) = -c j := Int.ofNat_natAbs_of_nonpos hcj.le
        rw [← Int.cast_natCast (R := ℝ), h1]; push_cast; ring
      rw [habs, hu_eq j hjne]; ring
    rw [hn] at htot
    have hR : (P : ℝ) = ((∑ j ∈ Ineg, (c j).natAbs * u j : ℕ) : ℝ) := by linarith
    exact_mod_cast hR
  have hP_pos : 0 < P := by simp only [P]; omega
  -- Helper to check that any weight-balanced sub-choice with w j1 <= ell + 1 and sum_pos > 0 contradicts hiso
  have hno_sub : ∀ (w1 : Fin n → ℕ) (w2 : Fin n → ℕ),
      (∀ i, i ∉ Ipos → w1 i = 0) →
      (∀ i ∈ Ipos', w1 i ≤ u i) →
      w1 j1 ≤ ell + 1 →
      (∀ j, j ∉ Ineg → w2 j = 0) →
      (∀ j ∈ Ineg, w2 j ≤ u j) →
      (∑ i ∈ Ipos, (c i).natAbs * w1 i) = (∑ j ∈ Ineg, (c j).natAbs * w2 j) →
      (0 < ∑ i ∈ Ipos, w1 i ∨ 0 < ∑ j ∈ Ineg, w2 j) → False := by
    intro w1 w2 hw1_out hw1_le hw1_j1 hw2_out hw2_le hbal hnz
    let w : Fin n → ℕ := fun i => if i ∈ Ipos then w1 i else if i ∈ Ineg then w2 i else 0
    have hdisj : Disjoint Ipos Ineg := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hw_ker : ∑ i, c i * (w i : ℤ) = 0 := by
      have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → c i * (w i : ℤ) = 0 := by
        intro i hi
        simp only [Finset.mem_union, not_or] at hi
        simp [w, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
          Finset.sum_union hdisj]
      have hp : ∑ i ∈ Ipos, c i * (w i : ℤ) = ((∑ i ∈ Ipos, (c i).natAbs * w1 i : ℕ) : ℤ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        simp only [w, hi, ↓reduceIte, abs_of_pos (Finset.mem_filter.mp hi).2]
      have hn : ∑ j ∈ Ineg, c j * (w j : ℤ) = -((∑ j ∈ Ineg, (c j).natAbs * w2 j : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hnotp : j ∉ Ipos := Finset.disjoint_right.mp hdisj hj
        simp only [w, hnotp, ↓reduceIte, hj, abs_of_neg (Finset.mem_filter.mp hj).2]; ring
      rw [hp, hn, hbal]; ring
    have hw_ceil : ∀ i, (w i : ℤ) ≤ ⌈z i⌉ := by
      intro i
      dsimp only [w]
      split_ifs with h1 h2
      · by_cases hij : i = j1
        · rw [hij, hceil_j1]; omega
        · rw [hceil_other i hij]
          exact Int.ofNat_le.mpr (hw1_le i (Finset.mem_erase.mpr ⟨hij, h1⟩))
      · have hjne : i ≠ j1 := by intro heq; rw [heq] at h1; exact h1 hj1_pos
        rw [hceil_other i hjne]
        exact Int.ofNat_le.mpr (hw2_le i h2)
      · exact Int.ceil_nonneg (hz0 i)
    have hw0 := hiso w hw_ker hw_ceil
    rcases hnz with hp | hn
    · have : ∑ i ∈ Ipos, w1 i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hwi : w i = 0 := congrFun hw0 i
        simpa [w, hi] using hwi
      omega
    · have : ∑ j ∈ Ineg, w2 j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hwi : w j = 0 := congrFun hw0 j
        have hnotp : j ∉ Ipos := Finset.disjoint_right.mp hdisj hj
        simpa [w, hnotp, hj] using hwi
      omega
  -- Inequality 1: H * (M + 1) <= P
  have hineq1 : H * (M + 1) ≤ P := by
    let u1 : Fin n → ℕ := fun i => if i = j1 then ell else u i
    let L1idx := listOfCounts Ipos u1
    let L2idx := listOfCounts Ineg u
    let L1 : List ℕ := (L1idx.map fun i => (c i).natAbs) ++ [r]
    let L2 : List ℕ := L2idx.map fun j => (c j).natAbs
    have hL1_len : L1.length = M + 1 := by
      simp only [L1, List.length_append, List.length_map, List.length_singleton, L1idx,
        listOfCounts_length, M, K]
      rw [← Finset.add_sum_erase _ _ hj1_pos]
      have hcongr : ∑ i ∈ Ipos.erase j1, u1 i = ∑ i ∈ Ipos.erase j1, u i :=
        Finset.sum_congr rfl (fun i hi => by simp [u1, Finset.ne_of_mem_erase hi])
      change u1 j1 + (∑ i ∈ Ipos.erase j1, u1 i) + 1 = (∑ i ∈ Ipos.erase j1, u i) + ell + 1
      rw [hcongr]; simp [u1]; ring
    have hL2_len : L2.length = H := by
      simp [L2, L2idx, listOfCounts_length, H]
    have hL1_sum : L1.sum = P := by
      simp only [L1, List.sum_append, List.sum_singleton, L1idx, listOfCounts_map_sum, P]
      rw [← Finset.add_sum_erase _ _ hj1_pos]
      have hcongr : ∑ i ∈ Ipos.erase j1, (c i).natAbs * u1 i = ∑ i ∈ Ipos.erase j1, (c i).natAbs * u i :=
        Finset.sum_congr rfl (fun i hi => by simp [u1, Finset.ne_of_mem_erase hi])
      have ha1_abs : (c j1).natAbs = a1 := by omega
      change (c j1).natAbs * u1 j1 + (∑ i ∈ Ipos.erase j1, (c i).natAbs * u1 i) + r =
        (∑ i ∈ Ipos.erase j1, (c i).natAbs * u i) + a1 * ell + r
      rw [hcongr, ha1_abs]; simp [u1]; ring
    have hL2_sum : L2.sum = P := by
      simp only [L2, L2idx, listOfCounts_map_sum, hP_neg]
    have hL1_pos : ∀ x ∈ L1, 0 < x := by
      intro x hx
      simp only [L1, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨i, hi, rfl⟩ | rfl
      · exact Int.natAbs_pos.mpr (ne_of_gt (Finset.mem_filter.mp (listOfCounts_mem Ipos u1 hi)).2)
      · exact hr1
    have hL2_pos : ∀ x ∈ L2, 0 < x := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact Int.natAbs_pos.mpr (ne_of_lt (Finset.mem_filter.mp (listOfCounts_mem Ineg u hj)).2)
    have hbd := sissokho_multiset_prod_le L1 L2 hL1_pos hL2_pos (by rw [hL1_sum, hL2_sum])
      (by rw [hL1_sum]; exact hP_pos) ?_
    · rw [hL1_len, hL2_len, hL1_sum] at hbd
      nlinarith
    · intro I1 I2 hI1_ne hI1_prop heq_s
      let lastIdx : Fin L1.length := ⟨L1idx.length, by simp [L1]⟩
      -- Choose (J1, J2) = (I1, I2) if lastIdx ∉ I1, else (I1ᶜ, I2ᶜ)
      obtain ⟨J1, J2, hJ1_no_last, hJ1_ne, hJ_eq⟩ :
          ∃ (J1 : Finset (Fin L1.length)) (J2 : Finset (Fin L2.length)),
            lastIdx ∉ J1 ∧ J1.Nonempty ∧
            (∑ k ∈ J1, L1[k.val]'(k.isLt)) = (∑ k ∈ J2, L2[k.val]'(k.isLt)) := by
        by_cases hlast : lastIdx ∈ I1
        · refine ⟨I1ᶜ, I2ᶜ, by simp [hlast], ?_, ?_⟩
          · by_contra hne; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne; exact hI1_prop hne
          · have h1tot : ∑ k : Fin L1.length, L1[k.val]'(k.isLt) = P := by
              rw [← hL1_sum, ← prefSum_length L1, prefSum_eq_finset_sum L1 L1.length le_rfl]
              apply Finset.sum_congr _ (fun _ _ => rfl); ext k; simp
            have h2tot : ∑ k : Fin L2.length, L2[k.val]'(k.isLt) = P := by
              rw [← hL2_sum, ← prefSum_length L2, prefSum_eq_finset_sum L2 L2.length le_rfl]
              apply Finset.sum_congr _ (fun _ _ => rfl); ext k; simp
            have hc1 := Finset.sum_compl_add_sum I1 (fun k : Fin L1.length => L1[k.val]'(k.isLt))
            have hc2 := Finset.sum_compl_add_sum I2 (fun k : Fin L2.length => L2[k.val]'(k.isLt))
            omega
        · exact ⟨I1, I2, hlast, hI1_ne, heq_s⟩
      -- Every element of J1 has val < L1idx.length
      have hJ1_lt : ∀ k ∈ J1, k.val < L1idx.length := by
        intro k hk
        have hle : k.val < L1idx.length + 1 := by simpa [L1] using k.isLt
        have hne_last : k.val ≠ L1idx.length := fun heq => hJ1_no_last (by convert hk; exact Fin.ext heq.symm)
        omega
      let J1' : Finset (Fin L1idx.length) :=
        Finset.univ.filter (fun k => (⟨k.val, by simp [L1, Nat.lt_succ_of_lt k.isLt]⟩ : Fin L1.length) ∈ J1)
      let J2' : Finset (Fin L2idx.length) := J2.map ⟨fun k => ⟨k.val, by simpa [L2] using k.isLt⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hJ1'_card : J1'.card = J1.card := by
        apply Finset.card_bij (fun k _ => (⟨k.val, by simp [L1, Nat.lt_succ_of_lt k.isLt]⟩ : Fin L1.length))
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb; exact ⟨⟨b.val, hJ1_lt b hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
      have hJ1'_sum : ∑ k ∈ J1', (c (L1idx[k.val]'(k.isLt))).natAbs = ∑ k ∈ J1, L1[k.val]'(k.isLt) := by
        apply Finset.sum_bij (fun k _ => (⟨k.val, by simp [L1, Nat.lt_succ_of_lt k.isLt]⟩ : Fin L1.length))
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb; exact ⟨⟨b.val, hJ1_lt b hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        · intro k _
          simp only [L1, List.getElem_append_left (by simp : k.val < (L1idx.map fun i => (c i).natAbs).length),
            List.getElem_map]
      have hJ2'_sum : ∑ k ∈ J2', (c (L2idx[k.val]'(k.isLt))).natAbs = ∑ k ∈ J2, L2[k.val]'(k.isLt) := by
        simp only [J2', Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _; simp [L2]; rfl
      apply hno_sub (fun i => if i ∈ Ipos then countOn L1idx J1' i else 0)
        (fun j => if j ∈ Ineg then countOn L2idx J2' j else 0)
      · intro i hi; simp [hi]
      · intro i hi
        have hip : i ∈ Ipos := Finset.mem_of_mem_erase hi
        have hne : i ≠ j1 := Finset.ne_of_mem_erase hi
        simp only [hip, ↓reduceIte]
        have hle := countOn_le_count L1idx J1' i
        rwa [listOfCounts_count, if_pos hip, show u1 i = u i by simp [u1, hne]] at hle
      · simp only [hj1_pos, ↓reduceIte]
        have hle := countOn_le_count L1idx J1' j1
        rw [listOfCounts_count, if_pos hj1_pos] at hle
        simp only [u1, ↓reduceIte] at hle
        omega
      · intro j hj; simp [hj]
      · intro j hj
        simp only [hj, ↓reduceIte]
        have hle := countOn_le_count L2idx J2' j
        rwa [listOfCounts_count, if_pos hj] at hle
      · have hs1 : ∑ i ∈ Ipos, (c i).natAbs * (if i ∈ Ipos then countOn L1idx J1' i else 0) =
            ∑ i ∈ Ipos, (c i).natAbs * countOn L1idx J1' i :=
          Finset.sum_congr rfl (fun i hi => by simp [hi])
        have hs2 : ∑ j ∈ Ineg, (c j).natAbs * (if j ∈ Ineg then countOn L2idx J2' j else 0) =
            ∑ j ∈ Ineg, (c j).natAbs * countOn L2idx J2' j :=
          Finset.sum_congr rfl (fun j hj => by simp [hj])
        rw [hs1, hs2,
            sum_mul_countOn Ipos L1idx (fun x hx => listOfCounts_mem Ipos u1 hx) (fun i => (c i).natAbs) J1',
            sum_mul_countOn Ineg L2idx (fun x hx => listOfCounts_mem Ineg u hx) (fun j => (c j).natAbs) J2',
            hJ1'_sum, hJ2'_sum, hJ_eq]
      · left
        have hs : ∑ i ∈ Ipos, (if i ∈ Ipos then countOn L1idx J1' i else 0) =
            ∑ i ∈ Ipos, countOn L1idx J1' i :=
          Finset.sum_congr rfl (fun i hi => by simp [hi])
        rw [hs, sum_countOn_eq_card Ipos L1idx (fun x hx => listOfCounts_mem Ipos u1 hx) J1', hJ1'_card]
        exact Finset.card_pos.mpr hJ1_ne
  -- Inequality 2: (H + 1) * (M + 1) <= P + (a1 - r)
  have hineq2 : (H + 1) * (M + 1) ≤ P + (a1 - r) := by
    let u2 : Fin n → ℕ := fun i => if i = j1 then ell + 1 else u i
    let L1idx := listOfCounts Ipos u2
    let L2idx := listOfCounts Ineg u
    let L1 : List ℕ := L1idx.map fun i => (c i).natAbs
    let L2 : List ℕ := (L2idx.map fun j => (c j).natAbs) ++ [a1 - r]
    have hL1_len : L1.length = M + 1 := by
      simp only [L1, List.length_map, L1idx, listOfCounts_length, M, K]
      rw [← Finset.add_sum_erase _ _ hj1_pos]
      have hcongr : ∑ i ∈ Ipos.erase j1, u2 i = ∑ i ∈ Ipos.erase j1, u i :=
        Finset.sum_congr rfl (fun i hi => by simp [u2, Finset.ne_of_mem_erase hi])
      change u2 j1 + (∑ i ∈ Ipos.erase j1, u2 i) = (∑ i ∈ Ipos.erase j1, u i) + ell + 1
      rw [hcongr]; simp [u2]; ring
    have hL2_len : L2.length = H + 1 := by
      simp [L2, L2idx, listOfCounts_length, H]
    have hL1_sum : L1.sum = P + (a1 - r) := by
      simp only [L1, L1idx, listOfCounts_map_sum, P]
      rw [← Finset.add_sum_erase _ _ hj1_pos]
      have hcongr : ∑ i ∈ Ipos.erase j1, (c i).natAbs * u2 i = ∑ i ∈ Ipos.erase j1, (c i).natAbs * u i :=
        Finset.sum_congr rfl (fun i hi => by simp [u2, Finset.ne_of_mem_erase hi])
      have ha1_abs : (c j1).natAbs = a1 := by omega
      change (c j1).natAbs * u2 j1 + (∑ i ∈ Ipos.erase j1, (c i).natAbs * u2 i) =
        (∑ i ∈ Ipos.erase j1, (c i).natAbs * u i) + a1 * ell + r + (a1 - r)
      rw [hcongr, ha1_abs]
      simp only [u2, ↓reduceIte, mul_add, mul_one]
      omega
    have hL2_sum : L2.sum = P + (a1 - r) := by
      simp only [L2, List.sum_append, List.sum_singleton, L2idx, listOfCounts_map_sum, hP_neg]
    have hL1_pos : ∀ x ∈ L1, 0 < x := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact Int.natAbs_pos.mpr (ne_of_gt (Finset.mem_filter.mp (listOfCounts_mem Ipos u2 hi)).2)
    have hL2_pos : ∀ x ∈ L2, 0 < x := by
      intro x hx
      simp only [L2, List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨j, hj, rfl⟩ | rfl
      · exact Int.natAbs_pos.mpr (ne_of_lt (Finset.mem_filter.mp (listOfCounts_mem Ineg u hj)).2)
      · omega
    have hbd := sissokho_multiset_prod_le L1 L2 hL1_pos hL2_pos (by rw [hL1_sum, hL2_sum])
      (by rw [hL1_sum]; omega) ?_
    · rw [hL1_len, hL2_len, hL1_sum] at hbd
      nlinarith
    · intro I1 I2 hI1_ne hI1_prop heq_s
      let lastIdx : Fin L2.length := ⟨L2idx.length, by simp [L2]⟩
      obtain ⟨J1, J2, hJ2_no_last, hJ1_ne, hJ_eq⟩ :
          ∃ (J1 : Finset (Fin L1.length)) (J2 : Finset (Fin L2.length)),
            lastIdx ∉ J2 ∧ J1.Nonempty ∧
            (∑ k ∈ J1, L1[k.val]'(k.isLt)) = (∑ k ∈ J2, L2[k.val]'(k.isLt)) := by
        by_cases hlast : lastIdx ∈ I2
        · refine ⟨I1ᶜ, I2ᶜ, by simp [hlast], ?_, ?_⟩
          · by_contra hne; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne; exact hI1_prop hne
          · have h1tot : ∑ k : Fin L1.length, L1[k.val]'(k.isLt) = P + (a1 - r) := by
              rw [← hL1_sum, ← prefSum_length L1, prefSum_eq_finset_sum L1 L1.length le_rfl]
              apply Finset.sum_congr _ (fun _ _ => rfl); ext k; simp
            have h2tot : ∑ k : Fin L2.length, L2[k.val]'(k.isLt) = P + (a1 - r) := by
              rw [← hL2_sum, ← prefSum_length L2, prefSum_eq_finset_sum L2 L2.length le_rfl]
              apply Finset.sum_congr _ (fun _ _ => rfl); ext k; simp
            have hc1 := Finset.sum_compl_add_sum I1 (fun k : Fin L1.length => L1[k.val]'(k.isLt))
            have hc2 := Finset.sum_compl_add_sum I2 (fun k : Fin L2.length => L2[k.val]'(k.isLt))
            omega
        · exact ⟨I1, I2, hlast, hI1_ne, heq_s⟩
      have hJ2_lt : ∀ k ∈ J2, k.val < L2idx.length := by
        intro k hk
        have hle : k.val < L2idx.length + 1 := by simpa [L2] using k.isLt
        have hne_last : k.val ≠ L2idx.length := fun heq => hJ2_no_last (by convert hk; exact Fin.ext heq.symm)
        omega
      let J1' : Finset (Fin L1idx.length) := J1.map ⟨fun k => ⟨k.val, by simpa [L1] using k.isLt⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let J2' : Finset (Fin L2idx.length) :=
        Finset.univ.filter (fun k => (⟨k.val, by simp [L2, Nat.lt_succ_of_lt k.isLt]⟩ : Fin L2.length) ∈ J2)
      have hJ1'_sum : ∑ k ∈ J1', (c (L1idx[k.val]'(k.isLt))).natAbs = ∑ k ∈ J1, L1[k.val]'(k.isLt) := by
        simp only [J1', Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _; simp [L1]; rfl
      have hJ2'_sum : ∑ k ∈ J2', (c (L2idx[k.val]'(k.isLt))).natAbs = ∑ k ∈ J2, L2[k.val]'(k.isLt) := by
        apply Finset.sum_bij (fun k _ => (⟨k.val, by simp [L2, Nat.lt_succ_of_lt k.isLt]⟩ : Fin L2.length))
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b hb; exact ⟨⟨b.val, hJ2_lt b hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        · intro k _
          simp only [L2, List.getElem_append_left (by simp : k.val < (L2idx.map fun j => (c j).natAbs).length),
            List.getElem_map]
      apply hno_sub (fun i => if i ∈ Ipos then countOn L1idx J1' i else 0)
        (fun j => if j ∈ Ineg then countOn L2idx J2' j else 0)
      · intro i hi; simp [hi]
      · intro i hi
        have hip : i ∈ Ipos := Finset.mem_of_mem_erase hi
        have hne : i ≠ j1 := Finset.ne_of_mem_erase hi
        simp only [hip, ↓reduceIte]
        have hle := countOn_le_count L1idx J1' i
        rwa [listOfCounts_count, if_pos hip, show u2 i = u i by simp [u2, hne]] at hle
      · simp only [hj1_pos, ↓reduceIte]
        have hle := countOn_le_count L1idx J1' j1
        rw [listOfCounts_count, if_pos hj1_pos] at hle
        simpa [u2] using hle
      · intro j hj; simp [hj]
      · intro j hj
        simp only [hj, ↓reduceIte]
        have hle := countOn_le_count L2idx J2' j
        rwa [listOfCounts_count, if_pos hj] at hle
      · have hs1 : ∑ i ∈ Ipos, (c i).natAbs * (if i ∈ Ipos then countOn L1idx J1' i else 0) =
            ∑ i ∈ Ipos, (c i).natAbs * countOn L1idx J1' i :=
          Finset.sum_congr rfl (fun i hi => by simp [hi])
        have hs2 : ∑ j ∈ Ineg, (c j).natAbs * (if j ∈ Ineg then countOn L2idx J2' j else 0) =
            ∑ j ∈ Ineg, (c j).natAbs * countOn L2idx J2' j :=
          Finset.sum_congr rfl (fun j hj => by simp [hj])
        rw [hs1, hs2,
            sum_mul_countOn Ipos L1idx (fun x hx => listOfCounts_mem Ipos u2 hx) (fun i => (c i).natAbs) J1',
            sum_mul_countOn Ineg L2idx (fun x hx => listOfCounts_mem Ineg u hx) (fun j => (c j).natAbs) J2',
            hJ1'_sum, hJ2'_sum, hJ_eq]
      · left
        have hs : ∑ i ∈ Ipos, (if i ∈ Ipos then countOn L1idx J1' i else 0) =
            ∑ i ∈ Ipos, countOn L1idx J1' i :=
          Finset.sum_congr rfl (fun i hi => by simp [hi])
        rw [hs, sum_countOn_eq_card Ipos L1idx (fun x hx => listOfCounts_mem Ipos u2 hx) J1']
        simpa [J1'] using Finset.card_pos.mpr hJ1_ne
  -- Upper bound P <= D * M + r
  have hP_le : P ≤ D * M + r := by
    have hsum_le : ∑ i ∈ Ipos', (c i).natAbs * u i ≤ D * K := by
      simp only [K, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hci : (c i).natAbs ≤ D := by
        have := hcD i
        have h1 : ((c i).natAbs : ℤ) = |c i| := Int.natCast_natAbs (c i)
        omega
      exact Nat.mul_le_mul_right (u i) hci
    have h2 : a1 * ell ≤ D * ell := Nat.mul_le_mul_right ell ha1_le_D
    simp only [P, M]
    nlinarith
  have halg := one_row_algebra D a1 r H M P hr1 hra ha1_le_D hineq1 hineq2 hP_le
  -- Convert halg to real inequality
  have hsum_pos_z : (a1 : ℝ) * (∑ i ∈ Ipos, z i) = ((M * a1 + r : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hj1_pos, mul_add, hz1_val]
    have hK_eq : ∑ i ∈ Ipos', z i = (K : ℝ) := by
      simp only [K]; push_cast
      apply Finset.sum_congr rfl
      intro i hi; exact (hu_eq i (Finset.ne_of_mem_erase hi)).symm
    rw [hK_eq]
    simp only [M]; push_cast; ring
  have hsum_neg_z : ∑ j ∈ Ineg, z j = (H : ℝ) := by
    simp only [H]; push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ j1 := by
      intro heq
      have hcj : c j < 0 := (Finset.mem_filter.mp hj).2
      rw [heq] at hcj; omega
    exact (hu_eq j hjne).symm
  rw [hP_pos_real, hsum_neg_z]
  have ha1R_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1_pos
  have hD1 : 1 ≤ D := by omega
  have halgR : (D : ℝ) * (H : ℝ) * ((M * a1 + r : ℕ) : ℝ) ≤ ((D : ℝ) - 1) * (P : ℝ) * (a1 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr halg
    push_cast [hD1] at h ⊢
    exact h
  have hmul : (a1 : ℝ) * ((D : ℝ) * (∑ i ∈ Ipos, z i) * (H : ℝ)) ≤
      (a1 : ℝ) * (((D : ℝ) - 1) * (P : ℝ)) := by
    calc (a1 : ℝ) * ((D : ℝ) * (∑ i ∈ Ipos, z i) * (H : ℝ))
        = (D : ℝ) * (H : ℝ) * ((a1 : ℝ) * (∑ i ∈ Ipos, z i)) := by ring
      _ = (D : ℝ) * (H : ℝ) * ((M * a1 + r : ℕ) : ℝ) := by rw [hsum_pos_z]
      _ ≤ ((D : ℝ) - 1) * (P : ℝ) * (a1 : ℝ) := halgR
      _ = (a1 : ℝ) * (((D : ℝ) - 1) * (P : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul ha1R_pos

/-! ### Part 3: Unimodular 2-Row Projection and Bilinear Lift -/

private lemma exists_nonparallel_col {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 2)
    (a0 a1 : ℤ) (hne : a0 ≠ 0 ∨ a1 ≠ 0) :
    ∃ k : Fin n, cRow A a0 a1 k ≠ 0 := by
  by_contra hall
  push Not at hall
  let AQ : Matrix (Fin 2) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let phi : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y => (a0 : ℚ) * y 1 - (a1 : ℚ) * y 0
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }
  have hle : LinearMap.range AQ.mulVecLin ≤ LinearMap.ker phi := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change (a0 : ℚ) * (∑ k, (A 1 k : ℚ) * x k) - (a1 : ℚ) * (∑ k, (A 0 k : ℚ) * x k) = 0
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have hk : (a0 : ℚ) * (A 1 k : ℚ) - (a1 : ℚ) * (A 0 k : ℚ) = 0 := by
      exact_mod_cast hall k
    linear_combination x k * hk
  have hphi_ne : LinearMap.ker phi ≠ ⊤ := by
    intro htop
    rcases hne with h0 | h1
    · have hmem : (Pi.single 1 (1 : ℚ)) ∈ LinearMap.ker phi := by rw [htop]; trivial
      rw [LinearMap.mem_ker] at hmem
      have : (a0 : ℚ) = 0 := by simpa [phi] using hmem
      exact h0 (by exact_mod_cast this)
    · have hmem : (Pi.single 0 (1 : ℚ)) ∈ LinearMap.ker phi := by rw [htop]; trivial
      rw [LinearMap.mem_ker] at hmem
      have : -(a1 : ℚ) = 0 := by simpa [phi] using hmem
      exact h1 (by exact_mod_cast (neg_eq_zero.mp this))
  have hlt : Module.finrank ℚ (LinearMap.ker phi) < Module.finrank ℚ (Fin 2 → ℚ) :=
    Submodule.finrank_lt hphi_ne
  have hle_rk : AQ.rank ≤ Module.finrank ℚ (LinearMap.ker phi) := Submodule.finrank_mono hle
  have hfin2 : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by simp
  have hrk2 : AQ.rank = 2 := hrank
  omega

private lemma col_decomp_0 {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (a0 a1 p q : ℤ)
    (hbez : p * a0 + q * a1 = 1) (i : Fin n) :
    A 0 i = a0 * tCol A p q i - q * cRow A a0 a1 i := by
  unfold tCol cRow
  linear_combination -A 0 i * hbez

private lemma col_decomp_1 {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (a0 a1 p q : ℤ)
    (hbez : p * a0 + q * a1 = 1) (i : Fin n) :
    A 1 i = a1 * tCol A p q i + p * cRow A a0 a1 i := by
  unfold tCol cRow
  linear_combination -A 1 i * hbez

private lemma minor_eq_tCol_cRow {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (a0 a1 p q : ℤ)
    (hbez : p * a0 + q * a1 = 1) (r s : Fin n) :
    minor A ![r, s] = cRow A a0 a1 s * tCol A p q r - cRow A a0 a1 r * tCol A p q s := by
  unfold minor tCol cRow
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(A 0 r * A 1 s - A 0 s * A 1 r) * hbez

private lemma g_mul_cRow_eq_minor {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 : ℤ) (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0) (i : Fin n) :
    (g : ℤ) * cRow A a0 a1 i = minor A ![j0, i] := by
  unfold minor cRow
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ha0, ← ha1]
  ring

private lemma cRow_j0 {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 : ℤ) (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0) :
    cRow A a0 a1 j0 = 0 := by
  unfold cRow
  rw [← ha0, ← ha1]
  ring

private lemma tCol_j0 {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1) :
    tCol A p q j0 = (g : ℤ) := by
  unfold tCol
  rw [← ha0, ← ha1]
  linear_combination (g : ℤ) * hbez

private lemma ker_iff_real {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1) (u : Fin n → ℝ) :
    (∀ r : Fin 2, ∑ i, (A r i : ℝ) * u i = 0) ↔
      (∑ i, (cRow A a0 a1 i : ℝ) * u i = 0) ∧ (g : ℝ) * u j0 + tReal A p q j0 u = 0 := by
  have ht0 : tCol A p q j0 = (g : ℤ) := tCol_j0 A j0 g a0 a1 p q ha0 ha1 hbez
  have htsum : ∑ i, (tCol A p q i : ℝ) * u i = (g : ℝ) * u j0 + tReal A p q j0 u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), ht0]
    simp [tReal]
  constructor
  · intro hu
    constructor
    · have h : ∑ i, (cRow A a0 a1 i : ℝ) * u i =
          (a0 : ℝ) * (∑ i, (A 1 i : ℝ) * u i) - (a1 : ℝ) * (∑ i, (A 0 i : ℝ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; unfold cRow; push_cast; ring
      rw [h, hu 1, hu 0]; ring
    · rw [← htsum]
      have h : ∑ i, (tCol A p q i : ℝ) * u i =
          (p : ℝ) * (∑ i, (A 0 i : ℝ) * u i) + (q : ℝ) * (∑ i, (A 1 i : ℝ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; unfold tCol; push_cast; ring
      rw [h, hu 0, hu 1]; ring
  · rintro ⟨hc, ht⟩ r
    rw [← htsum] at ht
    fin_cases r
    · change ∑ i, (A 0 i : ℝ) * u i = 0
      have h : ∑ i, (A 0 i : ℝ) * u i =
          (a0 : ℝ) * (∑ i, (tCol A p q i : ℝ) * u i) - (q : ℝ) * (∑ i, (cRow A a0 a1 i : ℝ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hd : (A 0 i : ℝ) = (a0 : ℝ) * (tCol A p q i : ℝ) - (q : ℝ) * (cRow A a0 a1 i : ℝ) := by
          exact_mod_cast col_decomp_0 A a0 a1 p q hbez i
        rw [hd]; ring
      rw [h, ht, hc]; ring
    · change ∑ i, (A 1 i : ℝ) * u i = 0
      have h : ∑ i, (A 1 i : ℝ) * u i =
          (a1 : ℝ) * (∑ i, (tCol A p q i : ℝ) * u i) + (p : ℝ) * (∑ i, (cRow A a0 a1 i : ℝ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hd : (A 1 i : ℝ) = (a1 : ℝ) * (tCol A p q i : ℝ) + (p : ℝ) * (cRow A a0 a1 i : ℝ) := by
          exact_mod_cast col_decomp_1 A a0 a1 p q hbez i
        rw [hd]; ring
      rw [h, ht, hc]; ring

private lemma tReal_bilinear_bound {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ)
    (hΔ : ∀ f, |minor A f| ≤ Δ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (z : Fin n → ℝ) (hz0 : ∀ i, 0 ≤ z i)
    (hc_ker : ∑ i, (cRow A a0 a1 i : ℝ) * z i = 0)
    (hsupp : ∀ i, i ≠ j0 → 0 < z i → cRow A a0 a1 i ≠ 0) :
    let c := cRow A a0 a1
    let Ipos := Finset.univ.filter (fun i : Fin n => 0 < c i)
    let Ineg := Finset.univ.filter (fun i : Fin n => c i < 0)
    let P := ∑ i ∈ Ipos, (c i : ℝ) * z i
    P * |tReal A p q j0 z| ≤ (Δ : ℝ) * (∑ i ∈ Ipos, z i) * (∑ j ∈ Ineg, z j) := by
  intro c Ipos Ineg P
  have hdisj : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hcj0 : c j0 = 0 := cRow_j0 A j0 g a0 a1 ha0 ha1
  have hj0_notP : j0 ∉ Ipos := by simp [Ipos, hcj0]
  have hj0_notN : j0 ∉ Ineg := by simp [Ineg, hcj0]
  have hP_neg : ∑ j ∈ Ineg, (c j : ℝ) * z j = -P := by
    have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → (c i : ℝ) * z i = 0 := by
      intro i hi
      simp only [Finset.mem_union, Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have : c i = 0 := by omega
      simp [this]
    have h := hc_ker
    rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
        Finset.sum_union hdisj] at h
    linarith
  have ht_eq : tReal A p q j0 z =
      (∑ i ∈ Ipos, (tCol A p q i : ℝ) * z i) + (∑ j ∈ Ineg, (tCol A p q j : ℝ) * z j) := by
    unfold tReal
    have hsub_u : Ipos ∪ Ineg ⊆ Finset.univ.erase j0 := by
      intro i hi
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ i⟩
      intro heq; rw [heq] at hi
      rw [Finset.mem_union] at hi
      rcases hi with h | h
      · exact hj0_notP h
      · exact hj0_notN h
    rw [← Finset.sum_subset hsub_u]
    · exact Finset.sum_union hdisj
    · intro i hi hnot
      have hne : i ≠ j0 := Finset.ne_of_mem_erase hi
      have hc0 : c i = 0 := by
        simp only [Finset.mem_union, Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        omega
      have hz_eq : z i = 0 := by
        rcases eq_or_lt_of_le (hz0 i) with h | h
        · exact h.symm
        · exact (hsupp i hne h hc0).elim
      simp [hz_eq]
  have hbilin : P * (-tReal A p q j0 z) =
      ∑ i ∈ Ipos, ∑ j ∈ Ineg, z i * z j * (minor A ![i, j] : ℝ) := by
    have hterm : ∀ i ∈ Ipos, ∀ j ∈ Ineg,
        z i * z j * (minor A ![i, j] : ℝ) =
        ((c j : ℝ) * z j) * ((tCol A p q i : ℝ) * z i) -
        ((c i : ℝ) * z i) * ((tCol A p q j : ℝ) * z j) := by
      intro i _ j _
      have hm : (minor A ![i, j] : ℝ) =
          (c j : ℝ) * (tCol A p q i : ℝ) - (c i : ℝ) * (tCol A p q j : ℝ) := by
        exact_mod_cast minor_eq_tCol_cRow A a0 a1 p q hbez i j
      rw [hm]; ring
    symm
    calc ∑ i ∈ Ipos, ∑ j ∈ Ineg, z i * z j * (minor A ![i, j] : ℝ)
        = ∑ i ∈ Ipos, ∑ j ∈ Ineg,
            (((c j : ℝ) * z j) * ((tCol A p q i : ℝ) * z i) -
             ((c i : ℝ) * z i) * ((tCol A p q j : ℝ) * z j)) := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro j hj
          exact hterm i hi j hj
      _ = (∑ i ∈ Ipos, (∑ j ∈ Ineg, (c j : ℝ) * z j) * ((tCol A p q i : ℝ) * z i)) -
          (∑ i ∈ Ipos, ((c i : ℝ) * z i) * (∑ j ∈ Ineg, (tCol A p q j : ℝ) * z j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = (-P) * (∑ i ∈ Ipos, (tCol A p q i : ℝ) * z i) -
          P * (∑ j ∈ Ineg, (tCol A p q j : ℝ) * z j) := by
          rw [hP_neg, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = P * (-tReal A p q j0 z) := by
          rw [ht_eq]; ring
  have hP_nn : 0 ≤ P := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (by exact_mod_cast (Finset.mem_filter.mp hi).2.le) (hz0 i)
  have habs_eq : P * |tReal A p q j0 z| = |P * (-tReal A p q j0 z)| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hP_nn]
  rw [habs_eq, hbilin]
  calc |∑ i ∈ Ipos, ∑ j ∈ Ineg, z i * z j * (minor A ![i, j] : ℝ)|
      ≤ ∑ i ∈ Ipos, |∑ j ∈ Ineg, z i * z j * (minor A ![i, j] : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ipos, ∑ j ∈ Ineg, |z i * z j * (minor A ![i, j] : ℝ)| := by
        apply Finset.sum_le_sum; intro i _
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ipos, ∑ j ∈ Ineg, (Δ : ℝ) * (z i * z j) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul, abs_mul, abs_of_nonneg (hz0 i), abs_of_nonneg (hz0 j)]
        have hm : |(minor A ![i, j] : ℝ)| ≤ (Δ : ℝ) := by exact_mod_cast hΔ ![i, j]
        have hzz : 0 ≤ z i * z j := mul_nonneg (hz0 i) (hz0 j)
        nlinarith
    _ = (Δ : ℝ) * (∑ i ∈ Ipos, z i) * (∑ j ∈ Ineg, z j) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]

private lemma minimal_1row_t_bound {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 2)
    (hΔ : ∀ f, |minor A f| ≤ Δ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (_hg : 0 < g)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (u : Fin n → ℕ) (hu0 : u j0 = 0) (hne : ∃ i, 0 < u i)
    (hker : ∑ i, cRow A a0 a1 i * (u i : ℤ) = 0)
    (hmin : ∀ w : Fin n → ℕ, w j0 = 0 → (∀ i, w i ≤ u i) →
      (∑ i, cRow A a0 a1 i * (w i : ℤ) = 0) → (∃ i, 0 < w i) → w = u) :
    |tInt A p q j0 (fun i => (u i : ℤ))| ≤ (Δ : ℤ) := by
  by_cases hzero_col : ∃ i0, 0 < u i0 ∧ cRow A a0 a1 i0 = 0
  · obtain ⟨i0, hui0, hci0⟩ := hzero_col
    have hi0_ne : i0 ≠ j0 := by intro heq; rw [heq] at hui0; omega
    let w : Fin n → ℕ := Pi.single i0 1
    have hw_eq : w = u := by
      apply hmin w
      · simp [w, Pi.single_eq_of_ne hi0_ne.symm]
      · intro i
        by_cases h : i = i0
        · rw [h]; simp [w]; omega
        · simp [w, Pi.single_eq_of_ne h]
      · rw [Finset.sum_eq_single i0]
        · simp [w, hci0]
        · intro i _ hne; simp [w, Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ i0)).elim
      · exact ⟨i0, by simp [w]⟩
    have ht_val : tInt A p q j0 (fun i => (u i : ℤ)) = tCol A p q i0 := by
      rw [← hw_eq]
      unfold tInt
      rw [Finset.sum_eq_single i0]
      · simp [w]
      · intro i _ hne; simp [w, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hi0_ne, Finset.mem_univ i0⟩)).elim
    rw [ht_val]
    have hane : a0 ≠ 0 ∨ a1 ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hbez; omega
    obtain ⟨k, hck⟩ := exists_nonparallel_col A hrank a0 a1 hane
    have hm := minor_eq_tCol_cRow A a0 a1 p q hbez i0 k
    rw [hci0, zero_mul, sub_zero] at hm
    have hbd := hΔ ![i0, k]
    rw [hm, abs_mul] at hbd
    have hck1 : (1 : ℤ) ≤ |cRow A a0 a1 k| := Int.one_le_abs hck
    nlinarith [abs_nonneg (tCol A p q i0)]
  · push Not at hzero_col
    have hmin' : ∀ w : Fin n → ℕ, (∀ i, w i ≤ u i) →
        (∑ i, cRow A a0 a1 i * (w i : ℤ) = 0) → (∃ i, 0 < w i) → w = u := by
      intro w hle hkw hnw
      apply hmin w (Nat.eq_zero_of_le_zero (by have := hle j0; omega)) hle hkw hnw
    have hhk := hilbert_one_row_hk_le (cRow A a0 a1) u hne hker hzero_col hmin'
    let Ipos := Finset.univ.filter (fun i : Fin n => 0 < cRow A a0 a1 i)
    let Ineg := Finset.univ.filter (fun i : Fin n => cRow A a0 a1 i < 0)
    have hP_pos : 0 < ∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i := by
      obtain ⟨i0, hi0⟩ := hne
      have hci0 : cRow A a0 a1 i0 ≠ 0 := hzero_col i0 hi0
      rcases lt_or_gt_of_ne hci0 with hlt | hgt
      · have hpos_eq : (∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i) =
            ∑ j ∈ Ineg, (cRow A a0 a1 j).natAbs * u j := by
          have hdisj : Disjoint Ipos Ineg := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          have hsub : ∀ i : Fin n, i ∉ Ipos ∪ Ineg → cRow A a0 a1 i * (u i : ℤ) = 0 := by
            intro i hi
            simp only [Finset.mem_union, Ipos, Ineg, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have : cRow A a0 a1 i = 0 := by omega
            simp [this]
          have h := hker
          rw [← Finset.sum_subset (Finset.subset_univ (Ipos ∪ Ineg)) (fun i _ hi => hsub i hi),
              Finset.sum_union hdisj] at h
          have hp : ∑ i ∈ Ipos, cRow A a0 a1 i * (u i : ℤ) =
              ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℤ) := by
            push_cast; apply Finset.sum_congr rfl; intro i hi
            rw [abs_of_pos (Finset.mem_filter.mp hi).2]
          have hn : ∑ j ∈ Ineg, cRow A a0 a1 j * (u j : ℤ) =
              -((∑ j ∈ Ineg, (cRow A a0 a1 j).natAbs * u j : ℕ) : ℤ) := by
            push_cast; rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j hj
            rw [abs_of_neg (Finset.mem_filter.mp hj).2]; ring
          rw [hp, hn] at h; omega
        rw [hpos_eq]
        exact lt_of_lt_of_le (Nat.mul_pos (Int.natAbs_pos.mpr hci0) hi0)
          (Finset.single_le_sum (f := fun j => (cRow A a0 a1 j).natAbs * u j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hlt⟩))
      · exact lt_of_lt_of_le (Nat.mul_pos (Int.natAbs_pos.mpr hci0) hi0)
          (Finset.single_le_sum (f := fun i => (cRow A a0 a1 i).natAbs * u i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hgt⟩))
    have hbil := tReal_bilinear_bound A Δ hΔ j0 g a0 a1 p q ha0 ha1 hbez (fun i => (u i : ℝ))
      (fun i => Nat.cast_nonneg _) (by exact_mod_cast hker)
      (fun i _ hpos => hzero_col i (by exact_mod_cast hpos))
    have hP_cast : ∑ i ∈ Ipos, (cRow A a0 a1 i : ℝ) * (u i : ℝ) =
        ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) := by
      push_cast; apply Finset.sum_congr rfl; intro i hi
      have h1 : ((cRow A a0 a1 i).natAbs : ℤ) = cRow A a0 a1 i :=
        Int.natAbs_of_nonneg (Finset.mem_filter.mp hi).2.le
      have h2 : ((cRow A a0 a1 i).natAbs : ℝ) = (cRow A a0 a1 i : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ), h1]
      rw [h2]
    have ht_cast : tReal A p q j0 (fun i => (u i : ℝ)) =
        (tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) := by
      unfold tReal tInt; push_cast; rfl
    have hhkR : (∑ i ∈ Ipos, (u i : ℝ)) * (∑ j ∈ Ineg, (u j : ℝ)) ≤
        ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hhk
      simpa only [Nat.cast_mul, Nat.cast_sum] using h
    dsimp only at hbil
    rw [hP_cast, ht_cast] at hbil
    have hPR_pos : (0 : ℝ) < ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) := by
      exact_mod_cast hP_pos
    have hleR : |(tInt A p q j0 (fun i => (u i : ℤ)) : ℝ)| ≤ (Δ : ℝ) := by
      have h1 : ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) *
          |(tInt A p q j0 (fun i => (u i : ℤ)) : ℝ)| ≤
          ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) * (Δ : ℝ) := by
        calc _ ≤ (Δ : ℝ) * (∑ i ∈ Ipos, (u i : ℝ)) * (∑ j ∈ Ineg, (u j : ℝ)) := hbil
          _ = (Δ : ℝ) * ((∑ i ∈ Ipos, (u i : ℝ)) * (∑ j ∈ Ineg, (u j : ℝ))) := by ring
          _ ≤ (Δ : ℝ) * ((∑ i ∈ Ipos, (cRow A a0 a1 i).natAbs * u i : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hhkR (Nat.cast_nonneg _)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hPR_pos
    exact_mod_cast hleR

/-! ### Part 4: Decomposition into Minimal Elements and Mod-`g` Pigeonhole -/

private lemma decompose_minimal_1row {n : ℕ} (c : Fin n → ℤ) (j0 : Fin n) (u : Fin n → ℕ)
    (hu0 : u j0 = 0) (hker : ∑ i, c i * (u i : ℤ) = 0) :
    ∃ L : List (Fin n → ℕ),
      (∀ v ∈ L, v j0 = 0 ∧ (∃ i, 0 < v i) ∧ (∑ i, c i * (v i : ℤ) = 0) ∧
        (∀ w : Fin n → ℕ, w j0 = 0 → (∀ i, w i ≤ v i) →
          (∑ i, c i * (w i : ℤ) = 0) → (∃ i, 0 < w i) → w = v)) ∧
      (∀ i, (L.map (fun v => v i)).sum = u i) := by
  classical
  suffices h : ∀ (N : ℕ) (u : Fin n → ℕ), (∑ i, u i) = N → u j0 = 0 →
      (∑ i, c i * (u i : ℤ) = 0) →
      ∃ L : List (Fin n → ℕ),
        (∀ v ∈ L, v j0 = 0 ∧ (∃ i, 0 < v i) ∧ (∑ i, c i * (v i : ℤ) = 0) ∧
          (∀ w : Fin n → ℕ, w j0 = 0 → (∀ i, w i ≤ v i) →
            (∑ i, c i * (w i : ℤ) = 0) → (∃ i, 0 < w i) → w = v)) ∧
        (∀ i, (L.map (fun v => v i)).sum = u i) by
    exact h (∑ i, u i) u rfl hu0 hker
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u hN hu0 hker
    by_cases h0 : ∀ i, u i = 0
    · exact ⟨[], by simp, fun i => by simp [h0 i]⟩
    · push Not at h0
      obtain ⟨i0, hi0⟩ := h0
      have hne : ∃ i, 0 < u i := ⟨i0, Nat.pos_of_ne_zero hi0⟩
      by_cases hmin : ∀ w : Fin n → ℕ, w j0 = 0 → (∀ i, w i ≤ u i) →
          (∑ i, c i * (w i : ℤ) = 0) → (∃ i, 0 < w i) → w = u
      · exact ⟨[u], fun v hv => by rw [List.mem_singleton.mp hv]; exact ⟨hu0, hne, hker, hmin⟩,
          fun i => by simp⟩
      · push Not at hmin
        obtain ⟨w, hw0, hwle, hwker, hwne, hwneq⟩ := hmin
        let r : Fin n → ℕ := fun i => u i - w i
        have hr_add : ∀ i, w i + r i = u i := fun i => Nat.add_sub_of_le (hwle i)
        have hsum_add : (∑ i, w i) + (∑ i, r i) = N := by
          rw [← Finset.sum_add_distrib, ← hN]
          exact Finset.sum_congr rfl (fun i _ => hr_add i)
        have hw_pos : 0 < ∑ i, w i := by
          obtain ⟨iw, hiw⟩ := hwne
          exact lt_of_lt_of_le hiw (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ iw))
        have hr_pos : 0 < ∑ i, r i := by
          by_contra hr0
          have hr_all : ∀ i, r i = 0 := by
            intro i
            have := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          apply hwneq
          funext i
          have := hr_add i
          have := hr_all i
          omega
        have hr_ker : ∑ i, c i * (r i : ℤ) = 0 := by
          have : (∑ i, c i * (w i : ℤ)) + (∑ i, c i * (r i : ℤ)) = ∑ i, c i * (u i : ℤ) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            have h1 : (w i : ℤ) + (r i : ℤ) = (u i : ℤ) := by exact_mod_cast hr_add i
            linear_combination c i * h1
          linarith
        obtain ⟨Lw, hLw, hLw_sum⟩ := ih (∑ i, w i) (by omega) w rfl hw0 hwker
        obtain ⟨Lr, hLr, hLr_sum⟩ := ih (∑ i, r i) (by omega) r rfl (by simp [r, hu0]) hr_ker
        refine ⟨Lw ++ Lr, fun v hv => ?_, fun i => ?_⟩
        · rw [List.mem_append] at hv
          rcases hv with h | h
          · exact hLw v h
          · exact hLr v h
        · rw [List.map_append, List.sum_append, hLw_sum i, hLr_sum i, hr_add i]

private lemma pigeonhole_mod_g_strict (g : ℕ) (hg : 0 < g) (L : List ℤ)
    (hlen : g < L.length) :
    ∃ a b : ℕ, a < b ∧ b < L.length ∧ (g : ℤ) ∣ ((L.take b).drop a).sum := by
  let f : Fin L.length → Fin g := fun r =>
    ⟨((L.take r.val).sum % (g : ℤ)).toNat, by
      have hnn : 0 ≤ (L.take r.val).sum % (g : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (L.take r.val).sum % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hcard : Fintype.card (Fin g) < Fintype.card (Fin L.length) := by simpa using hlen
  obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : p.val < q.val ∨ q.val < p.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hpq)
  obtain ⟨a, b, hab, hblt, hmod⟩ : ∃ a b : ℕ, a < b ∧ b < L.length ∧
      (L.take a).sum % (g : ℤ) = (L.take b).sum % (g : ℤ) := by
    have hto : ∀ r1 r2 : Fin L.length, f r1 = f r2 →
        (L.take r1.val).sum % (g : ℤ) = (L.take r2.val).sum % (g : ℤ) := by
      intro r1 r2 h
      have hval : ((L.take r1.val).sum % (g : ℤ)).toNat = ((L.take r2.val).sum % (g : ℤ)).toNat :=
        congrArg Fin.val h
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (L.take r1.val).sum (by omega : (g : ℤ) ≠ 0))
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (L.take r2.val).sum (by omega : (g : ℤ) ≠ 0))
      omega
    rcases hlt_or with h | h
    · exact ⟨p.val, q.val, h, q.isLt, hto p q heq⟩
    · exact ⟨q.val, p.val, h, p.isLt, hto q p heq.symm⟩
  refine ⟨a, b, hab, hblt, ?_⟩
  have hsplit : L.take a ++ (L.take b).drop a = L.take b := by
    have h1 : (L.take b).take a = L.take a := by rw [List.take_take, Nat.min_eq_left hab.le]
    conv_lhs => rw [← h1]
    exact List.take_append_drop a (L.take b)
  have hsum : (L.take a).sum + ((L.take b).drop a).sum = (L.take b).sum := by
    rw [← List.sum_append, hsplit]
  have hdvd := Int.ModEq.dvd hmod
  convert hdvd using 1
  linarith

private lemma pigeonhole_mod_g_le (g : ℕ) (hg : 0 < g) (L : List ℤ)
    (hlen : g ≤ L.length) :
    ∃ a b : ℕ, a < b ∧ b ≤ L.length ∧ (g : ℤ) ∣ ((L.take b).drop a).sum := by
  let f : Fin (L.length + 1) → Fin g := fun r =>
    ⟨((L.take r.val).sum % (g : ℤ)).toNat, by
      have hnn : 0 ≤ (L.take r.val).sum % (g : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (L.take r.val).sum % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hcard : Fintype.card (Fin g) < Fintype.card (Fin (L.length + 1)) := by simp; omega
  obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : p.val < q.val ∨ q.val < p.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hpq)
  obtain ⟨a, b, hab, hble, hmod⟩ : ∃ a b : ℕ, a < b ∧ b ≤ L.length ∧
      (L.take a).sum % (g : ℤ) = (L.take b).sum % (g : ℤ) := by
    have hto : ∀ r1 r2 : Fin (L.length + 1), f r1 = f r2 →
        (L.take r1.val).sum % (g : ℤ) = (L.take r2.val).sum % (g : ℤ) := by
      intro r1 r2 h
      have hval : ((L.take r1.val).sum % (g : ℤ)).toNat = ((L.take r2.val).sum % (g : ℤ)).toNat :=
        congrArg Fin.val h
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (L.take r1.val).sum (by omega : (g : ℤ) ≠ 0))
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (L.take r2.val).sum (by omega : (g : ℤ) ≠ 0))
      omega
    rcases hlt_or with h | h
    · exact ⟨p.val, q.val, h, Nat.lt_succ_iff.mp q.isLt, hto p q heq⟩
    · exact ⟨q.val, p.val, h, Nat.lt_succ_iff.mp p.isLt, hto q p heq.symm⟩
  refine ⟨a, b, hab, hble, ?_⟩
  have hsplit : L.take a ++ (L.take b).drop a = L.take b := by
    have h1 : (L.take b).take a = L.take a := by rw [List.take_take, Nat.min_eq_left hab.le]
    conv_lhs => rw [← h1]
    exact List.take_append_drop a (L.take b)
  have hsum : (L.take a).sum + ((L.take b).drop a).sum = (L.take b).sum := by
    rw [← List.sum_append, hsplit]
  have hdvd := Int.ModEq.dvd hmod
  convert hdvd using 1
  linarith

private lemma sublist_sum_le_list_sum {n : ℕ} (L : List (Fin n → ℕ)) (a b : ℕ) (i : Fin n) :
    (((L.take b).drop a).map (fun v => v i)).sum ≤ (L.map (fun v => v i)).sum := by
  have h1 := List.take_append_drop b L
  have h2 := List.take_append_drop a (L.take b)
  have hs1 : (L.map (fun v => v i)).sum =
      ((L.take b).map (fun v => v i)).sum + ((L.drop b).map (fun v => v i)).sum := by
    conv_lhs => rw [← h1, List.map_append, List.sum_append]
  have hs2 : ((L.take b).map (fun v => v i)).sum =
      (((L.take b).take a).map (fun v => v i)).sum + (((L.take b).drop a).map (fun v => v i)).sum := by
    conv_lhs => rw [← h2, List.map_append, List.sum_append]
  omega

private lemma minimal_2row_j0_bound {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 2)
    (hΔ : ∀ f, |minor A f| ≤ Δ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (hg : 0 < g)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (h : Fin n → ℤ) (hker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h i : ℝ) = 0)
    (hnn : ∀ i, i ≠ j0 → 0 ≤ h i)
    (hne : ∃ i, i ≠ j0 ∧ 0 < h i)
    (hmin : ∀ h' : Fin n → ℤ, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h' i : ℝ) = 0) →
      (∀ i, i ≠ j0 → 0 ≤ h' i ∧ h' i ≤ h i) → (∃ i, i ≠ j0 ∧ 0 < h' i) → h' = h) :
    |h j0| ≤ (Δ : ℤ) := by
  let u : Fin n → ℕ := fun i => if i = j0 then 0 else (h i).toNat
  have hu_eq : ∀ i, i ≠ j0 → (u i : ℤ) = h i := by
    intro i hi; simp [u, hi, Int.toNat_of_nonneg (hnn i hi)]
  have hker_ct := (ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez (fun i => (h i : ℝ))).mp hker
  have hu_ker : ∑ i, cRow A a0 a1 i * (u i : ℤ) = 0 := by
    have hR : ∑ i, (cRow A a0 a1 i : ℝ) * (u i : ℝ) = ∑ i, (cRow A a0 a1 i : ℝ) * (h i : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hij : i = j0
      · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
      · have : (u i : ℝ) = (h i : ℝ) := by exact_mod_cast hu_eq i hij
        rw [this]
    have h0 : ∑ i, (cRow A a0 a1 i : ℝ) * (u i : ℝ) = 0 := by rw [hR, hker_ct.1]
    exact_mod_cast h0
  obtain ⟨L, hL_prop, hL_sum⟩ := decompose_minimal_1row (cRow A a0 a1) j0 u (by simp [u]) hu_ker
  have hL_len_le : L.length ≤ g := by
    by_contra hgt
    push Not at hgt
    let tL : List ℤ := L.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))
    have htL_len : g < tL.length := by simpa [tL] using hgt
    obtain ⟨a, b, hab, hblt, hdvd⟩ := pigeonhole_mod_g_strict g hg tL htL_len
    have hbltL : b < L.length := by simpa [tL] using hblt
    let S := (L.take b).drop a
    have hS_ne : S ≠ [] := by
      have hlen : S.length = b - a := by
        simp [S, List.length_drop, List.length_take, Nat.min_eq_left hbltL.le]
      intro hempty; rw [hempty] at hlen; simp at hlen; omega
    let w : Fin n → ℕ := fun i => (S.map (fun v => v i)).sum
    have hw_j0 : w j0 = 0 := by
      simp only [w]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      have hvL : v ∈ L := List.mem_of_mem_take (List.mem_of_mem_drop hv)
      exact (hL_prop v hvL).1
    have hw_le : ∀ i, w i ≤ u i := by
      intro i
      rw [← hL_sum i]
      exact sublist_sum_le_list_sum L a b i
    have hw_ne : ∃ i, i ≠ j0 ∧ 0 < w i := by
      cases hS_eq : S with
      | nil => exact (hS_ne hS_eq).elim
      | cons v0 rest =>
        have hv0L : v0 ∈ L := by
          have : v0 ∈ S := by rw [hS_eq]; simp
          exact List.mem_of_mem_take (List.mem_of_mem_drop this)
        obtain ⟨hv0_j0, ⟨i0, hi0⟩, _, _⟩ := hL_prop v0 hv0L
        have hi0_ne : i0 ≠ j0 := by intro heq; rw [heq] at hi0; omega
        refine ⟨i0, hi0_ne, ?_⟩
        simp only [w, hS_eq, List.map_cons, List.sum_cons]
        omega
    have hw_lt : ∃ i, i ≠ j0 ∧ w i < u i := by
      let vLast := L[b]'hbltL
      have hvLastL : vLast ∈ L := List.getElem_mem hbltL
      obtain ⟨hvL_j0, ⟨iL, hiL⟩, _, _⟩ := hL_prop vLast hvLastL
      have hiL_ne : iL ≠ j0 := by intro heq; rw [heq] at hiL; omega
      refine ⟨iL, hiL_ne, ?_⟩
      have hsplit1 : L.take b ++ L.drop b = L := List.take_append_drop b L
      have hsplit2 : (L.take b).take a ++ S = L.take b := List.take_append_drop a (L.take b)
      have hdrop_mem : vLast ∈ L.drop b := by
        have h : (L.drop b)[0]'(by simp [hbltL]) = L[b]'hbltL := by simp
        dsimp only [vLast]; rw [← h]; exact List.getElem_mem _
      have hdrop_pos : 0 < ((L.drop b).map (fun v => v iL)).sum := by
        have hmem_m : vLast iL ∈ (L.drop b).map (fun v => v iL) := List.mem_map_of_mem hdrop_mem
        exact lt_of_lt_of_le hiL (List.le_sum_of_mem hmem_m)
      have hsum_all : (L.map (fun v => v iL)).sum =
          (((L.take b).take a).map (fun v => v iL)).sum + w iL +
          ((L.drop b).map (fun v => v iL)).sum := by
        conv_lhs => rw [← hsplit1, ← hsplit2, List.map_append, List.map_append,
          List.sum_append, List.sum_append]
      rw [← hL_sum iL]
      omega
    have hw_c : ∑ i, cRow A a0 a1 i * (w i : ℤ) = 0 := by
      have hlin : ∀ l : List (Fin n → ℕ),
          (∀ v ∈ l, ∑ i, cRow A a0 a1 i * (v i : ℤ) = 0) →
          ∑ i, cRow A a0 a1 i * (((l.map (fun v => v i)).sum : ℕ) : ℤ) = 0 := by
        intro l
        induction l with
        | nil => simp
        | cons v t ih =>
          intro hvt
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
          rw [hvt v (by simp), ih (fun v' hv' => hvt v' (by simp [hv'])), add_zero]
      exact hlin S (fun v hv => (hL_prop v (List.mem_of_mem_take (List.mem_of_mem_drop hv))).2.2.1)
    have hw_t : tInt A p q j0 (fun i => (w i : ℤ)) = ((tL.take b).drop a).sum := by
      have hlin : ∀ l : List (Fin n → ℕ),
          tInt A p q j0 (fun i => (((l.map (fun v => v i)).sum : ℕ) : ℤ)) =
          (l.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum := by
        intro l
        induction l with
        | nil => simp [tInt]
        | cons v t ih =>
          simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
          rw [ih]
      rw [hlin S]
      simp [S, tL, List.map_drop, List.map_take]
    obtain ⟨m, hm⟩ := hdvd
    let h' : Fin n → ℤ := fun i => if i = j0 then -m else (w i : ℤ)
    have hh'_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h' i : ℝ) = 0 := by
      rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
      constructor
      · have h1 : ∑ i, (cRow A a0 a1 i : ℝ) * (h' i : ℝ) =
            ∑ i, (cRow A a0 a1 i : ℝ) * (w i : ℝ) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hij : i = j0
          · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
          · simp [h', hij]
        rw [h1]; exact_mod_cast hw_c
      · have h2 : tReal A p q j0 (fun i => (h' i : ℝ)) =
            (tInt A p q j0 (fun i => (w i : ℤ)) : ℝ) := by
          unfold tReal tInt; push_cast
          apply Finset.sum_congr rfl; intro i hi
          simp [h', Finset.ne_of_mem_erase hi]
        rw [h2, hw_t, hm]
        simp only [h', ↓reduceIte, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
        ring
    have hh'_eq := hmin h' hh'_ker
      (fun i hi => ⟨by simp [h', hi], by rw [← hu_eq i hi]; simp [h', hi, hw_le i]⟩)
      (by obtain ⟨i0, hi0_ne, hi0⟩ := hw_ne; exact ⟨i0, hi0_ne, by simp [h', hi0_ne, hi0]⟩)
    obtain ⟨iL, hiL_ne, hiL_lt⟩ := hw_lt
    have hcontra := congrFun hh'_eq iL
    simp only [h', hiL_ne, ↓reduceIte] at hcontra
    rw [← hu_eq iL hiL_ne] at hcontra
    omega
  -- Now bound |g * h j0| = |tInt u| <= sum |tInt v| <= L.length * Δ <= g * Δ
  have ht_sum_eq : tInt A p q j0 (fun i => (u i : ℤ)) =
      (L.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum := by
    have hlin : ∀ l : List (Fin n → ℕ),
        tInt A p q j0 (fun i => (((l.map (fun v => v i)).sum : ℕ) : ℤ)) =
        (l.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum := by
      intro l
      induction l with
      | nil => simp [tInt]
      | cons v t ih =>
        simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
        rw [ih]
    have hcongr : tInt A p q j0 (fun i => (u i : ℤ)) =
        tInt A p q j0 (fun i => (((L.map (fun v => v i)).sum : ℕ) : ℤ)) := by
      unfold tInt
      apply Finset.sum_congr rfl; intro i _; dsimp only; rw [hL_sum i]
    rw [hcongr, hlin L]
  have hgh : (g : ℤ) * h j0 = -tInt A p q j0 (fun i => (u i : ℤ)) := by
    have htR : tReal A p q j0 (fun i => (h i : ℝ)) =
        (tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) := by
      unfold tReal tInt; push_cast
      apply Finset.sum_congr rfl; intro i hi
      have : (u i : ℝ) = (h i : ℝ) := by exact_mod_cast hu_eq i (Finset.ne_of_mem_erase hi)
      rw [this]
    have h0 : (g : ℝ) * (h j0 : ℝ) + (tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) = 0 := by
      rw [← htR]; exact hker_ct.2
    have h0z : (g : ℤ) * h j0 + tInt A p q j0 (fun i => (u i : ℤ)) = 0 := by exact_mod_cast h0
    linarith
  have hsum_abs : |(L.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum| ≤
      (L.length : ℤ) * (Δ : ℤ) := by
    have hgen : ∀ l : List (Fin n → ℕ),
        (∀ v ∈ l, |tInt A p q j0 (fun i => (v i : ℤ))| ≤ (Δ : ℤ)) →
        |(l.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum| ≤ (l.length : ℤ) * (Δ : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons v t ih =>
        intro hvt
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := abs_add_le (tInt A p q j0 (fun i => (v i : ℤ)))
          ((t.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum)
        have h2 := hvt v (by simp)
        have h3 := ih (fun v' hv' => hvt v' (by simp [hv']))
        linarith
    apply hgen L
    intro v hv
    obtain ⟨hv0, hvne, hvker, hvmin⟩ := hL_prop v hv
    exact minimal_1row_t_bound A Δ hrank hΔ j0 g a0 a1 p q hg ha0 ha1 hbez v hv0 hvne hvker hvmin
  have hmul_le : (g : ℤ) * |h j0| ≤ (g : ℤ) * (Δ : ℤ) := by
    calc (g : ℤ) * |h j0| = |(g : ℤ) * h j0| := by rw [abs_mul, abs_of_pos (a := (g : ℤ)) (by exact_mod_cast hg)]
      _ = |tInt A p q j0 (fun i => (u i : ℤ))| := by rw [hgh, abs_neg]
      _ = |(L.map (fun v => tInt A p q j0 (fun i => (v i : ℤ)))).sum| := by rw [ht_sum_eq]
      _ ≤ (L.length : ℤ) * (Δ : ℤ) := hsum_abs
      _ ≤ (g : ℤ) * (Δ : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hL_len_le) (Int.natCast_nonneg Δ)
  exact le_of_mul_le_mul_left hmul_le (by exact_mod_cast hg)

private lemma decompose_minimal_2row {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (hg : 0 < g)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (w : Fin n → ℤ) (hwker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0)
    (hwnn : ∀ i, i ≠ j0 → 0 ≤ w i) :
    ∃ L : List (Fin n → ℤ),
      (∀ h ∈ L, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h i : ℝ) = 0) ∧
        (∀ i, i ≠ j0 → 0 ≤ h i) ∧
        (∃ i, i ≠ j0 ∧ 0 < h i) ∧
        (∀ h' : Fin n → ℤ, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h' i : ℝ) = 0) →
          (∀ i, i ≠ j0 → 0 ≤ h' i ∧ h' i ≤ h i) → (∃ i, i ≠ j0 ∧ 0 < h' i) → h' = h)) ∧
      (∀ i, (L.map (fun h => h i)).sum = w i) := by
  classical
  suffices h : ∀ (N : ℕ) (w : Fin n → ℤ),
      (∑ i ∈ Finset.univ.erase j0, (w i).toNat) = N →
      (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) →
      (∀ i, i ≠ j0 → 0 ≤ w i) →
      ∃ L : List (Fin n → ℤ),
        (∀ h ∈ L, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h i : ℝ) = 0) ∧
          (∀ i, i ≠ j0 → 0 ≤ h i) ∧
          (∃ i, i ≠ j0 ∧ 0 < h i) ∧
          (∀ h' : Fin n → ℤ, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h' i : ℝ) = 0) →
            (∀ i, i ≠ j0 → 0 ≤ h' i ∧ h' i ≤ h i) → (∃ i, i ≠ j0 ∧ 0 < h' i) → h' = h)) ∧
        (∀ i, (L.map (fun h => h i)).sum = w i) by
    exact h (∑ i ∈ Finset.univ.erase j0, (w i).toNat) w rfl hwker hwnn
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro w hN hwker hwnn
    by_cases h0 : ∀ i, i ≠ j0 → w i = 0
    · have hwj0 : w j0 = 0 := by
        have ht := ((ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez (fun i => (w i : ℝ))).mp hwker).2
        have htr : tReal A p q j0 (fun i => (w i : ℝ)) = 0 := by
          unfold tReal
          apply Finset.sum_eq_zero; intro i hi
          simp [h0 i (Finset.ne_of_mem_erase hi)]
        rw [htr, add_zero] at ht
        have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
        exact_mod_cast (mul_eq_zero.mp ht).resolve_left hgne
      refine ⟨[], by simp, fun i => ?_⟩
      by_cases hij : i = j0
      · rw [hij]; simp [hwj0]
      · simp [h0 i hij]
    · push Not at h0
      obtain ⟨i0, hi0_ne, hi0_nz⟩ := h0
      have hne : ∃ i, i ≠ j0 ∧ 0 < w i := ⟨i0, hi0_ne, lt_of_le_of_ne (hwnn i0 hi0_ne) (Ne.symm hi0_nz)⟩
      by_cases hmin : ∀ h' : Fin n → ℤ, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h' i : ℝ) = 0) →
          (∀ i, i ≠ j0 → 0 ≤ h' i ∧ h' i ≤ w i) → (∃ i, i ≠ j0 ∧ 0 < h' i) → h' = w
      · exact ⟨[w], fun h hh => by rw [List.mem_singleton.mp hh]; exact ⟨hwker, hwnn, hne, hmin⟩,
          fun i => by simp⟩
      · push Not at hmin
        obtain ⟨u, huker, hubox, hune, huneq⟩ := hmin
        let v : Fin n → ℤ := fun i => w i - u i
        have hvker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (v i : ℝ) = 0 := by
          intro r
          have h1 : ∑ i, (A r i : ℝ) * (v i : ℝ) =
              (∑ i, (A r i : ℝ) * (w i : ℝ)) - (∑ i, (A r i : ℝ) * (u i : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; simp [v]; ring
          rw [h1, hwker r, huker r, sub_zero]
        have hvnn : ∀ i, i ≠ j0 → 0 ≤ v i := fun i hi => by have := (hubox i hi).2; simp [v]; omega
        have hadd_nat : ∀ i ∈ Finset.univ.erase j0, (u i).toNat + (v i).toNat = (w i).toNat := by
          intro i hi
          have hne' := Finset.ne_of_mem_erase hi
          have h1 := (hubox i hne').1
          have h2 := (hubox i hne').2
          simp only [v]; omega
        have hsum_add : (∑ i ∈ Finset.univ.erase j0, (u i).toNat) +
            (∑ i ∈ Finset.univ.erase j0, (v i).toNat) = N := by
          rw [← Finset.sum_add_distrib, ← hN]
          exact Finset.sum_congr rfl hadd_nat
        have hu_pos : 0 < ∑ i ∈ Finset.univ.erase j0, (u i).toNat := by
          obtain ⟨iu, hiu_ne, hiu_pos⟩ := hune
          have hmem : iu ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hiu_ne, Finset.mem_univ _⟩
          have h1 : 0 < (u iu).toNat := by omega
          exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun k => (u k).toNat) (fun _ _ => Nat.zero_le _) hmem)
        have hv_pos : 0 < ∑ i ∈ Finset.univ.erase j0, (v i).toNat := by
          by_contra hv0
          have hv_zero : ∀ i, i ≠ j0 → v i = 0 := by
            intro i hi
            have hmem : i ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
            have hle := Finset.single_le_sum (f := fun k => (v k).toNat) (fun _ _ => Nat.zero_le _) hmem
            have hnnv := hvnn i hi
            omega
          have hvj0 : v j0 = 0 := by
            have ht := ((ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez (fun i => (v i : ℝ))).mp hvker).2
            have htr : tReal A p q j0 (fun i => (v i : ℝ)) = 0 := by
              unfold tReal; apply Finset.sum_eq_zero; intro i hi
              simp [hv_zero i (Finset.ne_of_mem_erase hi)]
            rw [htr, add_zero] at ht
            have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
            exact_mod_cast (mul_eq_zero.mp ht).resolve_left hgne
          apply huneq
          funext i
          by_cases hij : i = j0
          · rw [hij]; simp only [v] at hvj0; omega
          · have := hv_zero i hij; simp only [v] at this; omega
        obtain ⟨Lu, hLu, hLu_sum⟩ := ih (∑ i ∈ Finset.univ.erase j0, (u i).toNat) (by omega)
          u rfl huker (fun i hi => (hubox i hi).1)
        obtain ⟨Lv, hLv, hLv_sum⟩ := ih (∑ i ∈ Finset.univ.erase j0, (v i).toNat) (by omega)
          v rfl hvker hvnn
        refine ⟨Lu ++ Lv, fun h hh => ?_, fun i => ?_⟩
        · rw [List.mem_append] at hh
          rcases hh with h1 | h2
          · exact hLu h h1
          · exact hLv h h2
        · rw [List.map_append, List.sum_append, hLu_sum i, hLv_sum i]
          simp [v]

/-! ### Part 5: Vertex Maximizer on Unbounded-`j0` Polytope `Q_{j0}` -/

private lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have ex : ∃ k : ℕ, ∃ x, P x ∧ f x = k := by
    obtain ⟨x, hx⟩ := h; exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]; exact Nat.find_min' ex ⟨y, hy, rfl⟩

private lemma exists_vertex_Q {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (hg : 0 < g)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (v : Fin n → ℝ) (hv0 : ∀ i, 0 ≤ v i)
    (hv_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * v i = 0) :
    ∃ vt : Fin n → ℝ,
      v j0 ≤ vt j0 ∧
      (∀ i, i ≠ j0 → 0 ≤ vt i ∧ vt i ≤ (⌈v i⌉ : ℝ)) ∧
      (∀ r : Fin 2, ∑ i, (A r i : ℝ) * vt i = 0) ∧
      (∀ u : Fin n → ℝ,
        (∀ r : Fin 2, ∑ i, (A r i : ℝ) * u i = 0) →
        (∀ i, i ≠ j0 → 0 ≤ u i ∧ u i ≤ (⌈v i⌉ : ℝ)) →
        u j0 ≤ vt j0) ∧
      (∀ d : Fin n → ℝ,
        (∀ r : Fin 2, ∑ i, (A r i : ℝ) * d i = 0) →
        (∀ i, i ≠ j0 → ¬ (0 < vt i ∧ vt i < (⌈v i⌉ : ℝ)) → d i = 0) →
        d = 0) := by
  classical
  let cap : Fin n → ℤ := fun i => ⌈v i⌉
  let Q : Set (Fin n → ℝ) :=
    { u | (∀ r : Fin 2, ∑ i, (A r i : ℝ) * u i = 0) ∧
          ∀ i, i ≠ j0 → 0 ≤ u i ∧ u i ≤ (cap i : ℝ) }
  have hvQ : v ∈ Q := ⟨hv_ker, fun i _ => ⟨hv0 i, Int.le_ceil (v i)⟩⟩
  have hQ_compact : IsCompact Q := by
    let B0 : ℝ := (∑ i ∈ Finset.univ.erase j0, |(tCol A p q i : ℝ)| * |(cap i : ℝ)|) / (g : ℝ)
    let box : Set (Fin n → ℝ) :=
      Set.univ.pi (fun i => if i = j0 then Set.Icc (-B0) B0 else Set.Icc (0 : ℝ) (cap i : ℝ))
    have hbox_cpt : IsCompact box := isCompact_univ_pi (fun i => by split_ifs <;> exact isCompact_Icc)
    have hQ_sub : Q ⊆ box := by
      intro u hu i _
      dsimp only [box]
      split_ifs with hij
      · rw [hij]
        have ht := ((ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez u).mp hu.1).2
        have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
        have habs : (g : ℝ) * |u j0| ≤
            ∑ k ∈ Finset.univ.erase j0, |(tCol A p q k : ℝ)| * |(cap k : ℝ)| := by
          have h1 : (g : ℝ) * |u j0| = |tReal A p q j0 u| := by
            rw [← abs_of_pos hg_posR, ← abs_mul]
            have : (g : ℝ) * u j0 = -tReal A p q j0 u := by linarith
            rw [this, abs_neg]
          rw [h1]
          unfold tReal
          calc |∑ k ∈ Finset.univ.erase j0, (tCol A p q k : ℝ) * u k|
              ≤ ∑ k ∈ Finset.univ.erase j0, |(tCol A p q k : ℝ) * u k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.univ.erase j0, |(tCol A p q k : ℝ)| * |(cap k : ℝ)| := by
                apply Finset.sum_le_sum; intro k hk
                rw [abs_mul]
                have hku := hu.2 k (Finset.ne_of_mem_erase hk)
                have habs_u : |u k| ≤ |(cap k : ℝ)| := by
                  rw [abs_of_nonneg hku.1, abs_of_nonneg (le_trans hku.1 hku.2)]
                  exact hku.2
                exact mul_le_mul_of_nonneg_left habs_u (abs_nonneg _)
        have hleB : |u j0| ≤ B0 := (le_div_iff₀ hg_posR).mpr (by linarith)
        exact abs_le.mp hleB
      · exact hu.2 i hij
    have hQ_closed : IsClosed Q := by
      let K : Set (Fin n → ℝ) := ⋂ r : Fin 2, { u : Fin n → ℝ | ∑ i, (A r i : ℝ) * u i = 0 }
      let C : Set (Fin n → ℝ) :=
        ⋂ i ∈ Finset.univ.erase j0, { u : Fin n → ℝ | 0 ≤ u i ∧ u i ≤ (cap i : ℝ) }
      have hK : IsClosed K := isClosed_iInter fun r => isClosed_eq
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const
      have hC : IsClosed C := isClosed_biInter fun i _ =>
        (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
      have hQeq : Q = K ∩ C := by
        ext u
        simp only [Q, K, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hQeq]; exact hK.inter hC
    exact hbox_cpt.of_isClosed_subset hQ_closed hQ_sub
  obtain ⟨v0, hv0Q, hv0max⟩ :=
    hQ_compact.exists_isMaxOn ⟨v, hvQ⟩ (continuous_apply j0).continuousOn
  let M : ℝ := v0 j0
  let freeSet : (Fin n → ℝ) → Finset (Fin n) :=
    fun u => (Finset.univ.erase j0).filter (fun i => 0 < u i ∧ u i < (cap i : ℝ))
  obtain ⟨vt, ⟨hvtQ, hvtM⟩, hvtmin⟩ :=
    exists_min_nat (fun u => u ∈ Q ∧ u j0 = M) (fun u => (freeSet u).card) ⟨v0, hv0Q, rfl⟩
  refine ⟨vt, by rw [hvtM]; exact hv0max hvQ, hvtQ.2, hvtQ.1,
    fun u hu1 hu2 => by rw [hvtM]; exact hv0max ⟨hu1, hu2⟩, ?_⟩
  intro d hd_ker hd_supp
  by_contra hd_ne
  -- Step 1: d j0 = 0, otherwise moving along ±d strictly increases u j0 on Q
  have hdj0 : d j0 = 0 := by
    by_contra hne0
    let d' : Fin n → ℝ := if d j0 < 0 then -d else d
    have hd'_pos : 0 < d' j0 := by
      dsimp only [d']; split_ifs with h
      · simp; linarith
      · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne0)
    have hd'_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * d' i = 0 := by
      intro r; dsimp only [d']; split_ifs
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd_ker r, neg_zero]
      · exact hd_ker r
    have hd'_supp : ∀ i, i ≠ j0 → i ∉ freeSet vt → d' i = 0 := by
      intro i hi hnot
      have hnot' : ¬ (0 < vt i ∧ vt i < (cap i : ℝ)) := by
        intro h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, h⟩)
      dsimp only [d']; split_ifs
      · simp [hd_supp i hi hnot']
      · exact hd_supp i hi hnot'
    let t : ℝ := if hF : (freeSet vt).Nonempty then
      (freeSet vt).inf' hF (fun i => min (vt i) ((cap i : ℝ) - vt i) / (|d' i| + 1)) else 1
    have ht_pos : 0 < t := by
      dsimp only [t]; split_ifs with hF
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hfree := (Finset.mem_filter.mp hi).2
        exact div_pos (lt_min hfree.1 (sub_pos.mpr hfree.2)) (by positivity)
      · norm_num
    let u : Fin n → ℝ := fun i => vt i + t * d' i
    have huQ : u ∈ Q := by
      refine ⟨fun r => ?_, fun i hi => ?_⟩
      · have hsum : ∑ i, (A r i : ℝ) * u i =
            (∑ i, (A r i : ℝ) * vt i) + t * (∑ i, (A r i : ℝ) * d' i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; dsimp only [u]; ring
        rw [hsum, hvtQ.1 r, hd'_ker r, mul_zero, add_zero]
      · by_cases hmem : i ∈ freeSet vt
        · have hF : (freeSet vt).Nonempty := ⟨i, hmem⟩
          have htle : t ≤ min (vt i) ((cap i : ℝ) - vt i) / (|d' i| + 1) := by
            dsimp only [t]; rw [dif_pos hF]; exact Finset.inf'_le _ hmem
          have h1 : t * (|d' i| + 1) ≤ min (vt i) ((cap i : ℝ) - vt i) :=
            (le_div_iff₀ (by positivity : 0 < |d' i| + 1)).mp htle
          have h2 : t * |d' i| ≤ min (vt i) ((cap i : ℝ) - vt i) := by nlinarith
          have h3 : -|d' i| ≤ d' i := neg_abs_le (d' i)
          have h4 : d' i ≤ |d' i| := le_abs_self (d' i)
          have h5 : min (vt i) ((cap i : ℝ) - vt i) ≤ vt i := min_le_left _ _
          have h6 : min (vt i) ((cap i : ℝ) - vt i) ≤ (cap i : ℝ) - vt i := min_le_right _ _
          dsimp only [u]
          constructor <;> nlinarith
        · simp [u, hd'_supp i hi hmem, hvtQ.2 i hi]
    have hmax : u j0 ≤ M := hv0max huQ
    have hgt : M < u j0 := by dsimp only [u]; rw [← hvtM]; linarith [mul_pos ht_pos hd'_pos]
    linarith
  -- Step 2: Pivot along d preserving u j0 = M to strictly reduce (freeSet vt).card
  let T : Finset (Fin n) := (Finset.univ.erase j0).filter (fun i => d i ≠ 0)
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hd_ne
    funext i
    by_cases hij : i = j0
    · rw [hij]; exact hdj0
    · have hi : i ∉ T := by rw [h]; exact Finset.notMem_empty i
      simpa [T, hij] using hi
  have hT_sub : T ⊆ freeSet vt := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hne := Finset.ne_of_mem_erase hmem.1
    rw [Finset.mem_filter]
    refine ⟨hmem.1, ?_⟩
    by_contra hnot
    exact hmem.2 (hd_supp i hne hnot)
  let step : Fin n → ℝ := fun i => if 0 < d i then ((cap i : ℝ) - vt i) / d i else vt i / (-d i)
  have hstep_pos : ∀ i ∈ T, 0 < step i := by
    intro i hi
    have hfree := (Finset.mem_filter.mp (hT_sub hi)).2
    have hdne := (Finset.mem_filter.mp hi).2
    dsimp only [step]; split_ifs with h
    · exact div_pos (sub_pos.mpr hfree.2) h
    · exact div_pos hfree.1 (by have := lt_of_le_of_ne (not_lt.mp h) hdne; linarith)
  obtain ⟨istar, histarT, histar_min⟩ := Finset.exists_min_image T step hT_ne
  let t : ℝ := step istar
  have ht_pos : 0 < t := hstep_pos istar histarT
  let vt' : Fin n → ℝ := fun i => vt i + t * d i
  have hvt'Q : vt' ∈ Q := by
    refine ⟨fun r => ?_, fun i hi => ?_⟩
    · have hsum : ∑ i, (A r i : ℝ) * vt' i =
          (∑ i, (A r i : ℝ) * vt i) + t * (∑ i, (A r i : ℝ) * d i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; dsimp only [vt']; ring
      rw [hsum, hvtQ.1 r, hd_ker r, mul_zero, add_zero]
    · by_cases hmem : i ∈ T
      · have hfree := (Finset.mem_filter.mp (hT_sub hmem)).2
        have hdne := (Finset.mem_filter.mp hmem).2
        have htle : t ≤ step i := histar_min i hmem
        dsimp only [step] at htle
        dsimp only [vt']
        split_ifs at htle with hpos
        · have h1 : t * d i ≤ (cap i : ℝ) - vt i := (le_div_iff₀ hpos).mp htle
          constructor <;> nlinarith
        · have hneg : d i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdne
          have h1 : t * (-d i) ≤ vt i := (le_div_iff₀ (by linarith : 0 < -d i)).mp htle
          constructor <;> nlinarith
      · have hd0 : d i = 0 := by simpa [T, hi] using hmem
        simp [vt', hd0, hvtQ.2 i hi]
  have hvt'M : vt' j0 = M := by simp [vt', hdj0, hvtM]
  have hsub_free : freeSet vt' ⊆ freeSet vt := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hne := Finset.ne_of_mem_erase hmem.1
    by_contra hnot
    have hd0 : d i = 0 := by
      have hnot' : ¬ (0 < vt i ∧ vt i < (cap i : ℝ)) := by
        intro h; exact hnot (Finset.mem_filter.mpr ⟨hmem.1, h⟩)
      exact hd_supp i hne hnot'
    have hvteq : vt' i = vt i := by simp [vt', hd0]
    rw [hvteq] at hmem
    exact hnot (Finset.mem_filter.mpr hmem)
  have histar_not_free : istar ∉ freeSet vt' := by
    intro hmem
    have hfree := (Finset.mem_filter.mp hmem).2
    have hdne := (Finset.mem_filter.mp histarT).2
    dsimp only [vt', t, step] at hfree
    split_ifs at hfree with hpos
    · have : ((cap istar : ℝ) - vt istar) / d istar * d istar = (cap istar : ℝ) - vt istar :=
        div_mul_cancel₀ _ (ne_of_gt hpos)
      linarith
    · have hneg : d istar < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdne
      have : vt istar / (-d istar) * d istar = -vt istar := by
        have h1 : vt istar / (-d istar) * d istar = -(vt istar / (-d istar) * (-d istar)) := by ring
        rw [h1, div_mul_cancel₀ _ (by linarith : -d istar ≠ 0)]
      linarith
  have hcard_lt : (freeSet vt').card < (freeSet vt).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub_free, fun heq => histar_not_free (heq ▸ hT_sub histarT)⟩)
  have hle := hvtmin vt' ⟨hvt'Q, hvt'M⟩
  omega

private lemma vertex_free_card_le_one {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (hg : 0 < g)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (F : Finset (Fin n)) (hj0F : j0 ∉ F)
    (hvert : ∀ d : Fin n → ℝ,
      (∀ r : Fin 2, ∑ i, (A r i : ℝ) * d i = 0) →
      (∀ i, i ≠ j0 → i ∉ F → d i = 0) →
      d = 0) :
    F.card ≤ 1 ∧ ∀ j1 ∈ F, cRow A a0 a1 j1 ≠ 0 := by
  constructor
  · by_contra hgt
    push Not at hgt
    obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.mp hgt
    have hj1_ne : j1 ≠ j0 := fun h => hj0F (h ▸ hj1)
    have hj2_ne : j2 ≠ j0 := fun h => hj0F (h ▸ hj2)
    let c1 : ℝ := (cRow A a0 a1 j1 : ℝ)
    let c2 : ℝ := (cRow A a0 a1 j2 : ℝ)
    by_cases hc1 : c1 = 0
    · let d : Fin n → ℝ := fun i =>
        if i = j1 then (g : ℝ) else if i = j0 then -(tCol A p q j1 : ℝ) else 0
      have hd_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * d i = 0 := by
        rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
        constructor
        · rw [Finset.sum_eq_single j1]
          · simp [d, show (cRow A a0 a1 j1 : ℝ) = 0 from hc1]
          · intro i _ hne
            by_cases hij : i = j0
            · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
            · simp [d, hne, hij]
          · intro h; exact (h (Finset.mem_univ j1)).elim
        · have htr : tReal A p q j0 d = (tCol A p q j1 : ℝ) * (g : ℝ) := by
            unfold tReal
            rw [Finset.sum_eq_single j1]
            · simp [d]
            · intro i hi hne; simp [d, hne, Finset.ne_of_mem_erase hi]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩)).elim
          rw [htr]; simp [d, hj1_ne.symm]; ring
      have hd_supp : ∀ i, i ≠ j0 → i ∉ F → d i = 0 := by
        intro i hi hnot
        have hne1 : i ≠ j1 := fun h => hnot (h ▸ hj1)
        simp [d, hne1, hi]
      have hd0 := hvert d hd_ker hd_supp
      have hdj1 : d j1 = (g : ℝ) := by simp [d]
      simp only [hd0, Pi.zero_apply] at hdj1
      have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
      linarith
    · let d : Fin n → ℝ := fun i =>
        if i = j1 then (g : ℝ) * c2
        else if i = j2 then -(g : ℝ) * c1
        else if i = j0 then -(tCol A p q j1 : ℝ) * c2 + (tCol A p q j2 : ℝ) * c1
        else 0
      have hd_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * d i = 0 := by
        rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
        constructor
        · have hsub : ∀ i : Fin n, i ∉ ({j1, j2} : Finset (Fin n)) →
              (cRow A a0 a1 i : ℝ) * d i = 0 := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            by_cases hij : i = j0
            · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
            · simp [d, hi.1, hi.2, hij]
          rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) (fun i _ hi => hsub i hi),
              Finset.sum_pair h12]
          simp only [d, ↓reduceIte, h12.symm, c1, c2]
          ring
        · have htr : tReal A p q j0 d =
              (tCol A p q j1 : ℝ) * ((g : ℝ) * c2) + (tCol A p q j2 : ℝ) * (-(g : ℝ) * c1) := by
            unfold tReal
            have hsub : ({j1, j2} : Finset (Fin n)) ⊆ Finset.univ.erase j0 := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_pair h12]
              simp only [d, ↓reduceIte, h12.symm]
            · intro i hi hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp [d, hnot.1, hnot.2, Finset.ne_of_mem_erase hi]
          rw [htr]; simp only [d, hj1_ne.symm, hj2_ne.symm, ↓reduceIte]; ring
      have hd_supp : ∀ i, i ≠ j0 → i ∉ F → d i = 0 := by
        intro i hi hnot
        have hne1 : i ≠ j1 := fun h => hnot (h ▸ hj1)
        have hne2 : i ≠ j2 := fun h => hnot (h ▸ hj2)
        simp [d, hne1, hne2, hi]
      have hd0 := hvert d hd_ker hd_supp
      have hdj2 : d j2 = -(g : ℝ) * c1 := by simp [d, h12.symm]
      simp only [hd0, Pi.zero_apply] at hdj2
      have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
      have : c1 = 0 := by
        have h0 : (g : ℝ) * c1 = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left hgne
      exact hc1 this
  · intro j1 hj1 hc0
    have hj1_ne : j1 ≠ j0 := fun h => hj0F (h ▸ hj1)
    let d : Fin n → ℝ := fun i =>
      if i = j1 then (g : ℝ) else if i = j0 then -(tCol A p q j1 : ℝ) else 0
    have hd_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * d i = 0 := by
      rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
      constructor
      · rw [Finset.sum_eq_single j1]
        · simp [d, hc0]
        · intro i _ hne
          by_cases hij : i = j0
          · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
          · simp [d, hne, hij]
        · intro h; exact (h (Finset.mem_univ j1)).elim
      · have htr : tReal A p q j0 d = (tCol A p q j1 : ℝ) * (g : ℝ) := by
          unfold tReal
          rw [Finset.sum_eq_single j1]
          · simp [d]
          · intro i hi hne; simp [d, hne, Finset.ne_of_mem_erase hi]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩)).elim
        rw [htr]; simp [d, hj1_ne.symm]; ring
    have hd_supp : ∀ i, i ≠ j0 → i ∉ F → d i = 0 := by
      intro i hi hnot
      have hne1 : i ≠ j1 := fun h => hnot (h ▸ hj1)
      simp [d, hne1, hi]
    have hd0 := hvert d hd_ker hd_supp
    have hdj1 : d j1 = (g : ℝ) := by simp [d]
    simp only [hd0, Pi.zero_apply] at hdj1
    have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    linarith

/-! ### Part 6: Isolated One-Fractional-Coordinate Lifting and Main Assembly -/

private lemma bound_isolated_one_frac {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 2)
    (hΔ : ∀ f, |minor A f| ≤ Δ) (j0 : Fin n)
    (g : ℕ) (a0 a1 p q : ℤ) (hg : 0 < g) (hgΔ : g ≤ Δ)
    (ha0 : (g : ℤ) * a0 = A 0 j0) (ha1 : (g : ℤ) * a1 = A 1 j0)
    (hbez : p * a0 + q * a1 = 1)
    (j1 : Fin n) (hj1_ne : j1 ≠ j0) (hc1_ne : cRow A a0 a1 j1 ≠ 0)
    (v : Fin n → ℝ) (hv_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * v i = 0)
    (hv_nn : ∀ i, i ≠ j0 → 0 ≤ v i)
    (hv_int : ∀ i, i ≠ j0 → i ≠ j1 → ∃ k : ℕ, v i = (k : ℝ))
    (hv_frac : ¬ ∃ k : ℕ, v j1 = (k : ℝ))
    (hiso_2row : ∀ w : Fin n → ℤ,
      (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) →
      (∀ i, i ≠ j0 → 0 ≤ w i ∧ w i ≤ ⌈v i⌉) → w = 0) :
    v j0 ≤ (Δ : ℝ) - 1 := by
  classical
  -- Maximize (sum_{i != j0, j1} U i, U j1) over U in ker(cRow) with 0 <= U <= ceil(v)
  let cap : Fin n → ℕ := fun i => if i = j0 then 0 else ⌈v i⌉.toNat
  have hcap_eq : ∀ i, i ≠ j0 → (cap i : ℤ) = ⌈v i⌉ := by
    intro i hi; simp [cap, hi, Int.toNat_of_nonneg (Int.ceil_nonneg (hv_nn i hi))]
  let validU : (Fin n → ℕ) → Prop := fun U =>
    U j0 = 0 ∧ (∀ i, U i ≤ cap i) ∧ ∑ i, cRow A a0 a1 i * (U i : ℤ) = 0
  have hvalid0 : validU 0 := ⟨rfl, fun _ => Nat.zero_le _, by simp⟩
  let B : ℕ := cap j1 + 1
  let score : (Fin n → ℕ) → ℕ := fun U =>
    B * (∑ i ∈ (Finset.univ.erase j0).erase j1, U i) + U j1
  let maxScore : ℕ := B * (∑ i ∈ (Finset.univ.erase j0).erase j1, cap i) + cap j1
  have hscore_le : ∀ U, validU U → score U ≤ maxScore := by
    intro U hU
    have h1 : ∑ i ∈ (Finset.univ.erase j0).erase j1, U i ≤
        ∑ i ∈ (Finset.univ.erase j0).erase j1, cap i :=
      Finset.sum_le_sum (fun i _ => hU.2.1 i)
    have h2 : U j1 ≤ cap j1 := hU.2.1 j1
    simp only [score, maxScore]; nlinarith
  obtain ⟨Ustar, hUstar_v, hUstar_min⟩ :=
    exists_min_nat validU (fun U => maxScore - score U) ⟨0, hvalid0⟩
  have hUstar_max : ∀ U, validU U → score U ≤ score Ustar := by
    intro U hU
    have h1 := hUstar_min U hU
    have h2 := hscore_le U hU
    have h3 := hscore_le Ustar hUstar_v
    omega
  -- Decompose Ustar into minimal 1-row elements; length <= g - 1
  obtain ⟨L, hL_prop, hL_sum⟩ := decompose_minimal_1row (cRow A a0 a1) j0 Ustar hUstar_v.1 hUstar_v.2.2
  have hL_len_lt : L.length ≤ g - 1 := by
    by_contra hge
    have hlen : g ≤ L.length := by omega
    let tL : List ℤ := L.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))
    obtain ⟨a, b, hab, hble, hdvd⟩ := pigeonhole_mod_g_le g hg tL (by simpa [tL] using hlen)
    have hbleL : b ≤ L.length := by simpa [tL] using hble
    let S := (L.take b).drop a
    have hS_ne : S ≠ [] := by
      have hlenS : S.length = b - a := by
        simp [S, List.length_drop, List.length_take, Nat.min_eq_left hbleL]
      intro hempty; rw [hempty] at hlenS; simp at hlenS; omega
    let w : Fin n → ℕ := fun i => (S.map (fun u => u i)).sum
    have hw_ne : ∃ i, i ≠ j0 ∧ 0 < w i := by
      cases hS_eq : S with
      | nil => exact (hS_ne hS_eq).elim
      | cons u0 rest =>
        have hu0L : u0 ∈ L := List.mem_of_mem_take (List.mem_of_mem_drop (show u0 ∈ S by rw [hS_eq]; simp))
        obtain ⟨hu0_j0, ⟨i0, hi0⟩, _, _⟩ := hL_prop u0 hu0L
        have hi0_ne : i0 ≠ j0 := by intro heq; rw [heq] at hi0; omega
        exact ⟨i0, hi0_ne, by simp only [w, hS_eq, List.map_cons, List.sum_cons]; omega⟩
    have hw_le : ∀ i, w i ≤ Ustar i := fun i => by rw [← hL_sum i]; exact sublist_sum_le_list_sum L a b i
    have hw_c : ∑ i, cRow A a0 a1 i * (w i : ℤ) = 0 := by
      have hlin : ∀ l : List (Fin n → ℕ),
          (∀ u ∈ l, ∑ i, cRow A a0 a1 i * (u i : ℤ) = 0) →
          ∑ i, cRow A a0 a1 i * (((l.map (fun u => u i)).sum : ℕ) : ℤ) = 0 := by
        intro l; induction l with
        | nil => simp
        | cons u t ih =>
          intro h; simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
          rw [h u (by simp), ih (fun u' hu' => h u' (by simp [hu'])), add_zero]
      exact hlin S (fun u hu => (hL_prop u (List.mem_of_mem_take (List.mem_of_mem_drop hu))).2.2.1)
    have hw_t : tInt A p q j0 (fun i => (w i : ℤ)) = ((tL.take b).drop a).sum := by
      have hlin : ∀ l : List (Fin n → ℕ),
          tInt A p q j0 (fun i => (((l.map (fun u => u i)).sum : ℕ) : ℤ)) =
          (l.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))).sum := by
        intro l; induction l with
        | nil => simp [tInt]
        | cons u t ih =>
          simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
          rw [ih]
      rw [hlin S]; simp [S, tL, List.map_drop, List.map_take]
    obtain ⟨m, hm⟩ := hdvd
    let wZ : Fin n → ℤ := fun i => if i = j0 then -m else (w i : ℤ)
    have hwZ_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (wZ i : ℝ) = 0 := by
      rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
      constructor
      · have h1 : ∑ i, (cRow A a0 a1 i : ℝ) * (wZ i : ℝ) =
            ∑ i, (cRow A a0 a1 i : ℝ) * (w i : ℝ) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hij : i = j0
          · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
          · simp [wZ, hij]
        rw [h1]; exact_mod_cast hw_c
      · have h2 : tReal A p q j0 (fun i => (wZ i : ℝ)) = (tInt A p q j0 (fun i => (w i : ℤ)) : ℝ) := by
          unfold tReal tInt; push_cast
          apply Finset.sum_congr rfl; intro i hi; simp [wZ, Finset.ne_of_mem_erase hi]
        rw [h2, hw_t, hm]; simp [wZ]
    have hwZ_box : ∀ i, i ≠ j0 → 0 ≤ wZ i ∧ wZ i ≤ ⌈v i⌉ := by
      intro i hi
      simp only [wZ, hi, ↓reduceIte]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      rw [← hcap_eq i hi]
      exact Int.ofNat_le.mpr ((hw_le i).trans (hUstar_v.2.1 i))
    have hwZ0 := hiso_2row wZ hwZ_ker hwZ_box
    obtain ⟨i0, hi0_ne, hi0_pos⟩ := hw_ne
    have h0 := congrFun hwZ0 i0
    simp [wZ, hi0_ne] at h0
    omega
  -- Bound |tInt Ustar| <= (g - 1) * Δ
  have htU_bound : |tInt A p q j0 (fun i => (Ustar i : ℤ))| ≤ ((g - 1 : ℕ) : ℤ) * (Δ : ℤ) := by
    have ht_eq : tInt A p q j0 (fun i => (Ustar i : ℤ)) =
        (L.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))).sum := by
      have hlin : ∀ l : List (Fin n → ℕ),
          tInt A p q j0 (fun i => (((l.map (fun u => u i)).sum : ℕ) : ℤ)) =
          (l.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))).sum := by
        intro l; induction l with
        | nil => simp [tInt]
        | cons u t ih =>
          simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
          rw [ih]
      have hcongr : tInt A p q j0 (fun i => (Ustar i : ℤ)) =
          tInt A p q j0 (fun i => (((L.map (fun u => u i)).sum : ℕ) : ℤ)) := by
        unfold tInt; apply Finset.sum_congr rfl; intro i _; dsimp only; rw [hL_sum i]
      rw [hcongr, hlin L]
    rw [ht_eq]
    have hgen : ∀ l : List (Fin n → ℕ),
        (∀ u ∈ l, |tInt A p q j0 (fun i => (u i : ℤ))| ≤ (Δ : ℤ)) →
        |(l.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))).sum| ≤ (l.length : ℤ) * (Δ : ℤ) := by
      intro l; induction l with
      | nil => simp
      | cons u t ih =>
        intro hvt
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := abs_add_le (tInt A p q j0 (fun i => (u i : ℤ)))
          ((t.map (fun u => tInt A p q j0 (fun i => (u i : ℤ)))).sum)
        have h2 := hvt u (by simp)
        have h3 := ih (fun u' hu' => hvt u' (by simp [hu']))
        linarith
    have h1 := hgen L (fun u hu => by
      obtain ⟨hu0, hune, huker, humin⟩ := hL_prop u hu
      exact minimal_1row_t_bound A Δ hrank hΔ j0 g a0 a1 p q hg ha0 ha1 hbez u hu0 hune huker humin)
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL_len_lt) (Int.natCast_nonneg Δ))
  -- Remainder vector rem = v - Ustar (on i != j0); flip column j1 if v j1 < Ustar j1
  let s1 : ℤ := if (Ustar j1 : ℝ) ≤ v j1 then 1 else -1
  have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp only [s1]; split_ifs <;> simp
  have hs1_sq : s1 * s1 = 1 := by rcases hs1 with h | h <;> simp [h]
  let A' : Matrix (Fin 2) (Fin n) ℤ := Matrix.of fun r i => if i = j1 then s1 * A r i else A r i
  let z : Fin n → ℝ := fun i =>
    if i = j0 then v j0 + (tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) / (g : ℝ)
    else if i = j1 then (s1 : ℝ) * (v j1 - (Ustar j1 : ℝ))
    else v i - (Ustar i : ℝ)
  -- Basic properties of A'
  have hA'_j0 : ∀ r, A' r j0 = A r j0 := fun r => by simp [A', hj1_ne.symm]
  have ha0' : (g : ℤ) * a0 = A' 0 j0 := by rw [hA'_j0]; exact ha0
  have ha1' : (g : ℤ) * a1 = A' 1 j0 := by rw [hA'_j0]; exact ha1
  have hcRow' : ∀ i, cRow A' a0 a1 i = if i = j1 then s1 * cRow A a0 a1 i else cRow A a0 a1 i := by
    intro i; unfold cRow; simp only [A', Matrix.of_apply]; split_ifs <;> ring
  have htCol' : ∀ i, tCol A' p q i = if i = j1 then s1 * tCol A p q i else tCol A p q i := by
    intro i; unfold tCol; simp only [A', Matrix.of_apply]; split_ifs <;> ring
  have hΔ' : ∀ f, |minor A' f| ≤ Δ := by
    intro f
    have hsub : A'.submatrix id f =
        (A.submatrix id f) * Matrix.diagonal (fun k : Fin 2 => if f k = j1 then s1 else 1) := by
      ext r k; simp only [A', Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.mul_diagonal]
      split_ifs <;> ring
    have hdet : minor A' f = minor A f * ∏ k : Fin 2, (if f k = j1 then s1 else 1) := by
      unfold minor; rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    rw [hdet, abs_mul, Finset.abs_prod]
    have hprod1 : ∏ k : Fin 2, |(if f k = j1 then s1 else 1 : ℤ)| = 1 := by
      apply Finset.prod_eq_one; intro k _
      split_ifs
      · rcases hs1 with h | h <;> simp [h]
      · simp
    rw [hprod1, mul_one]; exact hΔ f
  -- Check z properties
  have hz_nn : ∀ i, i ≠ j0 → 0 ≤ z i := by
    intro i hi
    by_cases hij1 : i = j1
    · rw [hij1]
      simp only [z, hj1_ne, ↓reduceIte, s1]
      split_ifs with hle
      · push_cast; linarith
      · push_cast; linarith [not_le.mp hle]
    · simp only [z, hi, hij1, ↓reduceIte]
      obtain ⟨k, hk⟩ := hv_int i hi hij1
      have hceil : (cap i : ℤ) = (k : ℤ) := by rw [hcap_eq i hi, hk, Int.ceil_natCast]
      have hle : Ustar i ≤ k := by have := hUstar_v.2.1 i; omega
      have hleR : (Ustar i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
      linarith
  have hz_int : ∀ i, i ≠ j0 → i ≠ j1 → ∃ k : ℕ, z i = (k : ℝ) := by
    intro i hi hij1
    obtain ⟨k, hk⟩ := hv_int i hi hij1
    have hceil : (cap i : ℤ) = (k : ℤ) := by rw [hcap_eq i hi, hk, Int.ceil_natCast]
    have hle : Ustar i ≤ k := by have := hUstar_v.2.1 i; omega
    refine ⟨k - Ustar i, ?_⟩
    simp only [z, hi, hij1, ↓reduceIte, hk]
    rw [Nat.cast_sub hle]
  have hz_frac : ¬ ∃ k : ℕ, z j1 = (k : ℝ) := by
    rintro ⟨k, hk⟩
    simp only [z, hj1_ne, ↓reduceIte] at hk
    dsimp only [s1] at hk
    split_ifs at hk with hle
    · push_cast at hk
      exact hv_frac ⟨k + Ustar j1, by push_cast; linarith⟩
    · push_cast at hk
      have hle_u : k ≤ Ustar j1 := by
        have hnn : 0 ≤ v j1 := hv_nn j1 hj1_ne
        have : (k : ℝ) ≤ (Ustar j1 : ℝ) := by linarith
        exact_mod_cast this
      exact hv_frac ⟨Ustar j1 - k, by rw [Nat.cast_sub hle_u]; linarith⟩
  have hz_ker_ct : (∑ i, (cRow A' a0 a1 i : ℝ) * z i = 0) ∧
      (g : ℝ) * z j0 + tReal A' p q j0 z = 0 := by
    have hvk := (ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez v).mp hv_ker
    have hs1R2 : (s1 : ℝ) * (s1 : ℝ) = 1 := by exact_mod_cast hs1_sq
    constructor
    · have hsum : ∑ i, (cRow A' a0 a1 i : ℝ) * z i =
          (∑ i, (cRow A a0 a1 i : ℝ) * v i) - (∑ i, (cRow A a0 a1 i : ℝ) * (Ustar i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        by_cases hij0 : i = j0
        · rw [hij0]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1, cRow_j0 A' j0 g a0 a1 ha0' ha1']
        · by_cases hij1 : i = j1
          · rw [hij1]
            simp only [hcRow', z, hj1_ne, ↓reduceIte, Int.cast_mul]
            calc (s1 : ℝ) * (cRow A a0 a1 j1 : ℝ) * ((s1 : ℝ) * (v j1 - (Ustar j1 : ℝ)))
                = ((s1 : ℝ) * (s1 : ℝ)) * (cRow A a0 a1 j1 : ℝ) * (v j1 - (Ustar j1 : ℝ)) := by ring
              _ = (cRow A a0 a1 j1 : ℝ) * v j1 - (cRow A a0 a1 j1 : ℝ) * (Ustar j1 : ℝ) := by
                  rw [hs1R2]; ring
          · simp only [hcRow', z, hij0, hij1, ↓reduceIte]; ring
      rw [hsum, hvk.1]
      have hU0 : ∑ i, (cRow A a0 a1 i : ℝ) * (Ustar i : ℝ) = 0 := by exact_mod_cast hUstar_v.2.2
      rw [hU0, sub_zero]
    · have htr : tReal A' p q j0 z =
          tReal A p q j0 v - (tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) := by
        unfold tReal tInt; push_cast
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i hi
        have hij0 : i ≠ j0 := Finset.ne_of_mem_erase hi
        by_cases hij1 : i = j1
        · rw [hij1]
          simp only [htCol', z, hj1_ne, ↓reduceIte, Int.cast_mul]
          calc (s1 : ℝ) * (tCol A p q j1 : ℝ) * ((s1 : ℝ) * (v j1 - (Ustar j1 : ℝ)))
              = ((s1 : ℝ) * (s1 : ℝ)) * (tCol A p q j1 : ℝ) * (v j1 - (Ustar j1 : ℝ)) := by ring
            _ = (tCol A p q j1 : ℝ) * v j1 - (tCol A p q j1 : ℝ) * (Ustar j1 : ℝ) := by
                rw [hs1R2]; ring
        · simp only [htCol', z, hij0, hij1, ↓reduceIte]; ring
      rw [htr]
      simp only [z, ↓reduceIte]
      have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
      have hmul : (g : ℝ) * ((tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) / (g : ℝ)) =
          (tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) := mul_div_cancel₀ _ hgne
      linarith [hvk.2]
  -- Isolation of z in ker(cRow A') on i != j0
  have hz_iso_1row : ∀ w : Fin n → ℕ, w j0 = 0 →
      (∑ i, cRow A' a0 a1 i * (w i : ℤ) = 0) →
      (∀ i, i ≠ j0 → (w i : ℤ) ≤ ⌈z i⌉) → w = 0 := by
    intro w hwj0 hwker hwceil
    by_contra hwne
    have hU' : ∃ U' : Fin n → ℕ, validU U' ∧ score Ustar < score U' := by
      by_cases hle1 : (Ustar j1 : ℝ) ≤ v j1
      · have hs1_1 : s1 = 1 := by simp [s1, hle1]
        let U' : Fin n → ℕ := fun i => Ustar i + w i
        have hvalid : validU U' := by
          refine ⟨by simp [U', hUstar_v.1, hwj0], fun i => ?_, ?_⟩
          · by_cases hij0 : i = j0
            · rw [hij0]; simp [U', hUstar_v.1, hwj0]
            · have hcwi := hwceil i hij0
              have hzi : z i = v i - (Ustar i : ℝ) := by
                by_cases hij1 : i = j1
                · rw [hij1]; simp [z, hj1_ne, hs1_1]
                · simp [z, hij0, hij1]
              have hceil_sub : ⌈v i - (Ustar i : ℝ)⌉ = ⌈v i⌉ - (Ustar i : ℤ) := by
                have h1 := Int.ceil_add_intCast (v i) (-(Ustar i : ℤ))
                push_cast at h1
                simpa only [sub_eq_add_neg] using h1
              rw [hzi, hceil_sub] at hcwi
              have hci := hcap_eq i hij0
              simp only [U']; omega
          · have hc_eq : ∀ i, cRow A' a0 a1 i = cRow A a0 a1 i := fun i => by
              rw [hcRow']; split_ifs <;> simp [hs1_1]
            simp only [U', Nat.cast_add, mul_add, Finset.sum_add_distrib]
            rw [hUstar_v.2.2, zero_add]
            simpa only [hc_eq] using hwker
        have hsc : score Ustar < score U' := by
          have hpos_any : ∃ i, i ≠ j0 ∧ 0 < w i := by
            by_contra h; push Not at h
            apply hwne; funext i
            by_cases hij : i = j0
            · rw [hij]; exact hwj0
            · exact Nat.eq_zero_of_le_zero (h i hij)
          obtain ⟨i0, hi0_ne, hi0_pos⟩ := hpos_any
          have h1 : ∑ i ∈ (Finset.univ.erase j0).erase j1, Ustar i ≤
              ∑ i ∈ (Finset.univ.erase j0).erase j1, U' i :=
            Finset.sum_le_sum (fun i _ => Nat.le_add_right _ _)
          have h2 : Ustar j1 ≤ U' j1 := Nat.le_add_right _ _
          by_cases hi01 : i0 = j1
          · rw [hi01] at hi0_pos
            have : Ustar j1 < U' j1 := by simp [U']; omega
            simp only [score]; nlinarith
          · have hmem : i0 ∈ (Finset.univ.erase j0).erase j1 :=
              Finset.mem_erase.mpr ⟨hi01, Finset.mem_erase.mpr ⟨hi0_ne, Finset.mem_univ _⟩⟩
            have hlt : ∑ i ∈ (Finset.univ.erase j0).erase j1, Ustar i <
                ∑ i ∈ (Finset.univ.erase j0).erase j1, U' i :=
              Finset.sum_lt_sum (fun i _ => Nat.le_add_right _ _) ⟨i0, hmem, by simp [U']; omega⟩
            have hBpos : 0 < B := by simp [B]
            simp only [score]; nlinarith
        exact ⟨U', hvalid, hsc⟩
      · have hs1_m1 : s1 = -1 := by simp [s1, hle1]
        have hlt1 : v j1 < (Ustar j1 : ℝ) := not_le.mp hle1
        have hU1_eq_cap : Ustar j1 = cap j1 := by
          have hle_c : Ustar j1 ≤ cap j1 := hUstar_v.2.1 j1
          have hge_c : (cap j1 : ℤ) ≤ (Ustar j1 : ℤ) := by
            rw [hcap_eq j1 hj1_ne]
            exact Int.ceil_le.mpr (by exact_mod_cast hlt1.le)
          omega
        have hU1_pos : 1 ≤ Ustar j1 := by
          have : (0 : ℝ) < (Ustar j1 : ℝ) := lt_of_le_of_lt (hv_nn j1 hj1_ne) hlt1
          have : 0 < Ustar j1 := by exact_mod_cast this
          omega
        have hz1_lt1 : z j1 < 1 := by
          simp only [z, hj1_ne, ↓reduceIte, hs1_m1, Int.cast_neg, Int.cast_one]
          have h1 : (Ustar j1 : ℝ) - 1 < v j1 := by
            have hfl : (⌈v j1⌉ : ℝ) - 1 < v j1 := by linarith [Int.ceil_lt_add_one (v j1)]
            have : (Ustar j1 : ℝ) = (⌈v j1⌉ : ℝ) := by
              rw [hU1_eq_cap]; exact_mod_cast hcap_eq j1 hj1_ne
            linarith
          linarith
        have hceil_z1 : ⌈z j1⌉ = 1 := by
          have hz1_pos : 0 < z j1 := by
            simp only [z, hj1_ne, ↓reduceIte, hs1_m1, Int.cast_neg, Int.cast_one]; linarith
          have h1 : (0 : ℤ) < ⌈z j1⌉ := Int.lt_ceil.mpr (by exact_mod_cast hz1_pos)
          have h2 : ⌈z j1⌉ ≤ 1 := Int.ceil_le.mpr (by exact_mod_cast hz1_lt1.le)
          omega
        have hw1_le : w j1 ≤ 1 := by have := hwceil j1 hj1_ne; rw [hceil_z1] at this; omega
        let U' : Fin n → ℕ := fun i => if i = j1 then Ustar j1 - w j1 else Ustar i + w i
        have hvalid : validU U' := by
          refine ⟨by simp [U', hj1_ne.symm, hUstar_v.1, hwj0], fun i => ?_, ?_⟩
          · by_cases hij0 : i = j0
            · rw [hij0]; simp [U', hj1_ne.symm, hUstar_v.1, hwj0]
            · by_cases hij1 : i = j1
              · rw [hij1]; simp only [U', ↓reduceIte]; have := hUstar_v.2.1 j1; omega
              · have hcwi := hwceil i hij0
                have hzi : z i = v i - (Ustar i : ℝ) := by simp [z, hij0, hij1]
                have hceil_sub : ⌈v i - (Ustar i : ℝ)⌉ = ⌈v i⌉ - (Ustar i : ℤ) := by
                  have h1 := Int.ceil_add_intCast (v i) (-(Ustar i : ℤ))
                  push_cast at h1
                  simpa only [sub_eq_add_neg] using h1
                rw [hzi, hceil_sub] at hcwi
                have hci := hcap_eq i hij0
                simp only [U', hij1, ↓reduceIte]; omega
          · have hdiff : ∑ i, cRow A a0 a1 i * (U' i : ℤ) =
                (∑ i, cRow A a0 a1 i * (Ustar i : ℤ)) + ∑ i, cRow A' a0 a1 i * (w i : ℤ) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              by_cases hij1 : i = j1
              · rw [hij1]
                have hwleU : w j1 ≤ Ustar j1 := le_trans hw1_le hU1_pos
                simp only [U', hcRow', ↓reduceIte, hs1_m1, Nat.cast_sub hwleU]
                ring
              · simp only [U', hcRow', hij1, ↓reduceIte, Nat.cast_add]; ring
            rw [hdiff, hUstar_v.2.2, hwker, add_zero]
        -- Since cRow A' j1 != 0 and w != 0, w must be nonzero on some i != j0, j1
        have hw_other_pos : ∃ i0, i0 ≠ j0 ∧ i0 ≠ j1 ∧ 0 < w i0 := by
          by_contra h; push Not at h
          have hw_zero_other : ∀ i, i ≠ j0 → i ≠ j1 → w i = 0 :=
            fun i h0 h1 => Nat.eq_zero_of_le_zero (h i h0 h1)
          have hker_j1 : cRow A' a0 a1 j1 * (w j1 : ℤ) = 0 := by
            rw [← hwker, Finset.sum_eq_single j1]
            · intro i _ hne
              by_cases hij0 : i = j0
              · rw [hij0]; simp [hwj0]
              · simp [hw_zero_other i hij0 hne]
            · intro hmem; exact (hmem (Finset.mem_univ j1)).elim
          have hc'ne : cRow A' a0 a1 j1 ≠ 0 := by
            rw [hcRow', if_pos rfl, hs1_m1]; omega
          have hwj1_0 : w j1 = 0 := by
            have := (mul_eq_zero.mp hker_j1).resolve_left hc'ne
            exact_mod_cast this
          apply hwne; funext i
          by_cases hij0 : i = j0
          · rw [hij0]; exact hwj0
          · by_cases hij1 : i = j1
            · rw [hij1]; exact hwj1_0
            · exact hw_zero_other i hij0 hij1
        obtain ⟨i0, hi0_ne0, hi0_ne1, hi0_pos⟩ := hw_other_pos
        have hmem : i0 ∈ (Finset.univ.erase j0).erase j1 :=
          Finset.mem_erase.mpr ⟨hi0_ne1, Finset.mem_erase.mpr ⟨hi0_ne0, Finset.mem_univ _⟩⟩
        have hsum_gt : (∑ i ∈ (Finset.univ.erase j0).erase j1, Ustar i) + 1 ≤
            ∑ i ∈ (Finset.univ.erase j0).erase j1, U' i := by
          have hlt := Finset.sum_lt_sum
            (f := Ustar) (g := U') (s := (Finset.univ.erase j0).erase j1)
            (fun i hi => by
              have hne1 : i ≠ j1 := Finset.ne_of_mem_erase hi
              simp [U', hne1])
            ⟨i0, hmem, by simp [U', hi0_ne1]; omega⟩
          omega
        have hsc : score Ustar < score U' := by
          have hU1_lt_B : Ustar j1 < B := by have := hUstar_v.2.1 j1; simp only [B]; omega
          simp only [score]
          nlinarith
        exact ⟨U', hvalid, hsc⟩
    obtain ⟨U', hU'v, hU'lt⟩ := hU'
    have := hUstar_max U' hU'v
    omega
  -- Now z has no nonzero 1-row integer kernel vector in [0, ceil(z)] on i != j0
  -- In particular, any i != j0 with cRow A' i = 0 has z i = 0
  have hz_supp : ∀ i, i ≠ j0 → 0 < z i → cRow A' a0 a1 i ≠ 0 := by
    intro i hi hpos hc0
    have hceil_pos : (1 : ℤ) ≤ ⌈z i⌉ := by
      have : (0 : ℤ) < ⌈z i⌉ := Int.lt_ceil.mpr (by exact_mod_cast hpos)
      omega
    let w : Fin n → ℕ := Pi.single i 1
    have hw0 : w = 0 := by
      apply hz_iso_1row w (by simp [w, Pi.single_eq_of_ne hi.symm])
      · rw [Finset.sum_eq_single i]
        · simp [w, hc0]
        · intro k _ hne; simp [w, Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro k hk
        by_cases hki : k = i
        · rw [hki]; simp [w, hceil_pos]
        · simp only [w, Pi.single_eq_of_ne hki, Nat.cast_zero]
          exact Int.ceil_nonneg (hz_nn k hk)
    have h1 : w i = 1 := by simp [w]
    simp only [hw0, Pi.zero_apply] at h1; simp at h1
  -- Set z0 with z0 j0 = 0 and z0 i = z i for i != j0, so we can apply prox_one_row_bound
  let z0 : Fin n → ℝ := fun i => if i = j0 then 0 else z i
  have hc'1_ne : cRow A' a0 a1 j1 ≠ 0 := by
    rw [hcRow', if_pos rfl]
    rcases hs1 with h | h <;> rw [h] <;> omega
  let sc : ℤ := if 0 < cRow A' a0 a1 j1 then 1 else -1
  have hsc : sc = 1 ∨ sc = -1 := by dsimp only [sc]; split_ifs <;> simp
  let cUse : Fin n → ℤ := fun i => sc * cRow A' a0 a1 i
  have hcUse_pos : 0 < cUse j1 := by
    dsimp only [cUse, sc]; split_ifs with h
    · linarith
    · have : cRow A' a0 a1 j1 < 0 := lt_of_le_of_ne (not_lt.mp h) hc'1_ne
      linarith
  let D : ℕ := Δ / g
  have hD_bound : ∀ i, |cUse i| ≤ D := by
    intro i
    have h1 : |cUse i| = |cRow A' a0 a1 i| := by
      dsimp only [cUse]; rw [abs_mul]
      rcases hsc with h | h <;> simp [h]
    rw [h1]
    have hm : (g : ℤ) * cRow A' a0 a1 i = minor A' ![j0, i] :=
      g_mul_cRow_eq_minor A' j0 g a0 a1 ha0' ha1' i
    have hbd : |(g : ℤ) * cRow A' a0 a1 i| ≤ (Δ : ℤ) := by rw [hm]; exact hΔ' ![j0, i]
    rw [abs_mul, abs_of_pos (by exact_mod_cast hg)] at hbd
    have hnat : g * (cRow A' a0 a1 i).natAbs ≤ Δ := by
      have : ((g * (cRow A' a0 a1 i).natAbs : ℕ) : ℤ) ≤ (Δ : ℤ) := by
        simpa only [Nat.cast_mul, Int.natCast_natAbs] using hbd
      exact_mod_cast this
    have hdiv : (cRow A' a0 a1 i).natAbs ≤ Δ / g := (Nat.le_div_iff_mul_le hg).mpr (by linarith)
    have : |(cRow A' a0 a1 i)| = ((cRow A' a0 a1 i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [this]; exact_mod_cast hdiv
  have hprox := prox_one_row_bound cUse D hD_bound j1 hcUse_pos z0
    (fun i => by dsimp only [z0]; split_ifs with h; exact le_rfl; exact hz_nn i h)
    (fun i hi => by
      dsimp only [z0]; split_ifs with h0
      · exact ⟨0, by simp⟩
      · exact hz_int i h0 hi)
    (by simpa [z0, hj1_ne] using hz_frac)
    (by
      have h : ∑ i, (cUse i : ℝ) * z0 i = (sc : ℝ) * ∑ i, (cRow A' a0 a1 i : ℝ) * z i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        by_cases hij0 : i = j0
        · rw [hij0]; simp [cUse, cRow_j0 A' j0 g a0 a1 ha0' ha1']
        · simp [cUse, z0, hij0]; ring
      rw [h, hz_ker_ct.1, mul_zero])
    (fun i hpos => by
      by_cases hij0 : i = j0
      · rw [hij0] at hpos; simp [z0] at hpos
      · have hne := hz_supp i hij0 (by simpa [z0, hij0] using hpos)
        dsimp only [cUse]; rcases hsc with h | h <;> rw [h] <;> omega)
    (fun w hwker hwceil => by
      have hwj0 : w j0 = 0 := by
        have := hwceil j0; simp [z0] at this; omega
      have hwker' : ∑ i, cRow A' a0 a1 i * (w i : ℤ) = 0 := by
        have h : sc * (∑ i, cRow A' a0 a1 i * (w i : ℤ)) = 0 := by
          rw [Finset.mul_sum]; simpa [cUse, mul_assoc] using hwker
        have hscne : sc ≠ 0 := by rcases hsc with h | h <;> simp [h]
        exact (mul_eq_zero.mp h).resolve_left hscne
      exact hz_iso_1row w hwj0 hwker' (fun i hi => by simpa [z0, hi] using hwceil i))
  -- Also apply tReal_bilinear_bound to z on A'
  have hbil := tReal_bilinear_bound A' Δ hΔ' j0 g a0 a1 p q ha0' ha1' hbez z0
    (fun i => by dsimp only [z0]; split_ifs with h; exact le_rfl; exact hz_nn i h)
    (by
      have h : ∑ i, (cRow A' a0 a1 i : ℝ) * z0 i = ∑ i, (cRow A' a0 a1 i : ℝ) * z i := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hij0 : i = j0
        · rw [hij0]; simp [cRow_j0 A' j0 g a0 a1 ha0' ha1']
        · simp [z0, hij0]
      rw [h, hz_ker_ct.1])
    (fun i hi hpos => hz_supp i hi (by simpa [z0, hi] using hpos))
  -- Relate (Ipos_cUse, Ineg_cUse) to (Ipos_cRow', Ineg_cRow')
  let Ipos' := Finset.univ.filter (fun i : Fin n => 0 < cRow A' a0 a1 i)
  let Ineg' := Finset.univ.filter (fun i : Fin n => cRow A' a0 a1 i < 0)
  let IposU := Finset.univ.filter (fun i : Fin n => 0 < cUse i)
  let InegU := Finset.univ.filter (fun i : Fin n => cUse i < 0)
  have hP_eq_and_prod :
      (∑ i ∈ Ipos', (cRow A' a0 a1 i : ℝ) * z0 i) = (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) ∧
      (∑ i ∈ Ipos', z0 i) * (∑ j ∈ Ineg', z0 j) = (∑ i ∈ IposU, z0 i) * (∑ j ∈ InegU, z0 j) := by
    rcases hsc with h1 | hm1
    · have hEqP : IposU = Ipos' := by ext i; simp [IposU, Ipos', cUse, h1]
      have hEqN : InegU = Ineg' := by ext i; simp [InegU, Ineg', cUse, h1]
      rw [hEqP, hEqN]
      exact ⟨Finset.sum_congr rfl (fun i _ => by simp [cUse, h1]), rfl⟩
    · have hEqP : IposU = Ineg' := by ext i; simp [IposU, Ineg', cUse, hm1]
      have hEqN : InegU = Ipos' := by ext i; simp [InegU, Ipos', cUse, hm1]
      rw [hEqP, hEqN]
      constructor
      · have hdisj : Disjoint Ipos' Ineg' := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        have hsub : ∀ i : Fin n, i ∉ Ipos' ∪ Ineg' → (cRow A' a0 a1 i : ℝ) * z0 i = 0 := by
          intro i hi
          simp only [Finset.mem_union, Ipos', Ineg', Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have : cRow A' a0 a1 i = 0 := by omega
          simp [this]
        have hker0 : ∑ i, (cRow A' a0 a1 i : ℝ) * z0 i = 0 := by
          have h : ∑ i, (cRow A' a0 a1 i : ℝ) * z0 i = ∑ i, (cRow A' a0 a1 i : ℝ) * z i := by
            apply Finset.sum_congr rfl; intro i _
            by_cases hij0 : i = j0
            · rw [hij0]; simp [cRow_j0 A' j0 g a0 a1 ha0' ha1']
            · simp [z0, hij0]
          rw [h, hz_ker_ct.1]
        rw [← Finset.sum_subset (Finset.subset_univ (Ipos' ∪ Ineg')) (fun i _ hi => hsub i hi),
            Finset.sum_union hdisj] at hker0
        have hneg_sum : ∑ i ∈ Ineg', (cUse i : ℝ) * z0 i = -∑ i ∈ Ineg', (cRow A' a0 a1 i : ℝ) * z0 i := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _; simp [cUse, hm1]
        linarith
      · ring
  have hPU_pos : 0 < ∑ i ∈ IposU, (cUse i : ℝ) * z0 i := by
    have hj1_in : j1 ∈ IposU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcUse_pos⟩
    have hz1_pos : 0 < z0 j1 := by
      simp only [z0, hj1_ne, ↓reduceIte]
      rcases eq_or_lt_of_le (hz_nn j1 hj1_ne) with h | h
      · exact (hz_frac ⟨0, by simp [h.symm]⟩).elim
      · exact h
    have hterm : 0 < (cUse j1 : ℝ) * z0 j1 := mul_pos (by exact_mod_cast hcUse_pos) hz1_pos
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i => (cUse i : ℝ) * z0 i) (fun i hi =>
      mul_nonneg (by exact_mod_cast (Finset.mem_filter.mp hi).2.le)
        (by by_cases h : i = j0
            · simp [z0, h]
            · simp [z0, h]; exact hz_nn i h)) hj1_in)
  have hD_pos : 0 < D := Nat.div_pos hgΔ hg
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have htr_z0 : tReal A' p q j0 z0 = tReal A' p q j0 z := by
    unfold tReal; apply Finset.sum_congr rfl; intro i hi; simp [z0, Finset.ne_of_mem_erase hi]
  dsimp only at hbil
  rw [htr_z0, hP_eq_and_prod.1] at hbil
  have hbil' : (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * |tReal A' p q j0 z| ≤
      (Δ : ℝ) * ((∑ i ∈ IposU, z0 i) * (∑ j ∈ InegU, z0 j)) := by
    rw [← hP_eq_and_prod.2]; linarith
  have hcomb : (D : ℝ) * (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * |tReal A' p q j0 z| ≤
      (Δ : ℝ) * (((D : ℝ) - 1) * (∑ i ∈ IposU, (cUse i : ℝ) * z0 i)) := by
    calc (D : ℝ) * (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * |tReal A' p q j0 z|
        = (D : ℝ) * ((∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * |tReal A' p q j0 z|) := by ring
      _ ≤ (D : ℝ) * ((Δ : ℝ) * ((∑ i ∈ IposU, z0 i) * (∑ j ∈ InegU, z0 j))) :=
          mul_le_mul_of_nonneg_left hbil' (le_of_lt hDR_pos)
      _ = (Δ : ℝ) * ((D : ℝ) * (∑ i ∈ IposU, z0 i) * (∑ j ∈ InegU, z0 j)) := by ring
      _ ≤ (Δ : ℝ) * (((D : ℝ) - 1) * (∑ i ∈ IposU, (cUse i : ℝ) * z0 i)) :=
          mul_le_mul_of_nonneg_left hprox (Nat.cast_nonneg Δ)
  have ht_z_le : (D : ℝ) * |tReal A' p q j0 z| ≤ (Δ : ℝ) * ((D : ℝ) - 1) := by
    have : (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * ((D : ℝ) * |tReal A' p q j0 z|) ≤
        (∑ i ∈ IposU, (cUse i : ℝ) * z0 i) * ((Δ : ℝ) * ((D : ℝ) - 1)) := by linarith
    exact le_of_mul_le_mul_left this hPU_pos
  have hDg_le : (D : ℝ) * (g : ℝ) ≤ (Δ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Δ g
  have hgz_le : (g : ℝ) * z j0 ≤ (Δ : ℝ) - (g : ℝ) := by
    have h1 : (g : ℝ) * z j0 = -tReal A' p q j0 z := by linarith [hz_ker_ct.2]
    have h2 : (g : ℝ) * z j0 ≤ |tReal A' p q j0 z| := by
      rw [h1]; exact neg_le_abs _
    have h3 : (D : ℝ) * ((g : ℝ) * z j0) ≤ (Δ : ℝ) * ((D : ℝ) - 1) :=
      (mul_le_mul_of_nonneg_left h2 (le_of_lt hDR_pos)).trans ht_z_le
    have h4 : (D : ℝ) * ((g : ℝ) * z j0) ≤ (D : ℝ) * ((Δ : ℝ) - (g : ℝ)) := by nlinarith
    exact le_of_mul_le_mul_left h4 hDR_pos
  -- Combine v j0 = z j0 - tInt(Ustar) / g
  have hgv_eq : (g : ℝ) * v j0 = (g : ℝ) * z j0 - (tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) := by
    simp only [z, ↓reduceIte]
    have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
    rw [mul_add, mul_div_cancel₀ _ hgne]; ring
  have htU_R : -(tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ) ≤ ((g : ℝ) - 1) * (Δ : ℝ) := by
    have h1 : |(tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ)| ≤ ((g - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
      exact_mod_cast htU_bound
    have h2 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub hg]; simp
    rw [h2] at h1
    linarith [neg_le_abs (tInt A p q j0 (fun k => (Ustar k : ℤ)) : ℝ)]
  have hgv_le : (g : ℝ) * v j0 ≤ (g : ℝ) * ((Δ : ℝ) - 1) := by linarith
  exact le_of_mul_le_mul_left hgv_le (by exact_mod_cast hg)

/-! ### Part 7: Coordinate Bound for Any `j0` (Case 1 and Case 2) -/

private lemma bound_coord {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ)
    (hΔ2 : 2 ≤ Δ)
    (hrank : (A.map (Int.cast : ℤ → ℚ)).rank = 2)
    (hΔ : ∀ f, |minor A f| ≤ Δ)
    (v : Fin n → ℝ) (hv0 : ∀ i, 0 ≤ v i)
    (hv_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * v i = 0)
    (hiso : ∀ w : Fin n → ℤ, (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) →
      (∀ i, 0 ≤ w i ∧ w i ≤ ⌈v i⌉) → w = 0)
    (j0 : Fin n) : v j0 ≤ (Δ : ℝ) - 1 := by
  classical
  -- Step 0: Zero column case
  by_cases hcol0 : A 0 j0 = 0 ∧ A 1 j0 = 0
  · by_contra hgt
    push Not at hgt
    have h1lt : (1 : ℝ) < v j0 := by
      have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
      linarith
    have h1le : (1 : ℤ) ≤ ⌈v j0⌉ := by
      have : (1 : ℤ) < ⌈v j0⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1lt)
      omega
    let w : Fin n → ℤ := Pi.single j0 1
    have hw0 : w = 0 := by
      apply hiso w
      · intro r
        rw [Finset.sum_eq_single j0]
        · fin_cases r <;> simp [w, hcol0.1, hcol0.2]
        · intro i _ hne; simp [w, Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      · intro i
        by_cases hij : i = j0
        · rw [hij]; simp [w, h1le]
        · simp only [w, Pi.single_eq_of_ne hij, le_refl, true_and]
          exact Int.ceil_nonneg (hv0 i)
    have h1 : w j0 = 1 := by simp [w]
    simp only [hw0, Pi.zero_apply] at h1; simp at h1
  -- Nonzero column: extract primitive direction (a0, a1), gcd g >= 1, Bezout (p, q)
  have hcol_ne : A 0 j0 ≠ 0 ∨ A 1 j0 ≠ 0 := by
    by_contra h; push Not at h; exact hcol0 h
  let g : ℕ := Int.gcd (A 0 j0) (A 1 j0)
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have h0 := Int.gcd_eq_zero_iff.mp hg0
    exact hcol0 h0
  let a0 : ℤ := A 0 j0 / (g : ℤ)
  let a1 : ℤ := A 1 j0 / (g : ℤ)
  have ha0 : (g : ℤ) * a0 = A 0 j0 := Int.mul_ediv_cancel' (Int.gcd_dvd_left (A 0 j0) (A 1 j0))
  have ha1 : (g : ℤ) * a1 = A 1 j0 := Int.mul_ediv_cancel' (Int.gcd_dvd_right (A 0 j0) (A 1 j0))
  let p : ℤ := Int.gcdA (A 0 j0) (A 1 j0)
  let q : ℤ := Int.gcdB (A 0 j0) (A 1 j0)
  have hbez : p * a0 + q * a1 = 1 := by
    have hgcd : (g : ℤ) = A 0 j0 * p + A 1 j0 * q := Int.gcd_eq_gcd_ab (A 0 j0) (A 1 j0)
    have hmul : (g : ℤ) * (p * a0 + q * a1) = (g : ℤ) * 1 := by
      calc (g : ℤ) * (p * a0 + q * a1) = ((g : ℤ) * a0) * p + ((g : ℤ) * a1) * q := by ring
        _ = A 0 j0 * p + A 1 j0 * q := by rw [ha0, ha1]
        _ = (g : ℤ) := hgcd.symm
        _ = (g : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt hg_pos)) hmul
  have hgΔ : g ≤ Δ := by
    have hane : a0 ≠ 0 ∨ a1 ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hbez; omega
    obtain ⟨k, hck⟩ := exists_nonparallel_col A hrank a0 a1 hane
    have hm : (g : ℤ) * cRow A a0 a1 k = minor A ![j0, k] :=
      g_mul_cRow_eq_minor A j0 g a0 a1 ha0 ha1 k
    have hbd := hΔ ![j0, k]
    rw [← hm, abs_mul, abs_of_pos (by exact_mod_cast hg_pos)] at hbd
    have hck1 : (1 : ℤ) ≤ |cRow A a0 a1 k| := Int.one_le_abs hck
    have : (g : ℤ) ≤ (Δ : ℤ) := by nlinarith
    exact_mod_cast this
  -- Split into Case 1 (exists w in S with w j0 > ceil(v j0)) and Case 2 (all nonzero w in S have w j0 < 0)
  by_cases hcase1 : ∃ w : Fin n → ℤ,
      (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) ∧
      (∀ i, i ≠ j0 → 0 ≤ w i ∧ w i ≤ ⌈v i⌉) ∧
      ⌈v j0⌉ < w j0
  · obtain ⟨w, hwker, hwbox, hwgt⟩ := hcase1
    obtain ⟨L, hL_prop, hL_sum⟩ := decompose_minimal_2row A j0 g a0 a1 p q hg_pos ha0 ha1 hbez w hwker
      (fun i hi => (hwbox i hi).1)
    -- Prefix sums of L in the j0 coordinate
    let prefJ0 : ℕ → ℤ := fun k => ((L.take k).map (fun h => h j0)).sum
    have hpref0 : prefJ0 0 = 0 := by simp [prefJ0]
    have hprefL : ⌈v j0⌉ < prefJ0 L.length := by
      have h1 : prefJ0 L.length = w j0 := by dsimp only [prefJ0]; rw [List.take_length, hL_sum j0]
      rw [h1]; exact hwgt
    -- Every prefix sum k >= 1 (with k <= L.length) is a nonzero element of S, so prefJ0 k not in [0, ceil(v j0)]
    have hpref_avoid : ∀ k, 1 ≤ k → k ≤ L.length → prefJ0 k ≤ -1 ∨ ⌈v j0⌉ < prefJ0 k := by
      intro k hk1 hkL
      let s : Fin n → ℤ := fun i => ((L.take k).map (fun h => h i)).sum
      have hs_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (s i : ℝ) = 0 := by
        have hlin : ∀ l : List (Fin n → ℤ),
            (∀ h ∈ l, ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (h i : ℝ) = 0) →
            ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (((l.map (fun h => h i)).sum : ℤ) : ℝ) = 0 := by
          intro l; induction l with
          | nil => intro _ r; simp
          | cons h t ih =>
            intro hlt r
            simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, Finset.sum_add_distrib]
            rw [hlt h (by simp) r, ih (fun h' hh' => hlt h' (by simp [hh'])) r, add_zero]
        exact hlin (L.take k) (fun h hh => (hL_prop h (List.mem_of_mem_take hh)).1)
      have hs_box_other : ∀ i, i ≠ j0 → 0 ≤ s i ∧ s i ≤ ⌈v i⌉ := by
        intro i hi
        have hnn_sum : ∀ l : List (Fin n → ℤ), (∀ h ∈ l, 0 ≤ h i) →
            0 ≤ (l.map (fun h => h i)).sum := by
          intro l; induction l with
          | nil => simp
          | cons h t ih =>
            intro hlt; simp only [List.map_cons, List.sum_cons]
            linarith [hlt h (by simp), ih (fun h' hh' => hlt h' (by simp [hh']))]
        have h1 : 0 ≤ s i := hnn_sum (L.take k) (fun h hh => (hL_prop h (List.mem_of_mem_take hh)).2.1 i hi)
        have hdrop : 0 ≤ ((L.drop k).map (fun h => h i)).sum :=
          hnn_sum (L.drop k) (fun h hh => (hL_prop h (List.mem_of_mem_drop hh)).2.1 i hi)
        have hsplit : s i + ((L.drop k).map (fun h => h i)).sum = w i := by
          rw [← hL_sum i, ← List.sum_append, ← List.map_append, List.take_append_drop]
        have hwle := (hwbox i hi).2
        omega
      have hs_ne : s ≠ 0 := by
        have hk0 : 0 < (L.take k).length := by simp [List.length_take, Nat.min_eq_left hkL]; omega
        cases htk : L.take k with
        | nil => rw [htk] at hk0; simp at hk0
        | cons h0 rest =>
          have hh0L : h0 ∈ L := List.mem_of_mem_take (by rw [htk]; simp)
          obtain ⟨_, _, ⟨i0, hi0_ne, hi0_pos⟩, _⟩ := hL_prop h0 hh0L
          have hrest_nn : 0 ≤ (rest.map (fun h => h i0)).sum := by
            have hnn_sum : ∀ l : List (Fin n → ℤ), (∀ h ∈ l, 0 ≤ h i0) →
                0 ≤ (l.map (fun h => h i0)).sum := by
              intro l; induction l with
              | nil => simp
              | cons h t ih =>
                intro hlt; simp only [List.map_cons, List.sum_cons]
                linarith [hlt h (by simp), ih (fun h' hh' => hlt h' (by simp [hh']))]
            exact hnn_sum rest (fun h hh => (hL_prop h (List.mem_of_mem_take (by rw [htk]; simp [hh]))).2.1 i0 hi0_ne)
          intro hs0
          have hsi0 : s i0 = 0 := congrFun hs0 i0
          simp only [s, htk, List.map_cons, List.sum_cons] at hsi0
          omega
      by_contra hnot
      push Not at hnot
      have hs0 := hiso s hs_ker (fun i => by
        by_cases hij : i = j0
        · rw [hij]; exact ⟨by change 0 ≤ prefJ0 k; omega, by change prefJ0 k ≤ ⌈v j0⌉; omega⟩
        · exact hs_box_other i hij)
      exact hs_ne hs0
    -- Take minimal k >= 1 with ceil(v j0) < prefJ0 k
    have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ L.length ∧ ⌈v j0⌉ < prefJ0 k := by
      have hLpos : 1 ≤ L.length := by
        by_contra h0; push Not at h0
        have : L.length = 0 := by omega
        rw [this, hpref0] at hprefL
        have := Int.ceil_nonneg (hv0 j0)
        omega
      exact ⟨L.length, hLpos, le_rfl, hprefL⟩
    let k := Nat.find hex
    obtain ⟨hk1, hkL, hkgt⟩ := Nat.find_spec hex
    have hk_sub_lt : k - 1 < L.length := by omega
    let hk_elt := L[k - 1]'hk_sub_lt
    have hk_mem : hk_elt ∈ L := List.getElem_mem hk_sub_lt
    have hstep_eq : prefJ0 k = prefJ0 (k - 1) + hk_elt j0 := by
      have htake : L.take k = L.take (k - 1) ++ [hk_elt] := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_eq]
        exact List.take_succ_eq_append_getElem hk_sub_lt
      dsimp only [prefJ0]
      rw [htake, List.map_append, List.sum_append]
      simp
    have hprev_le : prefJ0 (k - 1) ≤ 0 := by
      by_cases hk_eq1 : k = 1
      · rw [hk_eq1]; simp [hpref0]
      · have hprev1 : 1 ≤ k - 1 := by omega
        have hprev_not : ¬ (⌈v j0⌉ < prefJ0 (k - 1)) := by
          intro hgt'
          have := Nat.find_min hex (show k - 1 < k by omega)
          exact this ⟨hprev1, by omega, hgt'⟩
        rcases hpref_avoid (k - 1) hprev1 (by omega) with hneg | hgt'
        · omega
        · exact (hprev_not hgt').elim
    obtain ⟨hh1, hh2, hh3, hh4⟩ := hL_prop hk_elt hk_mem
    have hbd := minimal_2row_j0_bound A Δ hrank hΔ j0 g a0 a1 p q hg_pos ha0 ha1 hbez hk_elt hh1 hh2 hh3 hh4
    have hle_D : hk_elt j0 ≤ (Δ : ℤ) := (le_abs_self _).trans hbd
    have hceil_le : ⌈v j0⌉ ≤ (Δ : ℤ) - 1 := by linarith
    have hceilR : (⌈v j0⌉ : ℝ) ≤ (Δ : ℝ) - 1 := by exact_mod_cast hceil_le
    exact (Int.le_ceil (v j0)).trans hceilR
  · -- Case 2: Every nonzero integer vector w in ker(A) with 0 <= w_i <= ceil(v_i) (i != j0) has w j0 < 0
    push Not at hcase1
    have hall_neg : ∀ w : Fin n → ℤ,
        (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) →
        (∀ i, i ≠ j0 → 0 ≤ w i ∧ w i ≤ ⌈v i⌉) →
        w ≠ 0 → w j0 < 0 := by
      intro w hwker hwbox hwne
      have hle := hcase1 w hwker hwbox
      by_contra hnn
      push Not at hnn
      exact hwne (hiso w hwker (fun i => by
        by_cases hij : i = j0
        · rw [hij]; exact ⟨hnn, hle⟩
        · exact hwbox i hij))
    -- Take vertex maximizer vt of Q_{j0}
    obtain ⟨vt, hv_le_vt, hvt_box, hvt_ker, hvt_max, hvt_vert⟩ :=
      exists_vertex_Q A j0 g a0 a1 p q hg_pos ha0 ha1 hbez v hv0 hv_ker
    suffices hvt_bound : vt j0 ≤ (Δ : ℝ) - 1 by exact hv_le_vt.trans hvt_bound
    let F : Finset (Fin n) :=
      (Finset.univ.erase j0).filter (fun i => 0 < vt i ∧ vt i < (⌈v i⌉ : ℝ))
    have hj0F : j0 ∉ F := by simp [F]
    have hF_prop := vertex_free_card_le_one A j0 g a0 a1 p q hg_pos ha0 ha1 hbez F hj0F (fun d hd1 hd2 =>
      hvt_vert d hd1 (fun i hi hnot => hd2 i hi (fun hmem => hnot (Finset.mem_filter.mp hmem).2)))
    -- Helper: any i != j0 with i notin F is a natural number
    have hnotF_int : ∀ i, i ≠ j0 → i ∉ F → ∃ k : ℕ, vt i = (k : ℝ) := by
      intro i hi hnot
      have hbi := hvt_box i hi
      have hnot' : ¬ (0 < vt i ∧ vt i < (⌈v i⌉ : ℝ)) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, h⟩)
      by_cases h0 : vt i = 0
      · exact ⟨0, by simp [h0]⟩
      · have hpos : 0 < vt i := lt_of_le_of_ne hbi.1 (Ne.symm h0)
        have heq : vt i = (⌈v i⌉ : ℝ) := le_antisymm hbi.2 (not_lt.mp (fun hlt => hnot' ⟨hpos, hlt⟩))
        refine ⟨⌈v i⌉.toNat, ?_⟩
        rw [heq]; exact_mod_cast (Int.toNat_of_nonneg (Int.ceil_nonneg (hv0 i))).symm
    -- Check whether all i != j0 have integer vt i
    by_cases hall_int : ∀ i, i ≠ j0 → ∃ k : ℕ, vt i = (k : ℝ)
    · -- Subcase 2a: All i != j0 are nonnegative integers
      let u : Fin n → ℕ := fun i => if i = j0 then 0 else ⌊vt i⌋.toNat
      have hu_eq : ∀ i, i ≠ j0 → (u i : ℝ) = vt i := by
        intro i hi
        obtain ⟨k, hk⟩ := hall_int i hi
        simp [u, hi, hk, Int.floor_natCast]
      have hvt_ct := (ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez vt).mp hvt_ker
      have hu_ker : ∑ i, cRow A a0 a1 i * (u i : ℤ) = 0 := by
        have hR : ∑ i, (cRow A a0 a1 i : ℝ) * (u i : ℝ) = ∑ i, (cRow A a0 a1 i : ℝ) * vt i := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hij : i = j0
          · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
          · rw [hu_eq i hij]
        have h0 : ∑ i, (cRow A a0 a1 i : ℝ) * (u i : ℝ) = 0 := by rw [hR, hvt_ct.1]
        exact_mod_cast h0
      obtain ⟨L, hL_prop, hL_sum⟩ := decompose_minimal_1row (cRow A a0 a1) j0 u (by simp [u]) hu_ker
      have hL_len_lt : L.length ≤ g - 1 := by
        by_contra hge
        have hlen : g ≤ L.length := by omega
        let tL : List ℤ := L.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))
        obtain ⟨a, b, hab, hble, hdvd⟩ := pigeonhole_mod_g_le g hg_pos tL (by simpa [tL] using hlen)
        have hbleL : b ≤ L.length := by simpa [tL] using hble
        let S := (L.take b).drop a
        have hS_ne : S ≠ [] := by
          have hlenS : S.length = b - a := by
            simp [S, List.length_drop, List.length_take, Nat.min_eq_left hbleL]
          intro hempty; rw [hempty] at hlenS; simp at hlenS; omega
        let w : Fin n → ℕ := fun i => (S.map (fun x => x i)).sum
        have hw_ne : ∃ i, i ≠ j0 ∧ 0 < w i := by
          cases hS_eq : S with
          | nil => exact (hS_ne hS_eq).elim
          | cons x0 rest =>
            have hx0L : x0 ∈ L := List.mem_of_mem_take (List.mem_of_mem_drop (show x0 ∈ S by rw [hS_eq]; simp))
            obtain ⟨hx0_j0, ⟨i0, hi0⟩, _, _⟩ := hL_prop x0 hx0L
            have hi0_ne : i0 ≠ j0 := by intro heq; rw [heq] at hi0; omega
            exact ⟨i0, hi0_ne, by simp only [w, hS_eq, List.map_cons, List.sum_cons]; omega⟩
        have hw_le : ∀ i, w i ≤ u i := fun i => by rw [← hL_sum i]; exact sublist_sum_le_list_sum L a b i
        have hw_c : ∑ i, cRow A a0 a1 i * (w i : ℤ) = 0 := by
          have hlin : ∀ l : List (Fin n → ℕ),
              (∀ x ∈ l, ∑ i, cRow A a0 a1 i * (x i : ℤ) = 0) →
              ∑ i, cRow A a0 a1 i * (((l.map (fun x => x i)).sum : ℕ) : ℤ) = 0 := by
            intro l; induction l with
            | nil => simp
            | cons x t ih =>
              intro h; simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
              rw [h x (by simp), ih (fun x' hx' => h x' (by simp [hx'])), add_zero]
          exact hlin S (fun x hx => (hL_prop x (List.mem_of_mem_take (List.mem_of_mem_drop hx))).2.2.1)
        have hw_t : tInt A p q j0 (fun i => (w i : ℤ)) = ((tL.take b).drop a).sum := by
          have hlin : ∀ l : List (Fin n → ℕ),
              tInt A p q j0 (fun i => (((l.map (fun x => x i)).sum : ℕ) : ℤ)) =
              (l.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))).sum := by
            intro l; induction l with
            | nil => simp [tInt]
            | cons x t ih =>
              simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
              rw [ih]
          rw [hlin S]; simp [S, tL, List.map_drop, List.map_take]
        obtain ⟨m, hm⟩ := hdvd
        let wZ : Fin n → ℤ := fun i => if i = j0 then -m else (w i : ℤ)
        have hwZ_ker : ∀ r : Fin 2, ∑ i, (A r i : ℝ) * (wZ i : ℝ) = 0 := by
          rw [ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez]
          constructor
          · have h1 : ∑ i, (cRow A a0 a1 i : ℝ) * (wZ i : ℝ) = ∑ i, (cRow A a0 a1 i : ℝ) * (w i : ℝ) := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j0
              · rw [hij]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
              · simp [wZ, hij]
            rw [h1]; exact_mod_cast hw_c
          · have h2 : tReal A p q j0 (fun i => (wZ i : ℝ)) = (tInt A p q j0 (fun i => (w i : ℤ)) : ℝ) := by
              unfold tReal tInt; push_cast
              apply Finset.sum_congr rfl; intro i hi; simp [wZ, Finset.ne_of_mem_erase hi]
            rw [h2, hw_t, hm]; simp [wZ]
        have hwZ_box : ∀ i, i ≠ j0 → 0 ≤ wZ i ∧ wZ i ≤ ⌈v i⌉ := by
          intro i hi
          simp only [wZ, hi, ↓reduceIte]
          refine ⟨Int.natCast_nonneg _, ?_⟩
          have h1 : (w i : ℝ) ≤ (u i : ℝ) := by exact_mod_cast hw_le i
          have h2 : (u i : ℝ) ≤ (⌈v i⌉ : ℝ) := by rw [hu_eq i hi]; exact (hvt_box i hi).2
          exact_mod_cast h1.trans h2
        have hwZ_ne : wZ ≠ 0 := by
          obtain ⟨i0, hi0_ne, hi0_pos⟩ := hw_ne
          intro h0; have := congrFun h0 i0; simp [wZ, hi0_ne] at this; omega
        have hwZ_neg : wZ j0 < 0 := hall_neg wZ hwZ_ker hwZ_box hwZ_ne
        -- Then vt - wZ is in Q_{j0} with strictly larger j0 coordinate, contradicting hvt_max!
        let vt' : Fin n → ℝ := fun i => vt i - (wZ i : ℝ)
        have hvt'_le := hvt_max vt'
          (fun r => by
            have h1 : ∑ i, (A r i : ℝ) * vt' i =
                (∑ i, (A r i : ℝ) * vt i) - (∑ i, (A r i : ℝ) * (wZ i : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; simp [vt']; ring
            rw [h1, hvt_ker r, hwZ_ker r, sub_zero])
          (fun i hi => by
            simp only [vt', wZ, hi, ↓reduceIte, Int.cast_natCast]
            have h1 : (w i : ℝ) ≤ vt i := by rw [← hu_eq i hi]; exact_mod_cast hw_le i
            have h2 : (0 : ℝ) ≤ (w i : ℝ) := Nat.cast_nonneg _
            exact ⟨by linarith, by linarith [(hvt_box i hi).2]⟩)
        have hgt_j0 : vt j0 < vt' j0 := by
          simp only [vt']; have : (wZ j0 : ℝ) < 0 := by exact_mod_cast hwZ_neg
          linarith
        linarith
      -- Bound vt j0 = -tInt(u) / g <= (g - 1) * Δ / g <= Δ - 1
      have ht_sum_eq : tInt A p q j0 (fun i => (u i : ℤ)) =
          (L.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))).sum := by
        have hlin : ∀ l : List (Fin n → ℕ),
            tInt A p q j0 (fun i => (((l.map (fun x => x i)).sum : ℕ) : ℤ)) =
            (l.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))).sum := by
          intro l; induction l with
          | nil => simp [tInt]
          | cons x t ih =>
            simp only [tInt, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib] at ih ⊢
            rw [ih]
        have hcongr : tInt A p q j0 (fun i => (u i : ℤ)) =
            tInt A p q j0 (fun i => (((L.map (fun x => x i)).sum : ℕ) : ℤ)) := by
          unfold tInt; apply Finset.sum_congr rfl; intro i _; dsimp only; rw [hL_sum i]
        rw [hcongr, hlin L]
      have hgen : ∀ l : List (Fin n → ℕ),
          (∀ x ∈ l, |tInt A p q j0 (fun i => (x i : ℤ))| ≤ (Δ : ℤ)) →
          |(l.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))).sum| ≤ (l.length : ℤ) * (Δ : ℤ) := by
        intro l; induction l with
        | nil => simp
        | cons x t ih =>
          intro hvt
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := abs_add_le (tInt A p q j0 (fun i => (x i : ℤ)))
            ((t.map (fun x => tInt A p q j0 (fun i => (x i : ℤ)))).sum)
          have h2 := hvt x (by simp)
          have h3 := ih (fun x' hx' => hvt x' (by simp [hx']))
          linarith
      have htu_bd : |tInt A p q j0 (fun i => (u i : ℤ))| ≤ ((g - 1 : ℕ) : ℤ) * (Δ : ℤ) := by
        rw [ht_sum_eq]
        have h1 := hgen L (fun x hx => by
          obtain ⟨hx0, hxne, hxker, hxmin⟩ := hL_prop x hx
          exact minimal_1row_t_bound A Δ hrank hΔ j0 g a0 a1 p q hg_pos ha0 ha1 hbez x hx0 hxne hxker hxmin)
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL_len_lt) (Int.natCast_nonneg Δ))
      have htr_u : tReal A p q j0 vt = (tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) := by
        unfold tReal tInt; push_cast
        apply Finset.sum_congr rfl; intro i hi
        rw [hu_eq i (Finset.ne_of_mem_erase hi)]
      have hgvt : (g : ℝ) * vt j0 = -(tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) := by
        rw [htr_u] at hvt_ct; linarith [hvt_ct.2]
      have htu_R : -(tInt A p q j0 (fun i => (u i : ℤ)) : ℝ) ≤ ((g : ℝ) - 1) * (Δ : ℝ) := by
        have h1 : |(tInt A p q j0 (fun i => (u i : ℤ)) : ℝ)| ≤ ((g - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
          exact_mod_cast htu_bd
        rw [Nat.cast_sub hg_pos, Nat.cast_one] at h1
        linarith [neg_le_abs (tInt A p q j0 (fun i => (u i : ℤ)) : ℝ)]
      have hstep : (g : ℝ) * vt j0 ≤ (g : ℝ) * ((Δ : ℝ) - 1) := by
        have hgΔR : (g : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hgΔ
        nlinarith
      exact le_of_mul_le_mul_left hstep (by exact_mod_cast hg_pos)
    · -- Subcase 2b: Unique fractional coordinate j1 in F with cRow A a0 a1 j1 != 0
      push Not at hall_int
      obtain ⟨j1, hj1_ne, hj1_frac_all⟩ := hall_int
      have hj1_frac : ¬ ∃ k : ℕ, vt j1 = (k : ℝ) := fun ⟨k, hk⟩ => hj1_frac_all k hk
      have hj1F : j1 ∈ F := by
        by_contra hnot
        exact hj1_frac (hnotF_int j1 hj1_ne hnot)
      have hc1_ne : cRow A a0 a1 j1 ≠ 0 := hF_prop.2 j1 hj1F
      have hF_eq : F = {j1} := by
        have hle1 : F.card ≤ 1 := hF_prop.1
        have hge1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨j1, hj1F⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm hle1 hge1)
        rw [hx] at hj1F ⊢
        rw [Finset.mem_singleton.mp hj1F]
      have hvt_int_other : ∀ i, i ≠ j0 → i ≠ j1 → ∃ k : ℕ, vt i = (k : ℝ) := by
        intro i hi hij1
        apply hnotF_int i hi
        rw [hF_eq, Finset.mem_singleton]
        exact hij1
      -- Maximize sum_{i != j0, j1} u i over S' = {u in ker(A) : forall i != j0, 0 <= u i <= ceil(vt i)}
      let capT : Fin n → ℕ := fun i => if i = j0 then 0 else ⌈vt i⌉.toNat
      have hcapT_eq : ∀ i, i ≠ j0 → (capT i : ℤ) = ⌈vt i⌉ := by
        intro i hi; simp [capT, hi, Int.toNat_of_nonneg (Int.ceil_nonneg (hvt_box i hi).1)]
      let validW : (Fin n → ℤ) → Prop := fun u =>
        (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (u i : ℝ) = 0) ∧
        (∀ i, i ≠ j0 → 0 ≤ u i ∧ u i ≤ ⌈vt i⌉)
      have hvalidW0 : validW 0 := ⟨fun r => by simp, fun i hi => ⟨le_rfl, Int.ceil_nonneg (hvt_box i hi).1⟩⟩
      let maxW : ℕ := ∑ i ∈ (Finset.univ.erase j0).erase j1, capT i
      let scoreW : (Fin n → ℤ) → ℕ := fun u => ∑ i ∈ (Finset.univ.erase j0).erase j1, (u i).toNat
      have hscoreW_le : ∀ u, validW u → scoreW u ≤ maxW := by
        intro u hu
        apply Finset.sum_le_sum; intro i hi
        have hi0 : i ≠ j0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have h1 := hu.2 i hi0
        have h2 := hcapT_eq i hi0
        omega
      obtain ⟨ustar, hustar_v, hustar_min⟩ :=
        exists_min_nat validW (fun u => maxW - scoreW u) ⟨0, hvalidW0⟩
      have hustar_max : ∀ u, validW u → scoreW u ≤ scoreW ustar := by
        intro u hu
        have h1 := hustar_min u hu
        have h2 := hscoreW_le u hu
        have h3 := hscoreW_le ustar hustar_v
        omega
      -- Notice every u in validW satisfies 0 <= u i <= ceil(v i) (i != j0), hence if u != 0 then u j0 < 0!
      have hvalidW_in_S : ∀ u, validW u → ∀ i, i ≠ j0 → 0 ≤ u i ∧ u i ≤ ⌈v i⌉ := by
        intro u hu i hi
        refine ⟨(hu.2 i hi).1, (hu.2 i hi).2.trans ?_⟩
        exact Int.ceil_le.mpr (hvt_box i hi).2
      have hustar_j0_le : ustar j0 ≤ 0 := by
        by_cases h0 : ustar = 0
        · simp [h0]
        · exact (hall_neg ustar hustar_v.1 (hvalidW_in_S ustar hustar_v) h0).le
      -- Moreover, every nonzero u in validW MUST have u j1 = ceil(vt j1) (else vt - u contradicts hvt_max!)
      have hvalidW_nz_j1 : ∀ u, validW u → u ≠ 0 → u j1 = ⌈vt j1⌉ := by
        intro u hu hune
        have hle := (hu.2 j1 hj1_ne).2
        by_contra hneq
        have hlt : u j1 ≤ ⌈vt j1⌉ - 1 := by omega
        have huj1_le_vt : (u j1 : ℝ) ≤ vt j1 := by
          have h1 : (⌈vt j1⌉ : ℝ) - 1 < vt j1 := by linarith [Int.ceil_lt_add_one (vt j1)]
          have h2 : (u j1 : ℝ) ≤ (⌈vt j1⌉ : ℝ) - 1 := by exact_mod_cast hlt
          linarith
        have hu_neg : u j0 < 0 := hall_neg u hu.1 (hvalidW_in_S u hu) hune
        let vt' : Fin n → ℝ := fun i => vt i - (u i : ℝ)
        have hvt'_le := hvt_max vt'
          (fun r => by
            have h1 : ∑ i, (A r i : ℝ) * vt' i =
                (∑ i, (A r i : ℝ) * vt i) - (∑ i, (A r i : ℝ) * (u i : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; simp [vt']; ring
            rw [h1, hvt_ker r, hu.1 r, sub_zero])
          (fun i hi => by
            have hnn_u : (0 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast (hu.2 i hi).1
            have hu_le_vti : (u i : ℝ) ≤ vt i := by
              by_cases hij1 : i = j1
              · rw [hij1]; exact huj1_le_vt
              · obtain ⟨k, hk⟩ := hvt_int_other i hi hij1
                have hc : ⌈vt i⌉ = (k : ℤ) := by rw [hk, Int.ceil_natCast]
                have := (hu.2 i hi).2; rw [hc] at this
                rw [hk]; exact_mod_cast this
            exact ⟨by simp [vt']; linarith, by simp [vt']; linarith [(hvt_box i hi).2]⟩)
        have hgt_j0 : vt j0 < vt' j0 := by
          simp only [vt']; have : (u j0 : ℝ) < 0 := by exact_mod_cast hu_neg
          linarith
        linarith
      -- Split on whether ustar = 0 or ustar != 0
      by_cases hu0 : ustar = 0
      · -- ustar = 0 means validW = {0} (since any nonzero u in validW has scoreW u >= 1 > 0 = scoreW 0)!
        have hiso_vt : ∀ w : Fin n → ℤ,
            (∀ r : Fin 2, ∑ i, (A r i : ℝ) * (w i : ℝ) = 0) →
            (∀ i, i ≠ j0 → 0 ≤ w i ∧ w i ≤ ⌈vt i⌉) → w = 0 := by
          intro w hwker hwbox
          by_contra hwne
          have hwv : validW w := ⟨hwker, hwbox⟩
          have hsc_le := hustar_max w hwv
          have hsc0 : scoreW ustar = 0 := by simp [scoreW, hu0]
          have hw_zero_other : ∀ i, i ≠ j0 → i ≠ j1 → w i = 0 := by
            intro i hi0 hi1
            have hmem : i ∈ (Finset.univ.erase j0).erase j1 :=
              Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩⟩
            have hle := Finset.single_le_sum (f := fun k => (w k).toNat) (fun _ _ => Nat.zero_le _) hmem
            have hsc_w : scoreW w = 0 := by omega
            simp only [scoreW] at hsc_w
            have hnn := (hwbox i hi0).1
            omega
          have hct := (ker_iff_real A j0 g a0 a1 p q ha0 ha1 hbez (fun i => (w i : ℝ))).mp hwker
          have hcw1 : (cRow A a0 a1 j1 : ℝ) * (w j1 : ℝ) = 0 := by
            rw [← hct.1, Finset.sum_eq_single j1]
            · intro i _ hne
              by_cases hij0 : i = j0
              · rw [hij0]; simp [cRow_j0 A j0 g a0 a1 ha0 ha1]
              · simp [hw_zero_other i hij0 hne]
            · intro hmem; exact (hmem (Finset.mem_univ j1)).elim
          have hwj1 : w j1 = 0 := by
            have hcR : (cRow A a0 a1 j1 : ℝ) ≠ 0 := by exact_mod_cast hc1_ne
            exact_mod_cast (mul_eq_zero.mp hcw1).resolve_left hcR
          have hwj1_eq := hvalidW_nz_j1 w hwv hwne
          have hvt1_pos : 0 < vt j1 := (Finset.mem_filter.mp hj1F).2.1
          have hceil_pos : (0 : ℤ) < ⌈vt j1⌉ := Int.lt_ceil.mpr (by exact_mod_cast hvt1_pos)
          omega
        exact bound_isolated_one_frac A Δ hrank hΔ j0 g a0 a1 p q hg_pos hgΔ ha0 ha1 hbez
          j1 hj1_ne hc1_ne vt hvt_ker (fun i hi => (hvt_box i hi).1) hvt_int_other hj1_frac hiso_vt
      · -- ustar != 0: ustar j1 = ceil(vt j1) > vt j1; set v' = vt - ustar and flip column j1!
        have hu1_eq : ustar j1 = ⌈vt j1⌉ := hvalidW_nz_j1 ustar hustar_v hu0
        have hvt1_lt : vt j1 < (ustar j1 : ℝ) := by
          rw [hu1_eq]
          rcases lt_or_eq_of_le (Int.le_ceil (vt j1)) with hlt | heq
          · exact hlt
          · have hnn := Int.ceil_nonneg (hvt_box j1 hj1_ne).1
            exact (hj1_frac ⟨⌈vt j1⌉.toNat, heq.trans (by exact_mod_cast (Int.toNat_of_nonneg hnn).symm)⟩).elim
        let A' : Matrix (Fin 2) (Fin n) ℤ := Matrix.of fun r i => if i = j1 then -A r i else A r i
        let v' : Fin n → ℝ := fun i =>
          if i = j1 then (ustar j1 : ℝ) - vt j1 else vt i - (ustar i : ℝ)
        have hA'_j0 : ∀ r, A' r j0 = A r j0 := fun r => by simp [A', hj1_ne.symm]
        have ha0' : (g : ℤ) * a0 = A' 0 j0 := by rw [hA'_j0]; exact ha0
        have ha1' : (g : ℤ) * a1 = A' 1 j0 := by rw [hA'_j0]; exact ha1
        have hrank' : (A'.map (Int.cast : ℤ → ℚ)).rank = 2 := by
          let AQ : Matrix (Fin 2) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
          let AQ' : Matrix (Fin 2) (Fin n) ℚ := A'.map (Int.cast : ℤ → ℚ)
          let Dmat : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i => if i = j1 then -1 else 1)
          have hmul : AQ' = AQ * Dmat := by
            ext r i; simp only [AQ', AQ, A', Dmat, Matrix.map_apply, Matrix.of_apply, Matrix.mul_diagonal]
            split_ifs <;> simp
          have hD2 : Dmat * Dmat = 1 := by
            ext i k; simp only [Dmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs <;> simp
          have hrg : LinearMap.range AQ'.mulVecLin = LinearMap.range AQ.mulVecLin := by
            ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
            constructor
            · rintro ⟨x, rfl⟩; exact ⟨Dmat.mulVec x, by rw [hmul, Matrix.mulVec_mulVec]⟩
            · rintro ⟨x, rfl⟩; exact ⟨Dmat.mulVec x, by rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hD2, Matrix.mul_one]⟩
          change Module.finrank ℚ (LinearMap.range AQ'.mulVecLin) = 2
          rw [hrg]; exact hrank
        have hΔ' : ∀ f, |minor A' f| ≤ Δ := by
          intro f
          have hsub : A'.submatrix id f =
              (A.submatrix id f) * Matrix.diagonal (fun k : Fin 2 => if f k = j1 then (-1 : ℤ) else 1) := by
            ext r k; simp only [A', Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.mul_diagonal]
            split_ifs <;> ring
          have hdet : minor A' f = minor A f * ∏ k : Fin 2, (if f k = j1 then (-1 : ℤ) else 1) := by
            unfold minor; rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
          rw [hdet, abs_mul, Finset.abs_prod]
          have hprod1 : ∏ k : Fin 2, |(if f k = j1 then (-1 : ℤ) else 1 : ℤ)| = 1 := by
            apply Finset.prod_eq_one; intro k _; split_ifs <;> simp
          rw [hprod1, mul_one]; exact hΔ f
        have hc1'_ne : cRow A' a0 a1 j1 ≠ 0 := by
          have : cRow A' a0 a1 j1 = -cRow A a0 a1 j1 := by unfold cRow; simp [A']; ring
          omega
        have hv'_ker : ∀ r : Fin 2, ∑ i, (A' r i : ℝ) * v' i = 0 := by
          intro r
          have hsum : ∑ i, (A' r i : ℝ) * v' i =
              (∑ i, (A r i : ℝ) * vt i) - (∑ i, (A r i : ℝ) * (ustar i : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _
            by_cases hij1 : i = j1
            · rw [hij1]; simp [A', v']; ring
            · simp [A', v', hij1]; ring
          rw [hsum, hvt_ker r, hustar_v.1 r, sub_zero]
        have hv'_nn : ∀ i, i ≠ j0 → 0 ≤ v' i := by
          intro i hi
          by_cases hij1 : i = j1
          · rw [hij1]; simp [v']; linarith
          · simp only [v', hij1, ↓reduceIte]
            obtain ⟨k, hk⟩ := hvt_int_other i hi hij1
            have hc : ⌈vt i⌉ = (k : ℤ) := by rw [hk, Int.ceil_natCast]
            have hle := (hustar_v.2 i hi).2; rw [hc] at hle
            rw [hk]; have : (ustar i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
            linarith
        have hv'_int : ∀ i, i ≠ j0 → i ≠ j1 → ∃ k : ℕ, v' i = (k : ℝ) := by
          intro i hi hij1
          obtain ⟨k, hk⟩ := hvt_int_other i hi hij1
          have hc : ⌈vt i⌉ = (k : ℤ) := by rw [hk, Int.ceil_natCast]
          have hle := (hustar_v.2 i hi).2; rw [hc] at hle
          have hnn := (hustar_v.2 i hi).1
          refine ⟨k - (ustar i).toNat, ?_⟩
          have hto : ((ustar i).toNat : ℤ) = ustar i := Int.toNat_of_nonneg hnn
          have hleN : (ustar i).toNat ≤ k := by omega
          simp only [v', hij1, ↓reduceIte, hk, Nat.cast_sub hleN]
          have : ((ustar i).toNat : ℝ) = (ustar i : ℝ) := by exact_mod_cast hto
          rw [this]
        have hv'_frac : ¬ ∃ k : ℕ, v' j1 = (k : ℝ) := by
          rintro ⟨k, hk⟩
          simp only [v', ↓reduceIte] at hk
          have hnn1 := (hustar_v.2 j1 hj1_ne).1
          have hle_u : (k : ℝ) ≤ (ustar j1 : ℝ) := by linarith [(hvt_box j1 hj1_ne).1]
          have hle_z : (k : ℤ) ≤ ustar j1 := by exact_mod_cast hle_u
          refine hj1_frac ⟨(ustar j1 - k).toNat, ?_⟩
          have hto : ((ustar j1 - k).toNat : ℤ) = ustar j1 - k := Int.toNat_of_nonneg (by omega)
          have htoR : (((ustar j1 - k).toNat : ℕ) : ℝ) = (ustar j1 : ℝ) - (k : ℝ) := by
            have : (((ustar j1 - k).toNat : ℕ) : ℤ) = ustar j1 - k := hto
            exact_mod_cast this
          linarith
        have hceil_v'1 : ⌈v' j1⌉ = 1 := by
          have hpos : 0 < v' j1 := by simp [v']; linarith
          have hlt1 : v' j1 < 1 := by
            simp only [v', ↓reduceIte, hu1_eq]
            linarith [Int.ceil_lt_add_one (vt j1)]
          have h1 : (0 : ℤ) < ⌈v' j1⌉ := Int.lt_ceil.mpr (by exact_mod_cast hpos)
          have h2 : ⌈v' j1⌉ ≤ 1 := Int.ceil_le.mpr (by exact_mod_cast hlt1.le)
          omega
        have hiso_v' : ∀ w : Fin n → ℤ,
            (∀ r : Fin 2, ∑ i, (A' r i : ℝ) * (w i : ℝ) = 0) →
            (∀ i, i ≠ j0 → 0 ≤ w i ∧ w i ≤ ⌈v' i⌉) → w = 0 := by
          intro w hwker hwbox
          by_contra hwne
          let u' : Fin n → ℤ := fun i => if i = j1 then ustar j1 - w j1 else ustar i + w i
          have hu'_valid : validW u' := by
            refine ⟨fun r => ?_, fun i hi => ?_⟩
            · have hsum : ∑ i, (A r i : ℝ) * (u' i : ℝ) =
                  (∑ i, (A r i : ℝ) * (ustar i : ℝ)) + (∑ i, (A' r i : ℝ) * (w i : ℝ)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro i _
                by_cases hij1 : i = j1
                · rw [hij1]; simp [A', u']; ring
                · simp [A', u', hij1]; ring
              rw [hsum, hustar_v.1 r, hwker r, add_zero]
            · by_cases hij1 : i = j1
              · rw [hij1]
                have hw1 := hwbox j1 hj1_ne
                rw [hceil_v'1] at hw1
                have hvt1_pos : 0 < vt j1 := (Finset.mem_filter.mp hj1F).2.1
                have hceil_pos : (1 : ℤ) ≤ ⌈vt j1⌉ := by
                  have : (0 : ℤ) < ⌈vt j1⌉ := Int.lt_ceil.mpr (by exact_mod_cast hvt1_pos)
                  omega
                simp only [u', ↓reduceIte, hu1_eq]
                omega
              · have hwi := hwbox i hi
                have hci : ⌈v' i⌉ = ⌈vt i⌉ - ustar i := by
                  simp only [v', hij1, ↓reduceIte]
                  rw [show vt i - (ustar i : ℝ) = vt i + ((-ustar i : ℤ) : ℝ) by push_cast; ring,
                      Int.ceil_add_intCast]
                  ring
                rw [hci] at hwi
                have husi := hustar_v.2 i hi
                simp only [u', hij1, ↓reduceIte]
                omega
          -- w must be nonzero on some i != j0, j1 (since columns j0, j1 are linearly independent!)
          have hw_other : ∃ i0, i0 ≠ j0 ∧ i0 ≠ j1 ∧ 0 < w i0 := by
            by_contra h; push Not at h
            have hw_z : ∀ i, i ≠ j0 → i ≠ j1 → w i = 0 := by
              intro i hi0 hi1
              have hnn := (hwbox i hi0).1
              have hle := h i hi0 hi1
              omega
            have hct := (ker_iff_real A' j0 g a0 a1 p q ha0' ha1' hbez (fun i => (w i : ℝ))).mp hwker
            have hcw1 : (cRow A' a0 a1 j1 : ℝ) * (w j1 : ℝ) = 0 := by
              rw [← hct.1, Finset.sum_eq_single j1]
              · intro i _ hne
                by_cases hij0 : i = j0
                · rw [hij0]; simp [cRow_j0 A' j0 g a0 a1 ha0' ha1']
                · simp [hw_z i hij0 hne]
              · intro hmem; exact (hmem (Finset.mem_univ j1)).elim
            have hw1 : w j1 = 0 := by
              have hcR : (cRow A' a0 a1 j1 : ℝ) ≠ 0 := by exact_mod_cast hc1'_ne
              exact_mod_cast (mul_eq_zero.mp hcw1).resolve_left hcR
            have hw0 : w j0 = 0 := by
              have htr : tReal A' p q j0 (fun i => (w i : ℝ)) = 0 := by
                unfold tReal; apply Finset.sum_eq_zero; intro i hi
                have hi0 := Finset.ne_of_mem_erase hi
                by_cases hij1 : i = j1
                · rw [hij1]; simp [hw1]
                · simp [hw_z i hi0 hij1]
              have ht := hct.2; rw [htr, add_zero] at ht
              have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
              exact_mod_cast (mul_eq_zero.mp ht).resolve_left hgne
            apply hwne; funext i
            by_cases hi0 : i = j0
            · rw [hi0]; exact hw0
            · by_cases hi1 : i = j1
              · rw [hi1]; exact hw1
              · exact hw_z i hi0 hi1
          obtain ⟨i0, hi0_ne0, hi0_ne1, hi0_pos⟩ := hw_other
          have hmem : i0 ∈ (Finset.univ.erase j0).erase j1 :=
            Finset.mem_erase.mpr ⟨hi0_ne1, Finset.mem_erase.mpr ⟨hi0_ne0, Finset.mem_univ _⟩⟩
          have hsc_lt : scoreW ustar < scoreW u' := by
            apply Finset.sum_lt_sum
            · intro i hi
              have hi1 := Finset.ne_of_mem_erase hi
              have hi0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              have hnn1 := (hustar_v.2 i hi0).1
              have hnn2 := (hwbox i hi0).1
              simp only [u', hi1, ↓reduceIte]; omega
            · refine ⟨i0, hmem, ?_⟩
              have hnn1 := (hustar_v.2 i0 hi0_ne0).1
              simp only [u', hi0_ne1, ↓reduceIte]; omega
          have := hustar_max u' hu'_valid
          omega
        have hv'_bd := bound_isolated_one_frac A' Δ hrank' hΔ' j0 g a0 a1 p q hg_pos hgΔ ha0' ha1' hbez
          j1 hj1_ne hc1'_ne v' hv'_ker hv'_nn hv'_int hv'_frac hiso_v'
        have hv'j0 : v' j0 = vt j0 - (ustar j0 : ℝ) := by simp [v', hj1_ne.symm]
        have hu0_R : (ustar j0 : ℝ) ≤ 0 := by exact_mod_cast hustar_j0_le
        linarith

end IPProximityTwoRows

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R1_H2_R1.H1 := by
  intro n A Δ e _ hΔ2 hrank _ hΔ _ v hv0 hv_ker _ _ hiso j0
  exact IPProximityTwoRows.bound_coord A Δ hΔ2 hrank hΔ v hv0 hv_ker hiso j0
