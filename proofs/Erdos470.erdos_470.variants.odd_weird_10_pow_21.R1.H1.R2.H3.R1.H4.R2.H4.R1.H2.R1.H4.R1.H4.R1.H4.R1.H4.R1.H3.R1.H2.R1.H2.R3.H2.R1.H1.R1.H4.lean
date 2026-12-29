import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ·13ʲ with 17 and five primes from 19, or with six primes from 19.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of five small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2457.
open Nat renaming not_le → notLe, le_mul_of_pos_right → leMulR, mul_mod → mulMod
open Bool renaming and_eq_true → andTrue, false_or → dropFalse
open Nat renaming
  mul_le_mul → mulLE,
  mul_le_mul_left → mulL,
  mul_le_mul_right → mulR,
  pow_le_pow_left → powL,
  pow_le_pow_right → powR,
  le_of_succ_le → leStep,
  le_self_pow → lePow,
  mul_lt_mul_of_pos_right → mulLtR,
  mul_lt_mul_of_pos_left → mulLtL,
  mem_properDivisors → memPD,
  lt_of_mul_lt_mul_right → ltMulR

namespace WeirdSixBeyondThirteen

private abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e <;> simp [sigmaPE]

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [sigmaPE, Finset.sum_range_succ, *]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    conv_lhs => rw [sigmaPE, ih]
    rw [sigmaPE, Nat.mul_add, ← pow_succ', Nat.add_assoc]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    totalD n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, ValidIvs] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [ValidIvs, List.forall_mem_cons] at hacc
    rw [pushIv]
    split <;> simp only [ValidIvs, List.forall_mem_cons]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [mergeIvsRev, ValidIvs, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [mergeIvsRev]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine validIvs_pushIv ?_ ha | skip
    all_goals
      simp only [ValidIvs, List.forall_mem_cons] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [Finset.sum_insert (λ u ↦ hx (hT u)), hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (List.nodup_cons.mp h).1)
      (validIvs_subsetSumIvs xs (List.nodup_cons.mp h).2)

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [andTrue, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma combine {A q B : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [memPD]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (Nat.le_of_dvd hB dx).trans_lt (by simpa using mulLtR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := memPD.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, mulLtL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ totalD A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 15, 18]

private def bad (b : ℕ) : Bool := holes.contains b
private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [1, 13]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 7, 13]
  | 22 => [9, 13]
  | 23 => [3, 7, 13]
  | 24 => [1, 3, 7, 13]
  | 25 => [3, 9, 13]
  | 26 => [1, 3, 9, 13]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2457 % x = 0 ∧ x < 2457 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma small_rep {B b : ℕ} (hP0 : 2457 ∣ B) (hB : 2457 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [memPD]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ totalD A)
    (h2 : totalD A + 54 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := mulL q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := mulL q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * totalD B < q * (b + 27 + B) :=
        mulLtL (by omega) hq.pos
      have e2 : q * (totalD A + B) ≤ q * (totalD B + A) :=
        mulL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ totalD A)
    (h2 : totalD A + 54 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := leMulR A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : totalD (A * q ^ (j + 1)) =
        totalD A + q * totalD (A * q ^ j) := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ totalD A := by omega
    have hmono : totalD A + A * q ^ j ≤ (totalD (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : totalD A * q ^ j ≤ totalD A * sigmaPE q j :=
        mulL _ hXY
      have k2 : (totalD A - A) * 1 ≤ (totalD A - A) * q ^ j :=
        mulL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ totalD A * q ^ j := mulR _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        totalD A + q * totalD (A * q ^ j)
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

private lemma grow' {A q : ℕ} (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 53 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 54 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1800 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 13 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 2457 ≤ q * A := mulL q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mulR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mulL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2457 ≤ A) (hP0 : 2457 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, andTrue, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, andTrue] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [andTrue, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact memPD.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2457 ≤ A
  factor : 2457 ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * totalD A

private lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (leMulR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {n : ℕ} (hn : 2457 ≤ n) (hd : 2457 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13

private def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 17 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 17 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (Nat.le_of_dvd h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
private lemma wide_ok {q : ℕ} (hq : q.Prime) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wide
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (Nat.le_of_dvd h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

private def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

private lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, andTrue] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- An exact two-prime cofactor supplies a small divisor. If its
-- exponent is one, its successor divides the required divisor sum.
private def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    scan (λ j ↦
      let r := lo+j
      R % r != 0 || (R % (r^2) != 0 && T % (r+1) != 0)) (cap+1-lo)

private def reject (lo A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

private def residueTest (lo A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  let n := (t * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ 128) && (2*A*w % S == t % S) &&
    scan (λ j ↦ reject lo A S t (S*(j+1)-m)) n)

private def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

private lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mulMod, h1, h2]
    · right; rw [mulMod, h2, mul_zero, Nat.zero_mod]
  · right; rw [mulMod, h1, zero_mul, Nat.zero_mod]

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 17 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [mulMod, hi, hp4, Nat.add_mod, mulMod p, hp4, hs]
          decide
        · left
          rw [mulMod, hi, hp4, Nat.add_mod, mulMod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

private lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) (hxtra : extra lo R T = false) : residueTest lo A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / Nat.gcd (2*A) S)
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject lo A S t (t * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mulL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      decide_eq_false H, dropFalse, ← h, Nat.mul_div_cancel_left _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest lo A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, dropFalse,
    andTrue, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := Nat.mul_pos ht hr
  have hlim := mulL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (t * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scan_ok hscan (i := k-1) (by omega)
  change reject lo A S t (S*(k-1+1)-m) = true at hj
  rw [Nat.sub_add_cancel hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

private def first (i j k b : ℕ) := 27 * 7^i * 13^j * k^b
private def firstSum (i j k b : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE 13 j * sigmaPE k b

private def seed (i j : ℕ) := 27 * 7^i * 13^j
private def seedSum (i j : ℕ) := 40 * sigmaPE 7 i * sigmaPE 13 j

private def trial (i j : ℕ) := baseOK (seed i j) (seedSum i j) [(3,3),(7,i),(13,j)]

private lemma seed_sum (i j : ℕ) : totalD (seed i j) = seedSum i j := by
  have h7 : Nat.Prime 7 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h13' : ¬13 ∣ 27 * 7^i := ndvd_mul2 h13 (by decide) (ndvd_pow h13 h7 (by decide))
  have h27 : totalD (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow h13 h13' j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

private lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (i j : ℕ) :
    ¬ p ∣ seed i j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 13) (by omega))

private lemma first_sum {k : ℕ} (hk : k.Prime) (hk0 : 17 ≤ k) (i j b : ℕ) :
    totalD (first i j k b) = firstSum i j k b := by
  change totalD (seed i j * k^b) = seedSum i j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hk hk0 i j) b, seed_sum]

private lemma start_covered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    Covered (seed i j) (seedSum i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 2457 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 13 (by omega : j ≠ 0))
  have hpos : 0 < seed i j := by unfold seed; positivity
  exact ⟨Nat.le_of_dvd hpos hd,hd,hs,hp.1,hp.2⟩

private def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest (if m = 2 then p else 0) A S t

private def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

private def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The final upper bound is always checked in expand.
private def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

private def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

private def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    Nat.gcd wheel p != 1 || (decide (128 ≤ p) && Nat.gcd wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

-- If the three remaining primes each occur once, the cofactor sum
-- is zero or two modulo three. The three congruences force one.
private def blocked (A S t v : ℕ) : Bool :=
  decide (10^21 ≤ A * v^4) && decide (A % 27 = 0) &&
    ((t == 18 && S % 27 == 18) || (t == 6 && S % 9 == 6) || (t == 2 && S % 3 == 2))

-- Partition the finite search so that each kernel computation
-- handles just one set of prefixes. The choice lemma assigns every
-- possible tuple to a set before any case can be discarded.
private def gate0 (z i j : ℕ) : Bool :=
  if i ≠ 1 then z == i%9 else if j ≠ 2 then z == 9 else decide (10 ≤ z)

private def gate1 (z k : ℕ) : Bool :=
  if z < 10 then true else if k = 19 then decide (13 ≤ z) else
    z == (if k = 17 then 10 else if k = 23 then 11 else 12)

private def gate2 (z p : ℕ) : Bool :=
  if z < 13 then true else if p = 31 then decide (17 ≤ z) else z == 13 + p/2%4

private def gate3 (z q : ℕ) : Bool :=
  if z < 17 then true else z == 17 + q/2%16

private def afterQ (z t q A S : ℕ) : Bool :=
  !gate3 z q || blocked A S t (q+2) || cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ below X Y 2 (r+2) || cut X Y t 2 (r+2))

private def afterP (z t p A S : ℕ) : Bool :=
  let l := max 37 (p+2)
  !gate2 z p || cut A S t 4 l || expand A S 4 l (afterQ z t)

private def row (z k A S : ℕ) : Bool :=
  let l := max 29 (k+2)
  !gate1 z k || holes.all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP z t))

private def startRow (z i j : ℕ) : Bool :=
  let A := seed i j
  let S := seedSum i j
  !gate0 z i j || decide (10^21 ≤ A * (17*29*37*41*43*47)) ||
    (below A S 6 129 && expand A S 6 17 (row z))

private def table (z : ℕ) : Bool :=
  scan (λ i ↦ scan (λ j ↦ startRow z (i+1) (j+1)) 8) 10

private def seedsFor (i : ℕ) : Bool :=
  scan (λ j ↦ decide (10^21 ≤ seed i (j+1) * (17*29*37*41*43*47)) || trial i (j+1)) 8

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
private lemma baseData (z : ℕ) (h0 : 1 ≤ z) (hz : z < 11) : seedsFor z = true := by
  have H : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
private lemma allRows (z : ℕ) (hz : z < 33) : table z = true := by
  have H : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18 ∨ z = 19 ∨ z = 20 ∨ z = 21 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ z = 26 ∨ z = 27 ∨ z = 28 ∨ z = 29 ∨ z = 30 ∨ z = 31 ∨ z = 32 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {A S t R T m p : ℕ}
    (hA : Covered A S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 2457) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := lt_of_le_of_lt (mulL A hpow) hc
  simp only [cut, decide_eq_false (notLe.mpr hsm), decide_eq_false (notLe.mpr hdef), hn,
    Bool.or_self]

private lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact mulR p ih

private def RatioCap (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

private lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RatioCap v 1 (p^e) (sigmaPE p e) :=
  ⟨hv, by simpa only [pow_one] using leStep (geom_bound hv hp e)⟩

private lemma capMul (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RatioCap v n N T) :
    RatioCap v (n+1) (p^e * N) (sigmaPE p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mulLE (leStep (geom_bound b.1 hp e)) b.2 using 1 <;> ring

private lemma capLt {A S v n N T : ℕ} (b : RatioCap v n N T) (h : 2*A*N < S*T) :
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := mulLtR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mulL S b.2 using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (ltMulR bound))

private lemma capAdd {A S v n N T t : ℕ} (b : RatioCap v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

private lemma extra_two_false {lo r s f g : ℕ} (hr : r.Prime)
    (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) :
    extra lo (r^f * s^g) (sigmaPE r f * sigmaPE s g) = false := by
  let R := r^f * s^g
  let T := sigmaPE r f * sigmaPE s g
  have hr2 := hr.two_le
  have hprod := mulLE (leStep (geom_bound hr2 le_rfl f))
    (leStep (geom_bound hr2 hrs g))
  have hmul : (r-1)^2*T ≤ r^2*R := by
    unfold T R
    convert hprod using 1 <;> ring
  have heq : (r-1)^2 + 2*r = r^2+1 := by
    have h1 : r-1+1 = r := by omega
    nlinarith
  have hsub : r*T ≤ r*R + 2*T := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r*(r*T) = r^2*T := by ring
      _ ≤ ((r-1)^2 + 2*r)*T := mulR T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert Nat.add_le_add_right hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : extra lo R T = true := by simpa using h
  simp only [extra, andTrue, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hx := scan_ok hsn (i := r-lo) (by omega)
  simp only [Nat.add_sub_of_le hr0, Nat.mod_eq_zero_of_dvd hdiv, bne_self_eq_false,
    dropFalse, andTrue] at hx
  rcases Nat.eq_or_lt_of_le hf with he | he
  · have hd : r+1 ∣ T := by
      have h1 : sigmaPE r f = r+1 := by rw [← he]; simp [sigmaPE, add_comm]
      unfold T
      rw [h1]
      exact dvd_mul_right _ _
    simpa only [Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_eq_true] using hx.2
  · have hd : r^2 ∣ R := (pow_dvd_pow r he).mul_right _
    simpa only [Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_eq_true] using hx.1

private lemma smaller_sum {A R X : ℕ} (ha : 0 < A) (hr : 1 < R)
    (hd : ∀ x ∈ (A * R).properDivisors, x.Deficient) (hx : X ∣ A) :
    totalD X < 2*X := by
  have hh : X < A * R := lt_of_le_of_lt (Nat.le_of_dvd ha hx)
    (by simpa using mulLtL hr ha)
  have hxdef := hd X (memPD.mpr ⟨hx.mul_right R,hh⟩)
  have hsum := sum_div_split (Nat.pos_of_dvd_of_pos hx ha)
  unfold Nat.Deficient at hxdef
  omega

-- The product 2457*k*p is already nondeficient if p ≤ 23.
-- After that, q < 37 leaves only p = 29 and q = 31.
set_option maxHeartbeats 1800000 in
private lemma early {i j k b p q d e R : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hk : k.Prime) (hp : p.Prime) (hq : q.Prime)
    (hk0 : 17 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hR : 1 < R)
    (hdef : ∀ x ∈ (first i j k b * p^d * q^e * R).properDivisors, x.Deficient) :
    29 ≤ p ∧ 37 ≤ q := by
  have hA : 0 < first i j k b * p^d * q^e := by
    have := hk.pos; have := hp.pos; have := hq.pos
    unfold first
    positivity
  have hbase : 2457 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 13 (by omega : j ≠ 0))
  have hpair : first 1 1 k 1 * p^1 ∣ first i j k b * p^d :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul hbase (pow_dvd_pow k hb)) (pow_dvd_pow p hd)
  have hp' : ¬ p ∣ first 1 1 k 1 :=
    ndvd_mul2 hp (seed_free hp (by omega) 1 1) (ndvd_pow hp hk (by omega))
  have hq' : ¬ q ∣ first 1 1 k 1 * p^1 :=
    ndvd_mul2 hq (ndvd_mul2 hq (seed_free hq (by omega) 1 1)
      (ndvd_pow hq hk (by omega))) (ndvd_pow hq hp (by omega))
  have hkp : 4480*(k+1)*(p+1) < 2*(2457*k*p) := by
    have hu := smaller_sum hA hR hdef (hpair.mul_right (q^e))
    rw [sig_mul_pow hp hp' 1, first_sum hk hk0] at hu
    simpa only [firstSum,first,sigmaPE,Nat.zero_add,pow_one, Nat.add_comm 1 k,Nat.add_comm 1 p] using hu
  have hp29 : 29 ≤ p := by
    by_contra! h
    have hp23 := (by decide +kernel : ∀ n, n < 29 → Nat.Prime n → n ≤ 23) p h hp
    have hk19 := (by decide +kernel : ∀ n, n < 22 → Nat.Prime n → n ≤ 19)
      k (by omega) hk
    nlinarith [mulLE hk19 hp23, mulR p hk19, mulL k hp23]
  refine ⟨hp29,?_⟩
  by_contra! h
  have hkpq : 4480*(k+1)*(p+1)*(q+1) < 2*(2457*k*p*q) := by
    have hu := smaller_sum hA hR hdef (Nat.mul_dvd_mul hpair (pow_dvd_pow q he))
    rw [sig_mul_pow hq hq' 1, sig_mul_pow hp hp' 1, first_sum hk hk0] at hu
    simpa only [firstSum,first,sigmaPE,Nat.zero_add,pow_one, Nat.add_comm 1 k,
      Nat.add_comm 1 p,Nat.add_comm 1 q] using hu
  have hq31 := (by decide +kernel : ∀ n, n < 37 → 31 ≤ n → Nat.Prime n → n = 31)
    q h (by omega) hq
  have hpEq : p = 29 := by omega
  rw [hpEq,hq31] at hkpq
  omega

private lemma mod_three {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) :
    sigmaPE p 1 % 3 = 0 ∨ sigmaPE p 1 % 3 = 2 := by
  have hnd : ¬ 3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  simp only [sigmaPE,Nat.zero_add,pow_one]
  omega

private lemma blocked_false {A S t lo r s u f g h : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hl : 17 ≤ lo)
    (hr0 : lo ≤ r) (hs0 : lo ≤ s) (hu0 : lo ≤ u)
    (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hc : A * (r^f * (s^g * u^h)) < 10^21)
    (heq : S * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)) =
      2*A * (r^f * (s^g * u^h)) + t) :
    blocked A S t lo = false := by
  by_contra hn
  have hb : blocked A S t lo = true := by simpa using hn
  simp only [blocked, andTrue, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  obtain ⟨⟨hsize,ha⟩,hres⟩ := hb
  have hlr := hr0.trans (lePow (by omega : f ≠ 0) _)
  have hls := hs0.trans (lePow (by omega : g ≠ 0) _)
  have hlu := hu0.trans (lePow (by omega : h ≠ 0) _)
  have hbad : ¬ lo^4 ≤ r^f * (s^g * u^h) :=
    λ hle ↦ (Nat.not_lt.mpr (hsize.trans (mulL _ hle))) hc
  have hf1 : f = 1 := by
    by_contra! hne
    have hsq := (powL hr0 2).trans (powR hr.pos (by omega : 2 ≤ f))
    apply hbad
    rw [show lo^4 = lo^2 * (lo * lo) by ring]
    exact mulLE hsq (mulLE hls hlu)
  have hg1 : g = 1 := by
    by_contra! hne
    have hsq := (powL hs0 2).trans (powR hs.pos (by omega : 2 ≤ g))
    apply hbad
    rw [show lo^4 = lo * (lo^2 * lo) by ring]
    exact mulLE hlr (mulLE hsq hlu)
  have hh1 : h = 1 := by
    by_contra! hne
    have hsq := (powL hu0 2).trans (powR hu.pos (by omega : 2 ≤ h))
    apply hbad
    rw [show lo^4 = lo * (lo * lo^2) by ring]
    exact mulLE hlr (mulLE hls hsq)
  subst f; subst g; subst h
  let T := sigmaPE r 1 * (sigmaPE s 1 * sigmaPE u 1)
  have ht : T % 3 = 0 ∨ T % 3 = 2 := by
    unfold T
    rw [mulMod, mulMod (sigmaPE s 1)]
    rcases mod_three hr (hl.trans hr0) with hr3 | hr3 <;>
      rcases mod_three hs (hl.trans hs0) with hs3 | hs3 <;>
      rcases mod_three hu (hl.trans hu0) with hu3 | hu3 <;>
      rw [hr3,hs3,hu3] <;> decide
  have hmod : S*T % 27 = t % 27 := by
    unfold T
    rw [heq, Nat.add_mod, mulMod (2*A), mulMod 2 A, ha]
    simp
  rcases hres with (⟨ht18,hS⟩ | ⟨ht6,hS⟩) | ⟨ht2,hS⟩
  · rw [mulMod S T, hS] at hmod
    omega
  · have h9 : S*T % 9 = t % 9 := by omega
    rw [mulMod S T, hS] at h9
    omega
  · have h3 : S*T % 3 = t % 3 := by omega
    rw [mulMod S T, hS] at h3
    omega

private lemma lower_ok {A S p e : ℕ} (he : 1 ≤ e)
    (h : S * sigmaPE p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltMulR
    (lt_of_le_of_lt (mulL S (sigmaPE_ge_pow p e)) (by rwa [mul_assoc]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ sigmaPE p (e+1) := by
      rw [sigmaPE, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (sigmaPE_ge_pow p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mul_assoc S, mul_assoc (2*A), ← pow_succ', mul_assoc]
      exact lt_of_le_of_lt (mulL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltMulR hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

private lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, andTrue] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := lt_of_le_of_lt (mulL A (powL hvp m)) hs
    simp only [outside, decide_eq_false (notLe.mpr hsm), hgeo v hv hvp, Bool.or_self]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && Nat.gcd wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : Nat.gcd wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, dropFalse] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 7 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mulL A
        (powR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mul_assoc] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

private lemma choice_of_table (i j k p q : ℕ) :
    ∃ z, z < 33 ∧ gate0 z i j = true ∧ gate1 z k = true ∧
      gate2 z p = true ∧ gate3 z q = true := by
  by_cases hi : i ≠ 1
  · refine ⟨i%9, ?_⟩
    simp [gate0,gate1,gate2,gate3,hi, show i%9 < 10 by omega,
      show i%9 < 13 by omega, show i%9 < 17 by omega]
    omega
  by_cases hj : j ≠ 2
  · exact ⟨9,by simp [gate0,gate1,gate2,gate3,hi,hj]⟩
  by_cases hk : k = 19
  · by_cases hp : p = 31
    · refine ⟨17+q/2%16, ?_⟩
      simp [gate0,gate1,gate2,gate3,hi,hj,hk,hp]
      omega
    · refine ⟨13+p/2%4, ?_⟩
      simp [gate0,gate1,gate2,gate3,hi,hj,hk,hp]
      omega
  · by_cases h17 : k = 17
    · exact ⟨10,by simp [gate0,gate1,gate2,gate3,hi,hj,h17]⟩
    by_cases h23 : k = 23
    · exact ⟨11,by simp [gate0,gate1,gate2,gate3,hi,hj,h23]⟩
    exact ⟨12,by simp [gate0,gate1,gate2,gate3,hi,hj,hk,h17,h23]⟩

private lemma choose {z i j k b : ℕ} (hz : z < 33) (hg : gate0 z i j = true)
    (hk : k.Prime) (hks : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i j * k^6 < 10^21)
    (hp : first i j k b * (29*37*41*43*47) < 10^21)
    (hnext : firstSum i j k b < 2 * first i j k b)
    (hsize : first i j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i j) (seedSum i j) 6 v = false) :
    trial i j = true ∧ k < 129 ∧ row z k (first i j k b) (firstSum i j k b) = true := by
  have hlim : seed i j * (17*29*37*41*43*47) < 10^21 := by
    rw [show 17*29*37*41*43*47 = 17*(29*37*41*43*47) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (mulR _ (mulL (seed i j)
      (hks.trans (lePow (by omega : b ≠ 0) k)))) hp
  have h7 := lePow (by omega : i ≠ 0) 7
  have h13 := lePow (by omega : j ≠ 0) 13
  have hi' : i ≤ 10 := by
    by_contra! h
    have hlow := mulLE (mulL 27
      (powR (by decide : 0 < 7) h)) h13
    exact absurd (lt_of_le_of_lt (mulR _ hlow) hlim) (by decide)
  have hj' : j ≤ 8 := by
    by_contra! h
    have hlow := mulLE (mulL 27 h7)
      (powR (by decide : 0 < 13) h)
    exact absurd (lt_of_le_of_lt (mulR _ hlow) hlim) (by decide)
  have hb' : b ≤ 7 := by
    by_contra! h
    have ha := mulLE (mulL 27 h7) h13
    have h17 := (powL hks 8).trans (powR hk.pos h)
    have hm := mulR (29*37*41*43*47) (mulLE ha h17)
    exact absurd (lt_of_le_of_lt hm hp) (by decide)
  have hs := scan_ok (baseData i hi (by omega)) (i := j-1) (by omega)
  simp only [Nat.sub_add_cancel hj, decide_eq_false (notLe.mpr hlim), dropFalse] at hs
  have hh := scan_ok (scan_ok (allRows z hz) (i := i-1) (by omega)) (i := j-1) (by omega)
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at hh
  simp only [startRow, hg, Bool.not_true, decide_eq_false (notLe.mpr hlim), dropFalse,
    andTrue] at hh
  have hmax : k < 129 := by
    by_contra! h
    exact Bool.false_ne_true ((geo 129 (by decide) h).symm.trans hh.1)
  exact ⟨hs,hmax,expand_ok hh.2 hk hks hks hcap (by decide) geo hb hb' hnext hsize⟩

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,lt_of_le_of_lt (mulL _ (powL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
private lemma no_row {z i j k b p q r d e f t : ℕ}
    (hkG : gate1 z k = true) (hpG : gate2 z p = true) (hqG : gate3 z q = true)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : max 29 (k+2) ≤ p) (hq0 : max 37 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hrow : row z k (first i j k b) (firstSum i j k b) = true) (ht : t ∈ holes)
    (h5 : first i j k b * p^5 < 10^21)
    (h4 : first i j k b * p^d * q^4 < 10^21)
    (h3 : first i j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first i j k b) (firstSum i j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (first i j k b * p^d)
      (firstSum i j k b * sigmaPE p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) 3 v = false)
    (g2 : below (first i j k b * p^d * q^e * r^f)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 (r+2) = false)
    (hb3 : blocked (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) t (q+2) = false)
    (h0 : cut (first i j k b) (firstSum i j k b) t 5 (max 29 (k+2)) = false)
    (h1 : cut (first i j k b * p^d) (firstSum i j k b * sigmaPE p d) t 4 (max 37 (p+2)) = false)
    (h2 : cut (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i j k b * p^d * q^e * r^f)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  simp only [row, hkG, Bool.not_true, dropFalse] at hrow
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [h0, dropFalse] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hr' := next_data (p := r) (by omega) h3'
  have hpc := expand_ok hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP, hpG, Bool.not_true, h1, dropFalse] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ, hqG, Bool.not_true, h2, hb3, dropFalse] at hqc
  have hrc := expand_ok hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [g2, h3', dropFalse, Bool.false_eq_true] at hrc

set_option maxHeartbeats 5500000 in
private lemma ruled_out {i j k b p q r s u d e f g h : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 17 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact seed_free (by assumption) (by omega) i j
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have hA0 : 41769 ≤ A := mulLE (mulLE (mulL 27
    (lePow (by omega : i ≠ 0) 7)) (lePow (by omega : j ≠ 0) 13))
    (hks.trans (lePow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lePow (by omega) _
  have hqe : q ≤ q^e := lePow (by omega) _
  have hrf : r ≤ r^f := lePow (by omega) _
  have hsg : s ≤ s^g := lePow (by omega) _
  have huh : u ≤ u^h := lePow (by omega) _
  have hR : 1 < r^f * (s^g * u^h) := lt_of_lt_of_le (hr.one_lt.trans_le hrf)
    (leMulR _ (Nat.mul_pos (pow_pos hs.pos _) (pow_pos hu.pos _)))
  obtain ⟨hp29,hq37⟩ := early hi hj hb hd he hk hp hq hks hkp hq0 hR
    (by simpa only [mul_assoc] using hdef)
  have hr41 : 41 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 41 → 39 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have hu47 : 47 ≤ u := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 47 → 45 ≤ n → ¬ Nat.Prime n) u h (by omega) hu
  have wp := hp29.trans hpd
  have wq := hq37.trans hqe
  have wr := hr41.trans hrf
  have ws := (show 43 ≤ s by omega).trans hsg
  have wu := hu47.trans huh
  have hp0 := max_le hp29 hkp
  have hq1 := max_le hq37 hq0
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = p * (p * (p * (p * p))) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hmin : (max 29 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (powL hp0 5).trans hmin5
  have hbound := lt_of_le_of_lt (mulL (first i j k b) hmin) hlt
  have hcap6 : seed i j * k^6 < 10^21 := by
    rw [show seed i j * k^6 = seed i j * k * k^5 by ring]
    exact lt_of_le_of_lt (mulLE (mulL _ (lePow
      (by omega : b ≠ 0) k)) (powL (show k ≤ max 29 (k+2) by omega) 5)) hbound
  have htot : totalD (A * p^d * q^e * r^f * s^g * u^h) =
      firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    rw [sig_mul_pow hu freeu,
      sig_mul_pow hs frees,
      sig_mul_pow hr freer,
      sig_mul_pow hq freeq,
      sig_mul_pow hp freep, show A = seed i j * k^b from rfl,
      sig_mul_pow hk (seed_free hk (by omega) i j), seed_sum]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → below (seed i j) (seedSum i j) 6 v = false := by
    intro v hv hvk
    refine capLt (capMul k b hvk (capMul p d (by omega) (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))))) ?_
    simpa only [A,seed,seedSum,first,firstSum,mul_assoc] using hbig
  have hminProd : first i j k b * (29*37*41*43*47) < 10^21 := by
    rw [show (29*37*41*43*47 : ℕ) = 29*(37*(41*(43*47))) by decide]
    exact lt_of_le_of_lt (mulL _ (mulLE wp
      (mulLE wq (mulLE wr (mulLE ws wu))))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact lt_of_lt_of_le (by decide : 1 < 29^5)
        ((powL hp29 5).trans hmin5))
    (first_sum hk hks i j b) hdef
  have hsize1 := lt_of_le_of_lt (mulL (first i j k b)
    (powL (show k ≤ max 29 (k+2) by omega) 5)) hbound
  obtain ⟨z,hz,hiG,hkG,hpG,hqG⟩ := choice_of_table i j k p q
  obtain ⟨hor,hk129,hrow⟩ := choose hz hiG hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered (by omega : 1 ≤ i) hj hor
  have h0 : Covered A (firstSum i j k b) := extend hseed hk (seed_free hk (by omega) i j)
    (by omega) (le_trans (show 4*k+61 ≤ 2457 by omega) hseed.lower) b
  have hd6 : d ≤ 6 := by
    by_contra! hc
    have hz : 29^7 ≤ p^d := (powL (by omega : 29 ≤ p) 7).trans
      (powR hp.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE hz (mulLE wq (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hc5 : A * p^5 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin5) (by simpa only [A,mul_assoc] using hlt)
  have hpmax : p < 2100 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA0 (powL hc 5)) hc5) (by decide)
  have h1 := extend h0 hp freep
    (by omega) (show 4*p+61 ≤ A by omega) d
  have hA1 : 1211301 ≤ A * p^d := mulLE hA0 wp
  have he6 : e ≤ 6 := by
    by_contra! hc
    have hz : 37^7 ≤ q^e := (powL (by omega : 37 ≤ q) 7).trans
      (powR hq.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE wp (mulLE hz (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin4 : q^4 ≤ (q^e * (r^f * (s^g * u^h))) := by
    rw [show q^4 = (q * (q * (q * q))) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc4 : A * p^d * q^4 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have hqmax : q < 6000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA1 (powL hc 4)) hc4) (by decide)
  have h2 := extend h1 hq freeq
    (by omega) (show 4*q+61 ≤ A * p^d by omega) e
  have hA2 : 44818137 ≤ A * p^d * q^e := mulLE hA1 wq
  have hf6 : f ≤ 6 := by
    by_contra! hc
    have hz : 41^7 ≤ r^f := (powL (by omega : 41 ≤ r) 7).trans
      (powR hr.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE wp (mulLE wq (mulLE hz (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin3 : r^3 ≤ (r^f * (s^g * u^h)) := by
    rw [show r^3 = (r * (r * r)) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have hrmax : r < 30000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA2 (powL hc 3)) hc3) (by decide)
  have h3 := extend h2 hr freer
    (by omega) (show 4*r+61 ≤ A * p^d * q^e by omega) f
  have hA3 : 1837543617 ≤ A * p^d * q^e * r^f := mulLE hA2 wr
  have hmin2 : s^2 ≤ (s^g * u^h) := by
    rw [show s^2 = (s * s) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have hsmax : s < 800000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA3 (powL hc 2)) hc2) (by decide)
  have h4 := extend h3 hs frees
    (by omega) (show 4*s+61 ≤ A * p^d * q^e * r^f by omega) g
  have hA4 : 79014375531 ≤ A * p^d * q^e * r^f * s^g := mulLE hA3 ws
  have hmin1 : u^1 ≤ u^h := by
    rw [show u^1 = u by ring]
    exact huh
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have humax : u < 16000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA4 (powL hc 1)) hc1) (by decide)
  have h5 := extend h4 hu freeu
    (by omega) (show 4*u+61 ≤ A * p^d * q^e * r^f * s^g by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.lower h5.factor
    (by simpa only [A,mul_assoc] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ht
    omega
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp (by omega) d) wqrsu
  refine no_row hkG hpG hqG hp hq hr hp0 hq1 hr0 hd he hf hd6 he6 hf6 hrow ht
    hc5 hc4 hc3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv hvp
    refine capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega)))))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · intro v hv hvq
    refine capAdd (capMul q e hvq (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · intro v hv hvr
    refine capAdd (capMul r f hvr (capMul s g (by omega) (capLast u h hv (by omega)))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · refine capAdd (capMul s g hs0 (capLast u h (by omega) (by omega))) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · refine blocked_false hr hs hu (by omega) hr0 (by omega) (by omega) hf hg hh
      (by simpa only [A,mul_assoc] using hlt) ?_
    simpa only [A,mul_assoc] using heq
  · have hl : (max 29 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) := lt_of_lt_of_le (by decide : 1 < 29^5)
      (le_trans (powL (by omega) 5) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 37 (p+2))^4 ≤ (q^e * (r^f * (s^g * u^h))) := (powL hq1 4).trans hmin4
    have hpos : 1 < (q^e * (r^f * (s^g * u^h))) := lt_of_lt_of_le (by decide : 1 < 37^4)
      (le_trans (powL (by omega) 4) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (q+2)^3 ≤ (r^f * (s^g * u^h)) := (powL hr0 3).trans hmin3
    have hpos : 1 < (r^f * (s^g * u^h)) := lt_of_lt_of_le (by decide : 1 < 39^3)
      (le_trans (powL (by omega) 3) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (r+2)^2 ≤ (s^g * u^h) := (powL hs0 2).trans hmin2
    have hpos : 1 < (s^g * u^h) := lt_of_lt_of_le (by decide : 1 < 39^2)
      (le_trans (powL (by omega) 2) hl)
    refine cut_false h3 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wsu ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false hs hs0 (by omega : s ≤ u) hg)
    simpa only [A,mul_assoc] using heq

end WeirdSixBeyondThirteen

open WeirdSixBeyondThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4]
  constructor
  · intro xs ys hm _
    obtain ⟨hx,ht,hl⟩ := hm
    rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,j⟩, _ | ⟨⟨a4,b⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,hj⟩,⟨hk,rfl,hb⟩⟩ := hx
    subst h1
    rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
      _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons,List.foldr_nil] at ht
    obtain ⟨hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
    suffices H : ∀ n : ℕ, n = first i j 17 b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
        n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
      apply H
      simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]
      ring
    rintro n rfl hlt hw hdef
    exact ruled_out hi hj hb hk (by decide : 17 ≤ 17) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
      hd he hf hg hh hlt hw hdef
  · intro xs ys hm _
    obtain ⟨hx,ht,hl⟩ := hm
    rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,j⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,hj⟩⟩ := hx
    subst h1
    rcases ys with _ | ⟨⟨k,b⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
      _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons,List.foldr_nil] at ht
    obtain ⟨hk0,-,hk,-,hb,hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
    suffices H : ∀ n : ℕ, n = first i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
        n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
      apply H
      simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]
      ring
    rintro n rfl hlt hw hdef
    exact ruled_out hi hj hb hk (by omega : 17 ≤ k) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
      hd he hf hg hh hlt hw hdef
