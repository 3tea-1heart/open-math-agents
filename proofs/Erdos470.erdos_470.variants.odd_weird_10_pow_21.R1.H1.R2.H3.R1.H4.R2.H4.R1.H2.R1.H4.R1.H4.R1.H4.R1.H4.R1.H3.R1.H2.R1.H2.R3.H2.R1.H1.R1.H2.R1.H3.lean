import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ·17ʲ·19ᵇ·23ᶜ followed by four primes ≥ 25.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of six small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 3213.
open Nat renaming not_le → notLe, le_mul_of_pos_right → leMulR
open Bool renaming and_eq_true → andTrue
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

namespace WeirdAfterTwentyThree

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

private def holes : List ℕ := [2, 5, 6, 14, 15, 23]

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
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | 24 => [7, 17]
  | 25 => [1, 7, 17]
  | 26 => [9, 17]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3213 % x = 0 ∧ x < 3213 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma small_rep {B b : ℕ} (hP0 : 3213 ∣ B) (hB : 3213 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [memPD]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

private lemma grow' {A q : ℕ} (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 53 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 54 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1790 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 19 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 3213 ≤ q * A := mulL q hA
    have e1 : q * (1790 * A) = 1790 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1790 * (A * q ^ e) = (1790 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mulR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mulL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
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
  decide (1790 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1790 * P ≤ 1000 * totalD P := by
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
  lower : 3213 ≤ A
  factor : 3213 ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1790 * A ≤ 1000 * totalD A

private lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 19 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (leMulR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {n : ℕ} (hn : 3213 ≤ n) (hd : 3213 ∣ n) (hw : n.Weird)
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

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 31 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 31 → ¬ q ∣ i :=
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

private def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

private def residueTest (A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || (decide (t * (10^21 / A) < 2*S) && (2*A*w % S == t % S) &&
    reject A S t (S-m) && reject A S t (2*S-m))

private def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

private lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [Nat.mul_mod, h1, h2]
    · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
  · right; rw [Nat.mul_mod, h1, zero_mul, Nat.zero_mod]

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 31 ≤ p) (i : ℕ) :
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
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
        · left
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

private lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / Nat.gcd (2*A) S)
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mulL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    andTrue, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hc2, hco⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject A S t (S-m) = true at h1
  change reject A S t (2*S-m) = true at h2
  have hm0 := Nat.mul_pos ht hr
  have hlim := mulL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk3 : k < 3 := by
    by_contra! hk'
    have := mulL S hk'
    omega
  have hcases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hcases with rfl | rfl
  · rw [show S - m = t * R by omega, hre] at h1
    contradiction
  · rw [show 2 * S - m = t * R by omega, hre] at h2
    contradiction

private def first (i a w b k c : ℕ) := 27 * 7^i * 17^a * w^b * k^c
private def firstSum (i a w b k c : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE 17 a * sigmaPE w b * sigmaPE k c

private def pairs : List (ℕ × ℕ) :=
  [(19,23)]

private def miss (A S t : ℕ) : Bool := decide (2*A ≤ S) || residueTest A S t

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
    Nat.gcd wheel p != 1 ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

private def afterP (t p A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (p+2)^3) || miss A S t || expand A S 3 (p+2)
      (λ q X Y ↦ decide (10^21 ≤ X * (q+2)^2) || miss X Y t)

private def prefixTest (i a w b k c : ℕ) : Bool :=
  let A := first i a w b k c
  let S := firstSum i a w b k c
  decide (10^21 ≤ A * 64^4) ||
    holes.all (λ t ↦ miss A S t || expand A S 4 64 (afterP t))

private def checks (i : ℕ) : Bool :=
  pairs.all (λ z ↦ scan (λ a ↦ scan (λ b ↦
    scan (λ c ↦ prefixTest i (a+1) z.1 (b+1) z.2 (c+1)) 7) 7) 9)

private def seed (i j : ℕ) := 27 * 7^i * 17^j
private def seedSum (i j : ℕ) := 40 * sigmaPE 7 i * sigmaPE 17 j

private def trial (i j : ℕ) := baseOK (seed i j) (seedSum i j) [(3,3),(7,i),(17,j)]

private lemma seed_sum (i j : ℕ) : totalD (seed i j) = seedSum i j := by
  have h7 : Nat.Prime 7 := by decide
  have h17 : Nat.Prime 17 := by decide
  have h17' : ¬17 ∣ 27 * 7^i := ndvd_mul2 h17 (by decide) (ndvd_pow h17 h7 (by decide))
  have h27 : totalD (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow h17 h17' j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

private lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (i j : ℕ) :
    ¬ p ∣ seed i j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 17) (by omega))

private lemma start_covered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    Covered (seed i j) (seedSum i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 3213 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 17 (by omega : j ≠ 0))
  have hpos : 0 < seed i j := by unfold seed; positivity
  exact ⟨Nat.le_of_dvd hpos hd,hd,hs,hp.1,hp.2⟩

private def baseChecks (i : ℕ) : Bool :=
  scan (λ a ↦ decide (10^21 ≤ seed i (a+1) * 19 * 23 * 64^4) || trial i (a+1)) 9

-- Use one normalization per exponent to keep the kernel checks small.

set_option maxRecDepth 23000 in
set_option maxHeartbeats 18000000 in
private lemma checked {i : ℕ} (hi : 1 ≤ i) (hi' : i < 12) :
    baseChecks i = true ∧ checks i = true := by
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private lemma first_free {w k p : ℕ} (hw : w.Prime) (hk : k.Prime) (hp : p.Prime)
    (hw0 : 19 ≤ w) (hkw : w < k) (hl : k < p) (i a b c : ℕ) :
    ¬ p ∣ first i a w b k c :=
  ndvd_mul2 hp (ndvd_mul2 hp (seed_free hp (by omega) i a)
    (ndvd_pow hp hw (by omega))) (ndvd_pow hp hk (by omega))

private lemma first_covered {i a w k : ℕ} (hw : w.Prime) (hk : k.Prime)
    (hw0 : 19 ≤ w) (hkw : w < k) (hk1 : k ≤ 47)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (ht : trial i a = true) (b c : ℕ) :
    Covered (first i a w b k c) (firstSum i a w b k c) := by
  have h := start_covered hi ha ht
  have h1 := extend h hw (seed_free hw (by omega) i a) (by omega)
    (le_trans (show 4*w+61 ≤ 3213 by omega) h.lower) b
  exact extend h1 hk (ndvd_mul2 hk (seed_free hk (by omega) i a)
    (ndvd_pow hk hw (by omega))) (by omega)
    (le_trans (show 4*k+61 ≤ 3213 by omega) h1.lower) c

private lemma first_mono {i a w b k c i' a' b' c' : ℕ}
    (hw : 19 ≤ w) (hk : 23 ≤ k) (hi : i' ≤ i) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    first i' a' 19 b' 23 c' ≤ first i a w b k c :=
  mulLE (mulLE (mulLE (mulL 27
    (powR (by decide : 0 < 7) hi))
    (powR (by decide : 0 < 17) ha))
    ((powL hw _).trans (powR (by omega) hb)))
    ((powL hk _).trans (powR (by omega) hc))

private lemma prefix_checked {i a w b k c : ℕ} (hmem : (w,k) ∈ pairs)
    (hw : 19 ≤ w) (hk : 23 ≤ k) (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first i a w b k c * 64^4 < 10^21) :
    trial i a = true ∧ prefixTest i a w b k c = true := by
  have hl : 64^4 ≤ (64:ℕ)^4 := le_rfl
  have hi' : i < 12 := by
    by_contra! h
    exact (by decide : ¬ first 12 1 19 1 23 1 * 64^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hw hk h ha hb hc) hl) hlt)
  have ha' : a < 10 := by
    by_contra! h
    exact (by decide : ¬ first 1 10 19 1 23 1 * 64^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hw hk hi h hb hc) hl) hlt)
  have hb' : b < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 19 8 23 1 * 64^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hw hk hi ha h hc) hl) hlt)
  have hc' : c < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 19 1 23 8 * 64^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hw hk hi ha hb h) hl) hlt)
  obtain ⟨hseeds, hchecks⟩ := checked hi hi'
  have h0 := List.all_eq_true.mp hchecks (w,k) hmem
  have h1 := scan_ok h0 (i := a-1) (by omega)
  have h2 := scan_ok h1 (i := b-1) (by omega)
  have h := scan_ok h2 (i := c-1) (by omega)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
    Nat.sub_add_cancel hc] at h
  have hs := scan_ok hseeds (i := a-1) (by omega)
  have hs' : seed i a * 19 * 23 * 64^4 < 10^21 :=
    lt_of_le_of_lt (mulLE (first_mono hw hk (le_refl i) (le_refl a) hb hc) hl) hlt
  simp only [Nat.sub_add_cancel ha,
    decide_eq_false (notLe.mpr hs'), Bool.false_or] at hs
  exact ⟨hs,h⟩

private lemma miss_false {A S t R T : ℕ} (hA : Covered A S) (ht : 0 < t) (hR : 1 < R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : miss A S t = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 3213) hA.lower
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  simp only [miss, decide_eq_false (by omega : ¬ 2 * A ≤ S), hn, Bool.or_self]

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
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 31 ≤ p)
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
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, bne_self_eq_false, Bool.false_or] at hx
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

set_option maxHeartbeats 2000000 in
private lemma no_tail {i a w b k c p q r s d e f g t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 64 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hd' : d ≤ 6) (he' : e ≤ 6)
    (h0 : Covered (first i a w b k c) (firstSum i a w b k c))
    (h1 : Covered (first i a w b k c * p^d) (firstSum i a w b k c * sigmaPE p d))
    (h2 : Covered (first i a w b k c * p^d * q^e) (firstSum i a w b k c * sigmaPE p d * sigmaPE q e))
    (hsmall : first i a w b k c * 64^4 < 10^21) (hprefix : prefixTest i a w b k c = true)
    (hc : first i a w b k c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hdef : ∀ x ∈ (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient)
    (ht : t ∈ holes)
    (h : firstSum i a w b k c * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) =
      2 * first i a w b k c * (p^d * (q^e * (r^f * s^g))) + t) : False := by
  have htp : 0 < t := by
    simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  have wrs := clean_mul (clean_power hr (by omega) f) (clean_power hs (by omega) g)
  have wqrs := clean_mul (clean_power hq (by omega) e) wrs
  have hrf : 1 < r^f := lt_of_lt_of_le hr.one_lt (lePow (by omega) _)
  have hrs : 1 < r^f * s^g := lt_of_lt_of_le hrf (leMulR _ (pow_pos hs.pos _))
  have hqrs : 1 < q^e * (r^f * s^g) :=
    lt_of_lt_of_le hrs (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))
  have hall : 1 < p^d * (q^e * (r^f * s^g)) :=
    lt_of_lt_of_le hqrs (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have hh : firstSum i a w b k c * sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g)) =
      2 * (first i a w b k c * p^d) * (q^e * (r^f * s^g)) + t := by
    simpa only [mul_assoc] using h
  have low4 : p^4 ≤ p^d * (q^e * (r^f * s^g)) := by
    rw [show p^4 = p * (p * (p * p)) by ring]
    exact mulLE (lePow (by omega) _)
      (mulLE ((show p ≤ q by omega).trans (lePow (by omega) _))
        (mulLE ((show p ≤ r by omega).trans (lePow (by omega) _))
          ((show p ≤ s by omega).trans (lePow (by omega) _))))
  have low3 : q^3 ≤ q^e * (r^f * s^g) := by
    rw [show q^3 = q * (q * q) by ring]
    exact mulLE (lePow (by omega) _)
      (mulLE ((show q ≤ r by omega).trans (lePow (by omega) _))
        ((show q ≤ s by omega).trans (lePow (by omega) _)))
  have hcap4 := lt_of_le_of_lt (mulL (first i a w b k c) low4) hc
  have hcap3 : first i a w b k c * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (mulL _ low3) (by simpa only [mul_assoc] using hc)
  have hlim3 := lt_of_le_of_lt (mulL (first i a w b k c * p^d)
    (powL hq0 3)) hcap3
  have low2 : (q+2)^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact mulLE (hr0.trans (lePow (by omega) _))
      ((show q+2 ≤ s by omega).trans (lePow (by omega) _))
  have hlim2 : first i a w b k c * p^d * q^e * (q+2)^2 < 10^21 :=
    lt_of_le_of_lt (mulL _ low2) (by simpa only [mul_assoc] using hc)
  have m0 := miss_false h0 htp hall hc (clean_mul (clean_power hp (by omega) d) wqrs) h hdef
  have m1 := miss_false h1 htp hqrs (by simpa only [mul_assoc] using hc) wqrs hh
    (by simpa only [mul_assoc] using hdef)
  have m2 := miss_false h2 htp hrs (by simpa only [mul_assoc] using hc) wrs
    (by simpa only [mul_assoc] using h) (by simpa only [mul_assoc] using hdef)
  simp only [prefixTest, decide_eq_false (notLe.mpr hsmall), Bool.false_or] at hprefix
  have hrow := List.all_eq_true.mp hprefix t ht
  rw [m0, Bool.false_or] at hrow
  have gp : ∀ v, 2 ≤ v → v ≤ p →
      below (first i a w b k c) (firstSum i a w b k c) 4 v = false := by
    intro v hv hvp
    exact capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capLast s g hv (by omega))))) htp h
  have gq : ∀ v, 2 ≤ v → v ≤ q →
      below (first i a w b k c * p^d) (firstSum i a w b k c * sigmaPE p d) 3 v = false := by
    intro v hv hvq
    exact capAdd (capMul q e hvq (capMul r f (by omega) (capLast s g hv (by omega)))) htp hh
  have h1def : firstSum i a w b k c * sigmaPE p d < 2 * (first i a w b k c * p^d) := by
    simp only [miss, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at m1
    exact m1.1
  have h2def : firstSum i a w b k c * sigmaPE p d * sigmaPE q e <
      2 * (first i a w b k c * p^d * q^e) := by
    simp only [miss, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at m2
    exact m2.1
  have hp3 := lt_of_le_of_lt (mulL (first i a w b k c * p^d)
    (powL (show p ≤ p+2 by omega) 3)) hlim3
  have hq2 := lt_of_le_of_lt (mulL (first i a w b k c * p^d * q^e)
    (powL (show q ≤ q+2 by omega) 2)) hlim2
  have hpc := expand_ok hrow hp (by omega) hp0 hcap4 (by decide) gp hd (by omega) h1def hp3
  simp only [afterP, decide_eq_false (notLe.mpr hlim3), m1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 hcap3 (by decide) gq he (by omega) h2def hq2
  simp only [decide_eq_false (notLe.mpr hlim2), m2, Bool.false_or, Bool.false_eq_true] at hqc

set_option maxHeartbeats 2000000 in
private lemma ruled_out {i a w b k c p q r s d e f g : ℕ}
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : k.Prime)
    (hw' : w.Prime) (hw0 : 19 ≤ w) (hkw : w < k) (hmem : (w,k) ∈ pairs)
    (hk0 : 23 ≤ k) (hk1 : k ≤ 47)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpk : 64 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hlt : first i a w b k c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).properDivisors,
      x.Deficient) : False := by
  have hp0 : 64 ≤ p := by omega
  let A := first i a w b k c
  have hA : 1404081 ≤ A := first_mono hw0 hk0 hi ha hb hc
  have hpd : 64 ≤ p ^ d := hp0.trans (lePow (by omega) _)
  have hqe : p ≤ q ^ e := (show p ≤ q by omega).trans (lePow (by omega) _)
  have hrf : p ≤ r ^ f := (show p ≤ r by omega).trans (lePow (by omega) _)
  have hsg : s ≤ s ^ g := lePow (by omega) _
  have hrest := mulLE hqe (mulLE hrf ((show p ≤ s by omega).trans hsg))
  have hmin : A * 64^4 < 10^21 := by
    have hpz : 64 ≤ p^d := hpk.trans (lePow (by omega) _)
    have low4 := mulLE hpz ((mulLE hpk (mulLE hpk hpk)).trans hrest)
    rw [show (64:ℕ)^4 = 64 * (64 * (64 * 64)) by decide]
    exact lt_of_le_of_lt (mulL _ low4) hlt
  have hpn : p < 100000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (mulLE hA (mulLE
      (h.trans (lePow (by omega : d ≠ 0) p))
      ((mulLE h (mulLE h h)).trans hrest))) hlt
    exact absurd hh (by decide)
  have hd6 : d ≤ 6 := by
    by_contra! h
    have h4 : 64^7 ≤ p^d :=
      (powL hp0 _).trans (powR hp.pos h)
    have hh := lt_of_le_of_lt (mulLE hA (mulLE h4
      ((mulLE hp0 (mulLE hp0 hp0)).trans hrest))) hlt
    exact absurd hh (by decide)
  have he6 : e ≤ 6 := by
    by_contra! h
    have h4 : 64^7 ≤ q^e :=
      (powL (by omega : 64 ≤ q) _).trans (powR hq.pos h)
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE h4 (mulLE (hp0.trans hrf) ((show 64 ≤ s by omega).trans hsg))))) hlt
    exact absurd hh (by decide)
  have hrn : r < 10000000 := by
    by_contra! h
    have hR := h.trans (lePow (by omega : f ≠ 0) r)
    have hS := (show 10000000 ≤ s by omega).trans hsg
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE (hp0.trans hqe) (mulLE hR hS)))) hlt
    exact absurd hh (by decide)
  have hq64 : 64 ≤ q := by omega
  have hr64 : 64 ≤ r := by omega
  have hq64' := hq64.trans (lePow (by omega : e ≠ 0) q)
  have hr64' := hr64.trans (lePow (by omega : f ≠ 0) r)
  have hsn : s < 16000000000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE hq64' (mulLE hr64' (h.trans hsg))))) hlt
    exact absurd hh (by decide)
  obtain ⟨htrial,hprefix⟩ := prefix_checked hmem hw0 hk0 hi ha hb hc hmin
  have h0 := first_covered hw' hk hw0 hkw hk1 hi ha htrial b c
  obtain ⟨ndp, ndq, ndr, nds⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) := by
    and_intros
    all_goals
      repeat' first
        | exact first_free hw' hk (by assumption) hw0 hkw (by omega) i a b c
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have h1 := extend (A:=A) h0 hp ndp
    (by omega) (by omega) d
  have hA1 := mulLE hA hpd
  have h2 := extend h1 hq ndq (by omega) (by omega) e
  have hA2 := mulLE hA1 hq64'
  have h3 := extend h2 hr ndr
    (by omega) (by omega) f
  have hA3 := mulLE hA2 hr64'
  have h4 := extend h3 hs nds (by omega) (by omega) g
  obtain ⟨t, ht, hh⟩ := small_gap h4.lower h4.factor
    (by simpa only [mul_assoc] using hw) h4.interval
  apply no_tail hp hq hr hs hpk hq0 hr0 hs0 hd he hf hg hd6 he6
    h0 h1 h2 hmin hprefix hlt hdef ht
  simpa only [mul_assoc] using h4.total.symm.trans hh

private lemma smaller_sum {A R X : ℕ} (ha : 0 < A) (hr : 1 < R)
    (hd : ∀ x ∈ (A * R).properDivisors, x.Deficient) (hx : X ∣ A) :
    totalD X < 2*X := by
  have hh : X < A * R := lt_of_le_of_lt (Nat.le_of_dvd ha hx)
    (by simpa using mulLtL hr ha)
  have hxdef := hd X (memPD.mpr ⟨hx.mul_right R,hh⟩)
  have hsum := sum_div_split (Nat.pos_of_dvd_of_pos hx ha)
  unfold Nat.Deficient at hxdef
  omega

-- Include each of the six primes once. The resulting proper divisor
-- must itself be deficient, which leaves no p below 64.
private lemma next_large {i a b c p d R : ℕ} (hi : 1 ≤ i) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hp : p.Prime) (hp0 : 25 ≤ p) (hd : 1 ≤ d)
    (hr : 1 < R)
    (hdef : ∀ x ∈ (first i a 19 b 23 c * p^d * R).properDivisors, x.Deficient) :
    64 ≤ p := by
  have h19 : Nat.Prime 19 := by decide
  have h23 : Nat.Prime 23 := by decide
  have hX : first 1 1 19 1 23 1 ∣ first i a 19 b 23 c :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (dvd_refl 27) (pow_dvd_pow 7 hi)) (pow_dvd_pow 17 ha)) (pow_dvd_pow 19 hb))
      (pow_dvd_pow 23 hc)
  have hpos : 0 < first i a 19 b 23 c * p^d := by
    have := hp.pos
    unfold first
    positivity
  have hdef' := smaller_sum hpos hr hdef (Nat.mul_dvd_mul hX (pow_dvd_pow p hd))
  have hbase := first_covered h19 h23 le_rfl (by decide) (by decide)
    le_rfl le_rfl (by decide +kernel : trial 1 1 = true) 1 1
  have hndvd := first_free h19 h23 hp le_rfl (by decide) (by omega) 1 1 1 1
  rw [sig_mul_pow hp hndvd, hbase.total] at hdef'
  have hlin : 2764800*(1+p) < 2*(1404081*p) := by
    simpa only [sigmaPE,Nat.zero_add,pow_one,firstSum,first] using hdef'
  omega

end WeirdAfterTwentyThree

open WeirdAfterTwentyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3]
  intro xs ys hm _
  obtain ⟨hx,ht,hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,a⟩,
    _ | ⟨⟨a4,b⟩, _ | ⟨⟨a5,c⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,ha⟩,⟨h19,rfl,hb⟩,⟨h23,rfl,hc⟩⟩ := hx
  subst h1
  rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
    _ | ⟨⟨s,g⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,-⟩ := ht
  suffices H : ∀ n : ℕ, n = first i a 19 b 23 c * (p^d * (q^e * (r^f * s^g))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hn hdef
  have hR : 1 < q^e * (r^f * s^g) := lt_of_lt_of_le
    (hq.one_lt.trans_le (lePow (by omega : e ≠ 0) _))
    (leMulR _ (Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)))
  have hp64 := next_large hi ha hb hc hp hp0 hd hR (by simpa only [mul_assoc] using hdef)
  exact ruled_out hi ha hb hc h23 h19 le_rfl (by decide) (by decide) le_rfl (by decide)
    hp hq hr hs hp64 hq0 hr0 hs0 hd he hf hg hlt hn hdef
