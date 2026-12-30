import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ followed by seven primes ≥ 19.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to five possible first primes.
open Nat renaming Prime → primeN, not_le → notLe
open Bool renaming and_eq_true → andTrue, false_or → dropFalse
open List renaming all_eq_true → allTrue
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

namespace WeirdSevenFromNineteen

private abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => exact Nat.add_pos_left ih _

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
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (allTrue.mp hc iv hiv)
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

/- ### Subset sums grow along a coprime prime power (threshold 175) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 175 ≤ t → t + 175 + A ≤ totalD A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- The first prime after seven has only five possible values.
private def choices : List ℕ := [19,23,29,31,37]

private def holes : ℕ → List ℕ
  | 19 => [2,5,6,14,15,18,42,45]
  | 23 => [2,5,6,14,15,18]
  | 29 => [2,5,6,14,15,18,23,26]
  | 31 => [2,5,6,14,15,18,23,26,45,54,81,108,147,174]
  | _  => [2,5,6,14,15,18,23,26,42,126,153]

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (b : ℕ) : ℕ := if b = 6 ∨ b = 15 then 2 else 1

private def short (w : ℕ) : List ℕ := [1,3,7,9,21,27,63,w,3*w,7*w,9*w]

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (189*w % d = 0 ∧ d < 3591)) &&
    (List.range 175).all (λ b ↦ if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

set_option maxHeartbeats 4000000 in
private lemma small_table : choices.all smallOK = true := by decide +kernel

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 189*w % d = 0 ∧ d < 3591) ∧
    ∀ b < 175, (if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := allTrue.mp small_table w hw
  simpa only [smallOK,andTrue,decide_eq_true_eq,allTrue,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 175) (hh : bad w b = true) :
    bad w (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : 189*w ∣ B) (hB : 3591 ≤ B)
    (hb : b < 175) (hbad : bad w b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ B.properDivisors := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact memPD.mpr ⟨dvd_trans (Nat.dvd_of_mod_eq_zero h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (subsetSumIvs (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (validIvs_subsetSumIvs _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 3591 ≤ A) (hP0 : 189*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 349 + A ≤ totalD A)
    (h2 : totalD A + 350 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 175 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 175) q
  have hml := Nat.mod_lt (t - 175) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 175 ≤ a ∧ a ≤ 3 * q + 174 ∧
      (b < 175 → bad w b = false) ∧ q * b + 175 ≤ t := by
    by_cases hbad : (t - 175) / q < 175 ∧ bad w ((t - 175) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf ((t - 175) / q) ≤ q * 2 := mulL q hb3
      have hqb : q * shf ((t - 175) / q) ≤ q * ((t - 175) / q) := mulL q hb2
      have hsub : q * ((t - 175) / q - shf ((t - 175) / q)) =
          q * ((t - 175) / q) - q * shf ((t - 175) / q) := Nat.mul_sub _ _ _
      exact ⟨175 + (t - 175) % q + q * shf ((t - 175) / q), (t - 175) / q - shf ((t - 175) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨175 + (t - 175) % q, (t - 175) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 175) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 175 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * totalD B < q * (b + 175 + B) :=
        mulLtL (by omega) hq.pos
      have e2 : q * (totalD A + B) ≤ q * (totalD B + A) :=
        mulL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 3591 ≤ A) (hP0 : 189*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 349 + A ≤ totalD A)
    (h2 : totalD A + 350 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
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
    · exact half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1730/1000 -/

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 3591 ≤ A) (hP0 : 189*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 349 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 350 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1730 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 19 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 3591 ≤ q * A := mulL q hA
    have e1 : q * (1730 * A) = 1730 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1730 * (A * q ^ e) = (1730 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mulR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mulL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 3591 ≤ A) (hP0 : 189*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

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
  (decide (S < P + 350) ||
    containedB [(175, S - P - 175)] (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1730 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1730 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [andTrue, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (allTrue.mp hdv d hd)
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
private structure Covered (w A S : ℕ) : Prop where
  lower : 3591 ≤ A
  member : w ∈ choices
  factor : 189*w ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1730 * A ≤ 1000 * totalD A

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 19 ≤ p) (hsize : 5*p+300 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 3591 ≤ n) (hd : 189*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 175 with h | h
    · apply small_rep hc hd hn h
      by_contra he
      have hb : e ∈ holes w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19

private def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 23 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 23 → ¬ q ∣ i :=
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

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
private def rejectPower (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/sigmaPE r e
  R % r^e != 0 || T % sigmaPE r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
private def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    ((decide (128 ≤ lo) && Nat.gcd wide R != 1) ||
      scan (λ j ↦
        let r := l+2*j
        R % r != 0 || scan (λ d ↦ rejectPower r R T (d+1)) 7) ((cap+2-l)/2))

private def reject (lo A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || x % t != 0 || (2*A*R+t) % S != 0 ||
    Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

private def residueTest (lo A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  let n := (t * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 512) && (2*A*w % S == t % S) &&
    scan (λ j ↦ reject lo A S t (S*(j+1)-m)) n)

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

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 23 ≤ p) (i : ℕ) :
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
      Nat.mod_eq_zero_of_dvd (dvd_mul_right t R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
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

private def first (i w j k b : ℕ) := 27 * 7^i * w^j * k^b
private def firstSum (i w j k b : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE w j * sigmaPE k b

private def seed (i w j : ℕ) := 27 * 7^i * w^j
private def seedSum (i w j : ℕ) := 40 * sigmaPE 7 i * sigmaPE w j

private def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,3),(7,i),(w,j)]

private lemma seed_sum {w : ℕ} (hw : w.Prime) (hw0 : 19 ≤ w) (i j : ℕ) :
    totalD (seed i w j) = seedSum i w j := by
  have h7 : primeN 7 := by decide
  have hnw : ¬ w ∣ 27 * 7^i := by
    rw [show (27 : ℕ) = 3^3 by decide]
    exact ndvd_mul2 hw (ndvd_pow hw (by decide : primeN 3) (by omega))
      (ndvd_pow hw h7 (by omega))
  have h27 : totalD (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : primeN 3)]
    decide
  rw [seed, seedSum, sig_mul_pow hw hnw j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

private lemma seed_free {w p : ℕ} (hw : w.Prime) (hw0 : 19 ≤ w) (hp : p.Prime)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ seed i w j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : primeN 3) (by omega))
    (ndvd_pow hp (by decide : primeN 7) (by omega)))
    (ndvd_pow hp hw (by omega))

private lemma first_sum {w k : ℕ} (hw : w.Prime) (hw0 : 19 ≤ w)
    (hk : k.Prime) (hk0 : w < k) (i j b : ℕ) :
    totalD (first i w j k b) = firstSum i w j k b := by
  change totalD (seed i w j * k^b) = seedSum i w j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

private lemma start_covered {i w j : ℕ} (hw : w.Prime) (hw0 : 19 ≤ w) (hmem : w ∈ choices)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (seed i w j) (seedSum i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 189*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < seed i w j := by unfold seed; positivity
  exact ⟨(mulL 189 hw0).trans (Nat.le_of_dvd hpos hd),hmem,hd,hs,hp.1,hp.2⟩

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
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    Nat.gcd wheel p != 1 || (decide (128 ≤ p) && Nat.gcd wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

-- Limit the space needed by each kernel reduction. Each possible
-- list of prime powers is assigned to one of these checks in choice_of_table.
private def gate0 (z w i j : ℕ) : Bool :=
  if w = 19 ∧ j = 1 ∧ i = 1 then decide (10 ≤ z)
  else if w = 19 ∧ j = 1 ∧ i = 3 then decide (4 ≤ z ∧ z < 10)
  else z == i%4

private def gate1 (z k : ℕ) : Bool :=
  if z < 10 then true else if k = 23 then decide (13 ≤ z) else z == 10 + k/2%3

private def gate2 (z p : ℕ) : Bool :=
  if z < 4 then true else if z < 10 then z == 4 + p/2%6 else if z < 13 then true
  else if p ≤ 31 then decide (16 ≤ z) else z == 13 + p/2%3

private def gate3 (z q : ℕ) : Bool :=
  if z < 16 then true else if q = 31 ∨ q = 43 then decide (22 ≤ z) else z == 16 + q/2%6

private def gate4 (z r : ℕ) : Bool :=
  if z < 22 then true else z == 22 + r/2%12

private def afterQ (z t q A S : ℕ) : Bool :=
  !gate3 z q || cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ !gate4 z r || below X Y 2 (r+2) || cut X Y t 2 (r+2))

private def afterP (z t p A S : ℕ) : Bool :=
  let l := max 31 (p+2)
  !gate2 z p || cut A S t 4 l || expand A S 4 l (afterQ z t)

private def row (z w k A S : ℕ) : Bool :=
  let l := max 29 (k+2)
  !gate1 z k || (holes w).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP z t))

private def startRow (z w i j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  !gate0 z w i j || decide (10^21 ≤ A * (23*29*31*37*41*43)) ||
    (below A S 6 129 && expand A S 6 (max 23 (w+2)) (row z w))

private def table (z : ℕ) : Bool :=
  choices.all (λ w ↦ scan (λ i ↦ scan (λ j ↦ startRow z w (i+1) (j+1)) 7) 10)

private def seedsFor (i : ℕ) : Bool :=
  choices.all (λ w ↦ scan (λ j ↦
    decide (10^21 ≤ seed i w (j+1) * (23*29*31*37*41*43)) || trial i w (j+1)) 7)

set_option maxRecDepth 31000 in
set_option maxHeartbeats 60000000 in
private lemma baseData (i : ℕ) (hl : 1 ≤ i) (hu : i < 11) : seedsFor i = true := by
  have hh : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 31000 in
set_option maxHeartbeats 60000000 in
private lemma allRows (z : ℕ) (hu : z < 34) : table z = true := by
  have hh : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18 ∨ z = 19 ∨ z = 20 ∨ z = 21 ∨ z = 22 ∨ z = 23 ∨ z = 24 ∨ z = 25 ∨ z = 26 ∨ z = 27 ∨ z = 28 ∨ z = 29 ∨ z = 30 ∨ z = 31 ∨ z = 32 ∨ z = 33 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {w A S t R T m p : ℕ}
    (hA : Covered w A S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 3591) hA.lower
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

private lemma rejectPower_false {r s f g : ℕ} (hr : r.Prime) (hg : 0 < g) :
    rejectPower r (r^f * s^g) (sigmaPE r f * sigmaPE s g) f = false := by
  have hv : s^g < sigmaPE s g ∧ (sigmaPE s g - 1) % (sigmaPE s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : sigmaPE s (g+1) = sigmaPE s g + s^(g+1) := by rw [sigmaPE]
      have h2 := sigmaPE_succ_eq s g
      have h3 := sigmaPE_pos s g
      refine ⟨by omega, ?_⟩
      rw [show sigmaPE s (g+1) - 1 = s * sigmaPE s g by omega,
        show sigmaPE s (g+1) - s^(g+1) = sigmaPE s g by omega]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  simp only [rejectPower, Nat.mul_div_cancel_left _ (pow_pos hr.pos f),
    Nat.mul_div_cancel_left _ (sigmaPE_pos r f), Nat.mod_eq_zero_of_dvd (dvd_mul_right (r^f) (s^g)),
    Nat.mod_eq_zero_of_dvd (dvd_mul_right (sigmaPE r f) (sigmaPE s g)), hv.2,
    decide_eq_false (notLe.mpr hv.1), bne_self_eq_false, Bool.or_self]

set_option maxHeartbeats 800000 in
private lemma extra_two_false {lo r s f g : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 7) (hg : 0 < g) :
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
  have hw' : (decide (128 ≤ lo) && Nat.gcd wide R != 1) = false := by
    by_cases h : 128 ≤ lo
    · have hcop : Nat.gcd wide R = 1 := ((wide_ok hr (by omega)).pow_right f).mul_right
        ((wide_ok hs (by omega)).pow_right g)
      simp [hcop]
    · simp [h]
  rw [hw', dropFalse] at hsn
  have hsmall : (r+1)*r^f ≤ r*sigmaPE r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [sigmaPE, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact Nat.add_le_add_right (mulL r (sigmaPE_ge_pow r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mul_assoc, ← mul_assoc]
    exact mulLE hsmall (sigmaPE_ge_pow s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scan_ok hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, Nat.mod_eq_zero_of_dvd hdiv, bne_self_eq_false, dropFalse] at hx
  have hd := scan_ok hx (i := f-1) (by omega)
  rw [Nat.sub_add_cancel hf] at hd
  exact Bool.false_ne_true ((rejectPower_false (f := f) hr hg).symm.trans hd)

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
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 23 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 11 2 32768)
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

-- At 41 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
private lemma first_choices {i w j k b p q r s u d e f g h : ℕ}
    (hw : w.Prime) (hw0 : 19 ≤ w) (_hk : k.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (_hs : s.Prime) (hu : u.Prime)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) :
    w ∈ choices := by
  have hw41 : w < 41 := by
    by_contra! hz
    have hk43 : 43 ≤ k := by omega
    have hp47 : 47 ≤ p := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 47 → 45 ≤ n → ¬ primeN n) p hl (by omega) hp
    have hq53 : 53 ≤ q := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 53 → 49 ≤ n → ¬ primeN n) q hl (by omega) hq
    have hr59 : 59 ≤ r := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 59 → 55 ≤ n → ¬ primeN n) r hl (by omega) hr
    have hs61 : 61 ≤ s := by omega
    have hu67 : 67 ≤ u := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 67 → 63 ≤ n → ¬ primeN n) u hl (by omega) hu
    have t7 := leStep (geom_bound (by decide : 2 ≤ 7) (by omega : 7 ≤ 7) i)
    have tw := leStep (geom_bound (by decide : 2 ≤ 41) (by omega : 41 ≤ w) j)
    have tk := leStep (geom_bound (by decide : 2 ≤ 43) (by omega : 43 ≤ k) b)
    have tp := leStep (geom_bound (by decide : 2 ≤ 47) (by omega : 47 ≤ p) d)
    have tq := leStep (geom_bound (by decide : 2 ≤ 53) (by omega : 53 ≤ q) e)
    have tr := leStep (geom_bound (by decide : 2 ≤ 59) (by omega : 59 ≤ r) f)
    have ts := leStep (geom_bound (by decide : 2 ≤ 61) (by omega : 61 ≤ s) g)
    have tu := leStep (geom_bound (by decide : 2 ≤ 67) (by omega : 67 ≤ u) h)
    have hprod := (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE t7 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 149523223449600 * (firstSum i w j k b * sigmaPE p d * sigmaPE q e *
        sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
        296510939252920 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold firstSum first
      convert mulL (27*40) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 41 → 19 ≤ n → n.Prime → n ∈ choices) w hw41 hw0 hw

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (allTrue.mp (allTrue.mp h w hw) t ht)

set_option maxHeartbeats 900000 in
private lemma choice_of_table (w i j k p q r : ℕ) :
    ∃ z, z < 34 ∧ gate0 z w i j = true ∧ gate1 z k = true ∧
      gate2 z p = true ∧ gate3 z q = true ∧ gate4 z r = true := by
  by_cases h1 : w = 19 ∧ j = 1 ∧ i = 1
  · by_cases hk : k = 23
    · by_cases hp : p ≤ 31
      · by_cases hq : q = 31 ∨ q = 43
        · refine ⟨22+r/2%12, ?_⟩
          simp [gate0, gate1, gate2, gate3, gate4, h1, hk, hp, hq,
            show ¬ 22+r/2%12 < 4 by omega, show ¬ 22+r/2%12 < 10 by omega, show ¬ 22+r/2%12 < 13 by omega,
            show ¬ 22+r/2%12 < 16 by omega, show ¬ 22+r/2%12 < 22 by omega]; omega
        · refine ⟨16+q/2%6, ?_⟩
          simp [gate0, gate1, gate2, gate3, gate4, h1, hk, hp, hq,
            show ¬ 16+q/2%6 < 4 by omega, show ¬ 16+q/2%6 < 10 by omega, show ¬ 16+q/2%6 < 13 by omega,
            show ¬ 16+q/2%6 < 16 by omega, show 16+q/2%6 < 22 by omega]; omega
      · refine ⟨13+p/2%3, ?_⟩
        simp [gate0, gate1, gate2, gate3, gate4, h1, hk, hp,
          show ¬ 13+p/2%3 < 4 by omega, show ¬ 13+p/2%3 < 10 by omega, show ¬ 13+p/2%3 < 13 by omega,
          show 13+p/2%3 < 16 by omega, show 13+p/2%3 < 22 by omega]; omega
    · refine ⟨10+k/2%3, ?_⟩
      simp [gate0, gate1, gate2, gate3, gate4, h1, hk,
        show ¬ 10+k/2%3 < 4 by omega, show ¬ 10+k/2%3 < 10 by omega, show 10+k/2%3 < 13 by omega,
        show 10+k/2%3 < 16 by omega, show 10+k/2%3 < 22 by omega]; omega
  · by_cases h3 : w = 19 ∧ j = 1 ∧ i = 3
    · refine ⟨4+p/2%6, ?_⟩
      simp [gate0, gate1, gate2, gate3, gate4, h3,
        show ¬ 4+p/2%6 < 4 by omega, show 4+p/2%6 < 10 by omega, show 4+p/2%6 < 16 by omega,
        show 4+p/2%6 < 22 by omega]; omega
    · refine ⟨i%4, ?_⟩
      simp [gate0, gate1, gate2, gate3, gate4, h1, h3,
        show i%4 < 4 by omega, show i%4 < 10 by omega, show i%4 < 16 by omega,
        show i%4 < 22 by omega]; omega

private lemma choose {z i w j k b : ℕ} (hz : z < 34) (hg : gate0 z w i j = true)
    (hm : w ∈ choices) (hw0 : 19 ≤ w) (hkw : w+2 ≤ k) (hk : k.Prime) (hks : 23 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^6 < 10^21)
    (hp : first i w j k b * (29*31*37*41*43) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false) :
    trial i w j = true ∧ k < 129 ∧ row z w k (first i w j k b) (firstSum i w j k b) = true := by
  have hlim : seed i w j * (23*29*31*37*41*43) < 10^21 := by
    rw [show 23*29*31*37*41*43 = 23*(29*31*37*41*43) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (mulR _ (mulL (seed i w j)
      (hks.trans (lePow (by omega : b ≠ 0) k)))) hp
  have h7 := lePow (by omega : i ≠ 0) 7
  have h19 := hw0.trans (lePow (by omega : j ≠ 0) w)
  have hi' : i ≤ 10 := by
    by_contra! h
    have hlow := mulLE (mulL 27
      (powR (by decide : 0 < 7) h)) h19
    exact absurd (lt_of_le_of_lt (mulR _ hlow) hlim) (by decide)
  have hj' : j ≤ 7 := by
    by_contra! h
    have hlow := mulLE (mulL 27 h7)
      ((powL hw0 8).trans (powR (by omega : 0 < w) h))
    exact absurd (lt_of_le_of_lt (mulR _ hlow) hlim) (by decide)
  have hb' : b ≤ 7 := by
    by_contra! h
    have ha := mulLE (mulL 27 h7) h19
    have h23 := (powL hks 8).trans (powR hk.pos h)
    have hm := mulR (29*31*37*41*43) (mulLE ha h23)
    exact absurd (lt_of_le_of_lt hm hp) (by decide)
  have hs := scan_ok (allTrue.mp (baseData i hi (by omega)) w hm) (i := j-1) (by omega)
  simp only [Nat.sub_add_cancel hj, decide_eq_false (notLe.mpr hlim), dropFalse] at hs
  have ht := allTrue.mp (allRows z hz) w hm
  have hh := scan_ok (scan_ok ht (i := i-1) (by omega)) (i := j-1) (by omega)
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at hh
  simp only [startRow, hg, Bool.not_true, decide_eq_false (notLe.mpr hlim), dropFalse,
    andTrue] at hh
  have hmax : k < 129 := by
    by_contra! h
    exact Bool.false_ne_true ((geo 129 (by decide) h).symm.trans hh.1)
  exact ⟨hs,hmax,expand_ok hh.2 hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,lt_of_le_of_lt (mulL _ (powL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
private lemma no_row {z i w j k b p q r d e f t : ℕ}
    (hg1 : gate1 z k = true) (hg2 : gate2 z p = true)
    (hg3 : gate3 z q = true) (hg4 : gate4 z r = true)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : max 29 (k+2) ≤ p) (hq0 : max 31 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hrow : row z w k (first i w j k b) (firstSum i w j k b) = true) (ht : t ∈ holes w)
    (h5 : first i w j k b * p^5 < 10^21)
    (h4 : first i w j k b * p^d * q^4 < 10^21)
    (h3 : first i w j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (firstSum i w j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (firstSum i w j k b * sigmaPE p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 3 v = false)
    (g2 : below (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 (r+2) = false)
    (h0 : cut (first i w j k b) (firstSum i w j k b) t 5 (max 29 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (firstSum i w j k b * sigmaPE p d) t 4 (max 31 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  simp only [row, hg1, Bool.not_true, dropFalse] at hrow
  have hbr := allTrue.mp hrow t ht
  simp only [h0, dropFalse] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hr' := next_data (p := r) (by omega) h3'
  have hpc := expand_ok hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP, hg2, Bool.not_true, h1, dropFalse] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ, hg3, Bool.not_true, h2, dropFalse] at hqc
  have hrc := expand_ok hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [hg4, Bool.not_true, g2, h3', dropFalse, Bool.false_eq_true] at hrc

set_option maxHeartbeats 5500000 in
private lemma ruled_out {i w j k b p q r s u d e f g h : ℕ}
    (hw' : w.Prime) (hw0 : 19 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 23 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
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
        | exact seed_free hw' hw0 (by assumption) (by omega) i j
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have hA0 : 82593 ≤ A := mulLE (mulLE (mulL 27
    (lePow (by omega : i ≠ 0) 7)) (hw0.trans (lePow (by omega : j ≠ 0) w)))
    (hks.trans (lePow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lePow (by omega) _
  have hqe : q ≤ q^e := lePow (by omega) _
  have hrf : r ≤ r^f := lePow (by omega) _
  have hsg : s ≤ s^g := lePow (by omega) _
  have huh : u ≤ u^h := lePow (by omega) _
  have hp29 : 29 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ primeN n) p h (by omega) hp
  have hq31 : 31 ≤ q := by omega
  have hr37 : 37 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 37 → 33 ≤ n → ¬ primeN n) r h (by omega) hr
  have hs41 : 41 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 41 → 39 ≤ n → ¬ primeN n) s h (by omega) hs
  have hu43 : 43 ≤ u := by omega
  have wp := hp29.trans hpd
  have wq := hq31.trans hqe
  have wr := hr37.trans hrf
  have ws := (show 41 ≤ s by omega).trans hsg
  have wu := hu43.trans huh
  have hp0 := max_le hp29 hkp
  have hq1 := max_le hq31 hq0
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = p * (p * (p * (p * p))) by ring]
    repeat' refine mulLE ?_ ?_
    all_goals omega
  have hmin : (max 29 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (powL hp0 5).trans hmin5
  have hbound := lt_of_le_of_lt (mulL (first i w j k b) hmin) hlt
  have hcap6 : seed i w j * k^6 < 10^21 := by
    rw [show seed i w j * k^6 = seed i w j * k * k^5 by ring]
    exact lt_of_le_of_lt (mulLE (mulL _ (lePow
      (by omega : b ≠ 0) k)) (powL (show k ≤ max 29 (k+2) by omega) 5)) hbound
  have htot : totalD (A * p^d * q^e * r^f * s^g * u^h) =
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    rw [sig_mul_pow hu freeu,
      sig_mul_pow hs frees,
      sig_mul_pow hr freer,
      sig_mul_pow hq freeq,
      sig_mul_pow hp freep, show A = seed i w j * k^b from rfl,
      sig_mul_pow hk (seed_free hw' hw0 hk (by omega) i j), seed_sum hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false := by
    intro v hv hvk
    refine capLt (capMul k b hvk (capMul p d (by omega) (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))))) ?_
    simpa only [A,seed,seedSum,first,firstSum,mul_assoc] using hbig
  have hminProd : first i w j k b * (29*31*37*41*43) < 10^21 := by
    rw [show (29*31*37*41*43 : ℕ) = 29*(31*(37*(41*43))) by decide]
    exact lt_of_le_of_lt (mulL _ (mulLE wp
      (mulLE wq (mulLE wr (mulLE ws wu))))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact lt_of_lt_of_le (by decide : 1 < 29^5)
        ((powL hp29 5).trans hmin5))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := lt_of_le_of_lt (mulL (first i w j k b)
    (powL (show k ≤ max 29 (k+2) by omega) 5)) hbound
  obtain ⟨z,hz,hg0,hg1,hg2,hg3,hg4⟩ := choice_of_table w i j k p q r
  obtain ⟨hor,hk129,hrow⟩ := choose hz hg0 hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered hw' hw0 hmem (by omega : 1 ≤ i) hj hor
  have h0 : Covered w A (firstSum i w j k b) := extend hseed hk (seed_free hw' hw0 hk (by omega) i j)
    (by omega) (le_trans (show 5*k+300 ≤ 3591 by omega) hseed.lower) b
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
    (by omega) (show 5*p+300 ≤ A by omega) d
  have hA1 : 2395197 ≤ A * p^d := mulLE hA0 wp
  have he6 : e ≤ 6 := by
    by_contra! hc
    have hz : 31^7 ≤ q^e := (powL (by omega : 31 ≤ q) 7).trans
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
    (by omega) (show 5*q+300 ≤ A * p^d by omega) e
  have hA2 : 74251107 ≤ A * p^d * q^e := mulLE hA1 wq
  have hf6 : f ≤ 6 := by
    by_contra! hc
    have hz : 37^7 ≤ r^f := (powL (by omega : 37 ≤ r) 7).trans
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
    (by omega) (show 5*r+300 ≤ A * p^d * q^e by omega) f
  have hA3 : 2747290959 ≤ A * p^d * q^e * r^f := mulLE hA2 wr
  have hg7 : g ≤ 7 := by
    by_contra! hc
    have hz8 : 41^8 ≤ s^g := (powL hs41 8).trans
      (powR hs.pos hc)
    have hn := lt_of_le_of_lt (mulLE hA0 (mulLE wp
      (mulLE wq (mulLE wr (mulLE hz8 wu))))) hlt
    exact absurd hn (by decide)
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
    (by omega) (show 5*s+300 ≤ A * p^d * q^e * r^f by omega) g
  have hA4 : 112638929319 ≤ A * p^d * q^e * r^f * s^g := mulLE hA3 ws
  have hmin1 : u^1 ≤ u^h := by
    rw [show u^1 = u by ring]
    exact huh
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    lt_of_le_of_lt (mulL _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have humax : u < 16000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (mulLE hA4 (powL hc 1)) hc1) (by decide)
  have h5 := extend h4 hu freeu
    (by omega) (show 5*u+300 ≤ A * p^d * q^e * r^f * s^g by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.member h5.lower h5.factor
    (by simpa only [A,mul_assoc] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := holes_pos hmem ht
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp (by omega) d) wqrsu
  refine no_row hg1 hg2 hg3 hg4 hp hq hr hp0 hq1 hr0 hd he hf hd6 he6 hf6 hrow ht
    hc5 hc4 hc3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · have hl : (max 29 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) := lt_of_lt_of_le (by decide : 1 < 29^5)
      (le_trans (powL (by omega) 5) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 31 (p+2))^4 ≤ (q^e * (r^f * (s^g * u^h))) := (powL hq1 4).trans hmin4
    have hpos : 1 < (q^e * (r^f * (s^g * u^h))) := lt_of_lt_of_le (by decide : 1 < 31^4)
      (le_trans (powL (by omega) 4) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (q+2)^3 ≤ (r^f * (s^g * u^h)) := (powL hr0 3).trans hmin3
    have hpos : 1 < (r^f * (s^g * u^h)) := lt_of_lt_of_le (by decide : 1 < 33^3)
      (le_trans (powL (by omega) 3) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrsu ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (r+2)^2 ≤ (s^g * u^h) := (powL hs0 2).trans hmin2
    have hpos : 1 < (s^g * u^h) := lt_of_lt_of_le (by decide : 1 < 39^2)
      (le_trans (powL (by omega) 2) hl)
    refine cut_false h3 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wsu ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false (lo := r+2) hs hu (by omega) hs0 (by omega : s ≤ u) hg hg7 hh)
    simpa only [A,mul_assoc] using heq

end WeirdSevenFromNineteen

open WeirdSevenFromNineteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1]
  intro xs ys hm _
  obtain ⟨hx,ht,hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨_,_⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩⟩ := hx
  subst h1
  rcases ys with _ | ⟨⟨w,j⟩, _ | ⟨⟨k,b⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
    _ | ⟨⟨s,g⟩, _ | ⟨⟨u,h⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hw0,-,hw',-,hj,hk0,-,hk,-,hb,hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,hu0,-,hu,-,hh,-⟩ := ht
  have hk23 : 23 ≤ k := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ primeN n) k h (by omega) hk
  suffices H : ∀ n : ℕ, n = first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hw hdef
  exact ruled_out hw' hw0 hk0 hi hj hb hk hk23 hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw hdef
