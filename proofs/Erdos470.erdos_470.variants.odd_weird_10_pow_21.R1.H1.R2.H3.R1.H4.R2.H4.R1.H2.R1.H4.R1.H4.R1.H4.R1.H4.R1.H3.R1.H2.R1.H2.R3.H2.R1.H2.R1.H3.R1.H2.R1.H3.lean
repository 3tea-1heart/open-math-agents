import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7·11ᵃ·19ᵇ with five more primes ≥ 75.
For residual two-prime cofactors R with sum T, bound their least prime
by 2T/(T−R) and check its divisibility constraints on R and T.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of four small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
open Bool renaming and_eq_true → andTrue
open Nat renaming
  not_le → notLe, le_mul_of_pos_right → leMulR,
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

namespace WeirdNineteenFive

private abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e <;> simp [sigmaPE]

lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [sigmaPE, Finset.sum_range_succ, *]

lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    conv_lhs => rw [sigmaPE, ih]
    rw [sigmaPE, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    totalD n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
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

def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

lemma validIvs_mergeIvsRev {S : Finset ℕ} :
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

def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [Finset.sum_insert (λ u ↦ hx (hT u)), hs]; omega

def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (List.nodup_cons.mp h).1)
      (validIvs_subsetSumIvs xs (List.nodup_cons.mp h).2)

def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [andTrue, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

lemma combine {A q B : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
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

lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ totalD A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

def holes : List ℕ := [2, 5, 6, 26]

def bad (b : ℕ) : Bool := holes.contains b
def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [memPD]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 53 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 54 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1800 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 19 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 2079 ≤ q * A := mulL q hA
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

lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, andTrue, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, andTrue] at h
      exact nodup_of_descB h.2

def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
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

lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * totalD A

lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 19 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (leMulR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

lemma small_gap {n : ℕ} (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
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

def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 69 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 69 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (Nat.le_of_dvd h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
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
def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    scan (λ j ↦
      let r := lo+j
      R % r != 0 || (R % (r^2) != 0 && T % (r+1) != 0)) (cap+1-lo)

def reject (lo A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

def residueTest (lo A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || ((2*A*w % S == t % S) && decide (t * (10^21 / A) < 2*S) &&
    reject lo A S t (S-m) && reject lo A S t (2*S-m))

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [Nat.mul_mod, h1, h2]
    · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
  · right; rw [Nat.mul_mod, h1, zero_mul, Nat.zero_mod]

lemma clean_power {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) (i : ℕ) :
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

lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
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
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest lo A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    andTrue, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject lo A S t (S-m) = true at h1
  change reject lo A S t (2*S-m) = true at h2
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

def first (k a b c : ℕ) := 189 * 11^a * 19^b * k^c
def firstSum (k a b c : ℕ) := 320 * sigmaPE 11 a * sigmaPE 19 b * sigmaPE k c

def miss (lo A S t : ℕ) : Bool := decide (2*A ≤ S) || residueTest lo A S t

def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The guess is used only if the bound itself is certified.
def guess (A S m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x =>
    if outside A S m (x/2) then guess A S m fuel (x/2) else x

def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := guess A S m 9 8192
  outside A S m cap && scan (λ j ↦
    let p := lo+j
    Nat.gcd wheel p != 1 || outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1))) 6) (cap-lo)

def afterP (t p A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (p+2)^3) || miss 0 A S t || expand A S 3 (p+2)
    (λ q X Y ↦ decide (10^21 ≤ X * (q+2)^2) || miss (q+2) X Y t)

def prefixTest (k A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (k+2)^4) ||
    holes.all (λ t ↦ miss 0 A S t || expand A S 4 (k+2) (afterP t))

def row (a b : ℕ) : Bool :=
  let A := 189 * 11^a * 19^b
  let S := 320 * sigmaPE 11 a * sigmaPE 19 b
  decide (10^21 ≤ A * 75^5) || expand A S 5 75 prefixTest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
lemma allPrefix :
    scan (λ a ↦ scan (λ b ↦ row (a+1) (b+1)) 7) 9 = true :=
  by decide +kernel

set_option maxRecDepth 6000 in
lemma base_cases : ∀ i, i < 9 →
    baseOK (189 * 11^(i+1)) (320 * sigmaPE 11 (i+1)) [(3,3),(7,1),(11,i+1)] = true :=
  by decide +kernel

lemma start_covered {a : ℕ} (ha : 1 ≤ a) (ha' : a < 10) :
    Covered (189 * 11^a) (320 * sigmaPE 11 a) := by
  have h189 : totalD (189 : ℕ) = 320 := by
    rw [show (189 : ℕ) = 3^3 * 7^1 by decide,
      sig_mul_pow (A := 3^3) (by decide : Nat.Prime 7) (by decide) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  have hs : totalD (189 * 11^a) = 320 * sigmaPE 11 a := by
    rw [sig_mul_pow (A := 189) (by decide : Nat.Prime 11) (by decide) a, h189]
  have test := base_cases (a-1) (by omega)
  rw [Nat.sub_add_cancel ha] at test
  have hp := pp_of_baseOK hs test
  have hd : 2079 ∣ 189 * 11^a :=
    Nat.mul_dvd_mul (dvd_refl 189) (dvd_pow_self 11 (by omega : a ≠ 0))
  exact ⟨Nat.le_of_dvd (Nat.mul_pos (by decide) (pow_pos (by decide) _)) hd,
    hd, hs, hp.1, hp.2⟩

lemma start_free {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) (a : ℕ) :
    ¬ p ∣ 189 * 11^a := by
  rw [show (189 : ℕ) = 3^3 * 7^1 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 11) (by omega))

lemma first_free {k p : ℕ} (hk : k.Prime) (hp : p.Prime) (hk0 : 37 ≤ k)
    (hl : k < p) (a b c : ℕ) : ¬ p ∣ first k a b c :=
  ndvd_mul2 hp (ndvd_mul2 hp (start_free hp (by omega) a)
    (ndvd_pow hp (by decide : Nat.Prime 19) (by omega)))
    (ndvd_pow hp hk (by omega))

lemma first_covered {k a : ℕ} (hk : k.Prime) (hk0 : 37 ≤ k) (hk1 : k ≤ 2000)
    (ha : 1 ≤ a) (ha' : a < 10) {b : ℕ} (hb : 1 ≤ b) (c : ℕ) : Covered (first k a b c) (firstSum k a b c) := by
  have h := start_covered ha ha'
  have u : Nat.Prime 19 := by decide
  have h1 := extend h u (start_free u le_rfl a) (by decide)
    (le_trans (by decide : 4*19+61 ≤ 2079) h.lower) b
  have hmin : 39501 ≤ 189 * 11^a * 19^b :=
    mulLE (mulL 189 (powR (by decide : 0 < 11) ha))
      (powR (by decide : 0 < 19) hb)
  exact extend h1 hk (ndvd_mul2 hk (start_free hk (by omega) a) (ndvd_pow hk u (by omega)))
    (by omega) (show 4*k+61 ≤ 189 * 11^a * 19^b by omega) c

lemma first_mono {k a b c i j m : ℕ} (hk : 37 ≤ k) (ha : i ≤ a)
    (hb : j ≤ b) (hc : m ≤ c) : first 37 i j m ≤ first k a b c :=
  mulLE (mulLE (mulL _
    (powR (by decide : 0 < 11) ha))
    (powR (by decide : 0 < 19) hb))
    ((powL hk _).trans (powR (by omega) hc))

lemma prefix_checked {k a b c : ℕ} (hk0 : 37 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first k a b c * (k+2)^4 < 10^21) : a < 10 ∧ c ≤ 6 ∧ row a b = true := by
  have hl : 39^4 ≤ (k+2)^4 := powL (by omega) _
  have ha' : a < 10 := by
    by_contra! h
    exact (by decide : ¬ first 37 10 1 1 * 39^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hk0 h hb hc) hl) hlt)
  have hb' : b < 8 := by
    by_contra! h
    exact (by decide : ¬ first 37 1 8 1 * 39^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hk0 ha h hc) hl) hlt)
  have hc' : c < 7 := by
    by_contra! h
    exact (by decide : ¬ first 37 1 1 7 * 39^4 < 10^21)
      (lt_of_le_of_lt (mulLE (first_mono hk0 ha hb h) hl) hlt)
  have h1 := scan_ok allPrefix (i := a-1) (by omega)
  have h2 := scan_ok h1 (i := b-1) (by omega)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h2
  exact ⟨ha',by omega,h2⟩

lemma miss_false {lo A S t R T : ℕ} (hA : Covered A S) (ht : 0 < t) (hR : 1 < R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) (hxtra : extra lo R T = false) :
    miss lo A S t = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 2079) hA.lower
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  simp only [miss, decide_eq_false (by omega : ¬ 2 * A ≤ S), hn, Bool.or_self]

lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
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

lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 69 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 6) : f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := guess A S m 9 8192
  have hcap2 : 2 ≤ cap := by
    have aux : ∀ n x : ℕ, 2^(n+1) ≤ x → 2 ≤ guess A S m n x := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        rw [guess]
        split
        · exact ih _ (by omega)
        · have : 0 < (2:ℕ)^(n+1) := by positivity
          omega
    exact aux 9 8192 (by decide)
  simp only [expand, andTrue] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := lt_of_le_of_lt (mulL A (powL hvp m)) hs
    simp only [outside, decide_eq_false (notLe.mpr hsm), hgeo v hv hvp, Bool.or_self]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := p-lo) (show p-lo < cap-lo by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  simp only [Nat.add_sub_of_le hlo, hout p (by omega) le_rfl,
    hw, bne_self_eq_false, Bool.false_or] at hx
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

lemma extra_two_false {lo r s f g : ℕ} (hr : r.Prime)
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
    Bool.false_or, andTrue] at hx
  rcases Nat.eq_or_lt_of_le hf with he | he
  · have hd : r+1 ∣ T := by
      have h1 : sigmaPE r f = r+1 := by rw [← he]; simp [sigmaPE, add_comm]
      unfold T
      rw [h1]
      exact dvd_mul_right _ _
    simpa only [Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_eq_true] using hx.2
  · have hd : r^2 ∣ R := (pow_dvd_pow r he).mul_right _
    simpa only [Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_eq_true] using hx.1

set_option maxHeartbeats 1200000 in
lemma no_tail {k a b c p q r s d e f g t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk0 : 67 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hd' : d ≤ 6) (he' : e ≤ 6)
    (h0 : Covered (first k a b c) (firstSum k a b c))
    (h1 : Covered (first k a b c * p^d) (firstSum k a b c * sigmaPE p d))
    (h2 : Covered (first k a b c * p^d * q^e) (firstSum k a b c * sigmaPE p d * sigmaPE q e))
    (hsmall : first k a b c * (k+2)^4 < 10^21) (hprefix : prefixTest k (first k a b c) (firstSum k a b c) = true)
    (hc : first k a b c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hdef : ∀ x ∈ (first k a b c * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient)
    (ht : t ∈ holes)
    (h : firstSum k a b c * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) =
      2 * first k a b c * (p^d * (q^e * (r^f * s^g))) + t) : False := by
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
  have hh : firstSum k a b c * sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g)) =
      2 * (first k a b c * p^d) * (q^e * (r^f * s^g)) + t := by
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
  have hcap4 := lt_of_le_of_lt (mulL (first k a b c) low4) hc
  have hcap3 : first k a b c * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (mulL _ low3) (by simpa only [mul_assoc] using hc)
  have hlim3 := lt_of_le_of_lt (mulL (first k a b c * p^d)
    (powL hq0 3)) hcap3
  have low2 : (q+2)^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact mulLE (hr0.trans (lePow (by omega) _))
      ((show q+2 ≤ s by omega).trans (lePow (by omega) _))
  have hlim2 : first k a b c * p^d * q^e * (q+2)^2 < 10^21 :=
    lt_of_le_of_lt (mulL _ low2) (by simpa only [mul_assoc] using hc)
  have m0 := miss_false (lo := 0) h0 htp hall hc (clean_mul (clean_power hp (by omega) d) wqrs) h hdef (by simp [extra])
  have m1 := miss_false (lo := 0) h1 htp hqrs (by simpa only [mul_assoc] using hc) wqrs hh
    (by simpa only [mul_assoc] using hdef) (by simp [extra])
  have m2 := miss_false h2 htp hrs (by simpa only [mul_assoc] using hc) wrs
    (by simpa only [mul_assoc] using h) (by simpa only [mul_assoc] using hdef)
    (extra_two_false hr hr0 (by omega) hf)
  simp only [prefixTest, decide_eq_false (notLe.mpr hsmall), Bool.false_or] at hprefix
  have hrow := List.all_eq_true.mp hprefix t ht
  rw [m0, Bool.false_or] at hrow
  have gp : ∀ v, 2 ≤ v → v ≤ p →
      below (first k a b c) (firstSum k a b c) 4 v = false := by
    intro v hv hvp
    exact capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capLast s g hv (by omega))))) htp h
  have gq : ∀ v, 2 ≤ v → v ≤ q →
      below (first k a b c * p^d) (firstSum k a b c * sigmaPE p d) 3 v = false := by
    intro v hv hvq
    exact capAdd (capMul q e hvq (capMul r f (by omega) (capLast s g hv (by omega)))) htp hh
  have hpc := expand_ok hrow hp (by omega) hp0 hcap4 gp hd hd'
  simp only [afterP, decide_eq_false (notLe.mpr hlim3), m1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 hcap3 gq he he'
  simp only [decide_eq_false (notLe.mpr hlim2), m2, Bool.false_or, Bool.false_eq_true] at hqc

set_option maxHeartbeats 1200000 in
lemma ruled_out {k a b c p q r s d e f g : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : k.Prime)
    (hk75 : 75 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpk : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hlt : first k a b c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first k a b c * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first k a b c * (p^d * (q^e * (r^f * s^g)))).properDivisors,
      x.Deficient) : False := by
  have hk0 : 37 ≤ k := by omega
  have hp0 : 39 ≤ p := by omega
  let A := first k a b c
  have hA : 1461537 ≤ A := first_mono hk0 ha hb hc
  have hpd : 39 ≤ p ^ d := hp0.trans (lePow (by omega) _)
  have hqe : p ≤ q ^ e := (show p ≤ q by omega).trans (lePow (by omega) _)
  have hrf : p ≤ r ^ f := (show p ≤ r by omega).trans (lePow (by omega) _)
  have hsg : s ≤ s ^ g := lePow (by omega) _
  have hrest := mulLE hqe (mulLE hrf ((show p ≤ s by omega).trans hsg))
  have hmin : A * (k+2)^4 < 10^21 := by
    have hpz : k+2 ≤ p^d := hpk.trans (lePow (by omega) _)
    have low4 := mulLE hpz ((mulLE hpk (mulLE hpk hpk)).trans hrest)
    rw [show (k+2)^4 = (k+2) * ((k+2) * ((k+2) * (k+2))) by ring]
    exact lt_of_le_of_lt (mulL _ low4) hlt
  have hpn : p < 100000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (mulLE hA (mulLE
      (h.trans (lePow (by omega : d ≠ 0) p))
      ((mulLE h (mulLE h h)).trans hrest))) hlt
    exact absurd hh (by decide)
  have hd6 : d ≤ 6 := by
    by_contra! h
    have h4 : 39^7 ≤ p^d :=
      (powL hp0 _).trans (powR hp.pos h)
    have hh := lt_of_le_of_lt (mulLE hA (mulLE h4
      ((mulLE hp0 (mulLE hp0 hp0)).trans hrest))) hlt
    exact absurd hh (by decide)
  have he6 : e ≤ 6 := by
    by_contra! h
    have h4 : 39^7 ≤ q^e :=
      (powL (by omega : 39 ≤ q) _).trans (powR hq.pos h)
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE h4 (mulLE (hp0.trans hrf) ((show 39 ≤ s by omega).trans hsg))))) hlt
    exact absurd hh (by decide)
  have hrn : r < 10000000 := by
    by_contra! h
    have hR := h.trans (lePow (by omega : f ≠ 0) r)
    have hS := (show 10000000 ≤ s by omega).trans hsg
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE (hp0.trans hqe) (mulLE hR hS)))) hlt
    exact absurd hh (by decide)
  have hsn : s < 12000000000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (mulLE hA (mulLE hpd
      (mulLE (hp0.trans hqe) (mulLE (hp0.trans hrf) (h.trans hsg))))) hlt
    exact absurd hh (by decide)
  let X := 189 * 11^a * 19^b
  let Y := 320 * sigmaPE 11 a * sigmaPE 19 b
  have hlow : 39501 ≤ X :=
    mulLE (mulL 189 (powR (by decide : 0 < 11) ha))
      (powR (by decide : 0 < 19) hb)
  have hcap : X * k^5 < 10^21 := by
    rw [show X*k^5 = X*k*k^4 by ring]
    exact lt_of_le_of_lt (mulLE
      (mulL X (lePow (by omega : c ≠ 0) k))
      (powL (show k ≤ k+2 by omega) 4)) hmin
  have hk1 : k ≤ 2000 := by
    by_contra! h
    exact (by decide : ¬ 39501 * 2001^5 < 10^21)
      (lt_of_le_of_lt (mulLE hlow (powL h 5)) hcap)
  obtain ⟨ha',hc6,hrow⟩ := prefix_checked hk0 ha hb hc hmin
  have h0 := first_covered hk hk0 hk1 ha ha' hb c
  obtain ⟨ndp, ndq, ndr, nds⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) := by
    and_intros
    all_goals
      repeat' first
        | exact first_free hk (by assumption) (by omega) (by omega) a b c
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have h1 := extend (A:=A) h0 hp ndp
    (by omega) (by omega) d
  have hA1 := mulLE hA hpd
  have h2 := extend h1 hq ndq (by omega) (by omega) e
  have hA2 := mulLE hA1 (hp0.trans hqe)
  have h3 := extend h2 hr ndr
    (by omega) (by omega) f
  have hA3 := mulLE hA2 (hp0.trans hrf)
  have h4 := extend h3 hs nds (by omega) (by omega) g
  obtain ⟨t, ht, hh⟩ := small_gap h4.lower h4.factor
    (by simpa only [mul_assoc] using hw) h4.interval
  have ht0 : 0 < t := by
    simp only [holes, List.mem_cons,List.not_mem_nil,or_false] at ht
    omega
  have hsmall := lt_of_le_of_lt (mulL X (powL hk75 5)) hcap
  change (decide (10^21 ≤ X * 75^5) || expand X Y 5 75 prefixTest) = true at hrow
  simp only [decide_eq_false (notLe.mpr hsmall), Bool.false_or] at hrow
  have hgeo : ∀ v, 2 ≤ v → v ≤ k → below X Y 5 v = false := by
    intro v hv hvk
    apply capAdd (capMul k c hvk (capMul p d (by omega) (capMul q e (by omega) (capMul r f (by omega) (capLast s g hv (by omega)))))) ht0
    simpa only [A,X,Y,first,firstSum,mul_assoc] using h4.total.symm.trans hh
  have hprefix := expand_ok hrow hk (by omega) hk75 hcap hgeo hc hc6
  apply no_tail hp hq hr hs (by omega : 67 ≤ k) hpk hq0 hr0 hs0 hd he hf hg hd6 he6
    h0 h1 h2 hmin hprefix hlt hdef ht
  simpa only [mul_assoc] using h4.total.symm.trans hh

end WeirdNineteenFive

open WeirdNineteenFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro xs ys hm _
  obtain ⟨hx,ht,hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,e2⟩, _ | ⟨⟨a3,a⟩,
    _ | ⟨⟨a4,b⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,-,h2⟩,⟨-,rfl,ha⟩,⟨-,rfl,hb⟩⟩ := hx
  subst h1; subst h2
  rcases ys with _ | ⟨⟨k,c⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩,
    _ | ⟨⟨r,f⟩, _ | ⟨⟨s,g⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hk0,-,hk,-,hc,hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,-⟩ := ht
  suffices H : ∀ n : ℕ, n = first k a b c * (p^d * (q^e * (r^f * s^g))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hw hdef
  exact ruled_out ha hb hc hk hk0 hp hq hr hs
    hp0 hq0 hr0 hs0 hd he hf hg hlt hw hdef
