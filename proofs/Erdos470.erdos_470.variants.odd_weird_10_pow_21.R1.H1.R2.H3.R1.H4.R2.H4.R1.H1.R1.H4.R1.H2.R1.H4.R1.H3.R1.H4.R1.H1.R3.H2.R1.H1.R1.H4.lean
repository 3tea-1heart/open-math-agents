import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1
-- Combined direct proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)


-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false)] 43 4 (10^21) ∧     closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false)] 45 4 (10^21) ∧     closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(47,1,false)] 49 4 (10^21) ∧     closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(61,1,false)] 63 4 (10^21) ∧     closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] 91 5 (10^21)) →   closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] 39 5 (10^21)

-- An interval starting at 23 for proper divisors of 5175 grows through
-- powers of 5 and 23, then six increasing prime powers. For the small
-- gaps test the prefix gcd, two inverse bounds and, after a third
-- prime, all possible residues for the remaining product of three powers.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineTwentyThreeTwentyNine

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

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
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def Cover (m : ℕ) (mass : ℕ := 810) : Prop :=
  ∃ A ⊆ m.properDivisors, mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 45 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 23 ≤ t → t ≤ ys.sum - 23 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 23 ≤ t → t ≤ (ds ++ ys).sum - 23 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 23
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega

private lemma grow_scaled {w : ℕ} (hw : 0 < w) (ds : List ℕ) {S T : ℕ}
    (hg : grow ds S = true) (h : w*S ≤ T) : grow (ds.map (w * ·)) T = true := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    simp only [grow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    have hc := (Nat.mul_le_mul_left w hg.1).trans h
    rw [mul_add] at hc
    refine ⟨by omega, ih hg.2 ?_⟩
    rw [mul_add]; omega

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 810) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (mass*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (mass*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(mass*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, d ∉ m.properDivisors ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hv
      rcases hxm with hne|rfl
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hdv))
      · exact lt_irrefl _ hlt'
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (hA (Finset.mem_toList.mp hx))
  have hsub : (extra ++ A.toList).toFinset ⊆ (m*p).properDivisors := by
    intro d hd
    rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h
    · exact (hnew d h).2
    · obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp h))
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdv _, hlt.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  have hsum : (∑ d ∈ (extra ++ A.toList).toFinset, d) = (extra ++ A.toList).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  refine ⟨_, hsub, ?_, ?_⟩
  · rw [hsum, List.sum_append]
    have hmul : extra.sum = w * ds.sum := by
      unfold extra
      simpa using (List.sum_map_mul_left ds id w)
    rw [hmul, hw]
    have h1 := Nat.mul_le_mul_left w hs
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w mass, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) (e : ℕ) : Cover (m*p^e) mass := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private def seed : List ℕ := [1725, 1035, 575, 345, 225, 207, 115, 75, 69, 45, 25, 23, 15, 9, 5, 3, 1]
private def ds5 : List ℕ := [125, 375, 1125, 2875, 5175, 8625]
private def ds23 : List ℕ := [529, 1587, 2645, 4761, 5175, 7935, 13225, 23805, 39675]

private lemma core_cover {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Cover (3^2*5^a*23^b) := by
  have hn : seed.Nodup := by decide +kernel
  have hseed : ∀ d ∈ seed, 5175 % d = 0 ∧ d < 5175 := by decide +kernel
  have hm : 810*5175 ≤ 1000*seed.sum := by decide +kernel
  have hi : ∃ L ∈ subsetSumIvs seed, L.1 ≤ 23 ∧ seed.sum-23 ≤ L.2 := by decide +kernel
  obtain ⟨L,hL,h1,h2⟩ := hi
  have l5 : Layer 5175 5 ds5 810 := by unfold Layer; decide +kernel
  have l23 : Layer 5175 23 ds23 810 := by unfold Layer; decide +kernel
  have init : Cover 5175 810 := by
    refine ⟨seed.toFinset,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hdv,hlt⟩ := hseed d (List.mem_toFinset.mp hd)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs seed hn _ hL t (by omega) (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  have c5 := iterate_layer (by decide) dvd_rfl init l5 a
  convert iterate_layer (by positivity) (dvd_mul_right _ _) c5 l23 b using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (46 + p * 23) ≤ 810*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private def smallPrimes := 200560490130
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (37 ≤ p ∧ p.gcd smallPrimes = 1)

private def exps := (List.range 6).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def impossible (m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def nextP (z m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*z^4) || impossible m S d ||
    (decide (10^21 ≤ m*711^4) && (candidates 711).all fun p =>
      decide (p ≤ z ∨ 10^21 ≤ m*p^4) ||
        exps.all fun i => impossible (m*p^i) (S*sigmaPE p i) d)

private def checkZ (m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*39^5) || impossible m S d ||
    (decide (10^21 ≤ m*410^5) && (candidates 410).all fun z =>
      decide (z < 39 ∨ 10^21 ≤ m*z^5) ||
        exps.all fun e => nextP z (m*z^e) (S*sigmaPE z e) d)

private def checkW (m S d : ℕ) : Bool :=
  decide (d % Nat.gcd (2*m) S ≠ 0) ||
    checkZ (m*29^2) (S*sigmaPE 29 2) d

set_option maxHeartbeats 24000000 in
private lemma core_ok : ((List.range 12).map (· + 2)).all (fun a =>
    exps.all fun b => [2,7,11,22].all
      (checkW (3^2*5^a*23^b) (13*sigmaPE 5 a*sigmaPE 23 b))) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 37 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 31) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 37 ≤ p) :
    p ∈ candidates u := List.mem_filter.mpr ⟨List.mem_range.mpr hh, decide_eq_true ⟨hl,coprime_small hp hl⟩⟩

private lemma gcd_eq {m S x y d : ℕ} (he : 2*m*x+d = S*y) : d % Nat.gcd (2*m) S = 0 := by
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma inverse {m S x y d w g : ℕ} (he : 2*m*x+d = S*y) (hmod : (2*m*w+g) % S = 0) :
    g*x % S = w*d % S := by
  have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by linear_combination w * he
  have h := congrArg (· % S) hh
  rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
  exact h.symm

private lemma imp_false {m S d x y : ℕ} (hb : m*x < 10^21) (he : 2*m*x+d = S*y)
    (h : impossible m S d = true) : False := by
  simp only [impossible, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg,hmod,hb'⟩ := h.resolve_left (not_not_intro (gcd_eq he))
  rw [← inverse he hmod] at hb'
  have hu := hb'.trans (Nat.mul_le_mul_left m (Nat.mod_le _ _))
  rw [mul_left_comm m] at hu
  exact (Nat.mul_lt_mul_of_pos_left hb hg).not_ge hu

private lemma exp_mem {a : ℕ} (ha : 1 ≤ a) (ha' : a < 7) : a ∈ exps :=
  List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

private lemma cut {m x y k t : ℕ} (h : m*x < 10^21) (hx : y^k ≤ x) (hc : 10^21 ≤ m*t^k) : y < t := by
  by_contra! hn
  exact h.not_ge (hc.trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hn k).trans hx)))

private lemma no_gap {a b z p q r s e i j k l d : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ha1 : a < 14) (hb1 : b < 7)
    (hz : z.Prime) (hwz : 39 ≤ z) (hp : p.Prime) (hi1 : i < 7)
    (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (he1 : e < 7)
    (hd : d ∈ ([2,7,11,22] : List ℕ)) (hsize : 3^2*5^a*23^b*29^2*z^e*p^i*q^j*r^k*s^l < 10^21)
    (heq : 2*(3^2*5^a*23^b*29^2*z^e*p^i*q^j*r^k*s^l)+d =
      13*sigmaPE 5 a*sigmaPE 23 b*sigmaPE 29 2*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) : False := by
  let m := 3^2*5^a*23^b
  let S := 13*sigmaPE 5 a*sigmaPE 23 b
  let M := m*29^2
  let A := S*sigmaPE 29 2
  let P := M*z^e
  let T := A*sigmaPE z e
  have hb2 : M*(z^e*p^i*q^j*r^k*s^l) < 10^21 := by simpa only [M,m,mul_assoc] using hsize
  have hb3 : P*(p^i*q^j*r^k*s^l) < 10^21 := by simpa only [P,M,m,mul_assoc] using hsize
  have eq1 : 2*m*(29^2*z^e*p^i*q^j*r^k*s^l)+d =
      S*(sigmaPE 29 2*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [S,m,mul_assoc] using heq
  have eq2 : 2*M*(z^e*p^i*q^j*r^k*s^l)+d =
      A*(sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [A,M,S,m,mul_assoc] using heq
  have eq3 : 2*P*(p^i*q^j*r^k*s^l)+d = T*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [P,M,m,T,A,S,mul_assoc] using heq
  have hz5 : z^5 ≤ z^e*p^i*q^j*r^k*s^l := by
    rw [show z^5 = z^1*z^1*z^1*z^1*z^1 by ring]
    gcongr <;> omega
  have ca := List.all_eq_true.mp core_ok a (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
  have cb := List.all_eq_true.mp ca b (exp_mem hb hb1)
  have c2 := List.all_eq_true.mp cb d hd
  simp only [checkW, Bool.or_eq_true, decide_eq_true_eq] at c2
  have c4 := c2.resolve_left (not_not_intro (gcd_eq eq1))
  simp only [checkZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c4
  have c5 := c4.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left M ((Nat.pow_le_pow_left hwz 5).trans hz5)).trans_lt hb2).not_ge,
    imp_false hb2 eq2⟩)
  have cz := List.all_eq_true.mp c5.2 z (candidate_mem (cut hb2 hz5 c5.1) hz (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cz
  have c6 := List.all_eq_true.mp (cz.resolve_left (not_or.mpr ⟨hwz.not_gt,
    ((Nat.mul_le_mul_left M hz5).trans_lt hb2).not_ge⟩)) e (exp_mem he he1)
  have hp4 : p^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show p^4 = p^1*p^1*p^1*p^1 by ring]
    gcongr <;> omega
  simp only [nextP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c6
  have c7 := c6.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left P ((Nat.pow_le_pow_left hzp.le 4).trans hp4)).trans_lt hb3).not_ge,
    imp_false hb3 eq3⟩)
  have cp := List.all_eq_true.mp c7.2 p (candidate_mem (cut hb3 hp4 c7.1) hp (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cp
  have c8 := List.all_eq_true.mp (cp.resolve_left (not_or.mpr ⟨hzp.not_ge,
    ((Nat.mul_le_mul_left P hp4).trans_lt hb3).not_ge⟩)) i (exp_mem hi hi1)
  exact imp_false (m := P*p^i) (S := T*sigmaPE p i) (x := q^j*r^k*s^l) (y := sigmaPE q j*sigmaPE r k*sigmaPE s l)
    (by simpa only [mul_assoc] using hb3) (by simpa only [mul_assoc] using eq3) c8

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


private def DivisorSum (m S : ℕ) : Prop := (∑ d ∈ m.divisors, d) = S

private lemma core_sum (a b : ℕ) : DivisorSum (3^2*5^a*23^b) (13*sigmaPE 5 a*sigmaPE 23 b) := by
  let L : List (ℕ × ℕ) := [(3,2),(5,a),(23,b)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L])
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_one, show sigmaPE 3 2 = 13 by decide] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p : ℕ} (hp : p.Prime) (hp0 : 23 < p) (a b : ℕ) :
    ¬p ∣ 3^2*5^a*23^b := by
  apply not_dvd_extend b hp _ (by decide) hp0
  apply not_dvd_extend a hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private lemma divisors_deficient {n P t : ℕ} (hn : n = P*t) (hP : 0 < P) (ht : 1 < t)
    (h : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ ⦃M A : ℕ⦄, M ∣ P → DivisorSum M A → A < 2*M := by
  intro M A hd hs
  rw [← show (∑ d ∈ M.divisors, d) = A from hs]
  apply deficiency_bound (Nat.pos_of_dvd_of_pos hd hP)
  apply h
  rw [hn]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
    (Nat.le_of_dvd hP hd).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left ht hP)⟩

set_option maxHeartbeats 1500000 in
private lemma aux_bounds {a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : w = 29) (hz0 : 39 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 14 ∧ b < 7 ∧ c < 7 ∧ e < 7 ∧ i < 7 ∧ z < 1500 ∧ p < 3700 ∧ q < 17000 ∧
    r < 340000 ∧ s < 2900000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 3^2*5^14*23^1*29^1*39^1*39^1*39^1*39^1*39^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^7*29^1*39^1*39^1*39^1*39^1*39^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^7*39^1*39^1*39^1*39^1*39^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^7*39^1*39^1*39^1*39^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^1*39^7*39^1*39^1*39^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*1500^1*1500^1*1500^1*1500^1*1500^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^1*3700^1*3700^1*3700^1*3700^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^1*39^1*17000^1*17000^1*17000^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^1*39^1*39^1*340000^1*340000^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*23^1*29^1*39^1*39^1*39^1*39^1*2900000000^1 ≤
        3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

set_option maxHeartbeats 1200000 in
private lemma full_cover {a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : w = 29) (hz0 : 39 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) :
    (Cover (3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l)) ∧
    DivisorSum (3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k)
      (13*sigmaPE 5 a*sigmaPE 23 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k) ∧
    DivisorSum (3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l)
      (13*sigmaPE 5 a*sigmaPE 23 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
  obtain ⟨_,_,_,_,_,hz1,hp1,hq1,hr1,hs1⟩ := aux_bounds ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
  have cw {v : ℕ} (hv : v.Prime) (hv0 : 23 < v) := core_coprime hv hv0 a b
  have cz {v : ℕ} (hv : v.Prime) (hv0 : w < v) := not_dvd_extend c hv (cw hv (by omega)) hw1.pos hv0
  have cp {v : ℕ} (hv : v.Prime) (hv0 : z < v) := not_dvd_extend e hv (cz hv (by omega)) hz.pos hv0
  have cq {v : ℕ} (hv : v.Prime) (hv0 : p < v) := not_dvd_extend i hv (cp hv (by omega)) hp.pos hv0
  have cr {v : ℕ} (hv : v.Prime) (hv0 : q < v) := not_dvd_extend j hv (cq hv (by omega)) hq.pos hv0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have s1 := (core_sum a b).extend hw1 (cw hw1 (by omega)) c
  have s2 := s1.extend hz (cz hz (by omega)) e
  have s3 := s2.extend hp (cp hp (by omega)) i
  have s4 := s3.extend hq (cq hq (by omega)) j
  have s5 := s4.extend hr (cr hr (by omega)) k
  have s6 := s5.extend hs cs l
  refine ⟨?_,s5,s6⟩
  have hm1 : 3^2*5^2*23^1*29^1 ≤ 3^2*5^a*23^b*w^c := by gcongr <;> omega
  have hm0 : 3^2*5^2*23^1 ≤ 3^2*5^a*23^b := by gcongr <;> omega
  have c1 := lift_cover c (core_cover ha hb) hw1 (cw hw1 (by omega)) (by omega)
  have c2 := lift_cover e c1 hz (cz hz (by omega)) (by omega)
  have hm2 := Nat.mul_le_mul hm1 ((by omega : 39 ≤ z).trans (Nat.le_self_pow (by omega : e ≠ 0) z))
  have c3 := lift_cover i c2 hp (cp hp (by omega)) (by omega)
  have hm3 := Nat.mul_le_mul hm2 ((by omega : 39 ≤ p).trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have c4 := lift_cover j c3 hq (cq hq (by omega)) (by omega)
  have hm4 := Nat.mul_le_mul hm3 ((by omega : 39 ≤ q).trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have c5 := lift_cover k c4 hr (cr hr (by omega)) (by omega)
  have hm5 := Nat.mul_le_mul hm4 ((by omega : 39 ≤ r).trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have c6 := lift_cover l c5 hs cs (by omega)
  exact c6

private def tinySeed225 : List ℕ := [75,45,25,15,9,5,3,1]


private lemma tinyMany {n d : ℕ} (hcore : 225 ∣ n) (hn : 225 ≤ n) (hd : 0 < d) (hd' : d < 23)
    (hrep : d ∉ ([2,7,11,22] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed225.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed225.all (fun x => decide (225 % x = 0 ∧ x < 225)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed225 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed225 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed225.toFinset, ∑ x ∈ T, x = d := by
    by_cases h : d = 1
    · exact hiv (0,1) (by decide +kernel) _ (by omega) (by omega)
    by_cases h' : d ≤ 6
    · exact hiv (3,6) (by decide +kernel) _ (by omega) (by omega)
    by_cases h'' : d ≤ 10
    · exact hiv (8,10) (by decide +kernel) _ (by omega) (by omega)
    exact hiv (12,21) (by decide +kernel) _ (by omega) (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

set_option maxHeartbeats 1800000 in
private lemma main_step {n a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : w = 29) (hc2 : 2 = c) (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hz0 : 39 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k*s^l) (hsize : n < 10^21)
    (hw : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hc : 1 ≤ c := by omega
  let P := 3^2*5^a*23^b*w^c*z^e*p^i*q^j*r^k
  let S := 13*sigmaPE 5 a*sigmaPE 23 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hn' : n = P*s^l := hn
  have hwpos := hw1.pos
  have hzpos := hz.pos
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have hnpos : 0 < n := by rw [hn]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hd' := divisors_deficient hn' hP (hs.one_lt.trans_le (Nat.le_self_pow (by omega : l ≠ 0) s)) hd
  rw [hn] at hsize
  obtain ⟨cov,hS,h4⟩ := full_cover ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize hw1 hz hp hq hr hs
  have hdef : S < 2*P := hd' dvd_rfl hS
  change DivisorSum _ (S*sigmaPE s l) at h4
  rw [← hn] at h4
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (by omega : 23 ≤ s) l
  have hu : S*sigmaPE s l*22 ≤ 46*n := by
    rw [hn']
    have h := Nat.mul_le_mul hdef.le hs1.le
    convert h using 1 <;> ring
  have h225 : 225 ∣ n := by
    rw [hn]
    iterate 7 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl (3^2)) (Nat.pow_dvd_pow 5 ha)
  have hn0 := Nat.le_of_dvd hnpos h225
  have hab' : 2*n < S*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have ha' : n < ∑ d ∈ n.properDivisors, d := hw.1
    omega
  obtain ⟨A,hA,hB,hiv⟩ := cov
  rw [← hn] at hA hB
  let d := S*sigmaPE s l - 2*n
  have hpos : 0 < d := Nat.sub_pos_of_lt hab'
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 23 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by unfold d; omega)
      exact ⟨T,hT.trans hA,ht⟩
    by_cases hrep : d ∈ ([2,7,11,22] : List ℕ)
    · obtain ⟨ha1,hb1,_,he1,hi1,_⟩ := aux_bounds ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
      have heq : 2*n+d = S*sigmaPE s l := Nat.add_sub_of_le hab'.le
      rw [hn] at heq
      subst w c
      exact False.elim (no_gap ha hb ha1 hb1 hz hz0 hp hi1 hzp hpq hqr hrs he hi hj hk hl he1 hrep hsize heq)
    exact tinyMany h225 hn0 hpos (by omega) hrep
  unfold DivisorSum at h4
  exact hw.2 (pseudoperfect_of_complement hnpos (by rw [h4]; exact hab') hT (by rw [h4]; exact ht))

end OddNineTwentyThreeTwentyNine

open OddNineTwentyThreeTwentyNine

private theorem prove_H1 : (
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false)] 43 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false)] 45 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(47,1,false)] 49 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(61,1,false)] 63 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] 91 5 (10^21)) →
  closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] 39 5 (10^21)) := by
  dsimp only
  intro _ xs ys ⟨hxs,hys,hlen⟩ hgood hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨u,m⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨v,a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨w,b⟩, xs3, h23, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨w1,c⟩, xs4, hw4, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨h3,rfl,_,heq⟩
  rcases h5 with ⟨h5,rfl,ha,_⟩
  rcases h23 with ⟨h23,rfl,hb,_⟩
  rcases hw4 with ⟨hw1,rfl,_,hc⟩
  have hm : 2 = m := heq rfl
  subst m
  rcases ys with _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hz0,_,hz,_,he,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩ := hys
  change 39 ≤ z at hz0
  change z+2 ≤ p at hzp
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  have hn : (List.map (fun x => x.1 ^ x.2) ([(3, 2), (5, a), (23, b), (29, c)] ++ [(z, e), (p, i), (q, j), (r, k), (s, l)])).prod =
      3^2*5^a*23^b*29^c*z^e*p^i*q^j*r^k*s^l := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  exact main_step ha hb rfl (hc rfl) hw1 hz hp hq hr hs hz0 (by omega) (by omega) (by omega) (by omega)
    he hi hj hk hl hn hnmax hw hdef


namespace ProveH2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen framework for 3^2 * 5^e * 23^c * 29^2 * p4^d * 4 primes (depth-15 R3.H2.R1.H1.R1.H4.R1.H2).
-- Both branches (p4=41, next=43 and p4=43, next=45) close directly via a single concludeTopGen' call each.
-- Small excesses E in {7, 11} are impossible by parity + 10^21 bound; E in {2, 22} are impossible by mod 3 + AM-GM4 (with 2+1/10000 margin),
-- plus 30 small split decide theorems for the remaining (p4=43, e4=1, e5=2, e23=2, e_i=1, p_i ≡ 1 mod 3) triples.

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_pow_ge_mul (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sig (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hne : p ^ (k + 1) ≠ 0 := by have := hp.pos; positivity
  have hmem1 : p ^ (k + 1) ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hne⟩
  have hmem2 : p ^ k ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨⟨p, by rw [pow_succ]⟩, hne⟩
  have hne_d : p ^ (k + 1) ≠ p ^ k := by
    have : p ^ k < p ^ k * p := by
      have hp1 : 1 < p := hp.one_lt
      have hpos : 0 < p ^ k := pow_pos hp.pos k
      nlinarith
    rw [pow_succ]; omega
  have hsub : ({p ^ (k + 1), p ^ k} : Finset ℕ) ⊆ (p ^ (k + 1)).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hge : p ^ (k + 1) + p ^ k ≤ sig (p ^ (k + 1)) := by
    unfold sig
    calc p ^ (k + 1) + p ^ k
        = ∑ x ∈ ({p ^ (k + 1), p ^ k} : Finset ℕ), x := (Finset.sum_pair (f := fun x => x) hne_d).symm
      _ ≤ ∑ x ∈ (p ^ (k + 1)).divisors, x := Finset.sum_le_sum_of_subset hsub
  have hmul : p * (p ^ (k + 1) + p ^ k) ≤ p * sig (p ^ (k + 1)) := Nat.mul_le_mul_left p hge
  have heq : p * (p ^ (k + 1) + p ^ k) = (p + 1) * p ^ (k + 1) := by rw [pow_succ]; ring
  rw [← heq]; exact hmul

private lemma sig_pow_ge_mul_k (p k e : ℕ) (hp : p.Prime) (he : k ≤ e) :
    sig (p ^ k) * p ^ e ≤ p ^ k * sig (p ^ e) := by
  induction he with
  | refl => rw [mul_comm]
  | @step m hm ih =>
    have hstep : sig (p ^ m) * p ^ (m + 1) ≤ p ^ m * sig (p ^ (m + 1)) := by
      rw [sig_pow_succ hp m, pow_succ]
      have hge : sig (p ^ m) ≤ p * sig (p ^ m) := Nat.le_mul_of_pos_left _ hp.pos
      calc sig (p ^ m) * (p ^ m * p) = p ^ m * (p * sig (p ^ m)) := by ring
        _ ≤ p ^ m * (1 + p * sig (p ^ m)) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < p ^ m := pow_pos hp.pos m
    have h1 : sig (p ^ k) * p ^ m * p ^ (m + 1) ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) :=
      Nat.mul_le_mul_right _ ih
    have h2 : p ^ k * (sig (p ^ m) * p ^ (m + 1)) ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) :=
      Nat.mul_le_mul_left _ hstep
    have h3 : p ^ m * (sig (p ^ k) * p ^ (m + 1)) ≤ p ^ m * (p ^ k * sig (p ^ (m + 1))) := by
      calc p ^ m * (sig (p ^ k) * p ^ (m + 1)) = sig (p ^ k) * p ^ m * p ^ (m + 1) := by ring
        _ ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) := h1
        _ = p ^ k * (sig (p ^ m) * p ^ (m + 1)) := by ring
        _ ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) := h2
        _ = p ^ m * (p ^ k * sig (p ^ (m + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpos

private lemma concludeTopGen' {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 53 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 54*L ≤ 52*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      sig (B*M) < 2*(B*M) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := getFull z (wi.trans (maxz b hmc)) closed
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have dm_mem : B*M ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨s^(h'+1), by rw [hn]⟩, mn⟩
  have dm_def : sig (B*M) < 2*(B*M) := by
    have d := defi (B*M) dm_mem
    unfold Nat.Deficient at d
    rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have E1_lt : E1 < P + m := by
    have : sig n ≤ sig (B*M) + 2*n - s := by
      have hss : s * sig n' + s ≤ 2*n := by
        have := Nat.mul_le_mul_left s sign'
        rw [mul_add, mul_one] at this
        have h2n : s * (2 * n') = 2 * n := by rw [nn]; ring
        omega
      omega
    have hsm' : sig (B*M) = P + m := hsm
    omega
  have mdvd : m ∣ n := ⟨s^(h'+1), rfl⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm dm_def
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    push Not at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have m_le : B*M + 54*L ≤ 52*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (54*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 54*L)*M = B*M + 54*L*M := by ring
          have : 52*S*M = 52*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 : s * (P - L + 1) ≤ s * y0 := Nat.mul_le_mul_left s hc'
        have k2 : s * (P - L) + s = s * (P - L + 1) := by ring
        have k3 : s * (P - L) ≤ T - 1 := by omega
        have k4 : 53 * (P - L) ≤ s * (P - L) := Nat.mul_le_mul_right _ hs
        have hT_ub : T ≤ B * M + L - 1 := by omega
        have hPL : L ≤ P := by omega
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega

private def start0 : Finset ℕ := {25,23,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 81 at hi
  have u : i ≤ 58 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{1,5,9,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,15,23},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩

private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 23)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)) : hits start0 E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{1,5,9},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exfalso; exact hE (by simp)

/-! ## Helper lemmas for small E elimination -/

private lemma next_prime_ge (a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime)
    {p : ℕ} (hp : p.Prime) (hpa : a ≤ p) : b ≤ p := by
  by_contra hc
  exact h p hpa (by omega) hp

private lemma cop_pow_ne {p q e1 e2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p^e1) (q^e2) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow e1 e2

private lemma dvd_sig_of_odd_exp {q e : ℕ} (hq : q.Prime) (hqodd : Odd q) (he : Odd e) :
    2 ∣ sig (q^e) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hq]
  rcases he with ⟨k, rfl⟩
  have h1 : ∀ i, (q^i) % 2 = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases hqodd with ⟨m, hm⟩
      omega
  have hsum : (∑ i ∈ Finset.range (2*k+1+1), q^i) % 2 = 0 := by
    have : ∀ m, (∑ i ∈ Finset.range (2*m), q^i) % 2 = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2*(m+1) = 2*m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have a := h1 (2*m)
        have b := h1 (2*m+1)
        omega
    simpa [show 2*k+1+1 = 2*(k+1) by omega] using this (k+1)
  exact Nat.dvd_of_mod_eq_zero hsum

private lemma sig_pow_mod3_q2 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 2) :
    ∀ e, sig (q^e) % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q2 hq hmod e, hmod]
    split_ifs with h1 h2 <;> omega

private lemma sig_pow_mod3_q1 {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 1) :
    ∀ e, sig (q^e) % 3 = (e + 1) % 3
  | 0 => by simp [sig]
  | e+1 => by
    rw [sig_pow_succ hq, Nat.add_mod, Nat.mul_mod, sig_pow_mod3_q1 hq hmod e, hmod]
    omega

private lemma not_dvd_sig_of_mod3 {q e : ℕ} (hq : q.Prime) (h : ¬ 3 ∣ sig (q^e)) :
    (q % 3 = 2 → e % 2 = 0) ∧ (q % 3 = 1 → e % 3 ≠ 2) := by
  constructor
  · intro hq2
    have := sig_pow_mod3_q2 hq hq2 e
    split_ifs at this with he
    · exact he
    · exfalso; apply h; exact Nat.dvd_of_mod_eq_zero this
  · intro hq1 he2
    have := sig_pow_mod3_q1 hq hq1 e
    apply h; exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma amgm4_nat {a b c d : ℕ} : 256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h4 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) + b - (c + d))]
  have ha : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
    Nat.mul_le_mul h1 h2
  have hb : 16 * ((4 * a * b) * (4 * c * d)) ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) :=
    Nat.mul_le_mul_left 16 ha
  have hc : 16 * ((a + b) ^ 2 * (c + d) ^ 2) = (4 * (a + b) * (c + d)) ^ 2 := by ring
  have hd : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h4 2
  have he : ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by ring
  have h0 : 256 * a * b * c * d = 16 * ((4 * a * b) * (4 * c * d)) := by ring
  linarith

private lemma no_def_of_amgm4 {bval sb a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsb : sb < 2 * bval)
    (hprod : (2 * bval - sb) ^ 4 * (a * b * c * d) ≤ 256 * sb ^ 4)
    (hdef : sb * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) < 2 * bval * (a * b * c * d)) : False := by
  have hexp : a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    have : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
        a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) +
        (a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1) := by ring
    omega
  set P := a * b * c * d with hP
  set S := b * c * d + a * c * d + a * b * d + a * b * c with hS
  have hPpos : 0 < P := by positivity
  have hlt1 : sb * (P + S) < 2 * bval * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left sb hexp) hdef
  have hlt2 : sb * S < (2 * bval - sb) * P := by
    rw [mul_add] at hlt1
    have : (2 * bval - sb) * P + sb * P = 2 * bval * P := by
      rw [← add_mul, Nat.sub_add_cancel hsb.le]
    omega
  have hpow : (sb * S) ^ 4 < ((2 * bval - sb) * P) ^ 4 :=
    Nat.pow_lt_pow_left hlt2 (by decide)
  have hA : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_nat (a := b * c * d) (b := a * c * d) (c := a * b * d) (d := a * b * c)
    have heq : 256 * (b * c * d) * (a * c * d) * (a * b * d) * (a * b * c) = 256 * P ^ 3 := by
      rw [hP]; ring
    rw [← heq]; exact h
  have hB : 256 * sb ^ 4 * P ^ 3 ≤ (sb * S) ^ 4 := by
    calc 256 * sb ^ 4 * P ^ 3 = sb ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ sb ^ 4 * S ^ 4 := Nat.mul_le_mul_left (sb ^ 4) hA
      _ = (sb * S) ^ 4 := by ring
  have hC : ((2 * bval - sb) * P) ^ 4 = ((2 * bval - sb) ^ 4 * P) * P ^ 3 := by ring
  have hD : ((2 * bval - sb) ^ 4 * P) * P ^ 3 ≤ 256 * sb ^ 4 * P ^ 3 :=
    Nat.mul_le_mul_right (P ^ 3) hprod
  omega

/-- Variant with threshold (2 + 1/10000) to contradict 10000 * sig < 20001 * n. -/
private lemma no_eps_of_amgm4 {bval sb a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsb : 10000 * sb < 20001 * bval)
    (hprod : (20001 * bval - 10000 * sb) ^ 4 * (a * b * c * d) ≤ 256 * (10000 * sb) ^ 4)
    (hdef : 10000 * sb * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) < 20001 * bval * (a * b * c * d)) : False := by
  have hexp : a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) ≤
      (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    have : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
        a * b * c * d + (b * c * d + a * c * d + a * b * d + a * b * c) +
        (a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1) := by ring
    omega
  set P := a * b * c * d with hP
  set S := b * c * d + a * c * d + a * b * d + a * b * c with hS
  set B' := 20001 * bval with hB'
  set S' := 10000 * sb with hS'
  have hPpos : 0 < P := by positivity
  have hlt1 : S' * (P + S) < B' * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left S' hexp) hdef
  have hlt2 : S' * S < (B' - S') * P := by
    rw [mul_add] at hlt1
    have : (B' - S') * P + S' * P = B' * P := by
      rw [← add_mul, Nat.sub_add_cancel hsb.le]
    omega
  have hpow : (S' * S) ^ 4 < ((B' - S') * P) ^ 4 :=
    Nat.pow_lt_pow_left hlt2 (by decide)
  have hA : 256 * P ^ 3 ≤ S ^ 4 := by
    have h := amgm4_nat (a := b * c * d) (b := a * c * d) (c := a * b * d) (d := a * b * c)
    have heq : 256 * (b * c * d) * (a * c * d) * (a * b * d) * (a * b * c) = 256 * P ^ 3 := by
      rw [hP]; ring
    rw [← heq]; exact h
  have hB : 256 * S' ^ 4 * P ^ 3 ≤ (S' * S) ^ 4 := by
    calc 256 * S' ^ 4 * P ^ 3 = S' ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ S' ^ 4 * S ^ 4 := Nat.mul_le_mul_left (S' ^ 4) hA
      _ = (S' * S) ^ 4 := by ring
  have hC : ((B' - S') * P) ^ 4 = ((B' - S') ^ 4 * P) * P ^ 3 := by ring
  have hD : ((B' - S') ^ 4 * P) * P ^ 3 ≤ 256 * S' ^ 4 * P ^ 3 :=
    Nat.mul_le_mul_right (P ^ 3) hprod
  omega

/-! ## Chain certificate and sigma values -/

private lemma sb0_B : ∀ d ∈ start0, d ∣ 4352175 ∧ d < 4352175 := by decide
private lemma ch_B : testChain 4352175 25 23 4072137 0 0 [1,3,5,9,15,23,25,29,45,69,75,87,115,145,207,225,261,345,435,575,667,725,841,1035,1305,1725,2001,2175,2523,3335,4205,5175,6003,6525,7569,10005,12615,16675,19343,21025,30015,37845,50025,58029,63075,96715,150075,174087,189225,290145,483575,870435,1450725] = true := by decide

private lemma sig_3_2 : sig (3^2) = 13 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 3)]
private lemma sig_5_2 : sig (5^2) = 31 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 5)]
private lemma sig_5_4 : sig (5^4) = 781 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 5)]
private lemma sig_23_2 : sig (23^2) = 553 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 23)]
private lemma sig_23_4 : sig (23^4) = 292561 := by
  rw [sig_pow_succ (by decide) 3, sig_pow_succ (by decide) 2, sig_pow_succ (by decide) 1,
      pow_one, sig_prime (by decide : Nat.Prime 23)]
private lemma sig_29_2 : sig (29^2) = 871 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 29)]
private lemma sig_41_2 : sig (41^2) = 1723 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 41)]
private lemma sig_43_1 : sig 43 = 44 := sig_prime (by decide : Nat.Prime 43)
private lemma sig_43_2 : sig (43^2) = 1893 := by
  rw [sig_pow_succ (by decide) 1, pow_one, sig_prime (by decide : Nat.Prime 43)]

private lemma sig_B : sig 4352175 = 8424312 := by
  rw [show (4352175 : ℕ) = 3^2 * (5^2 * (23 * 29^2)) by norm_num]
  rw [sig_mul (by decide), sig_mul (by decide), sig_mul (by decide)]
  rw [sig_3_2, sig_5_2, sig_prime (by decide : Nat.Prime 23), sig_29_2]

/-! ## Split finite checker for (p4=43, e4=1, e5=2, e23=2, e_i=1, p_i ≡ 1 mod 3) -/

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (n % d ≠ 0) && noDivFrom n (d + 1) k

private lemma noDivFrom_of_prime {n d k : ℕ} (h : n.Prime) (hd : 2 ≤ d) (hhi : d + k ≤ n) :
    noDivFrom n d k = true := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    unfold noDivFrom
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (by omega) (by omega)⟩
    intro hmod
    rcases h.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 (min (n - 2) 61)

private lemma isPrimeB_of_prime {n : ℕ} (h : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h2 : 2 ≤ n := h.two_le
  exact ⟨h2, noDivFrom_of_prime h (by omega) (by omega)⟩

private def p1All : List ℕ := [127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997,1009,1021,1033,1039,1051,1063,1069,1087,1093,1117,1123,1129,1153,1171,1201,1213,1231,1237,1249,1279,1291,1297,1303,1321,1327,1381,1399,1423,1429,1447,1453,1459,1471,1483,1489,1531,1543,1549,1567,1579,1597,1609,1621,1627,1657,1663,1669,1693,1699,1723,1741,1747,1753,1759,1777,1783,1789,1801,1831,1861,1867,1873,1879,1933,1951,1987,1993,1999,2011,2017,2029,2053,2083,2089,2113,2131,2137,2143,2161,2179,2203,2221,2239,2251,2269,2281,2287,2293,2311,2341,2347,2371,2377,2383,2389,2437,2467,2473,2503,2521,2539,2551,2557,2593,2617,2647,2659,2671,2677,2683,2689,2707,2713,2719,2731,2749,2767,2791,2797,2803,2833,2851,2857,2887,2917,2953,2971,3001,3019,3037,3049,3061,3067,3079,3109,3121,3163,3169,3181,3187,3217,3229,3253,3259,3271,3301,3307,3313,3319,3331,3343,3361,3373,3391,3433,3457,3463,3469,3499,3511,3517,3529,3541,3547,3559,3571,3583,3607,3613]

private theorem p1_chk_0 : (List.range' 127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([127,139,151,157,163,181,193,199,211,223] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_1 : (List.range' 227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([229,241,271,277,283,307,313] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_2 : (List.range' 327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([331,337,349,367,373,379,397,409,421] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_3 : (List.range' 427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([433,439,457,463,487,499,523] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_4 : (List.range' 527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([541,547,571,577,601,607,613,619] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_5 : (List.range' 627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([631,643,661,673,691,709] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_6 : (List.range' 727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([727,733,739,751,757,769,787,811,823] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_7 : (List.range' 827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([829,853,859,877,883,907,919] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_8 : (List.range' 927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([937,967,991,997,1009,1021] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_9 : (List.range' 1027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_10 : (List.range' 1127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1129,1153,1171,1201,1213] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_11 : (List.range' 1227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_12 : (List.range' 1327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1327,1381,1399,1423] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_13 : (List.range' 1427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_14 : (List.range' 1527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_15 : (List.range' 1627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_16 : (List.range' 1727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_17 : (List.range' 1827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1831,1861,1867,1873,1879] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_18 : (List.range' 1927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_19 : (List.range' 2027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2029,2053,2083,2089,2113] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_20 : (List.range' 2127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_21 : (List.range' 2227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_22 : (List.range' 2327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2341,2347,2371,2377,2383,2389] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_23 : (List.range' 2427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2437,2467,2473,2503,2521] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_24 : (List.range' 2527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2539,2551,2557,2593,2617] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_25 : (List.range' 2627 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_26 : (List.range' 2727 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2731,2749,2767,2791,2797,2803] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_27 : (List.range' 2827 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2833,2851,2857,2887,2917] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_28 : (List.range' 2927 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([2953,2971,3001,3019] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_29 : (List.range' 3027 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_30 : (List.range' 3127 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3163,3169,3181,3187,3217] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_31 : (List.range' 3227 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_32 : (List.range' 3327 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3331,3343,3361,3373,3391] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_33 : (List.range' 3427 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_34 : (List.range' 3527 100).all (fun p => !(isPrimeB p && p % 3 == 1) || ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).contains p) = true := by decide +kernel
private theorem p1_chk_35 : (List.range' 3627 2).all (fun p => !(isPrimeB p && p % 3 == 1) || ([] : List ℕ).contains p) = true := by decide +kernel

private lemma p1All_mem {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) (hlo : 127 ≤ p) (hhi : p ≤ 3628) :
    p ∈ p1All := by
  by_cases h_0 : p ≤ 226
  · have h := List.all_eq_true.mp p1_chk_0 p (List.mem_range'.mpr ⟨p - 127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([127,139,151,157,163,181,193,199,211,223] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([127,139,151,157,163,181,193,199,211,223] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([127,139,151,157,163,181,193,199,211,223] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_1 : p ≤ 326
  · have h := List.all_eq_true.mp p1_chk_1 p (List.mem_range'.mpr ⟨p - 227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([229,241,271,277,283,307,313] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([229,241,271,277,283,307,313] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([229,241,271,277,283,307,313] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_2 : p ≤ 426
  · have h := List.all_eq_true.mp p1_chk_2 p (List.mem_range'.mpr ⟨p - 327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([331,337,349,367,373,379,397,409,421] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([331,337,349,367,373,379,397,409,421] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([331,337,349,367,373,379,397,409,421] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_3 : p ≤ 526
  · have h := List.all_eq_true.mp p1_chk_3 p (List.mem_range'.mpr ⟨p - 427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([433,439,457,463,487,499,523] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([433,439,457,463,487,499,523] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([433,439,457,463,487,499,523] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_4 : p ≤ 626
  · have h := List.all_eq_true.mp p1_chk_4 p (List.mem_range'.mpr ⟨p - 527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([541,547,571,577,601,607,613,619] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([541,547,571,577,601,607,613,619] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([541,547,571,577,601,607,613,619] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_5 : p ≤ 726
  · have h := List.all_eq_true.mp p1_chk_5 p (List.mem_range'.mpr ⟨p - 627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([631,643,661,673,691,709] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([631,643,661,673,691,709] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([631,643,661,673,691,709] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_6 : p ≤ 826
  · have h := List.all_eq_true.mp p1_chk_6 p (List.mem_range'.mpr ⟨p - 727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([727,733,739,751,757,769,787,811,823] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([727,733,739,751,757,769,787,811,823] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([727,733,739,751,757,769,787,811,823] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_7 : p ≤ 926
  · have h := List.all_eq_true.mp p1_chk_7 p (List.mem_range'.mpr ⟨p - 827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([829,853,859,877,883,907,919] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([829,853,859,877,883,907,919] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([829,853,859,877,883,907,919] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_8 : p ≤ 1026
  · have h := List.all_eq_true.mp p1_chk_8 p (List.mem_range'.mpr ⟨p - 927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([937,967,991,997,1009,1021] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([937,967,991,997,1009,1021] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([937,967,991,997,1009,1021] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_9 : p ≤ 1126
  · have h := List.all_eq_true.mp p1_chk_9 p (List.mem_range'.mpr ⟨p - 1027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1033,1039,1051,1063,1069,1087,1093,1117,1123] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_10 : p ≤ 1226
  · have h := List.all_eq_true.mp p1_chk_10 p (List.mem_range'.mpr ⟨p - 1127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1129,1153,1171,1201,1213] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1129,1153,1171,1201,1213] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1129,1153,1171,1201,1213] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_11 : p ≤ 1326
  · have h := List.all_eq_true.mp p1_chk_11 p (List.mem_range'.mpr ⟨p - 1227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1231,1237,1249,1279,1291,1297,1303,1321] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_12 : p ≤ 1426
  · have h := List.all_eq_true.mp p1_chk_12 p (List.mem_range'.mpr ⟨p - 1327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1327,1381,1399,1423] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1327,1381,1399,1423] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1327,1381,1399,1423] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_13 : p ≤ 1526
  · have h := List.all_eq_true.mp p1_chk_13 p (List.mem_range'.mpr ⟨p - 1427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1429,1447,1453,1459,1471,1483,1489] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1429,1447,1453,1459,1471,1483,1489] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_14 : p ≤ 1626
  · have h := List.all_eq_true.mp p1_chk_14 p (List.mem_range'.mpr ⟨p - 1527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1531,1543,1549,1567,1579,1597,1609,1621] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_15 : p ≤ 1726
  · have h := List.all_eq_true.mp p1_chk_15 p (List.mem_range'.mpr ⟨p - 1627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1627,1657,1663,1669,1693,1699,1723] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1627,1657,1663,1669,1693,1699,1723] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_16 : p ≤ 1826
  · have h := List.all_eq_true.mp p1_chk_16 p (List.mem_range'.mpr ⟨p - 1727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1741,1747,1753,1759,1777,1783,1789,1801] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_17 : p ≤ 1926
  · have h := List.all_eq_true.mp p1_chk_17 p (List.mem_range'.mpr ⟨p - 1827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1831,1861,1867,1873,1879] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1831,1861,1867,1873,1879] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1831,1861,1867,1873,1879] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_18 : p ≤ 2026
  · have h := List.all_eq_true.mp p1_chk_18 p (List.mem_range'.mpr ⟨p - 1927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([1933,1951,1987,1993,1999,2011,2017] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([1933,1951,1987,1993,1999,2011,2017] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_19 : p ≤ 2126
  · have h := List.all_eq_true.mp p1_chk_19 p (List.mem_range'.mpr ⟨p - 2027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2029,2053,2083,2089,2113] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2029,2053,2083,2089,2113] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2029,2053,2083,2089,2113] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_20 : p ≤ 2226
  · have h := List.all_eq_true.mp p1_chk_20 p (List.mem_range'.mpr ⟨p - 2127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2131,2137,2143,2161,2179,2203,2221] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2131,2137,2143,2161,2179,2203,2221] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_21 : p ≤ 2326
  · have h := List.all_eq_true.mp p1_chk_21 p (List.mem_range'.mpr ⟨p - 2227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2239,2251,2269,2281,2287,2293,2311] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2239,2251,2269,2281,2287,2293,2311] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_22 : p ≤ 2426
  · have h := List.all_eq_true.mp p1_chk_22 p (List.mem_range'.mpr ⟨p - 2327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2341,2347,2371,2377,2383,2389] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2341,2347,2371,2377,2383,2389] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2341,2347,2371,2377,2383,2389] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_23 : p ≤ 2526
  · have h := List.all_eq_true.mp p1_chk_23 p (List.mem_range'.mpr ⟨p - 2427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2437,2467,2473,2503,2521] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2437,2467,2473,2503,2521] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2437,2467,2473,2503,2521] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_24 : p ≤ 2626
  · have h := List.all_eq_true.mp p1_chk_24 p (List.mem_range'.mpr ⟨p - 2527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2539,2551,2557,2593,2617] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2539,2551,2557,2593,2617] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2539,2551,2557,2593,2617] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_25 : p ≤ 2726
  · have h := List.all_eq_true.mp p1_chk_25 p (List.mem_range'.mpr ⟨p - 2627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2647,2659,2671,2677,2683,2689,2707,2713,2719] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_26 : p ≤ 2826
  · have h := List.all_eq_true.mp p1_chk_26 p (List.mem_range'.mpr ⟨p - 2727, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2731,2749,2767,2791,2797,2803] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2731,2749,2767,2791,2797,2803] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2731,2749,2767,2791,2797,2803] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_27 : p ≤ 2926
  · have h := List.all_eq_true.mp p1_chk_27 p (List.mem_range'.mpr ⟨p - 2827, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2833,2851,2857,2887,2917] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2833,2851,2857,2887,2917] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2833,2851,2857,2887,2917] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_28 : p ≤ 3026
  · have h := List.all_eq_true.mp p1_chk_28 p (List.mem_range'.mpr ⟨p - 2927, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([2953,2971,3001,3019] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([2953,2971,3001,3019] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([2953,2971,3001,3019] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_29 : p ≤ 3126
  · have h := List.all_eq_true.mp p1_chk_29 p (List.mem_range'.mpr ⟨p - 3027, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3037,3049,3061,3067,3079,3109,3121] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3037,3049,3061,3067,3079,3109,3121] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_30 : p ≤ 3226
  · have h := List.all_eq_true.mp p1_chk_30 p (List.mem_range'.mpr ⟨p - 3127, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3163,3169,3181,3187,3217] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3163,3169,3181,3187,3217] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3163,3169,3181,3187,3217] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_31 : p ≤ 3326
  · have h := List.all_eq_true.mp p1_chk_31 p (List.mem_range'.mpr ⟨p - 3227, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3229,3253,3259,3271,3301,3307,3313,3319] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_32 : p ≤ 3426
  · have h := List.all_eq_true.mp p1_chk_32 p (List.mem_range'.mpr ⟨p - 3327, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3331,3343,3361,3373,3391] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3331,3343,3361,3373,3391] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3331,3343,3361,3373,3391] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_33 : p ≤ 3526
  · have h := List.all_eq_true.mp p1_chk_33 p (List.mem_range'.mpr ⟨p - 3427, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3433,3457,3463,3469,3499,3511,3517] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3433,3457,3463,3469,3499,3511,3517] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_34 : p ≤ 3626
  · have h := List.all_eq_true.mp p1_chk_34 p (List.mem_range'.mpr ⟨p - 3527, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([3529,3541,3547,3559,3571,3583,3607,3613] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  by_cases h_35 : p ≤ 3628
  · have h := List.all_eq_true.mp p1_chk_35 p (List.mem_range'.mpr ⟨p - 3627, by omega, by omega⟩)
    have hpb : isPrimeB p = true := isPrimeB_of_prime hp
    have hc : ([] : List ℕ).contains p = true := by simpa [hpb, hmod] using h
    have hm : p ∈ ([] : List ℕ) := List.contains_iff_mem.mp hc
    have hsub : ([] : List ℕ).all (fun x => p1All.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub p hm)
  omega

private def checkP7s (p5 p6 : ℕ) : List ℕ → Bool
  | [] => true
  | p7 :: rest =>
    if p5 * p6 * p7 * p7 ≥ 232325755698 then true
    else
      let sm := 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)
      let m  := 4304301075 * p5 * p6 * p7
      (if sm < 2 * m then
        let d := 2 * m - sm
        let s := (sm - 1) / d
        decide (22 < d ∧ ¬ (p7 < s ∧ p5 * p6 * p7 * s < 232325755698 ∧ sm - d * s ≤ 22))
       else true) && checkP7s p5 p6 rest

private lemma checkP7s_head_sound (p5 p6 p7 s : ℕ)
    (hs_gt : p7 < s) (hlim : p5 * p6 * p7 * s < 232325755698)
    (hdef : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7)
    (hup : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22)
    (hlo : 2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1))
    (hhead : decide (22 < (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)) ∧
      ¬ (p7 < ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) ∧
      p5 * p6 * p7 * ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) < 232325755698 ∧
      8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) -
        (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)) *
        ((8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) - 1) /
          (2 * (4304301075 * p5 * p6 * p7) - 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1))) ≤ 22)) = true) :
    False := by
  simp only [decide_eq_true_eq] at hhead
  obtain ⟨hd_gt22, hhead⟩ := hhead
  set sm := 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1)
  set m  := 4304301075 * p5 * p6 * p7
  set d  := 2 * m - sm
  have hdef' : sm < 2 * m := by
    have heq : 2 * m = 2 * 4304301075 * p5 * p6 * p7 := by dsimp [m]; ring
    linarith
  have hup' : sm * (s + 1) ≤ 2 * m * s + 22 := by
    have heq : 2 * m * s = 2 * 4304301075 * p5 * p6 * p7 * s := by dsimp [m]; ring
    linarith
  have hlo' : 2 * m * s < sm * (s + 1) := by
    have heq : 2 * m * s = 2 * 4304301075 * p5 * p6 * p7 * s := by dsimp [m]; ring
    linarith
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hdef'
  have hrel_add : d * s + sm * s = 2 * m * s := by rw [← add_mul, Nat.sub_add_cancel hdef'.le]
  have hds_lt : d * s < sm := by linarith
  have hds_ge : sm ≤ d * s + 22 := by linarith
  have hs_eq : s = (sm - 1) / d := by
    have hsm_pos : 0 < sm := lt_of_le_of_lt (Nat.zero_le _) hds_lt
    have h1 : s * d ≤ sm - 1 := by rw [mul_comm]; exact Nat.le_sub_one_of_lt hds_lt
    have h2 : sm - 1 < (s + 1) * d := calc
      sm - 1 < sm := Nat.sub_lt hsm_pos Nat.one_pos
      _ ≤ d * s + 22 := hds_ge
      _ < d * s + d := Nat.add_lt_add_left hd_gt22 _
      _ = (s + 1) * d := by ring
    exact (Nat.div_eq_of_lt_le h1 h2).symm
  exact hhead ⟨hs_eq ▸ hs_gt, hs_eq ▸ hlim, by rw [← hs_eq]; exact Nat.sub_le_of_le_add (by linarith)⟩

private lemma checkP7s_sound (p5 p6 : ℕ) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) → checkP7s p5 p6 ps = true →
    ∀ p7 ∈ ps, ∀ s : ℕ, p7 < s → p5 * p6 * p7 * s < 232325755698 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22 →
    2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) → False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; cases hmem
  | cons q rest ih =>
    intro hpw hchk p7 hmem s hs_gt hlim hdef hup hlo
    unfold checkP7s at hchk
    by_cases hge : p5 * p6 * q * q ≥ 232325755698
    · exfalso
      have hq_le : q ≤ p7 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw).1 p7 hr).le
      have h1 : p5 * p6 * q * q ≤ p5 * p6 * p7 * p7 := by
        calc p5 * p6 * q * q = (p5 * p6) * (q * q) := by ring
          _ ≤ (p5 * p6) * (p7 * p7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_le hq_le)
          _ = p5 * p6 * p7 * p7 := by ring
      have h2 : p5 * p6 * p7 * p7 < p5 * p6 * p7 * s := by
        by_cases hpos : 0 < p5 * p6 * p7
        · exact Nat.mul_lt_mul_of_pos_left hs_gt hpos
        · have hz : p5 * p6 * p7 = 0 := Nat.eq_zero_of_not_pos hpos
          have hz2 : p5 * p6 * p7 * p7 = 0 := by rw [hz, zero_mul]
          exact absurd (hge.trans (h1.trans hz2.le)) (by norm_num)
      exact not_lt_of_ge (hge.trans h1) (by linarith)
    · rw [if_neg hge] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hhead, htail⟩ := hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · rw [if_pos (by linarith)] at hhead
        exact checkP7s_head_sound p5 p6 p7 s hs_gt hlim hdef hup hlo hhead
      · exact ih (List.pairwise_cons.mp hpw).2 htail p7 hr s hs_gt hlim hdef hup hlo

private def checkP6s (p5 : ℕ) : List ℕ → Bool
  | [] => true
  | p6 :: rest =>
    if p5 * p6 * p6 * p6 ≥ 232325755698 then true
    else if 8540848316 * (p5 + 1) * (p6 + 1) ≥ 2 * 4304301075 * p5 * p6 then checkP6s p5 rest
    else checkP7s p5 p6 (rest) && checkP6s p5 rest

private lemma checkP6s_sound (p5 : ℕ) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) → checkP6s p5 ps = true →
    ∀ p6 ∈ ps, ∀ p7 ∈ ps, p6 < p7 → ∀ s : ℕ, p7 < s → p5 * p6 * p7 * s < 232325755698 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7 →
    8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22 →
    2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) → False := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hmem; cases hmem
  | cons q rest ih =>
    intro hpw hchk p6 h6 p7 h7 h67 s hs_gt hlim hdef hup hlo
    unfold checkP6s at hchk
    have ⟨hq_all, hpw_r⟩ := List.pairwise_cons.mp hpw
    by_cases hge : p5 * q * q * q ≥ 232325755698
    · exfalso
      have hq6 : q ≤ p6 := by
        rcases List.mem_cons.mp h6 with rfl | hr
        · exact le_rfl
        · exact (hq_all p6 hr).le
      have h1 : p5 * q * q * q ≤ p5 * p6 * p6 * p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left p5 hq6) hq6) hq6
      have h2 : p5 * p6 * p6 * p6 ≤ p5 * p6 * p7 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h67.le) (le_trans h67.le hs_gt.le)
      exact not_lt_of_ge (hge.trans (h1.trans h2)) hlim
    · rw [if_neg hge] at hchk
      by_cases hab : 8540848316 * (p5 + 1) * (q + 1) ≥ 2 * 4304301075 * p5 * q
      · rw [if_pos hab] at hchk
        rcases List.mem_cons.mp h6 with rfl | hr6
        · exfalso
          have h1 : 2 * 4304301075 * p5 * p6 * p7 ≤ 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) := by
            have := Nat.mul_le_mul_right (p7 + 1) hab
            have : 2 * 4304301075 * p5 * p6 * p7 ≤ 2 * 4304301075 * p5 * p6 * (p7 + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ p7)
            linarith
          exact not_lt_of_ge h1 hdef
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd (hq_all p6 hr6) (not_lt_of_gt h67)
            · exact hr7
          exact ih hpw_r hchk p6 hr6 p7 hr7 h67 s hs_gt hlim hdef hup hlo
      · rw [if_neg hab] at hchk
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨hhead, htail⟩ := hchk
        rcases List.mem_cons.mp h6 with rfl | hr6
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd h67 (Nat.lt_irrefl _)
            · exact hr7
          exact checkP7s_sound p5 p6 rest hpw_r hhead p7 hr7 s hs_gt hlim hdef hup hlo
        · have hr7 : p7 ∈ rest := by
            rcases List.mem_cons.mp h7 with rfl | hr7
            · exact absurd (hq_all p6 hr6) (not_lt_of_gt h67)
            · exact hr7
          exact ih hpw_r htail p6 hr6 p7 hr7 h67 s hs_gt hlim hdef hup hlo

private def checkP5 (p5 : ℕ) : Bool := checkP6s p5 (p1All.filter (· > p5))

private def isSortedB : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedB (b :: rest)

private lemma pairwise_of_isSortedB : ∀ (l : List ℕ), isSortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold isSortedB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isSortedB (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hr)

private lemma p1All_pw : p1All.Pairwise (· < ·) :=
  pairwise_of_isSortedB p1All (by decide)

private lemma checkP5_sound (p5 : ℕ) (hchk : checkP5 p5 = true)
    {p6 p7 s : ℕ} (h56 : p5 < p6) (h67 : p6 < p7) (h7s : p7 < s)
    (hp6 : p6 ∈ p1All) (hp7 : p7 ∈ p1All)
    (hlim : p5 * p6 * p7 * s < 232325755698)
    (hdef : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) < 2 * 4304301075 * p5 * p6 * p7)
    (hup : 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1) ≤ 2 * 4304301075 * p5 * p6 * p7 * s + 22)
    (hlo : 2 * 4304301075 * p5 * p6 * p7 * s < 8540848316 * (p5 + 1) * (p6 + 1) * (p7 + 1) * (s + 1)) : False :=
  checkP6s_sound p5 (p1All.filter (· > p5)) (p1All_pw.filter _) hchk
    p6 (List.mem_filter.mpr ⟨hp6, decide_eq_true h56⟩)
    p7 (List.mem_filter.mpr ⟨hp7, decide_eq_true (lt_trans h56 h67)⟩)
    h67 s h7s hlim hdef hup hlo

private theorem chk43_151 : checkP5 151 = true := by decide
private theorem chk43_157 : checkP5 157 = true := by decide
private theorem chk43_163 : checkP5 163 = true := by decide
private theorem chk43_181 : checkP5 181 = true := by decide
private theorem chk43_193 : checkP5 193 = true := by decide
private theorem chk43_199 : checkP5 199 = true := by decide
private theorem chk43_211 : checkP5 211 = true := by decide
private theorem chk43_223 : checkP5 223 = true := by decide
private theorem chk43_229 : checkP5 229 = true := by decide
private theorem chk43_241 : checkP5 241 = true := by decide
private theorem chk43_271 : checkP5 271 = true := by decide
private theorem chk43_277 : checkP5 277 = true := by decide
private theorem chk43_283 : checkP5 283 = true := by decide
private theorem chk43_307 : checkP5 307 = true := by decide
private theorem chk43_313 : checkP5 313 = true := by decide
private theorem chk43_331 : checkP5 331 = true := by decide
private theorem chk43_337 : checkP5 337 = true := by decide
private theorem chk43_349 : checkP5 349 = true := by decide
private theorem chk43_367 : checkP5 367 = true := by decide
private theorem chk43_373 : checkP5 373 = true := by decide
private theorem chk43_379 : checkP5 379 = true := by decide
private theorem chk43_397 : checkP5 397 = true := by decide
private theorem chk43_409 : checkP5 409 = true := by decide
private theorem chk43_421 : checkP5 421 = true := by decide
private theorem chk43_433 : checkP5 433 = true := by decide
private theorem chk43_439 : checkP5 439 = true := by decide
private theorem chk43_457 : checkP5 457 = true := by decide
private theorem chk43_463 : checkP5 463 = true := by decide
private theorem chk43_487 : checkP5 487 = true := by decide
private theorem chk43_499 : checkP5 499 = true := by decide

private lemma no_43_e1_small {p1 p2 p3 s : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hm1 : p1 % 3 = 1) (hm2 : p2 % 3 = 1) (hm3 : p3 % 3 = 1)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3s : p3 < s)
    (hp1_lo : 127 ≤ p1) (hp1_hi : p1 ≤ 505)
    (hlim : p1 * p2 * p3 * s < 232325755698)
    (hdef : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * 4304301075 * p1 * p2 * p3)
    (hup : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) ≤ 2 * 4304301075 * p1 * p2 * p3 * s + 22)
    (hlo : 2 * 4304301075 * p1 * p2 * p3 * s < 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) : False := by
  have hp1_not127 : p1 ≠ 127 := by
    intro h; subst h
    have hp2_ub : p2 < 1230 := by
      by_contra hc; push Not at hc
      have h1 : 127 * 1230 * 1231 * 1232 ≤ 127 * p2 * p3 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 127 hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
      have h2 : 232325755698 ≤ 127 * 1230 * 1231 * 1232 := by norm_num
      exact not_lt_of_ge (h2.trans h1) hlim
    have hc127 : 2 * 4304301075 * 127 * 1230 < 8540848316 * 128 * 1231 := by norm_num
    have hmul : 1231 * p2 ≤ (p2 + 1) * 1230 := by linarith
    have h1 : 2 * 4304301075 * 127 * p2 * p3 * 1230 < 8540848316 * 128 * (p2 + 1) * (p3 + 1) * 1230 := by
      calc 2 * 4304301075 * 127 * p2 * p3 * 1230
          = (2 * 4304301075 * 127 * 1230) * (p2 * p3) := by ring
        _ < (8540848316 * 128 * 1231) * (p2 * p3) := Nat.mul_lt_mul_of_pos_right hc127 (Nat.mul_pos (by linarith) (by linarith))
        _ = 8540848316 * 128 * (1231 * p2) * p3 := by ring
        _ ≤ 8540848316 * 128 * ((p2 + 1) * 1230) * (p3 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul) (Nat.le_succ p3)
        _ = 8540848316 * 128 * (p2 + 1) * (p3 + 1) * 1230 := by ring
    have h2 : 2 * 4304301075 * 127 * p2 * p3 < 8540848316 * 128 * (p2 + 1) * (p3 + 1) :=
      Nat.lt_of_mul_lt_mul_right h1
    exact not_lt_of_ge hdef.le h2
  have hp1_not139 : p1 ≠ 139 := by
    intro h; subst h
    have hp2_ub : p2 < 1200 := by
      by_contra hc; push Not at hc
      have h1 : 139 * 1200 * 1201 * 1202 ≤ 139 * p2 * p3 * s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 139 hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
      have h2 : 232325755698 ≤ 139 * 1200 * 1201 * 1202 := by norm_num
      exact not_lt_of_ge (h2.trans h1) hlim
    have hc139 : 2 * 4304301075 * 139 * 1200 < 8540848316 * 140 * 1201 := by norm_num
    have hmul : 1201 * p2 ≤ (p2 + 1) * 1200 := by linarith
    have h1 : 2 * 4304301075 * 139 * p2 * p3 * 1200 < 8540848316 * 140 * (p2 + 1) * (p3 + 1) * 1200 := by
      calc 2 * 4304301075 * 139 * p2 * p3 * 1200
          = (2 * 4304301075 * 139 * 1200) * (p2 * p3) := by ring
        _ < (8540848316 * 140 * 1201) * (p2 * p3) := Nat.mul_lt_mul_of_pos_right hc139 (Nat.mul_pos (by linarith) (by linarith))
        _ = 8540848316 * 140 * (1201 * p2) * p3 := by ring
        _ ≤ 8540848316 * 140 * ((p2 + 1) * 1200) * (p3 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hmul) (Nat.le_succ p3)
        _ = 8540848316 * 140 * (p2 + 1) * (p3 + 1) * 1200 := by ring
    have h2 : 2 * 4304301075 * 139 * p2 * p3 < 8540848316 * 140 * (p2 + 1) * (p3 + 1) :=
      Nat.lt_of_mul_lt_mul_right h1
    exact not_lt_of_ge hdef.le h2
  have hp2_hi : p2 ≤ 3628 := by
    by_contra hc; push Not at hc
    have h1 : 127 * 3629 * 3630 * 3631 ≤ p1 * p2 * p3 * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_lo hc) (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)))
        (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_le_of_lt hc h23)) h3s))
    have h2 : 232325755698 ≤ 127 * 3629 * 3630 * 3631 := by norm_num
    exact not_lt_of_ge (h2.trans h1) hlim
  have hp3_hi : p3 ≤ 3628 := by
    by_contra hc; push Not at hc
    have hp1_ge : 140 ≤ p1 := by
      by_contra hlt140; push Not at hlt140
      have hm : p1 ∈ p1All.filter (· < 151) :=
        List.mem_filter.mpr ⟨p1All_mem hp1 hm1 hp1_lo (by omega), decide_eq_true (by omega)⟩
      have hsmall : p1All.filter (· < 151) = [127, 139] := by decide +kernel
      rw [hsmall] at hm
      simp at hm
      rcases hm with h1 | h1
      · exact hp1_not127 h1
      · exact hp1_not139 h1
    have hp2_lo : 141 ≤ p2 := Nat.succ_le_of_lt (lt_of_le_of_lt hp1_ge h12)
    have h1 : 140 * 141 * 3629 * 3630 ≤ p1 * p2 * p3 * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_ge hp2_lo) hc)
        (Nat.succ_le_of_lt (lt_of_le_of_lt hc h3s))
    have h2 : 232325755698 ≤ 140 * 141 * 3629 * 3630 := by norm_num
    exact not_lt_of_ge (h2.trans h1) hlim
  have hp1_mem : p1 ∈ p1All := p1All_mem hp1 hm1 hp1_lo (by omega)
  have hp2_mem : p2 ∈ p1All := p1All_mem hp2 hm2 (by omega) hp2_hi
  have hp3_mem : p3 ∈ p1All := p1All_mem hp3 hm3 (by omega) hp3_hi
  have hp1_sub : p1 ∈ ([151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499] : List ℕ) := by
    have hchk_lo : p1All.all (fun p => decide (p < 151 ∨ 505 < p ∨ p ∈ [151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499])) = true := by decide +kernel
    have h := List.all_eq_true.mp hchk_lo p1 hp1_mem
    simp only [decide_eq_true_eq] at h
    rcases h with h | h | h
    · exfalso
      have : p1 ∈ p1All.filter (· < 151) := List.mem_filter.mpr ⟨hp1_mem, decide_eq_true h⟩
      have hsmall : p1All.filter (· < 151) = [127, 139] := by decide +kernel
      rw [hsmall] at this
      simp at this
      rcases this with h1 | h1
      · exact hp1_not127 h1
      · exact hp1_not139 h1
    · omega
    · exact h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_sub
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 151 chk43_151 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 157 chk43_157 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 163 chk43_163 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 181 chk43_181 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 193 chk43_193 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 199 chk43_199 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 211 chk43_211 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 223 chk43_223 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 229 chk43_229 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 241 chk43_241 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 271 chk43_271 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 277 chk43_277 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 283 chk43_283 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 307 chk43_307 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 313 chk43_313 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 331 chk43_331 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 337 chk43_337 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 349 chk43_349 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 367 chk43_367 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 373 chk43_373 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 379 chk43_379 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 397 chk43_397 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 409 chk43_409 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 421 chk43_421 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 433 chk43_433 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 439 chk43_439 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 457 chk43_457 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 463 chk43_463 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  rcases hp1_sub with rfl | hp1_sub
  · exact checkP5_sound 487 chk43_487 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo
  subst hp1_sub
  exact checkP5_sound 499 chk43_499 h12 h23 h3s hp2_mem hp3_mem hlim hdef hup hlo

private lemma hp1_hi_bound {p1 p2 p3 s : ℕ}
    (hp1_pos : 0 < p1) (hp2_pos : 0 < p2) (hp3_pos : 0 < p3) (hs_pos : 0 < s)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3s : p3 < s)
    (hge : 2 * 4304301075 * p1 * p2 * p3 * s < 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) :
    p1 ≤ 505 := by
  by_contra hc; push Not at hc
  have h1 : 506 ≤ p1 := hc
  have h2 : 506 ≤ p2 := le_trans hc h12.le
  have h3 : 506 ≤ p3 := le_trans h2 h23.le
  have h4 : 506 ≤ s := le_trans h3 h3s.le
  have hd1 : (p1 + 1) * 506 ≤ 507 * p1 := by linarith
  have hd2 : (p2 + 1) * 506 ≤ 507 * p2 := by linarith
  have hd3 : (p3 + 1) * 506 ≤ 507 * p3 := by linarith
  have hds : (s + 1) * 506 ≤ 507 * s := by linarith
  have hmul : (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4 ≤ 507^4 * (p1 * p2 * p3 * s) := by
    calc (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4
        = ((p1 + 1) * 506) * ((p2 + 1) * 506) * ((p3 + 1) * 506) * ((s + 1) * 506) := by ring
      _ ≤ (507 * p1) * (507 * p2) * (507 * p3) * (507 * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd1 hd2) hd3) hds
      _ = 507^4 * (p1 * p2 * p3 * s) := by ring
  have hc506 : (8540848316 : ℕ) * 507^4 < 2 * 4304301075 * 506^4 := by norm_num
  have hpos : 0 < p1 * p2 * p3 * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos) hs_pos
  have hcomb : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4 <
      2 * 4304301075 * p1 * p2 * p3 * s * 506^4 := by
    calc 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4
        = 8540848316 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) * 506^4) := by ring
      _ ≤ 8540848316 * (507^4 * (p1 * p2 * p3 * s)) := Nat.mul_le_mul_left _ hmul
      _ = (8540848316 * 507^4) * (p1 * p2 * p3 * s) := by ring
      _ < (2 * 4304301075 * 506^4) * (p1 * p2 * p3 * s) := Nat.mul_lt_mul_of_pos_right hc506 hpos
      _ = 2 * 4304301075 * p1 * p2 * p3 * s * 506^4 := by ring
  exact not_lt_of_ge (Nat.lt_of_mul_lt_mul_right hcomb).le hge

/-! ## Branch 1: (3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false), next=43, rem=4 -/

private lemma close_41 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 43) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩ n hlt hw hdef
  have hxs_len : xs.length = 5 := by
    have := hxs.length_eq
    simpa using this.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e29⟩, _ | ⟨⟨q4, e41⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hxs_len
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨_, hq0, he3_le, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩,
          ⟨_, hq3, he29_le, he29_eq⟩, ⟨_, hq4, he41, _⟩, _⟩ := hxs
  subst hq0; subst hq1; subst hq2; subst hq3; subst hq4
  have he3 : e3 = 2 := (he3_eq trivial).symm
  have he29 : e29 = 2 := (he29_eq trivial).symm
  subst he3; subst he29
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩
  all_goals simp at hlen
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 4352175 * (5^(e5-2) * 23^(e23-1) * 41^e41 * p1^e1 * p2^e2 * p3^e3') * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,2),(5,e5),(23,e23),(29,2),(41,e41),(p1,e1),(p2,e2),(p3,e3'),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    rw [h5e, h23e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 43 ≤ p1 := hp1_lo
  have hp2g : 47 ≤ p2 := next_prime_ge 45 47 (by decide) P2 (by omega)
  have hp3g : 53 ≤ p3 := next_prime_ge 49 53 (by decide) P3 (by omega)
  have hsg : 59 ≤ s := next_prime_ge 55 59 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 41^e41 * p1^e1 * p2^e2 * p3^e3' with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (by positivity)) (by positivity))
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)
  have hp3_ub : p3 ≤ 162883 := by
    by_contra hc; push Not at hc
    have hMge : 41 * p1 * p2 * p3 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
      have a3 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
      have a4 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
      have a5 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
      calc 41 * p1 * p2 * p3 = 1 * 41 * p1 * p2 * p3 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 41^e41 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have h1 : 4352175 * (41 * p1 * p2 * p3) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 4352175 * (41 * 43 * 47 * 162884) * 162886 ≤ 4352175 * (41 * p1 * p2 * p3) * s := by
      have hp3_ge : 162884 ≤ p3 := by omega
      have hs_ge : 162886 ≤ s := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41 hp1g) hp2g) hp3_ge)) hs_ge
    have h3 : (10:ℕ)^21 ≤ 4352175 * (41 * 43 * 47 * 162884) * 162886 := by norm_num
    omega
  have hMbd : bounded 162883 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 hp3_ub _
  have hcopBM : Nat.Coprime (4352175 * M) s := by
    rw [hMdef]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Sp.coprime_iff_not_dvd.mpr (by
        intro h
        have h1 : s ∣ 3^2 * 5^2 * 23 * 29^2 := by simpa using h
        rcases Sp.dvd_mul.mp h1 with h1 | h1
        · rcases Sp.dvd_mul.mp h1 with h1 | h1
          · rcases Sp.dvd_mul.mp h1 with h1 | h1
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 3)).mp (Sp.dvd_of_dvd_pow h1); omega
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 5)).mp (Sp.dvd_of_dvd_pow h1); omega
          · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 23)).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 29)).mp (Sp.dvd_of_dvd_pow h1); omega)).symm
    · have c5 : Nat.Coprime (5^(e5-2)) s := ((Nat.coprime_primes (by decide : Nat.Prime 5) Sp).mpr (by omega)).pow_left _
      have c23 : Nat.Coprime (23^(e23-1)) s := ((Nat.coprime_primes (by decide : Nat.Prime 23) Sp).mpr (by omega)).pow_left _
      have c41 : Nat.Coprime (41^e41) s := ((Nat.coprime_primes (by decide : Nat.Prime 41) Sp).mpr (by omega)).pow_left _
      have cp1 : Nat.Coprime (p1^e1) s := ((Nat.coprime_primes P1 Sp).mpr (by omega)).pow_left _
      have cp2 : Nat.Coprime (p2^e2) s := ((Nat.coprime_primes P2 Sp).mpr (by omega)).pow_left _
      have cp3 : Nat.Coprime (p3^e3') s := ((Nat.coprime_primes P3 Sp).mpr (by omega)).pow_left _
      exact ((((c5.mul_left c23).mul_left c41).mul_left cp1).mul_left cp2).mul_left cp3
  have hoddBM : Odd (4352175 * M) := by
    rw [hMdef]
    exact (by decide : Odd 4352175).mul
      ((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 41).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow)
  have hbig : (s + 2) * 23 ≤ 4072137 * M := by
    by_contra hc; push Not at hc
    have hMge : 41 * 43 * 47 * 53 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 41 ≤ 41^e41 := Nat.le_self_pow (by omega) 41
      have a3 : 43 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have a4 : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have a5 : 53 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      calc 41 * 43 * 47 * 53 = 1 * 41 * 43 * 47 * 53 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 41^e41 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have hs1 : 4072137 * (41 * 43 * 47 * 53) < 23 * s + 46 := by
      have := Nat.mul_le_mul_left 4072137 hMge; omega
    have hmin : 4352175 * (41 * 43 * 47 * 53) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 4352175 * (41 * 43 * 47 * 53) * 700000000000 ≤
        4352175 * (41 * 43 * 47 * 53) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 4352175 * (41 * 43 * 47 * 53) * 700000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=4352175) (K:=25) (L:=23) (S:=4072137) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_B hMbd hMpos)
    start0 sb0_B init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq _
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 4352175 * M * s^hs =
        3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      rw [h5e, h23e]; ring
    have hsig_fac : sig (4352175 * M * s^hs) =
        sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (41^e41) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs) := by
      rw [hprod_eq]
      have c3 : Nat.Coprime (3^2) (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=5) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P3 (by omega))
          (cop_pow_ne (p:=3) (by decide) Sp (by omega))))))))
      have c5 : Nat.Coprime (5^e5) (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P3 (by omega))
          (cop_pow_ne (p:=5) (by decide) Sp (by omega)))))))
      have c23 : Nat.Coprime (23^e23) (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P3 (by omega))
          (cop_pow_ne (p:=23) (by decide) Sp (by omega))))))
      have c29 : Nat.Coprime (29^2) (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=29) (q:=41) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P3 (by omega))
          (cop_pow_ne (p:=29) (by decide) Sp (by omega)))))
      have c41 : Nat.Coprime (41^e41) (p1^e1 * (p2^e2 * (p3^e3' * s^hs))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=41) (by decide) P3 (by omega))
          (cop_pow_ne (p:=41) (by decide) Sp (by omega))))
      have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * s^hs)) :=
        Nat.Coprime.mul_right (cop_pow_ne P1 P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne P1 P3 (by omega))
          (cop_pow_ne P1 Sp (by omega)))
      have cp2 : Nat.Coprime (p2^e2) (p3^e3' * s^hs) :=
        Nat.Coprime.mul_right (cop_pow_ne P2 P3 (by omega))
          (cop_pow_ne P2 Sp (by omega))
      have cp3 : Nat.Coprime (p3^e3') (s^hs) := cop_pow_ne P3 Sp (by omega)
      rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c29, sig_mul c41,
          sig_mul cp1, sig_mul cp2, sig_mul cp3]
      ring
    have even_case : ¬ 2 ∣ sig (4352175 * M * s^hs) → False := by
      intro h2
      have he5_ev : 2 ≤ e5 := he5
      have he23_ev : 2 ≤ e23 := by
        by_contra hc
        have h1 : e23 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (23^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hdv _) _) _) _) _) _) _
      have he41_ev : 2 ≤ e41 := by
        by_contra hc
        have h1 : e41 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (41^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _) _) _
      have he1_ev : 2 ≤ e1 := by
        by_contra hc
        have h1 : e1 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p1^1) := dvd_sig_of_odd_exp P1 oP1 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hdv _) _) _) _
      have he2_ev : 2 ≤ e2 := by
        by_contra hc
        have h1 : e2 = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p2^1) := dvd_sig_of_odd_exp P2 oP2 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
      have he3_ev : 2 ≤ e3' := by
        by_contra hc
        have h1 : e3' = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (p3^1) := dvd_sig_of_odd_exp P3 oP3 (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _
      have hhs_ev : 2 ≤ hs := by
        by_contra hc
        have h1 : hs = 1 := by omega
        subst h1
        have hdv : 2 ∣ sig (s^1) := dvd_sig_of_odd_exp Sp oS (by decide)
        apply h2; rw [hsig_fac]
        exact dvd_mul_of_dvd_right hdv _
      have hlow : 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43^2 * (47^2 * (53^2 * 59^2))))))) ≤
          4352175 * M * s^hs := by
        rw [hprod_eq]
        have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5_ev
        have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
        have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
        have ap1 : 43^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos he1_ev)
        have ap2 : 47^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos he2_ev)
        have ap3 : 53^2 ≤ p3^e3' := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos he3_ev)
        have as' : 59^2 ≤ s^hs := le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos hhs_ev)
        gcongr
      have hbig10 : (10:ℕ)^21 ≤ 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43^2 * (47^2 * (53^2 * 59^2))))))) := by norm_num
      omega
    have mod3_case : (E = 2 ∨ E = 22) → False := by
      intro hE2
      have h3_ndvd : ¬ 3 ∣ sig (4352175 * M * s^hs) := by
        intro h3
        have h3n : 3 ∣ 4352175 * M * s^hs := ⟨1450725 * M * s^hs, by ring⟩
        rcases hE2 with rfl | rfl <;> omega
      have hndvd_each : ∀ a b, a * b = sig (4352175 * M * s^hs) → ¬ 3 ∣ a := by
        intro a b hab h3a; apply h3_ndvd; rw [← hab]; exact dvd_mul_of_dvd_left h3a b
      have he23_ev : 2 ≤ e23 := by
        have hnd : ¬ 3 ∣ sig (23^e23) := hndvd_each _
          (sig (3^2) * sig (5^e5) * sig (29^2) * sig (41^e41) *
            sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
        have hm := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 23) hnd).1 (by norm_num)
        omega
      have he41_ev : 2 ≤ e41 := by
        have hnd : ¬ 3 ∣ sig (41^e41) := hndvd_each _
          (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) *
            sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
        have hm := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 41) hnd).1 (by norm_num)
        omega
      set bval : ℕ := 168268142025
      set sb : ℕ := 334451855647
      have hb_eq : bval = 3^2 * 5^2 * 23^2 * 29^2 * 41^2 := by norm_num
      have hsb_eq : sb = sig (3^2) * sig (5^2) * sig (23^2) * sig (29^2) * sig (41^2) := by
        rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, sig_41_2]
      have hP_lt : p1 * p2 * p3 * s < 5942895595 := by
        have hge : bval * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, hb_eq]
          have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
          have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
          have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 3^2 * 5^2 * 23^2 * 29^2 * 41^2 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (p1 * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        omega
      have hn_ge : 10^15 ≤ 4352175 * M * s^hs := by
        have hge : bval * (43 * 47 * 53 * 59) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, hb_eq]
          have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
          have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
          have a41 : 41^2 ≤ 41^e41 := Nat.pow_le_pow_right (by norm_num) he41_ev
          have ap1 : 43 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
          have ap2 : 47 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
          have ap3 : 53 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
          have as' : 59 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
          calc 3^2 * 5^2 * 23^2 * 29^2 * 41^2 * (43 * 47 * 53 * 59)
              = 3^2 * (5^2 * (23^2 * (29^2 * (41^2 * (43 * (47 * (53 * 59))))))) := by ring
            _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (41^e41 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        have : (10:ℕ)^15 ≤ bval * (43 * 47 * 53 * 59) := by norm_num
        exact this.trans hge
      have hrat : sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) ≤
          sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s)) := by
        have g5 := sig_pow_ge_mul_k 5 2 e5 (by decide) he5
        have g23 := sig_pow_ge_mul_k 23 2 e23 (by decide) he23_ev
        have g41 := sig_pow_ge_mul_k 41 2 e41 (by decide) he41_ev
        have gp1 := sig_pow_ge_mul p1 e1 P1 he1
        have gp2 := sig_pow_ge_mul p2 e2 P2 he2
        have gp3 := sig_pow_ge_mul p3 e3' P3 he3'
        have gs' := sig_pow_ge_mul s hs Sp hhs
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul g5 g23) g41) gp1) gp2) gp3) gs'
        rw [hsig_fac, hprod_eq, hsb_eq, hb_eq]
        have hLHS := Nat.mul_le_mul_left (sig (3^2) * sig (29^2) * 3^2 * 29^2) hmul
        linarith
      have heps : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) <
          20001 * bval * (p1 * p2 * p3 * s) := by
        have h1 : 10000 * sig (4352175 * M * s^hs) < 20001 * (4352175 * M * s^hs) := by
          rcases hE2 with rfl | rfl <;> omega
        have h2 : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) <
            20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by
          calc 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)
              = 10000 * (sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)) := by ring
            _ ≤ 10000 * (sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s))) := Nat.mul_le_mul_left _ hrat
            _ = (10000 * sig (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) := by ring
            _ < (20001 * (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) :=
                Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by ring
        exact Nat.lt_of_mul_lt_mul_right h2
      have hprod_ok : (20001 * bval - 10000 * sb) ^ 4 * (p1 * p2 * p3 * s) ≤ 256 * (10000 * sb) ^ 4 := by
        have hstep : (20001 * bval - 10000 * sb) ^ 4 * 5942895595 ≤ 256 * (10000 * sb) ^ 4 := by norm_num
        exact (Nat.mul_le_mul_left _ hP_lt.le).trans hstep
      exact no_eps_of_amgm4 P1.pos P2.pos P3.pos Sp.pos (by norm_num) hprod_ok heps
    rcases hE with rfl | rfl | rfl | rfl
    · exact mod3_case (Or.inl rfl)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod] at h2)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod] at h2)
    · exact mod3_case (Or.inr rfl)
  · exact small_hits0 E hE0 hE1 hE

/-! ## Branch 2: (3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false), next=45, rem=4 -/

private lemma close_43_even {e5 e23 e43 p1 p2 p3 s e1 e2 e3' hs : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (Sp : s.Prime)
    (oP1 : Odd p1) (oP2 : Odd p2) (oP3 : Odd p3) (oS : Odd s)
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43)
    (he1pos : 0 < e1) (he2pos : 0 < e2) (he3pos : 0 < e3') (hhspos : 0 < hs)
    (hp1g : 47 ≤ p1) (hp2g : 53 ≤ p2) (hp3g : 59 ≤ p3) (hsg : 61 ≤ s)
    (M : ℕ) (hlt : 4352175 * M * s^hs < 10^21)
    (hprod_eq : 4352175 * M * s^hs = 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))))
    (hsig_fac : sig (4352175 * M * s^hs) =
      sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
      sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs))
    (h2 : ¬ 2 ∣ sig (4352175 * M * s^hs)) : False := by
  have he23_ev : 2 ≤ e23 := by
    by_contra hc
    have h1 : e23 = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (23^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hdv _) _) _) _) _) _) _
  have he43_ev : 2 ≤ e43 := by
    by_contra hc
    have h1 : e43 = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (43^1) := dvd_sig_of_odd_exp (by decide) (by decide) (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _) _) _
  have he1_ev : 2 ≤ e1 := by
    by_contra hc
    have h1 : e1 = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (p1^1) := dvd_sig_of_odd_exp P1 oP1 (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hdv _) _) _) _
  have he2_ev : 2 ≤ e2 := by
    by_contra hc
    have h1 : e2 = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (p2^1) := dvd_sig_of_odd_exp P2 oP2 (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
  have he3_ev : 2 ≤ e3' := by
    by_contra hc
    have h1 : e3' = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (p3^1) := dvd_sig_of_odd_exp P3 oP3 (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _
  have hhs_ev : 2 ≤ hs := by
    by_contra hc
    have h1 : hs = 1 := by omega
    subst h1
    have hdv : 2 ∣ sig (s^1) := dvd_sig_of_odd_exp Sp oS (by decide)
    apply h2; rw [hsig_fac]
    exact dvd_mul_of_dvd_right hdv _
  have hlow : 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (47^2 * (53^2 * (59^2 * 61^2))))))) ≤
      4352175 * M * s^hs := by
    rw [hprod_eq]
    have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
    have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
    have a43 : 43^2 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) he43_ev
    have ap1 : 47^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos he1_ev)
    have ap2 : 53^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos he2_ev)
    have ap3 : 59^2 ≤ p3^e3' := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos he3_ev)
    have as' : 61^2 ≤ s^hs := le_trans (Nat.pow_le_pow_left hsg 2) (Nat.pow_le_pow_right Sp.pos hhs_ev)
    gcongr
  have hbig10 : (10:ℕ)^21 ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (47^2 * (53^2 * (59^2 * 61^2))))))) := by norm_num
  exact absurd (le_trans hbig10 hlow) (not_le_of_gt hlt)

private lemma close_43 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 45) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, hpw⟩ n hlt hw hdef
  have hxs_len : xs.length = 5 := by
    have := hxs.length_eq
    simpa using this.symm
  rcases xs with _ | ⟨⟨q0, e3⟩, _ | ⟨⟨q1, e5⟩, _ | ⟨⟨q2, e23⟩, _ | ⟨⟨q3, e29⟩, _ | ⟨⟨q4, e43⟩, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hxs_len
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨_, hq0, he3_le, he3_eq⟩, ⟨_, hq1, he5, _⟩, ⟨_, hq2, he23, _⟩,
          ⟨_, hq3, he29_le, he29_eq⟩, ⟨_, hq4, he43, _⟩, _⟩ := hxs
  subst hq0; subst hq1; subst hq2; subst hq3; subst hq4
  have he3 : e3 = 2 := (he3_eq trivial).symm
  have he29 : e29 = 2 := (he29_eq trivial).symm
  subst he3; subst he29
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨s, hs⟩, _ | _⟩⟩⟩⟩
  all_goals simp at hlen
  dsimp only [List.foldr] at hys
  obtain ⟨hp1_lo, _, P1, oP1, he1, hp2_lo, _, P2, oP2, he2, hp3_lo, _, P3, oP3, he3',
          hs_lo, _, Sp, oS, hhs, _⟩ := hys
  have en : n = 4352175 * (5^(e5-2) * 23^(e23-1) * 43^e43 * p1^e1 * p2^e2 * p3^e3') * s^hs := by
    change ((List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      [(3,2),(5,e5),(23,e23),(29,2),(43,e43),(p1,e1),(p2,e2),(p3,e3'),(s,hs)]).prod) = _
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have h5e : 5^e5 = 25 * 5^(e5-2) := by
      have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
      rw [show 2+(e5-2) = e5 by omega] at this; omega
    have h23e : 23^e23 = 23 * 23^(e23-1) := by
      have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
      rw [show 1+(e23-1) = e23 by omega] at this; omega
    rw [h5e, h23e]; ring
  rw [en] at hlt hw hdef
  have hp1g : 47 ≤ p1 := next_prime_ge 45 47 (by decide) P1 hp1_lo
  have hp2g : 53 ≤ p2 := next_prime_ge 49 53 (by decide) P2 (by omega)
  have hp3g : 59 ≤ p3 := next_prime_ge 55 59 (by decide) P3 (by omega)
  have hsg : 61 ≤ s := next_prime_ge 61 61 (by decide) Sp (by omega)
  set M := 5^(e5-2) * 23^(e23-1) * 43^e43 * p1^e1 * p2^e2 * p3^e3' with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (by positivity)) (by positivity))
      (Nat.pow_pos P1.pos)) (Nat.pow_pos P2.pos)) (Nat.pow_pos P3.pos)
  have hp3_ub : p3 ≤ 162883 := by
    by_contra hc; push Not at hc
    have hMge : 43 * p1 * p2 * p3 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
      have a3 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
      have a4 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
      have a5 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
      calc 43 * p1 * p2 * p3 = 1 * 43 * p1 * p2 * p3 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 43^e43 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have h1 : 4352175 * (43 * p1 * p2 * p3) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have h2 : 4352175 * (43 * 47 * 53 * 162884) * 162886 ≤ 4352175 * (43 * p1 * p2 * p3) * s := by
      have hp3_ge : 162884 ≤ p3 := by omega
      have hs_ge : 162886 ≤ s := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 43 hp1g) hp2g) hp3_ge)) hs_ge
    have h3 : (10:ℕ)^21 ≤ 4352175 * (43 * 47 * 53 * 162884) * 162886 := by norm_num
    omega
  have hMbd : bounded 162883 M := by
    rw [hMdef]
    refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr (by decide) (by norm_num) _
    · exact bound_pwr P1 (by omega) _
    · exact bound_pwr P2 (by omega) _
    · exact bound_pwr P3 hp3_ub _
  have hcopBM : Nat.Coprime (4352175 * M) s := by
    rw [hMdef]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Sp.coprime_iff_not_dvd.mpr (by
        intro h
        have h1 : s ∣ 3^2 * 5^2 * 23 * 29^2 := by simpa using h
        rcases Sp.dvd_mul.mp h1 with h1 | h1
        · rcases Sp.dvd_mul.mp h1 with h1 | h1
          · rcases Sp.dvd_mul.mp h1 with h1 | h1
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 3)).mp (Sp.dvd_of_dvd_pow h1); omega
            · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 5)).mp (Sp.dvd_of_dvd_pow h1); omega
          · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 23)).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq Sp (by decide : Nat.Prime 29)).mp (Sp.dvd_of_dvd_pow h1); omega)).symm
    · have c5 : Nat.Coprime (5^(e5-2)) s := ((Nat.coprime_primes (by decide : Nat.Prime 5) Sp).mpr (by omega)).pow_left _
      have c23 : Nat.Coprime (23^(e23-1)) s := ((Nat.coprime_primes (by decide : Nat.Prime 23) Sp).mpr (by omega)).pow_left _
      have c43 : Nat.Coprime (43^e43) s := ((Nat.coprime_primes (by decide : Nat.Prime 43) Sp).mpr (by omega)).pow_left _
      have cp1 : Nat.Coprime (p1^e1) s := ((Nat.coprime_primes P1 Sp).mpr (by omega)).pow_left _
      have cp2 : Nat.Coprime (p2^e2) s := ((Nat.coprime_primes P2 Sp).mpr (by omega)).pow_left _
      have cp3 : Nat.Coprime (p3^e3') s := ((Nat.coprime_primes P3 Sp).mpr (by omega)).pow_left _
      exact ((((c5.mul_left c23).mul_left c43).mul_left cp1).mul_left cp2).mul_left cp3
  have hoddBM : Odd (4352175 * M) := by
    rw [hMdef]
    exact (by decide : Odd 4352175).mul
      ((((((by decide : Odd 5).pow.mul (by decide : Odd 23).pow).mul (by decide : Odd 43).pow).mul
        oP1.pow).mul oP2.pow).mul oP3.pow)
  have hbig : (s + 2) * 23 ≤ 4072137 * M := by
    by_contra hc; push Not at hc
    have hMge : 43 * 47 * 53 * 59 ≤ M := by
      rw [hMdef]
      have a1 : 1 ≤ 5^(e5-2) * 23^(e23-1) := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
      have a2 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
      have a3 : 47 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
      have a4 : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
      have a5 : 59 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
      calc 43 * 47 * 53 * 59 = 1 * 43 * 47 * 53 * 59 := by ring
        _ ≤ (5^(e5-2) * 23^(e23-1)) * 43^e43 * p1^e1 * p2^e2 * p3^e3' := by gcongr
    have hs1 : 4072137 * (43 * 47 * 53 * 59) < 23 * s + 46 := by
      have := Nat.mul_le_mul_left 4072137 hMge; omega
    have hmin : 4352175 * (43 * 47 * 53 * 59) * s ≤ 4352175 * M * s^hs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) s)
    have hfinal : 4352175 * (43 * 47 * 53 * 59) * 1000000000000 ≤
        4352175 * (43 * 47 * 53 * 59) * s := Nat.mul_le_mul_left _ (by omega)
    have h10 : (10:ℕ)^21 ≤ 4352175 * (43 * 47 * 53 * 59) * 1000000000000 := by norm_num
    omega
  refine concludeTopGen' (B:=4352175) (K:=25) (L:=23) (S:=4072137) (M:=M) (s:=s) (h:=hs)
    Sp hcopBM hhs (by omega) hMpos hoddBM (by norm_num)
    (by rw [sig_B]) (by norm_num) (by norm_num) hbig
    (fun z hz ic => extendChain ic hz (by norm_num) _ ch_B hMbd hMpos)
    start0 sb0_B init0 (by norm_num [start0, wt]) ?_ hw hdef
  intro E hE0 hE1 heq hdefm
  by_cases hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
  · exfalso
    have hprod_eq : 4352175 * M * s^hs =
        3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by
      rw [hMdef]
      have h5e : 5^e5 = 25 * 5^(e5-2) := by
        have : 5^2 * 5^(e5-2) = 5^(2+(e5-2)) := (pow_add 5 2 (e5-2)).symm
        rw [show 2+(e5-2) = e5 by omega] at this; omega
      have h23e : 23^e23 = 23 * 23^(e23-1) := by
        have : 23^1 * 23^(e23-1) = 23^(1+(e23-1)) := (pow_add 23 1 (e23-1)).symm
        rw [show 1+(e23-1) = e23 by omega] at this; omega
      rw [h5e, h23e]; ring
    have hsig_fac : sig (4352175 * M * s^hs) =
        sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs) := by
      rw [hprod_eq]
      have c3 : Nat.Coprime (3^2) (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=5) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=3) (by decide) P3 (by omega))
          (cop_pow_ne (p:=3) (by decide) Sp (by omega))))))))
      have c5 : Nat.Coprime (5^e5) (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=23) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=5) (by decide) P3 (by omega))
          (cop_pow_ne (p:=5) (by decide) Sp (by omega)))))))
      have c23 : Nat.Coprime (23^e23) (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=29) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=23) (by decide) P3 (by omega))
          (cop_pow_ne (p:=23) (by decide) Sp (by omega))))))
      have c29 : Nat.Coprime (29^2) (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs)))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=29) (q:=43) (by decide) (by decide) (by decide))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=29) (by decide) P3 (by omega))
          (cop_pow_ne (p:=29) (by decide) Sp (by omega)))))
      have c43 : Nat.Coprime (43^e43) (p1^e1 * (p2^e2 * (p3^e3' * s^hs))) :=
        Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P1 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne (p:=43) (by decide) P3 (by omega))
          (cop_pow_ne (p:=43) (by decide) Sp (by omega))))
      have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3^e3' * s^hs)) :=
        Nat.Coprime.mul_right (cop_pow_ne P1 P2 (by omega))
        (Nat.Coprime.mul_right (cop_pow_ne P1 P3 (by omega))
          (cop_pow_ne P1 Sp (by omega)))
      have cp2 : Nat.Coprime (p2^e2) (p3^e3' * s^hs) :=
        Nat.Coprime.mul_right (cop_pow_ne P2 P3 (by omega))
          (cop_pow_ne P2 Sp (by omega))
      have cp3 : Nat.Coprime (p3^e3') (s^hs) := cop_pow_ne P3 Sp (by omega)
      rw [sig_mul c3, sig_mul c5, sig_mul c23, sig_mul c29, sig_mul c43,
          sig_mul cp1, sig_mul cp2, sig_mul cp3]
      ring
    have even_case : ¬ 2 ∣ sig (4352175 * M * s^hs) → False :=
      close_43_even P1 P2 P3 Sp oP1 oP2 oP3 oS he5 he23 he43 (by omega) (by omega) (by omega) (by omega)
        hp1g hp2g hp3g hsg M hlt hprod_eq hsig_fac
    have mod3_case : (E = 2 ∨ E = 22) → False := by
      intro hE2
      have h3_ndvd : ¬ 3 ∣ sig (4352175 * M * s^hs) := by
        intro h3
        have h3n : 3 ∣ 4352175 * M * s^hs := ⟨1450725 * M * s^hs, by ring⟩
        rcases hE2 with rfl | rfl <;> omega
      have hndvd_each : ∀ a b, a * b = sig (4352175 * M * s^hs) → ¬ 3 ∣ a := by
        intro a b hab h3a; apply h3_ndvd; rw [← hab]; exact dvd_mul_of_dvd_left h3a b
      have he5_m := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 5) (hndvd_each _
        (sig (3^2) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring))).1 (by norm_num)
      have he23_m := (not_dvd_sig_of_mod3 (by decide : Nat.Prime 23) (hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring))).1 (by norm_num)
      have he23_ev : 2 ≤ e23 := by omega
      have h10k_sig : 10000 * sig (4352175 * M * s^hs) < 20001 * (4352175 * M * s^hs) := by
        have hn_ge : 10^15 ≤ 4352175 * M * s^hs := by
          have hge : 4352175 * (43 * 47 * 53 * 59 * 61) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23 ≤ 23^e23 := Nat.le_self_pow (by omega) 23
            have a43 : 43 ≤ 43^e43 := Nat.le_self_pow (by omega) 43
            have ap1 : 47 ≤ p1^e1 := le_trans hp1g (Nat.le_self_pow (by omega) p1)
            have ap2 : 53 ≤ p2^e2 := le_trans hp2g (Nat.le_self_pow (by omega) p2)
            have ap3 : 59 ≤ p3^e3' := le_trans hp3g (Nat.le_self_pow (by omega) p3)
            have as' : 61 ≤ s^hs := le_trans hsg (Nat.le_self_pow (by omega) s)
            calc 4352175 * (43 * 47 * 53 * 59 * 61)
                = 3^2 * (5^2 * (23 * (29^2 * (43 * (47 * (53 * (59 * 61))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          have : (10:ℕ)^15 ≤ 4352175 * (43 * 47 * 53 * 59 * 61) := by norm_num
          omega
        rcases hE2 with rfl | rfl <;> omega
      -- Reusable helper to close any case where bval = 3^2 * 5^k5 * 23^k23 * 29^2 * 43^k43
      have close_eps : ∀ (k5 k23 k43 bval sb lim : ℕ),
          k5 ≤ e5 → k23 ≤ e23 → k43 ≤ e43 →
          bval = 3^2 * 5^k5 * 23^k23 * 29^2 * 43^k43 →
          sb = sig (3^2) * sig (5^k5) * sig (23^k23) * sig (29^2) * sig (43^k43) →
          p1 * p2 * p3 * s < lim →
          10000 * sb < 20001 * bval →
          (20001 * bval - 10000 * sb) ^ 4 * lim ≤ 256 * (10000 * sb) ^ 4 → False := by
        intro k5 k23 k43 bval sb lim hk5 hk23 hk43 hb_eq hsb_eq hP_lt hsb_lt hstep
        have hrat : sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) ≤
            sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s)) := by
          have g5 := sig_pow_ge_mul_k 5 k5 e5 (by decide) hk5
          have g23 := sig_pow_ge_mul_k 23 k23 e23 (by decide) hk23
          have g43 := sig_pow_ge_mul_k 43 k43 e43 (by decide) hk43
          have gp1 := sig_pow_ge_mul p1 e1 P1 he1
          have gp2 := sig_pow_ge_mul p2 e2 P2 he2
          have gp3 := sig_pow_ge_mul p3 e3' P3 he3'
          have gs' := sig_pow_ge_mul s hs Sp hhs
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul g5 g23) g43) gp1) gp2) gp3) gs'
          rw [hsig_fac, hprod_eq, hsb_eq, hb_eq]
          have hLHS := Nat.mul_le_mul_left (sig (3^2) * sig (29^2) * 3^2 * 29^2) hmul
          linarith
        have heps : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) <
            20001 * bval * (p1 * p2 * p3 * s) := by
          have h2 : 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs) <
              20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by
            calc 10000 * sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)
                = 10000 * (sb * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1)) * (4352175 * M * s^hs)) := by ring
              _ ≤ 10000 * (sig (4352175 * M * s^hs) * (bval * (p1 * p2 * p3 * s))) := Nat.mul_le_mul_left _ hrat
              _ = (10000 * sig (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) := by ring
              _ < (20001 * (4352175 * M * s^hs)) * (bval * (p1 * p2 * p3 * s)) :=
                  Nat.mul_lt_mul_of_pos_right h10k_sig
                    (Nat.mul_pos (by rw [hb_eq]; positivity)
                      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P1.pos P2.pos) P3.pos) Sp.pos))
              _ = 20001 * bval * (p1 * p2 * p3 * s) * (4352175 * M * s^hs) := by ring
          exact Nat.lt_of_mul_lt_mul_right h2
        exact no_eps_of_amgm4 P1.pos P2.pos P3.pos Sp.pos hsb_lt
          ((Nat.mul_le_mul_left _ hP_lt.le).trans hstep) heps
      -- Case e43 >= 2
      by_cases h43_2 : 2 ≤ e43
      · have hP_lt : p1 * p2 * p3 * s < 5402924552 := by
          have hge : 185084946225 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
            have a43 : 43^2 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) h43_2
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 185084946225 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^2 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 2 2 2 185084946225 367450587777 5402924552 he5 he23_ev h43_2
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, sig_43_2])
          hP_lt (by norm_num) (by norm_num)
      have he43_1 : e43 = 1 := by omega
      -- Case e5 >= 4
      by_cases h5_4 : 4 ≤ e5
      · have hP_lt : p1 * p2 * p3 * s < 9293030228 := by
          have hge : 107607526875 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^4 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) h5_4
            have a23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) he23_ev
            have a43 : 43^1 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 107607526875 * (p1 * p2 * p3 * s)
                = 3^2 * (5^4 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 4 2 1 107607526875 215174275316 9293030228 h5_4 he23_ev (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_4, sig_23_2, sig_29_2, pow_one, sig_43_1])
          hP_lt (by norm_num) (by norm_num)
      have he5_2 : e5 = 2 := by omega
      -- Case e23 >= 4
      by_cases h23_4 : 4 ≤ e23
      · have hP_lt : p1 * p2 * p3 * s < 439179123 := by
          have hge : 2276975268675 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq]
            have a5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by norm_num) he5
            have a23 : 23^4 ≤ 23^e23 := Nat.pow_le_pow_right (by norm_num) h23_4
            have a43 : 43^1 ≤ 43^e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 2276975268675 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^4 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^e5 * (23^e23 * (29^2 * (43^e43 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
          omega
        exact close_eps 2 4 1 2276975268675 4518479428892 439179123 he5 h23_4 (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_4, sig_29_2, pow_one, sig_43_1])
          hP_lt (by norm_num) (by norm_num)
      have he23_2 : e23 = 2 := by omega
      -- Helper for base 4304301075 = 3^2 * 5^2 * 23^2 * 29^2 * 43
      have hP_lt_base : p1 * p2 * p3 * s < 232325755698 := by
        have hge : 4304301075 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) := by gcongr
        have hlt_b : 4304301075 * (p1 * p2 * p3 * s) < 4304301075 * 232325755698 :=
          lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num))
        exact Nat.lt_of_mul_lt_mul_left hlt_b
      have close_smallP : p1 * p2 * p3 * s < 63024204182 → False := fun h =>
        close_eps 2 2 1 4304301075 8540848316 63024204182 (by omega) (by omega) (by omega)
          (by norm_num) (by rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, pow_one, sig_43_1])
          h (by norm_num) (by norm_num)
      -- Each of p1, p2, p3, s must be ≡ 1 (mod 3) and have exponent 1
      have hmod_ne0 : ∀ q, q.Prime → 47 ≤ q → q % 3 = 1 ∨ q % 3 = 2 := by
        intro q hq hqlo
        have : q % 3 ≠ 0 := by
          intro h0
          have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h3
          omega
        omega
      have hp1_nd3 : ¬ 3 ∣ sig (p1^e1) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p2^e2) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hp2_nd3 : ¬ 3 ∣ sig (p2^e2) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p3^e3') * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hp3_nd3 : ¬ 3 ∣ sig (p3^e3') := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (s^hs)) (by rw [hsig_fac]; ring)
      have hs_nd3 : ¬ 3 ∣ sig (s^hs) := hndvd_each _
        (sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (43^e43) *
          sig (p1^e1) * sig (p2^e2) * sig (p3^e3')) (by rw [hsig_fac]; ring)
      have hm1 : p1 % 3 = 1 := by
        rcases hmod_ne0 p1 P1 hp1g with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P1 hp1_nd3).1 h
          have he2 : 2 ≤ e1 := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : 47 * p1 ≤ p1^e1 := by
              have : p1 * p1 ≤ p1^e1 := by simpa [sq] using Nat.pow_le_pow_right P1.pos he2
              exact (Nat.mul_le_mul_right p1 hp1g).trans this
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * ((47 * p1) * (p2 * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hm2 : p2 % 3 = 1 := by
        rcases hmod_ne0 p2 P2 (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P2 hp2_nd3).1 h
          have he2 : 2 ≤ e2 := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : 47 * p2 ≤ p2^e2 := by
              have : p2 * p2 ≤ p2^e2 := by simpa [sq] using Nat.pow_le_pow_right P2.pos he2
              exact (Nat.mul_le_mul_right p2 (by omega)).trans this
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * ((47 * p2) * (p3 * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hm3 : p3 % 3 = 1 := by
        rcases hmod_ne0 p3 P3 (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 P3 hp3_nd3).1 h
          have he2 : 2 ≤ e3' := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : 47 * p3 ≤ p3^e3' := by
              have : p3 * p3 ≤ p3^e3' := by simpa [sq] using Nat.pow_le_pow_right P3.pos he2
              exact (Nat.mul_le_mul_right p3 (by omega)).trans this
            have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * ((47 * p3) * s))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hms : s % 3 = 1 := by
        rcases hmod_ne0 s Sp (by omega) with h | h
        · exact h
        · exfalso
          have he := (not_dvd_sig_of_mod3 Sp hs_nd3).1 h
          have he2 : 2 ≤ hs := by omega
          apply close_smallP
          have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
            rw [hprod_eq, he5_2, he23_2, he43_1]
            have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
            have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
            have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
            have as' : 47 * s ≤ s^hs := by
              have : s * s ≤ s^hs := by simpa [sq] using Nat.pow_le_pow_right Sp.pos he2
              exact (Nat.mul_le_mul_right s (by omega)).trans this
            calc 4304301075 * 47 * (p1 * p2 * p3 * s)
                = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * (47 * s)))))))) := by ring
              _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he1_1 : e1 = 1 := by
        by_contra hc
        have he2 : 2 ≤ e1 := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : 47 * p1 ≤ p1^e1 := by
            have : p1 * p1 ≤ p1^e1 := by simpa [sq] using Nat.pow_le_pow_right P1.pos he2
            exact (Nat.mul_le_mul_right p1 hp1g).trans this
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * ((47 * p1) * (p2 * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he2_1 : e2 = 1 := by
        by_contra hc
        have he2 : 2 ≤ e2 := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : 47 * p2 ≤ p2^e2 := by
            have : p2 * p2 ≤ p2^e2 := by simpa [sq] using Nat.pow_le_pow_right P2.pos he2
            exact (Nat.mul_le_mul_right p2 (by omega)).trans this
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * ((47 * p2) * (p3 * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have he3_1 : e3' = 1 := by
        by_contra hc
        have he2 : 2 ≤ e3' := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : 47 * p3 ≤ p3^e3' := by
            have : p3 * p3 ≤ p3^e3' := by simpa [sq] using Nat.pow_le_pow_right P3.pos he2
            exact (Nat.mul_le_mul_right p3 (by omega)).trans this
          have as' : s ≤ s^hs := Nat.le_self_pow (by omega) s
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * ((47 * p3) * s))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      have hhs_1 : hs = 1 := by
        by_contra hc
        have he2 : 2 ≤ hs := by omega
        apply close_smallP
        have hge : 4304301075 * 47 * (p1 * p2 * p3 * s) ≤ 4352175 * M * s^hs := by
          rw [hprod_eq, he5_2, he23_2, he43_1]
          have ap1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
          have ap2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
          have ap3 : p3 ≤ p3^e3' := Nat.le_self_pow (by omega) p3
          have as' : 47 * s ≤ s^hs := by
            have : s * s ≤ s^hs := by simpa [sq] using Nat.pow_le_pow_right Sp.pos he2
            exact (Nat.mul_le_mul_right s (by omega)).trans this
          calc 4304301075 * 47 * (p1 * p2 * p3 * s)
              = 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1 * (p2 * (p3 * (47 * s)))))))) := by ring
            _ ≤ 3^2 * (5^2 * (23^2 * (29^2 * (43^1 * (p1^e1 * (p2^e2 * (p3^e3' * s^hs))))))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap1 (Nat.mul_le_mul ap2 (Nat.mul_le_mul ap3 as')))))))
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge (lt_of_lt_of_le hlt (by norm_num)))
      -- Now all exponents are exact: e5=2, e23=2, e43=1, e1=e2=e3'=hs=1!
      have hsig_exact : sig (4352175 * M * s^hs) = 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) := by
        rw [hsig_fac, he5_2, he23_2, he43_1, he1_1, he2_1, he3_1, hhs_1]
        rw [sig_3_2, sig_5_2, sig_23_2, sig_29_2, pow_one, sig_43_1,
            pow_one, sig_prime P1, pow_one, sig_prime P2, pow_one, sig_prime P3, pow_one, sig_prime Sp]
        ring
      have hn_exact : 4352175 * M * s^hs = 4304301075 * p1 * p2 * p3 * s := by
        rw [hprod_eq, he5_2, he23_2, he43_1, he1_1, he2_1, he3_1, hhs_1]; ring
      have hdef_m : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * 4304301075 * p1 * p2 * p3 := by
        have hm_eq : 4352175 * M = 4304301075 * p1 * p2 * p3 := by
          have : 4352175 * M * s = 4304301075 * p1 * p2 * p3 * s := by
            simpa [hhs_1] using hn_exact
          exact Nat.eq_of_mul_eq_mul_right Sp.pos this
        have hsm_eq : sig (4352175 * M) = 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
          have : sig (4352175 * M * s) = sig (4352175 * M) * sig s := sig_mul hcopBM
          rw [hhs_1, pow_one] at hsig_exact
          rw [sig_prime Sp, add_comm 1 s] at this
          have := this.symm.trans hsig_exact
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) this
        rw [← hsm_eq]
        exact hdefm.trans_eq (by rw [hm_eq]; ring)
      have hp1_lo' : 127 ≤ p1 := by
        by_contra hc; push Not at hc
        have h1 : 2 * 4304301075 * p1 ≤ 8540848316 * (p1 + 1) := by omega
        have h2 : 2 * 4304301075 * p1 * p2 * p3 ≤ 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_succ p2)) (Nat.le_succ p3)
        exact not_lt_of_ge h2 hdef_m
      have h12' : p1 < p2 := by linarith only [hp2_lo]
      have h23' : p2 < p3 := by linarith only [hp3_lo]
      have h3s' : p3 < s := by linarith only [hs_lo]
      have hlo' : 2 * 4304301075 * p1 * p2 * p3 * s <
          8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) := by
        have heq' := heq
        rw [hsig_exact, hn_exact] at heq'
        rcases hE2 with rfl | rfl <;> linarith only [heq']
      have hp1_hi' : p1 ≤ 505 :=
        hp1_hi_bound P1.pos P2.pos P3.pos Sp.pos h12' h23' h3s' hlo'
      have hup' : 8540848316 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (s + 1) ≤
          2 * 4304301075 * p1 * p2 * p3 * s + 22 := by
        have heq' := heq
        rw [hsig_exact, hn_exact] at heq'
        rcases hE2 with rfl | rfl <;> linarith only [heq']
      exact no_43_e1_small P1 P2 P3 hm1 hm2 hm3 h12' h23' h3s'
        hp1_lo' hp1_hi' hP_lt_base hdef_m hup' hlo'
    rcases hE with rfl | rfl | rfl | rfl
    · exact mod3_case (Or.inl rfl)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod] at h2)
    · exact even_case (by rintro ⟨k, hk⟩; have h2 := congrArg (· % 2) (heq.trans hk); simp [Nat.add_mod] at h2)
    · exact mod3_case (Or.inr rfl)
  · exact small_hits0 E hE0 hE1 hE

theorem prove_H2 : (
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(41,1,false)] 43 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(43,1,false)] 45 4 (10^21)) :=
  ⟨close_41, close_43⟩
end ProveH2

namespace ProveH3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen/srchG framework for 3^2 * 5^a * 23^b * 29^2 * p3^c * 4 primes (depth-15 R3.H2.R1.H1.R1.H4.R1.H3).
-- Both branches (p3=47, next=49 and p3=61, next=63) share start0={1,3,5,9,15,23,25}, L=23, K=25.
-- concludeTopGen applies directly (no concludeTopD needed) since (s+2)*23 <= S*M holds for all M >= minR3.
-- Missing E in [1,22] are {2,7,11,22}: E in {7,11} die by parity (min_n >= 3.6e25 > 10^21); E in {2,22} die via split srchG decide +kernel lemmas.

open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private def testChainStep (B K L : ℕ) : ℕ → ℕ → List ℕ → Option (ℕ × ℕ)
  | p,u,[] => some (p, u)
  | p,u,d::ds => if decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u))
      then testChainStep B K L d (u+d) ds
      else none

private lemma testChain_append {B K L S p u p' u' : ℕ} {xs ys : List ℕ}
    (hx : testChainStep B K L p u xs = some (p', u')) :
    testChain B K L S p u (xs ++ ys) = testChain B K L S p' u' ys := by
  induction xs generalizing p u with
  | nil =>
    simp only [testChainStep, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx; rfl
  | cons d ds ih =>
    simp only [testChainStep] at hx
    split_ifs at hx with h
    · simp only [List.cons_append, testChain, h, Bool.true_and]
      exact ih hx

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

private lemma concludeTopGen {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 55 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 56*L ≤ 54*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      sig (B*M) < 2*(B*M) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := getFull z (wi.trans (maxz b hmc)) closed
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  have dm_def : sig (B*M) < 2*(B*M) := by
    have := defi (B*M) (mem_pd ⟨s^h, by rw [hn]⟩ mn)
    unfold Nat.Deficient at this
    have := sig_eq (B*M)
    omega
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have Ebound : E1 + s ≤ sig (B*M) := by
    have t1 := Nat.mul_le_mul_left s sign'
    have t2 : s*(2*n') = 2*n := by rw [nn]; ring
    rw [mul_add, mul_one, t2] at t1
    omega
  change sig (B*M) = P + B*M at hsm
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm dm_def
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    push Not at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have m_le : B*M + 56*L ≤ 54*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (56*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 56*L)*M = B*M + 56*L*M := by ring
          have : 54*S*M = 54*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 55*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨w1,hw1,ew1⟩ := bandP x xL (by rw [wP]; exact xP)
    obtain ⟨w2,hw2,ew2⟩ := bandP y yL (by rw [wP]; exact y_up)
    have sub1 : w1 ⊆ n.properDivisors := hw1.trans pd_m_sub
    have sub2 : w2.image (·*s) ⊆ n.properDivisors := by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨d1,d2⟩ := Nat.mem_properDivisors.mp (hw2 hd)
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [nn]
        have hd' : d ∣ n' := dvd_trans d1 ⟨s^h', by rw [hn']⟩
        exact Nat.mul_dvd_mul hd' (dvd_refl s)
      · have : d < n' := lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right _ (by positivity))
        rw [nn]; exact Nat.mul_lt_mul_of_pos_right this spos
    have disj : Disjoint w1 (w2.image (·*s)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha2
      have hdm : d*s ∣ B*M := (Nat.mem_properDivisors.mp (hw1 ha1)).1
      have hsm : s ∣ B*M := dvd_trans (dvd_mul_left s d) hdm
      exact sP.not_dvd_one (cop.symm.dvd_of_dvd_mul_left (by simpa using hsm))
    have wt2 : wt (w2.image (·*s)) = s * wt w2 := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right spos h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    refine ⟨w1 ∪ w2.image (·*s), Finset.union_subset sub1 sub2, ?_⟩
    rw [show wt (w1 ∪ w2.image (·*s)) = wt w1 + wt (w2.image (·*s)) from Finset.sum_union disj,
      wt2, ew1, ew2]
    omega
  obtain ⟨w,hw',ew⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at ew
  omega

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q-1)*geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    have hq1 : q = (q-1) + 1 := by omega
    calc (q-1)*geo q (e+1) + 1 = (q-1)*(geo q e * q + 1) + 1 := rfl
      _ = q * ((q-1)*geo q e + 1) := by
          have : (q-1)*(geo q e * q + 1) + 1 = q * ((q-1)*geo q e) + q := by nlinarith
          linarith
      _ = q * q^(e+1) := by rw [ih]
      _ = q^(e+2) := by rw [← pow_succ']

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    simp only [geo, pow_succ]
    have := Nat.mul_le_mul_right q (pow_le_geo q e)
    omega

private lemma sig_pow_geo {s : ℕ} (hs : s.Prime) : ∀ e, sig (s^e) = geo s e
  | 0 => by simp [sig, geo]
  | e+1 => by
    rw [sig_pow_succ hs, sig_pow_geo hs e, geo]
    ring

private lemma nearPerfect {m s h : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (ab : 2*(m*s^h) < sig (m*s^h)) : 2*m*(s-1) < s * sig m := by
  have s2 : 2 ≤ s := sP.two_le
  have copp : Nat.Coprime m (s^h) := Nat.Coprime.pow_right _ cop
  rw [sig_mul copp, sig_pow_geo sP] at ab
  have g := geo_mul s (by omega) h
  rw [pow_succ] at g
  set A := geo s h
  set T := s^h
  set sm := sig m
  have k1 : 2*(m*T)*(s-1) < sm*A*(s-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
  have k2 : sm*A*(s-1) ≤ sm*(s*T) := by
    have : A*(s-1) ≤ s*T := by nlinarith
    have := Nat.mul_le_mul_left sm this
    linarith
  have k3 : 2*(m*T)*(s-1) < sm*(s*T) := lt_of_lt_of_le k1 k2
  have hTpos : 0 < T := by rw [show T = s^h from rfl]; positivity
  have k4 : (2*m*(s-1))*T < (s*sm)*T := by linarith
  exact Nat.lt_of_mul_lt_mul_right k4

private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true
  else let D := 2*m - sm
    if 2*m ≤ p*D then true
    else
      (decide (sm ≤ E) || (sm - E) % D != 0 || decide ((sm - E)/D < p) || decide (Bd ≤ m * ((sm-E)/D))) &&
      let r := sm / D
      (decide (r + 1 < p) || decide (Bd ≤ m*(r+1)*(r+1)) || decide (sm ≤ E) || (sm - E) % (r+1) != 0 || decide ((((sm-E)/(r+1)) + E) % (r+1) != 0))

private lemma chkE_sound {Bd m sm p s h E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hp : p ≤ s) (hh : 0 < h)
    (top : m * s^h < Bd) (eq : 2*(m*s^h) + E = sm * sig (s^h)) (hsc : sig m = sm)
    (hdef : sm < 2*m) (hdefn : sig (m*s^(h-1)) < 2*(m*s^(h-1))) (Epos : 0 < E)
    (chk : chkE Bd m sm p E = true) : False := by
  have ab : 2*(m*s^h) < sig (m*s^h) := by
    rw [sig_mul (Nat.Coprime.pow_right _ cop), hsc]; omega
  have np := nearPerfect sP cop ab
  rw [hsc] at np
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdefn
  rw [sig_pow_succ sP] at eq
  rw [sig_mul (Nat.Coprime.pow_right _ cop), hsc] at hdefn
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eq top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  simp only [Nat.add_sub_cancel] at np
  have key : sm = E + (r+1)*Dn := by
    have e1 : sm * (1 + (r+1)*A) = sm + (r+1)*(sm*A) := by ring
    have e2 : 2*(m*((r+1)*T)) = (r+1)*(2*(m*T)) := by ring
    have e3 : (r+1)*(2*(m*T)) = (r+1)*(sm*A) + (r+1)*Dn := by rw [hDn]; ring
    omega
  have e4 : 2*m*r = sm*r + D*r := by rw [hD]; ring
  have rD : D*r < sm := by
    have : sm*r + D*r < (r+1)*sm := by rw [← e4]; exact np
    have e5 : (r+1)*sm = sm*r + sm := by ring
    omega
  unfold chkE at chk
  rw [if_neg (by omega)] at chk
  have hD' : 2*m - sm = D := by omega
  rw [hD'] at chk
  have pD : p*D < 2*m := by
    have : p*D ≤ (r+1)*D := Nat.mul_le_mul_right D (by omega)
    have e6 : (r+1)*D = D*r + D := by ring
    omega
  rw [if_neg (by omega)] at chk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨c1, c2⟩ := chk
  have s30 : sm - E = (r+1)*Dn := by omega
  have rDn : 0 < (r+1)*Dn := Nat.mul_pos (by omega) Dnpos
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · have : sm = E + (r+1)*D := by rw [← DnD]; exact key
      have : 0 < (r+1)*D := Nat.mul_pos (by omega) Dpos
      omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      have htop' : m * (r + 1) < Bd := by simpa [T1] using top
      exact absurd (lt_of_lt_of_le htop' c) (lt_irrefl _)
  · obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
    have T'pos : 0 < T' := by rw [hT']; positivity
    have hA3 : A = A' + (r+1)*T' := by
      rw [hA2]
      have : (r+1)*A' = r*A' + A' := by ring
      have : T'*(r+1) = (r+1)*T' := by ring
      omega
    have lower : sm < (r+1)*D := by
      have e7 : 2*(m*T) = (sm + D)*((r+1)*T') := by rw [hTT, ← hD]; ring
      have e8 : (sm + D)*((r+1)*T') = sm*((r+1)*T') + D*(r+1)*T' := by ring
      have e9 : sm*A = sm*A' + sm*((r+1)*T') := by rw [hA3]; ring
      have e10 : sm*T' ≤ sm*A' := Nat.mul_le_mul_left _ A'ge
      have e11 : sm*T' < ((r+1)*D)*T' := by
        have : D*(r+1)*T' = ((r+1)*D)*T' := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right e11
    have sdiv : sm / D = r := by
      apply Nat.div_eq_of_lt_le
      · have : r*D = D*r := by ring
        omega
      · omega
    rw [sdiv] at c2
    have s30' : (sm - E) / (r+1) = Dn := by rw [s30, Nat.mul_div_cancel_left _ (by omega)]
    rcases c2 with ((((c | c) | c) | c) | c)
    · have := c; omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      exact absurd (lt_of_le_of_lt this top) (Nat.not_lt_of_le c)
    · have : sm = E + (r+1)*Dn := key; omega
    · apply c; rw [s30]; simp
    · apply c
      rw [s30']
      have e12 : 2*(m*T) = sm*A + Dn := hDn
      rw [hTT, hA2, key] at e12
      have e13 : Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (r+1)*(2*m*T') := by
        rw [show Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (E + (r+1)*Dn)*(1 + (r+1)*A') + Dn by ring,
          ← e12]
        ring
      have e14 : (Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A')) % (r+1) = 0 := by
        rw [e13]; simp
      rwa [Nat.add_mul_mod_self_left] at e14

private def eLoop (T W q F S : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, qk, sq => if W*qk < T then k (F*qk) (S*sq) && eLoop T W q F S k f (qk*q) (sq*q+1) else true

private lemma eLoop_sound {T W q F S : ℕ} {k : ℕ → ℕ → Bool} (hq : 1 ≤ q) :
    ∀ f e, eLoop T W q F S k f (q^e) (geo q e) = true →
      ∀ j, W*q^(e+j) < T → k (F*q^(e+j)) (S*geo q (e+j)) = true := by
  intro f
  induction f with
  | zero => intro e h; simp [eLoop] at h
  | succ f ih =>
    intro e h j hj
    simp only [eLoop] at h
    by_cases hb : W*q^e < T
    · rw [if_pos hb] at h
      simp only [Bool.and_eq_true] at h
      rcases j with _ | j
      · simpa using h.1
      · have h2 : eLoop T W q F S k f (q^(e+1)) (geo q (e+1)) = true := by
          rw [pow_succ]; exact h.2
        have := ih (e+1) h2 j (by rw [show e+1+j = e+(j+1) by omega]; exact hj)
        rwa [show e+1+j = e+(j+1) by omega] at this
    · exfalso; apply hb
      have : q^e ≤ q^(e+j) := Nat.pow_le_pow_right hq (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W this) hj

private def start0 : Finset ℕ := {25,23,15,9,5,3,1}
private lemma init0 : band start0 23 := by
  intro i lo hi
  change i+23 ≤ 81 at hi
  have u : i ≤ 58 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{1,3,5,15},by decide,by decide⟩
  · exact ⟨{1,9,15},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{3,9,15},by decide,by decide⟩
  · exact ⟨{1,3,9,15},by decide,by decide⟩
  · exact ⟨{5,9,15},by decide,by decide⟩
  · exact ⟨{1,5,9,15},by decide,by decide⟩
  · exact ⟨{3,5,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15},by decide,by decide⟩
  · exact ⟨{1,3,5,25},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{5,9,23},by decide,by decide⟩
  · exact ⟨{1,5,9,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,23},by decide,by decide⟩
  · exact ⟨{1,3,15,23},by decide,by decide⟩
  · exact ⟨{5,15,23},by decide,by decide⟩
  · exact ⟨{1,5,15,23},by decide,by decide⟩
  · exact ⟨{5,15,25},by decide,by decide⟩
  · exact ⟨{3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,23},by decide,by decide⟩
  · exact ⟨{1,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,15,25},by decide,by decide⟩
  · exact ⟨{3,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,5,9,15,23},by decide,by decide⟩
  · exact ⟨{5,9,15,25},by decide,by decide⟩
  · exact ⟨{3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,23},by decide,by decide⟩
  · exact ⟨{3,5,9,15,25},by decide,by decide⟩
  · exact ⟨{1,3,5,9,15,25},by decide,by decide⟩

private lemma small_hits0 (E : ℕ) (h0 : 0 < E) (h1 : E < 23)
    (hE : ¬ (E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)) : hits start0 E := by
  interval_cases E
  · exact ⟨{1},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,5},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exfalso; exact hE (by simp)
  · exact ⟨{3,9},by decide,by decide⟩
  · exact ⟨{1,3,9},by decide,by decide⟩
  · exact ⟨{5,9},by decide,by decide⟩
  · exact ⟨{1,5,9},by decide,by decide⟩
  · exact ⟨{1,15},by decide,by decide⟩
  · exact ⟨{3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,5,9},by decide,by decide⟩
  · exact ⟨{1,3,15},by decide,by decide⟩
  · exact ⟨{5,15},by decide,by decide⟩
  · exact ⟨{1,5,15},by decide,by decide⟩
  · exfalso; exact hE (by simp)

private def okm (p3 x : ℕ) : Bool :=
  x % 3 != 0 && x % 5 != 0 && x % 23 != 0 && x % 29 != 0 && x % p3 != 0

private lemma okm_true {p3 x N E sR : ℕ}
    (d3 : 3 ∣ N) (d5 : 5 ∣ N) (d23 : 23 ∣ N) (d29 : 29 ∣ N) (dp3 : p3 ∣ N)
    (hp3 : p3 = 47 ∨ p3 = 61)
    (eq : x * sR = 2*N + E) (hE : E = 2 ∨ E = 22) : okm p3 x = true := by
  have nd_of : ∀ {q : ℕ}, q ∣ N → ¬ q ∣ E → x % q ≠ 0 := fun hd hnd h =>
    hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp (eq ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) sR))
  have nd3 : x % 3 ≠ 0 := nd_of d3 (by rcases hE with rfl | rfl <;> decide)
  have nd5 : x % 5 ≠ 0 := nd_of d5 (by rcases hE with rfl | rfl <;> decide)
  have nd23 : x % 23 ≠ 0 := nd_of d23 (by rcases hE with rfl | rfl <;> decide)
  have nd29 : x % 29 ≠ 0 := nd_of d29 (by rcases hE with rfl | rfl <;> decide)
  have ndp3 : x % p3 ≠ 0 := nd_of dp3 (by rcases hp3 with rfl | rfl <;> rcases hE with rfl | rfl <;> decide)
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨nd3, nd5⟩, nd23⟩, nd29⟩, ndp3⟩

private def PL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) :
    Nat.gcd p 102481630431415235 = 1 := by
  have hd : PL.prod = 102481630431415235 := by decide
  rw [← hd]
  have h1 : ∀ q ∈ PL, q.Prime := by decide
  have h2 : ∀ q ∈ PL, q < p := fun q hq => lt_of_le_of_lt (by
    have : ∀ x ∈ PL, x ≤ 47 := by decide
    exact this q hq) (by omega)
  suffices ∀ (L : List ℕ), (∀ q ∈ L, q.Prime ∧ q < p) → Nat.gcd p L.prod = 1 from
    this PL (fun q hq => ⟨h1 q hq, h2 q hq⟩)
  intro L
  induction L with
  | nil => intro _; simp
  | cons q qs ih =>
    intro hq
    simp only [List.prod_cons]
    have c1 : Nat.Coprime p q := (Nat.coprime_primes hp (hq q (by simp)).1).mpr (by have := (hq q (by simp)).2; omega)
    have c2 : Nat.Coprime p qs.prod := ih (fun x hx => hq x (by simp [hx]))
    exact c1.mul_right c2

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h; have := sig_eq d; omega

private lemma dvd_sig_of_odd_exp {p e : ℕ} (hp : p.Prime) (hodd_p : Odd p) (hodd_e : Odd e) :
    2 ∣ sig (p^e) := by
  rw [sig_pow_geo hp]
  have hmod : ∀ k, geo p k % 2 = (k + 1) % 2 := by
    intro k
    induction k with
    | zero => simp [geo]
    | succ k ih =>
      simp only [geo]
      rcases hodd_p with ⟨m, rfl⟩
      have h1 : (geo (2*m+1) k * (2*m+1) + 1) % 2 = ((geo (2*m+1) k % 2) * ((2*m+1) % 2) + 1) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod]; simp
      rw [h1, ih]
      have : (2*m+1) % 2 = 1 := by omega
      rw [this, mul_one]
      omega
  rcases hodd_e with ⟨k, rfl⟩
  exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; omega)

private def Rest : ℕ → ℕ → ℕ → Prop
  | 0, p0, R => ∃ s h, s.Prime ∧ p0 ≤ s ∧ 0 < h ∧ R = s^h
  | j+1, p0, R => ∃ p e R', p.Prime ∧ p0 ≤ p ∧ 0 < e ∧ Rest j (p+2) R' ∧ R = p^e * R'

private lemma rest_zero {s h p0 : ℕ} (sP : s.Prime) (hs : p0 ≤ s) (hh : 0 < h) :
    Rest 0 p0 (s^h) := by
  simp only [Rest]; exact ⟨s, h, sP, hs, hh, rfl⟩

private lemma rest_succ {j p0 p e R' : ℕ} (pP : p.Prime) (hp : p0 ≤ p) (he : 0 < e)
    (hR : Rest j (p+2) R') : Rest (j+1) p0 (p^e*R') := by
  simp only [Rest]; exact ⟨p, e, R', pP, hp, he, hR, rfl⟩

private lemma rest_ndvd : ∀ j p0 R, Rest j p0 R → ∀ q, q.Prime → q < p0 → ¬ q ∣ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, _, rfl⟩ := h
    have := (Nat.prime_dvd_prime_iff_eq qP sP).mp (qP.dvd_of_dvd_pow hd)
    omega
  | succ j ih =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    rcases (Nat.Prime.dvd_mul qP).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq qP pP).mp (qP.dvd_of_dvd_pow h1); omega
    · exact ih (p+2) R' hR' q qP (by omega) h1

private lemma rest_ge : ∀ j p0 R, Rest j p0 R → p0^(j+1) ≤ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := h
    have : s ≤ s^h := Nat.le_self_pow (by omega) s
    simpa using hs.trans this
  | succ j ih =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := h
    have a1 := ih (p+2) R' hR'
    have a2 : p0^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
    have a3 : p ≤ p^e := Nat.le_self_pow (by omega) p
    rw [pow_succ']
    exact Nat.mul_le_mul (hp.trans a3) (a2.trans a1)

private lemma pp_bound {p x : ℕ} (pP : p.Prime) (hx : 2 ≤ x) (hxp : x ≤ p) (e : ℕ) :
    sig (p^e) * (x-1) ≤ x * p^e := by
  rw [sig_pow_geo pP]
  have gm := geo_mul p (by omega) e
  rw [pow_succ] at gm
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p-1, by have := pP.two_le; omega⟩
  simp only [Nat.add_sub_cancel] at gm ⊢
  set G := geo (r+1) e
  set u := (r+1)^e
  have hyr : y ≤ r := by omega
  have h1 : G*y*(r+1) ≤ (G*r)*(y+1) := by
    have := Nat.mul_le_mul_left G hyr
    nlinarith
  have e1 : (G*r)*(y+1) + (y+1) = ((y+1)*u)*(r+1) := by
    calc (G*r)*(y+1) + (y+1) = (r*G+1)*(y+1) := by ring
      _ = (u*(r+1))*(y+1) := by rw [gm]
      _ = ((y+1)*u)*(r+1) := by ring
  have h3 : G*y*(r+1) < ((y+1)*u)*(r+1) := by omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private lemma rest_sig : ∀ j p0 R, Rest j p0 R → ∀ x, 2 ≤ x → x ≤ p0 →
    sig R * (x-1)^(j+1) ≤ x^(j+1) * R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨s, k, sP, hs, _, rfl⟩ := h
    simpa using pp_bound sP hx (by omega) k
  | succ j ih =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    have cop : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cop]
    have a1 := pp_bound pP hx (by omega) e
    have a2 := ih (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^(j+1+1)
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
      _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
      _ = x^(j+1+1) * (p^e * R') := by ring

private def pL (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm p3 sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j p3 k cap f (p+6)

private def Concl (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm p3 (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j p3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j p3 k p

private lemma pL_sound {Bd c sc j p3 cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j p3 k cap f y = true → 49 ≤ y → Cover Bd c sc j p3 k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold Concl
    simp only [pL] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨hc, hr⟩ := h
      by_cases hpy : p = y
      · subst hpy
        rcases hc with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (eLoop_sound (by omega : 1 ≤ p) 80 1 h1))
      · have hres := ih (y+6) hr (by omega) p (by omega) hpc (by omega)
        unfold Concl at hres
        rcases hres with ⟨x, hx1, hx2, hx3⟩ | hres
        · exact Or.inl ⟨x, hx1, hx2, hx3⟩
        · exact Or.inr hres

private lemma use_concl {Bd c sc j p3 p e R' E : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (pP : p.Prime) (hp49 : 49 ≤ p) (he : 0 < e) (hR' : Rest j (p+2) R')
    (d3 : 3 ∣ c) (d5 : 5 ∣ c) (d23 : 23 ∣ c) (d29 : 29 ∣ c) (dp3 : p3 ∣ c)
    (hp3 : p3 = 47 ∨ p3 = 61)
    (top : c * (p^e * R') < Bd)
    (eq : sc * sig (p^e * R') = 2*(c * (p^e * R')) + E)
    (hE : E = 2 ∨ E = 22)
    (hconcl : Concl Bd c sc j p3 k p)
    (hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e * R'))
    (hk : ∀ c' sc', c' = c * p^e → sc' = sc * geo p e → k c' sc' (p+2) = true →
      c' * R' < Bd → sc' * sig R' = 2*(c' * R') + E → False) : False := by
  unfold Concl at hconcl
  rcases hconcl with ⟨x, hx1, hx2, hx3⟩ | hg | heL
  · rcases hx3 with hab | hbd
    · have hrs := hR_sig x (by omega) hx2
      have h1 : sc * sig (p^e * R') * (x-1)^(j+2) ≤ sc * x^(j+2) * (p^e * R') := by
        calc sc * sig (p^e * R') * (x-1)^(j+2)
            = sc * (sig (p^e * R') * (x-1)^(j+2)) := by ring
          _ ≤ sc * (x^(j+2) * (p^e * R')) := Nat.mul_le_mul_left sc hrs
          _ = sc * x^(j+2) * (p^e * R') := by ring
      have h2 : sc * x^(j+2) * (p^e * R') ≤ 2*c * (x-1)^(j+2) * (p^e * R') :=
        Nat.mul_le_mul_right _ hab
      have h3 : (2*(c * (p^e * R')) + E) * (x-1)^(j+2) ≤ 2*(c * (p^e * R')) * (x-1)^(j+2) := by
        rw [← eq]; linarith
      have h4 : 0 < (x-1)^(j+2) := pow_pos (by omega) _
      have : E * (x-1)^(j+2) = 0 := by nlinarith
      have hEpos : 0 < E := by rcases hE with rfl | rfl <;> omega
      exact absurd this (Nat.ne_of_gt (Nat.mul_pos hEpos h4))
    · have hge := rest_ge j (p+2) R' hR'
      have hx_le : x^(j+2) ≤ p^e * R' := by
        rw [pow_succ']
        have a1 : x ≤ p^e := le_trans hx2 (Nat.le_self_pow (by omega) p)
        have a2 : x^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
        exact Nat.mul_le_mul a1 (a2.trans hge)
      have : c * x^(j+2) ≤ c * (p^e * R') := Nat.mul_le_mul_left c hx_le
      omega
  · exact hg (cop_PRM pP hp49)
  · obtain ⟨i, hi⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    subst hi
    have hRge : (p+2)^(j+1) ≤ R' := rest_ge j (p+2) R' hR'
    have hlt : c * (p+2)^(j+1) * p^(1+i) < Bd := by
      have : c * (p+2)^(j+1) * p^(1+i) ≤ c * (p^(1+i) * R') := by
        calc c * (p+2)^(j+1) * p^(1+i) = c * (p^(1+i) * (p+2)^(j+1)) := by ring
          _ ≤ c * (p^(1+i) * R') := Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ hRge)
      omega
    have hh := heL i hlt
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hh
    have hcop_pe : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have hsig_split : sc * sig (p^(1+i) * R') = (sc * geo p (1+i)) * sig R' := by
      rw [sig_mul hcop_pe, sig_pow_geo pP]; ring
    have heq' : (sc * geo p (1+i)) * sig R' = 2*(c * (p^(1+i) * R')) + E := by
      rw [← hsig_split]; exact eq
    have hokm : okm p3 (sc * geo p (1+i)) = true :=
      okm_true (dvd_mul_right _ _ |> dvd_trans d3)
        (dvd_mul_right _ _ |> dvd_trans d5)
        (dvd_mul_right _ _ |> dvd_trans d23)
        (dvd_mul_right _ _ |> dvd_trans d29)
        (dvd_mul_right _ _ |> dvd_trans dp3)
        hp3 heq' hE
    rcases hh with hbad | hgood
    · rw [hokm] at hbad; cases hbad
    · exact hk (c * p^(1+i)) (sc * geo p (1+i)) rfl rfl hgood
        (by rw [mul_assoc]; exact top)
        (by calc sc * geo p (1+i) * sig R' = 2 * (c * (p^(1+i) * R')) + E := heq'
              _ = 2 * (c * p^(1+i) * R') + E := by ring)

private def st (r p0 c sc : ℕ) : ℕ :=
  let m := max p0 (sc / (2*c - sc) + 1)
  m + (r + 6 - m % 6) % 6

private def srchG (Bd p3 E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c, sc, p0 => decide (2*c ≤ sc) || chkE Bd c sc p0 E
  | j+1, c, sc, p0 => decide (2*c ≤ sc) ||
      (pL Bd c sc j p3 (srchG Bd p3 E j) Bd 5000 (st 1 p0 c sc) &&
       pL Bd c sc j p3 (srchG Bd p3 E j) Bd 5000 (st 5 p0 c sc))

private lemma mod6_of_prime {p : ℕ} (pP : p.Prime) (hp : 49 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pP).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private lemma st_ge (r p0 c sc : ℕ) (h1 : 49 ≤ p0) : 49 ≤ st r p0 c sc ∧ p0 ≤ st r p0 c sc := by
  unfold st; dsimp only; omega

private lemma st_mod (r p0 c sc : ℕ) (hr : r = 1 ∨ r = 5) : st r p0 c sc % 6 = r := by
  unfold st; dsimp only; rcases hr with rfl | rfl <;> omega

private lemma geo_ge_succ (p : ℕ) : ∀ e, 0 < e → p^e + p^(e-1) ≤ geo p e
  | 0, h => by omega
  | 1, _ => by simp [geo]
  | e+2, _ => by
    have ih := geo_ge_succ p (e+1) (by omega)
    rw [show e + 1 - 1 = e by omega] at ih
    rw [show e + 2 - 1 = e + 1 by omega, geo, pow_succ p (e+1)]
    have hm : (p^(e+1) + p^e) * p ≤ geo p (e+1) * p := Nat.mul_le_mul_right p ih
    have hexp : (p^(e+1) + p^e) * p = p^(e+1) * p + p^(e+1) := by rw [add_mul, ← pow_succ p e]
    omega

private lemma st_le_of_def {r p0 c sc p e : ℕ} (hr : r = 1 ∨ r = 5) (hp : p0 ≤ p)
    (hmod : p % 6 = r) (he : 0 < e) (hdef : sc < 2*c)
    (hdef_pe : sc * geo p e < 2*c * p^e) : st r p0 c sc ≤ p := by
  unfold st; dsimp only
  have hge : p^e + p^(e-1) ≤ geo p e := geo_ge_succ p e he
  have hD : 0 < 2*c - sc := by omega
  have h1 : sc * (p^e + p^(e-1)) < 2*c * p^e :=
    lt_of_le_of_lt (Nat.mul_le_mul_left sc hge) hdef_pe
  have hp_eq : p^e = p * p^(e-1) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ, mul_comm]
  have hp_pos : 0 < p^(e-1) := pow_pos (by omega) _
  have h1' : (sc * (p + 1)) * p^(e-1) < (2*c * p) * p^(e-1) := by
    calc (sc * (p + 1)) * p^(e-1) = sc * (p * p^(e-1) + p^(e-1)) := by ring
      _ = sc * (p^e + p^(e-1)) := by rw [← hp_eq]
      _ < 2*c * p^e := h1
      _ = (2*c * p) * p^(e-1) := by rw [hp_eq]; ring
  have h1'' : sc * (p + 1) < 2*c * p := Nat.lt_of_mul_lt_mul_right h1'
  have h1''' : sc * p + sc < 2*c * p := by linarith
  have h2 : sc < p * (2*c - sc) := by
    have : p * (2*c - sc) = 2*c*p - sc*p := by rw [Nat.mul_sub_left_distrib]; ring
    rw [this]; omega
  have h3 : sc / (2*c - sc) < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have h4 : max p0 (sc / (2*c - sc) + 1) ≤ p := max_le hp (by omega)
  rcases hr with rfl | rfl <;> omega

private lemma srchG_sound {Bd p3 E : ℕ} (hp3 : p3 = 47 ∨ p3 = 61) (hE : E = 2 ∨ E = 22) :
    ∀ j c sc p0 R, 49 ≤ p0 → E < sc → Rest j p0 R →
      3 ∣ c → 5 ∣ c → 23 ∣ c → 29 ∣ c → p3 ∣ c →
      Nat.Coprime c R → sig c = sc → c * R < Bd →
      2*(c * R) + E = sc * sig R →
      (∀ d ∈ (c * R).properDivisors, sig d < 2*d) →
      srchG Bd p3 E j c sc p0 = true → False := by
  intro j
  induction j with
  | zero =>
    intro c sc p0 R hp0 hElt hR _ _ _ _ _ hcop hsc top eq hdef hsr
    dsimp only [Rest] at hR
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := hR
    have hc_pos : 0 < c := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp [sig] at hsc; omega
      · exact Nat.pos_of_ne_zero hne
    have hRge_pos : 0 < c * s^h := Nat.mul_pos hc_pos (pow_pos sP.pos h)
    have hc_def : sc < 2*c := by
      have hm_lt : c < c * s^h := by
        have : 1 < s^h := lt_of_lt_of_le sP.one_lt (Nat.le_self_pow (by omega) s)
        simpa using Nat.mul_lt_mul_of_pos_left this (Nat.pos_of_mul_pos_right hRge_pos)
      rw [← hsc]; exact hdef c (mem_pd ⟨s^h, rfl⟩ hm_lt)
    simp only [srchG, Bool.or_eq_true, decide_eq_true_eq] at hsr
    rcases hsr with hab | hchk
    · omega
    · have hcop_s : Nat.Coprime c s := by
        rw [show s^h = s * s^(h-1) by rw [← pow_succ']; congr 1; omega] at hcop
        exact hcop.coprime_mul_right_right
      have hdefn : sig (c * s^(h-1)) < 2 * (c * s^(h-1)) := by
        have hm_lt : c * s^(h-1) < c * s^h := by
          have : s^(h-1) < s^h := Nat.pow_lt_pow_right sP.one_lt (by omega : h - 1 < h)
          exact Nat.mul_lt_mul_of_pos_left this (Nat.pos_of_mul_pos_right hRge_pos)
        exact hdef (c * s^(h-1)) (mem_pd ⟨s, by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hh]⟩ hm_lt)
      exact chkE_sound sP hcop_s hs hh top eq hsc hc_def hdefn (by rcases hE with rfl | rfl <;> omega) hchk
  | succ j ih =>
    intro c sc p0 R hp0 hElt hR d3 d5 d23 d29 dp3 hcop hsc top eq hdef hsr
    rw [Rest] at hR
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
    have hc_pos : 0 < c := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp [sig] at hsc; omega
      · exact Nat.pos_of_ne_zero hne
    have hc_def : sc < 2*c := by
      have hge := rest_ge j (p+2) R' hR'
      have h1 : 1 < p^e * R' := by
        have a1 : 2 ≤ p^e := le_trans pP.two_le (Nat.le_self_pow (by omega) p)
        have a2 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) hge
        exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul a1 a2)
      have hm_lt : c < c * (p^e * R') := by simpa using Nat.mul_lt_mul_of_pos_left h1 hc_pos
      rw [← hsc]; exact hdef c (mem_pd ⟨p^e * R', rfl⟩ hm_lt)
    simp only [srchG, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsr
    rcases hsr with hab | ⟨h1, h5⟩
    · exact absurd hab (Nat.not_le_of_gt hc_def)
    · have hmod := mod6_of_prime pP (by omega)
      have hcop_split := Nat.coprime_mul_iff_right.mp hcop
      have hcop_pe : Nat.Coprime c (p^e) := hcop_split.1
      have hcop_R' : Nat.Coprime (c * p^e) R' :=
        Nat.Coprime.mul_left hcop_split.2
          (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega))))
      have hdef_pe : sc * geo p e < 2 * (c * p^e) := by
        have hRge : 1 < R' := by
          have := rest_ge j (p+2) R' hR'
          exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
        have hlt : c * p^e < c * (p^e * R') := by
          rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (Nat.mul_pos hc_pos (pow_pos pP.pos e))
        have := hdef (c * p^e) (mem_pd ⟨R', by ring⟩ hlt)
        rwa [sig_mul hcop_pe, hsc, sig_pow_geo pP] at this
      have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e * R') := by
        intro x hx hxp
        have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
          ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
        rw [sig_mul cp]
        have a1 := pp_bound pP hx hxp e
        have a2 := rest_sig j (p+2) R' hR' x hx (by omega)
        calc sig (p^e) * sig R' * (x-1)^(j+2)
            = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
          _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
          _ = x^(j+2) * (p^e * R') := by ring
      have hp_lt_bd : p < Bd := by
        have hRge_1 : 1 ≤ R' := le_trans (Nat.one_le_pow _ _ (by omega)) (rest_ge j (p+2) R' hR')
        have hp_le : p ≤ c * (p^e * R') := by
          have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
          have a2 : p ≤ p^e * R' := le_trans a1 (Nat.le_mul_of_pos_right _ hRge_1)
          exact le_trans a2 (Nat.le_mul_of_pos_left _ hc_pos)
        exact lt_of_le_of_lt hp_le top
      have hconcl : Concl Bd c sc j p3 (srchG Bd p3 E j) p := by
        rcases hmod with hm | hm
        · have hcv := pL_sound 5000 (st 1 p0 c sc) h1 (st_ge 1 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inl rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 1 p0 c sc (Or.inl rfl)])
        · have hcv := pL_sound 5000 (st 5 p0 c sc) h5 (st_ge 5 p0 c sc hp0).1
          exact hcv p (st_le_of_def (Or.inr rfl) hp hm he hc_def (by linarith)) hp_lt_bd (by rw [hm, st_mod 5 p0 c sc (Or.inr rfl)])
      exact use_concl pP (by omega) he hR' d3 d5 d23 d29 dp3 hp3 top eq.symm hE hconcl hR_sig
        (fun c' sc' hc' hsc' hkk htop' heq' =>
          ih c' sc' (p+2) R' (by omega)
            (by rw [hsc']; exact lt_of_lt_of_le hElt (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos pP.pos e) (pow_le_geo p e))))
            hR'
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d3)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d5)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d23)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans d29)
            (hc' ▸ dvd_mul_right _ _ |> dvd_trans dp3)
            (hc' ▸ hcop_R')
            (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc])
            htop' heq'.symm
            (fun d hd => hdef d (by
              rw [hc', mul_assoc] at hd; exact hd))
            hkk)

-- ===================== BRANCH A: B47 = 3^2 * 5^2 * 23 * 29^2 * 47 =====================

private lemma sig_B47 : sig 204552225 = 404366976 := by
  have c1 : Nat.Coprime (3^2) (5^2) := by decide
  have c2 : Nat.Coprime (3^2 * 5^2) 23 := by decide
  have c3 : Nat.Coprime (3^2 * 5^2 * 23) (29^2) := by decide
  have c4 : Nat.Coprime (3^2 * 5^2 * 23 * 29^2) 47 := by decide
  rw [show (204552225 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 47 by norm_num,
      sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
      sig_prime (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
      sig_prime (by decide : Nat.Prime 47)]
  decide

private lemma chain_B47_ok_c0 : testChainStep 204552225 25 23 0 0 [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] = some (2115, 18278) := by decide +kernel
private lemma chain_B47_ok_c1 : testChainStep 204552225 25 23 2115 18278 [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] = some (94047, 883826) := by decide +kernel
private lemma chain_B47_ok_c2 : testChain 204552225 25 23 199814751 94047 883826 [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = true := by decide +kernel

private lemma chain_B47_ok : testChain 204552225 25 23 199814751 0 0 [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = true := by
  have h0 : testChain 204552225 25 23 199814751 0 0 ([1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] ++ [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075]) = _ := rfl
  rw [show [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115] ++ [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] from rfl]
  rw [testChain_append chain_B47_ok_c0]
  have h1 : testChain 204552225 25 23 199814751 2115 18278 ([2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] ++ [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075]) = _ := rfl
  rw [show [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] = [2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047] ++ [96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] from rfl]
  rw [testChain_append chain_B47_ok_c1]
  exact chain_B47_ok_c2


private lemma b47_2_2_2_E2 : srchG (10^21) 47 2 3 221120955225 438106696573 53 = true := by decide +kernel
private lemma b47_4_2_2_E2 : srchG (10^21) 47 2 3 5528023880625 11037462258823 53 = true := by decide +kernel
private lemma b47_2_2_2_E22 : srchG (10^21) 47 22 3 221120955225 438106696573 53 = true := by decide +kernel
private lemma b47_4_2_2_E22 : srchG (10^21) 47 22 3 5528023880625 11037462258823 53 = true := by decide +kernel

-- ===================== BRANCH B: B61 = 3^2 * 5^2 * 23 * 29^2 * 61 =====================

private lemma sig_B61 : sig 265482675 = 522307344 := by
  have c1 : Nat.Coprime (3^2) (5^2) := by decide
  have c2 : Nat.Coprime (3^2 * 5^2) 23 := by decide
  have c3 : Nat.Coprime (3^2 * 5^2 * 23) (29^2) := by decide
  have c4 : Nat.Coprime (3^2 * 5^2 * 23 * 29^2) 61 := by decide
  rw [show (265482675 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 61 by norm_num,
      sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
      sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
      sig_prime (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
      sig_prime (by decide : Nat.Prime 61)]
  decide

private lemma chain_B61_ok_c0 : testChainStep 265482675 25 23 0 0 [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] = some (2175, 19878) := by decide +kernel
private lemma chain_B61_ok_c1 : testChainStep 265482675 25 23 2175 19878 [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] = some (105225, 1012382) := by decide +kernel
private lemma chain_B61_ok_c2 : testChain 265482675 25 23 256824669 105225 1012382 [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = true := by decide +kernel

private lemma chain_B61_ok : testChain 265482675 25 23 256824669 0 0 [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = true := by
  have h0 : testChain 265482675 25 23 256824669 0 0 ([1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] ++ [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225]) = _ := rfl
  rw [show [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175] ++ [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] from rfl]
  rw [testChain_append chain_B61_ok_c0]
  have h1 : testChain 265482675 25 23 256824669 2175 19878 ([2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] ++ [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225]) = _ := rfl
  rw [show [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] = [2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225] ++ [122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] from rfl]
  rw [testChain_append chain_B61_ok_c1]
  exact chain_B61_ok_c2


private lemma b61_2_2_3_E2 : srchG (10^21) 61 2 3 22720803774525 44793643654396 67 = true := by decide +kernel
private lemma b61_2_4_1_E2 : srchG (10^21) 61 2 3 3230127706725 6366948286166 67 = true := by decide +kernel
private lemma b61_4_2_1_E2 : srchG (10^21) 61 2 3 152652538125 303200115218 67 = true := by decide +kernel
private lemma b61_6_2_1_E2 : srchG (10^21) 61 2 3 3816313453125 7582332202718 67 = true := by decide +kernel
private lemma b61_2_2_3_E22 : srchG (10^21) 61 22 3 22720803774525 44793643654396 67 = true := by decide +kernel
private lemma b61_2_4_1_E22 : srchG (10^21) 61 22 3 3230127706725 6366948286166 67 = true := by decide +kernel
private lemma b61_4_2_1_E22 : srchG (10^21) 61 22 3 152652538125 303200115218 67 = true := by decide +kernel
private lemma b61_6_2_1_E22 : srchG (10^21) 61 22 3 3816313453125 7582332202718 67 = true := by decide +kernel
private lemma b61_221_E2_r5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 40 71 = true := by decide +kernel
private lemma b61_221_E2_r1_0 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 79 10 73 = true := by decide +kernel
private lemma b61_221_E2_r1_1 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 97 10 79 = true := by decide +kernel
private lemma b61_221_E2_r1_2 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 103 10 97 = true := by decide +kernel
private lemma b61_221_E2_r1_3 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 109 10 103 = true := by decide +kernel
private lemma b61_221_E2_r1_4 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 127 10 109 = true := by decide +kernel
private lemma b61_221_E2_r1_5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 133 10 127 = true := by decide +kernel
private lemma b61_221_E2_r1_6 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 151 10 133 = true := by decide +kernel
private lemma b61_221_E2_r1_7 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 157 10 151 = true := by decide +kernel
private lemma b61_221_E2_r1_8 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 163 10 157 = true := by decide +kernel
private lemma b61_221_E2_r1_9 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 169 10 163 = true := by decide +kernel
private lemma b61_221_E2_r1_10 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 181 10 169 = true := by decide +kernel
private lemma b61_221_E2_r1_11 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 187 10 181 = true := by decide +kernel
private lemma b61_221_E2_r1_12 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 193 10 187 = true := by decide +kernel
private lemma b61_221_E2_r1_13 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 199 10 193 = true := by decide +kernel
private lemma b61_221_E2_r1_14 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 211 10 199 = true := by decide +kernel
private lemma b61_221_E2_r1_15 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 217 10 211 = true := by decide +kernel
private lemma b61_221_E2_r1_16 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 223 10 217 = true := by decide +kernel
private lemma b61_221_E2_r1_17 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 229 10 223 = true := by decide +kernel
private lemma b61_221_E2_r1_18 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 241 10 229 = true := by decide +kernel
private lemma b61_221_E2_r1_19 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) 247 10 241 = true := by decide +kernel
private lemma b61_221_E2_r1_20 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 40 247 = true := by decide +kernel

private lemma b61_221_E2_cov1 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 73 := by
  intro p hp hpc hmod
  by_cases h0 : p < 79
  · exact pL_sound _ 73 b61_221_E2_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 97
  · exact pL_sound _ 79 b61_221_E2_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 103
  · exact pL_sound _ 97 b61_221_E2_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 109
  · exact pL_sound _ 103 b61_221_E2_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 127
  · exact pL_sound _ 109 b61_221_E2_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 133
  · exact pL_sound _ 127 b61_221_E2_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 133 b61_221_E2_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 157
  · exact pL_sound _ 151 b61_221_E2_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 163
  · exact pL_sound _ 157 b61_221_E2_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 169
  · exact pL_sound _ 163 b61_221_E2_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 169 b61_221_E2_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 187
  · exact pL_sound _ 181 b61_221_E2_r1_11 (by omega) p (by omega) h11 (by omega)
  by_cases h12 : p < 193
  · exact pL_sound _ 187 b61_221_E2_r1_12 (by omega) p (by omega) h12 (by omega)
  by_cases h13 : p < 199
  · exact pL_sound _ 193 b61_221_E2_r1_13 (by omega) p (by omega) h13 (by omega)
  by_cases h14 : p < 211
  · exact pL_sound _ 199 b61_221_E2_r1_14 (by omega) p (by omega) h14 (by omega)
  by_cases h15 : p < 217
  · exact pL_sound _ 211 b61_221_E2_r1_15 (by omega) p (by omega) h15 (by omega)
  by_cases h16 : p < 223
  · exact pL_sound _ 217 b61_221_E2_r1_16 (by omega) p (by omega) h16 (by omega)
  by_cases h17 : p < 229
  · exact pL_sound _ 223 b61_221_E2_r1_17 (by omega) p (by omega) h17 (by omega)
  by_cases h18 : p < 241
  · exact pL_sound _ 229 b61_221_E2_r1_18 (by omega) p (by omega) h18 (by omega)
  by_cases h19 : p < 247
  · exact pL_sound _ 241 b61_221_E2_r1_19 (by omega) p (by omega) h19 (by omega)
  exact pL_sound _ 247 b61_221_E2_r1_20 (by omega) p (by omega) hpc (by omega)

private lemma b61_221_E2_cov5 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) (10^21) 71 :=
  pL_sound 40 71 b61_221_E2_r5 (by omega)
private lemma b61_221_E22_r5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 40 71 = true := by decide +kernel
private lemma b61_221_E22_r1_0 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 79 10 73 = true := by decide +kernel
private lemma b61_221_E22_r1_1 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 97 10 79 = true := by decide +kernel
private lemma b61_221_E22_r1_2 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 103 10 97 = true := by decide +kernel
private lemma b61_221_E22_r1_3 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 109 10 103 = true := by decide +kernel
private lemma b61_221_E22_r1_4 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 127 10 109 = true := by decide +kernel
private lemma b61_221_E22_r1_5 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 133 10 127 = true := by decide +kernel
private lemma b61_221_E22_r1_6 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 151 10 133 = true := by decide +kernel
private lemma b61_221_E22_r1_7 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 157 10 151 = true := by decide +kernel
private lemma b61_221_E22_r1_8 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 163 10 157 = true := by decide +kernel
private lemma b61_221_E22_r1_9 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 169 10 163 = true := by decide +kernel
private lemma b61_221_E22_r1_10 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 181 10 169 = true := by decide +kernel
private lemma b61_221_E22_r1_11 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 187 10 181 = true := by decide +kernel
private lemma b61_221_E22_r1_12 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 193 10 187 = true := by decide +kernel
private lemma b61_221_E22_r1_13 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 199 10 193 = true := by decide +kernel
private lemma b61_221_E22_r1_14 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 211 10 199 = true := by decide +kernel
private lemma b61_221_E22_r1_15 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 217 10 211 = true := by decide +kernel
private lemma b61_221_E22_r1_16 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 223 10 217 = true := by decide +kernel
private lemma b61_221_E22_r1_17 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 229 10 223 = true := by decide +kernel
private lemma b61_221_E22_r1_18 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 241 10 229 = true := by decide +kernel
private lemma b61_221_E22_r1_19 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) 247 10 241 = true := by decide +kernel
private lemma b61_221_E22_r1_20 : pL (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 40 247 = true := by decide +kernel

private lemma b61_221_E22_cov1 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 73 := by
  intro p hp hpc hmod
  by_cases h0 : p < 79
  · exact pL_sound _ 73 b61_221_E22_r1_0 (by omega) p (by omega) h0 (by omega)
  by_cases h1 : p < 97
  · exact pL_sound _ 79 b61_221_E22_r1_1 (by omega) p (by omega) h1 (by omega)
  by_cases h2 : p < 103
  · exact pL_sound _ 97 b61_221_E22_r1_2 (by omega) p (by omega) h2 (by omega)
  by_cases h3 : p < 109
  · exact pL_sound _ 103 b61_221_E22_r1_3 (by omega) p (by omega) h3 (by omega)
  by_cases h4 : p < 127
  · exact pL_sound _ 109 b61_221_E22_r1_4 (by omega) p (by omega) h4 (by omega)
  by_cases h5 : p < 133
  · exact pL_sound _ 127 b61_221_E22_r1_5 (by omega) p (by omega) h5 (by omega)
  by_cases h6 : p < 151
  · exact pL_sound _ 133 b61_221_E22_r1_6 (by omega) p (by omega) h6 (by omega)
  by_cases h7 : p < 157
  · exact pL_sound _ 151 b61_221_E22_r1_7 (by omega) p (by omega) h7 (by omega)
  by_cases h8 : p < 163
  · exact pL_sound _ 157 b61_221_E22_r1_8 (by omega) p (by omega) h8 (by omega)
  by_cases h9 : p < 169
  · exact pL_sound _ 163 b61_221_E22_r1_9 (by omega) p (by omega) h9 (by omega)
  by_cases h10 : p < 181
  · exact pL_sound _ 169 b61_221_E22_r1_10 (by omega) p (by omega) h10 (by omega)
  by_cases h11 : p < 187
  · exact pL_sound _ 181 b61_221_E22_r1_11 (by omega) p (by omega) h11 (by omega)
  by_cases h12 : p < 193
  · exact pL_sound _ 187 b61_221_E22_r1_12 (by omega) p (by omega) h12 (by omega)
  by_cases h13 : p < 199
  · exact pL_sound _ 193 b61_221_E22_r1_13 (by omega) p (by omega) h13 (by omega)
  by_cases h14 : p < 211
  · exact pL_sound _ 199 b61_221_E22_r1_14 (by omega) p (by omega) h14 (by omega)
  by_cases h15 : p < 217
  · exact pL_sound _ 211 b61_221_E22_r1_15 (by omega) p (by omega) h15 (by omega)
  by_cases h16 : p < 223
  · exact pL_sound _ 217 b61_221_E22_r1_16 (by omega) p (by omega) h16 (by omega)
  by_cases h17 : p < 229
  · exact pL_sound _ 223 b61_221_E22_r1_17 (by omega) p (by omega) h17 (by omega)
  by_cases h18 : p < 241
  · exact pL_sound _ 229 b61_221_E22_r1_18 (by omega) p (by omega) h18 (by omega)
  by_cases h19 : p < 247
  · exact pL_sound _ 241 b61_221_E22_r1_19 (by omega) p (by omega) h19 (by omega)
  exact pL_sound _ 247 b61_221_E22_r1_20 (by omega) p (by omega) hpc (by omega)

private lemma b61_221_E22_cov5 : Cover (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) (10^21) 71 :=
  pL_sound 40 71 b61_221_E22_r5 (by omega)

private lemma b61_221_sound {E R : ℕ} (hE : E = 2 ∨ E = 22)
    (hR : Rest 3 67 R)
    (hlt : 6106101525 * R < 10^21)
    (heq : 2 * (6106101525 * R) + E = 12034831718 * sig R)
    (hdef : ∀ d ∈ (6106101525 * R).properDivisors, sig d < 2*d) : False := by
  rw [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have hc_def : 12034831718 < 2 * 6106101525 := by norm_num
  have hmod := mod6_of_prime pP (by omega)
  have hcop_pe : Nat.Coprime 6106101525 (p^e) := by
    have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q (p^e) := fun q hq hltq =>
      ((Nat.coprime_primes hq pP).mpr (by omega)).pow_right e
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((cp 3 (by decide) (by omega)).pow_left 2)
      ((cp 5 (by decide) (by omega)).pow_left 2))
      ((cp 23 (by decide) (by omega)).pow_left 2))
      ((cp 29 (by decide) (by omega)).pow_left 2))
      (cp 61 (by decide) (by omega))
  have hcop_R' : Nat.Coprime (6106101525 * p^e) R' := by
    have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q R' := fun q hq hltq =>
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 2 (p+2) R' hR' q hq (by omega))
    refine Nat.Coprime.mul_left ?_
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 2 (p+2) R' hR' p pP (by omega))))
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      ((cp 3 (by decide) (by omega)).pow_left 2)
      ((cp 5 (by decide) (by omega)).pow_left 2))
      ((cp 23 (by decide) (by omega)).pow_left 2))
      ((cp 29 (by decide) (by omega)).pow_left 2))
      (cp 61 (by decide) (by omega))
  have hsc61 : sig 6106101525 = 12034831718 := by
    rw [show (6106101525 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 * 61 by norm_num]
    have c1 : Nat.Coprime (3^2) (5^2) := by decide
    have c2 : Nat.Coprime (3^2 * 5^2) (23^2) := by decide
    have c3 : Nat.Coprime (3^2 * 5^2 * 23^2) (29^2) := by decide
    have c4 : Nat.Coprime (3^2 * 5^2 * 23^2 * 29^2) 61 := by decide
    rw [sig_mul c4, sig_mul c3, sig_mul c2, sig_mul c1,
        sig_pow_geo (by decide : Nat.Prime 3), sig_pow_geo (by decide : Nat.Prime 5),
        sig_pow_geo (by decide : Nat.Prime 23), sig_pow_geo (by decide : Nat.Prime 29),
        sig_prime (by decide : Nat.Prime 61)]
    decide
  have hdef_pe : 12034831718 * geo p e < 2 * 6106101525 * p^e := by
    have hRge : 1 < R' := by
      have := rest_ge 2 (p+2) R' hR'
      exact lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) this)
    have hlt_pe : 6106101525 * p^e < 6106101525 * (p^e * R') := by
      rw [← mul_assoc]; simpa using Nat.mul_lt_mul_of_pos_left hRge (by positivity)
    have := hdef (6106101525 * p^e) (mem_pd ⟨R', by ring⟩ hlt_pe)
    rw [sig_mul hcop_pe, hsc61, sig_pow_geo pP] at this
    linarith
  have hR_sig : ∀ x, 2 ≤ x → x ≤ p → sig (p^e * R') * (x-1)^4 ≤ x^4 * (p^e * R') := by
    intro x hx hxp
    have cp : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd 2 (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cp]
    have a1 := pp_bound pP hx hxp e
    have a2 := rest_sig 2 (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^4
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^3) := by ring
      _ ≤ (x * p^e) * (x^3 * R') := Nat.mul_le_mul a1 a2
      _ = x^4 * (p^e * R') := by ring
  have hst1_eq : st 1 67 6106101525 12034831718 = 73 := by decide +kernel
  have hst5_eq : st 5 67 6106101525 12034831718 = 71 := by decide +kernel
  have hp_ge_st1 : p % 6 = 1 → 73 ≤ p := fun hm => by
    rw [← hst1_eq]; exact st_le_of_def (Or.inl rfl) hp hm he hc_def hdef_pe
  have hp_ge_st5 : p % 6 = 5 → 71 ≤ p := fun hm => by
    rw [← hst5_eq]; exact st_le_of_def (Or.inr rfl) hp hm he hc_def hdef_pe
  have hRge_1 : 1 ≤ R' := le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (p+2)) (rest_ge 2 (p+2) R' hR'))
  have hp_lt_bd : p < 10^21 := by
    have hp_le : p ≤ 6106101525 * (p^e * R') := by
      have a1 : p ≤ p^e := Nat.le_self_pow (by omega) p
      nlinarith
    exact lt_of_le_of_lt hp_le hlt
  rcases hE with rfl | rfl
  · have hconcl : Concl (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 2 2) p := by
      rcases hmod with hm | hm
      · exact b61_221_E2_cov1 p (hp_ge_st1 hm) hp_lt_bd (by rw [hm])
      · exact b61_221_E2_cov5 p (hp_ge_st5 hm) hp_lt_bd (by rw [hm])
    exact use_concl pP (by omega) he hR' (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr rfl) hlt heq.symm (Or.inl rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) (Or.inl rfl) 2 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; have := pow_le_geo p e; have := pP.pos; omega) (show Rest 2 (p+2) R' from hR')
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc61])
          htop' heq'.symm
          (fun d hd => hdef d (by
            rw [hc', mul_assoc] at hd; exact hd))
          hkk)
  · have hconcl : Concl (10^21) 6106101525 12034831718 2 61 (srchG (10^21) 61 22 2) p := by
      rcases hmod with hm | hm
      · exact b61_221_E22_cov1 p (hp_ge_st1 hm) hp_lt_bd (by rw [hm])
      · exact b61_221_E22_cov5 p (hp_ge_st5 hm) hp_lt_bd (by rw [hm])
    exact use_concl pP (by omega) he hR' (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr rfl) hlt heq.symm (Or.inr rfl) hconcl hR_sig
      (fun c' sc' hc' hsc' hkk htop' heq' =>
        srchG_sound (Or.inr rfl) (Or.inr rfl) 2 c' sc' (p+2) R' (by omega)
          (by rw [hsc']; have := pow_le_geo p e; have := pP.pos; omega) (show Rest 2 (p+2) R' from hR')
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ dvd_mul_right _ _ |> dvd_trans (by decide))
          (hc' ▸ hcop_R')
          (by rw [hc', hsc', sig_mul hcop_pe, sig_pow_geo pP, hsc61])
          htop' heq'.symm
          (fun d hd => hdef d (by
            rw [hc', mul_assoc] at hd; exact hd))
          hkk)

-- ===================== MAIN BRANCH CLOSERS =====================

private lemma odd_exp_contra {p3 e5 e23 ep3 p1 p2 p3' p4 e1 e2 e3 e4 : ℕ}
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3'.Prime) (P4 : p4.Prime)
    (hp3_ge : 47 ≤ p3) (hp1g : 53 ≤ p1) (hp2g : 59 ≤ p2) (hp3g : 61 ≤ p3') (hp4g : 67 ≤ p4)
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (hep3 : 1 ≤ ep3)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4) < 10^21)
    (hodd : Odd (sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4))))
    (hfac : sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) =
      13 * sig (5^e5) * sig (23^e23) * 871 * sig (p3^ep3) *
        sig (p1^e1) * sig (p2^e2) * sig (p3'^e3) * sig (p4^e4))
    (hp3P : p3.Prime) : False := by
  have hex_odd : Odd e5 ∨ Odd e23 ∨ Odd ep3 ∨ Odd e1 ∨ Odd e2 ∨ Odd e3 ∨ Odd e4 := by
    by_contra hc; push Not at hc
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hc
    have ev_ge : ∀ {x : ℕ}, 1 ≤ x → ¬ Odd x → 2 ≤ x := by
      intro x hx hno
      have : x % 2 = 0 := by rw [Nat.odd_iff] at hno; omega
      omega
    have g5 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by decide) (ev_ge (by omega) h1)
    have g23 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by decide) (ev_ge (by omega) h2)
    have gp3 : 47^2 ≤ p3^ep3 := le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right hp3P.pos (ev_ge (by omega) h3))
    have g1 : 53^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1g 2) (Nat.pow_le_pow_right P1.pos (ev_ge (by omega) h4))
    have g2 : 59^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2g 2) (Nat.pow_le_pow_right P2.pos (ev_ge (by omega) h5))
    have g3 : 61^2 ≤ p3'^e3 := le_trans (Nat.pow_le_pow_left hp3g 2) (Nat.pow_le_pow_right P3.pos (ev_ge (by omega) h6))
    have g4 : 67^2 ≤ p4^e4 := le_trans (Nat.pow_le_pow_left hp4g 2) (Nat.pow_le_pow_right P4.pos (ev_ge (by omega) h7))
    have hm1 : 9 * 5^2 * 23^2 * 841 * 47^2 ≤ 9 * 5^e5 * 23^e23 * 841 * p3^ep3 := by gcongr
    have hm2 : 53^2 * 59^2 * 61^2 * 67^2 ≤ p1^e1 * p2^e2 * p3'^e3 * p4^e4 := by gcongr
    have hbig : 9 * 5^2 * 23^2 * 841 * 47^2 * (53^2 * 59^2 * 61^2 * 67^2) ≤
        9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4) := Nat.mul_le_mul hm1 hm2
    norm_num at hbig; omega
  have odd_of_ge3 : ∀ {q : ℕ}, q.Prime → 3 ≤ q → Odd q := fun hq h3 =>
    Nat.Prime.odd_of_ne_two hq (by omega)
  have h2 : 2 ∣ sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) := by
    rw [hfac]
    rcases hex_odd with h|h|h|h|h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp (by decide) (by decide) h) _) _) _) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp (by decide) (by decide) h) _) _) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp hp3P (odd_of_ge3 hp3P (by omega)) h) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P1 (odd_of_ge3 P1 (by omega)) h) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P2 (odd_of_ge3 P2 (by omega)) h) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P3 (odd_of_ge3 P3 (by omega)) h) _) _
    · exact dvd_mul_of_dvd_right (dvd_sig_of_odd_exp P4 (odd_of_ge3 P4 (by omega)) h) _
  rcases h2 with ⟨k, hk⟩
  rcases hodd with ⟨m, hm⟩
  omega


private lemma odd_pow_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) : Odd (a * b) := ha.mul hb

private lemma sig_pre_eq {p3 : ℕ} (hp3 : p3 = 47 ∨ p3 = 61) (e5 e23 ep3 : ℕ) :
    sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3) = 13 * geo 5 e5 * geo 23 e23 * 871 * geo p3 ep3 := by
  have cp3_5 : Nat.Coprime 9 (5^e5) := (by norm_num : Nat.Coprime 9 5).pow_right e5
  have cp3_23 : Nat.Coprime 9 (23^e23) := (by norm_num : Nat.Coprime 9 23).pow_right e23
  have cp3_29 : Nat.Coprime 9 841 := by norm_num
  have cp5_23 : Nat.Coprime (5^e5) (23^e23) := (by norm_num : Nat.Coprime 5 23).pow e5 e23
  have cp5_29 : Nat.Coprime (5^e5) 841 := (by norm_num : Nat.Coprime 5 841).pow_left e5
  have cp23_29 : Nat.Coprime (23^e23) 841 := (by norm_num : Nat.Coprime 23 841).pow_left e23
  have cp_p3_9 : Nat.Coprime 9 (p3^ep3) := (show Nat.Coprime 9 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow_right ep3
  have cp_p3_5 : Nat.Coprime (5^e5) (p3^ep3) := (show Nat.Coprime 5 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow e5 ep3
  have cp_p3_23 : Nat.Coprime (23^e23) (p3^ep3) := (show Nat.Coprime 23 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow e23 ep3
  have cp_p3_29 : Nat.Coprime 841 (p3^ep3) := (show Nat.Coprime 841 p3 by rcases hp3 with rfl | rfl <;> norm_num).pow_right ep3
  have hp3P : p3.Prime := by rcases hp3 with rfl | rfl <;> norm_num
  have c_p3 : Nat.Coprime (9 * 5^e5 * 23^e23 * 841) (p3^ep3) :=
    ((cp_p3_9.mul_left cp_p3_5).mul_left cp_p3_23).mul_left cp_p3_29
  have c_23 : Nat.Coprime (9 * 5^e5 * 841) (23^e23) :=
    (cp3_23.mul_left cp5_23).mul_left cp23_29.symm
  have c_5 : Nat.Coprime (9 * 841) (5^e5) := cp3_5.mul_left cp5_29.symm
  rw [sig_mul c_p3, show 9 * 5^e5 * 23^e23 * 841 = 9 * 5^e5 * 841 * 23^e23 by ring,
      sig_mul c_23, show 9 * 5^e5 * 841 = 9 * 841 * 5^e5 by ring,
      sig_mul c_5, sig_mul cp3_29,
      show sig (9 : ℕ) = 13 by rw [show (9:ℕ)=3^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 3)]; decide,
      show sig (841 : ℕ) = 871 by rw [show (841:ℕ)=29^2 by norm_num, sig_pow_geo (by norm_num : Nat.Prime 29)]; decide,
      sig_pow_geo (by norm_num : Nat.Prime 5), sig_pow_geo (by norm_num : Nat.Prime 23), sig_pow_geo hp3P]
  ring

private lemma sig_full_eq {p3 : ℕ} (hp3 : p3 = 47 ∨ p3 = 61)
    (e5 e23 ep3 p1 p2 p3' p4 e1 e2 e3 e4 : ℕ)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3'.Prime) (P4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3') (h34 : p3' < p4)
    (hp1g : p3 < p1) (hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * p3^ep3) (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) :
    sig (9 * 5^e5 * 23^e23 * 841 * p3^ep3 * (p1^e1 * p2^e2 * p3'^e3 * p4^e4)) =
      13 * sig (5^e5) * sig (23^e23) * 871 * sig (p3^ep3) *
        sig (p1^e1) * sig (p2^e2) * sig (p3'^e3) * sig (p4^e4) := by
  have cp3 : Nat.Coprime (p3'^e3) (p4^e4) := ((Nat.coprime_primes P3 P4).mpr (by omega)).pow _ _
  have cp2 : Nat.Coprime (p2^e2) (p3'^e3 * p4^e4) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P2 P3).mpr (by omega)).pow _ _)
      (((Nat.coprime_primes P2 P4).mpr (by omega)).pow _ _)
  have cp1 : Nat.Coprime (p1^e1) (p2^e2 * (p3'^e3 * p4^e4)) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes P1 P2).mpr (by omega)).pow _ _)
      (Nat.Coprime.mul_right (((Nat.coprime_primes P1 P3).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes P1 P4).mpr (by omega)).pow _ _))
  have hp3P : p3.Prime := by rcases hp3 with rfl | rfl <;> norm_num
  rw [sig_mul hcop_R, sig_pre_eq hp3 e5 e23 ep3,
      show p1^e1 * p2^e2 * p3'^e3 * p4^e4 = p1^e1 * (p2^e2 * (p3'^e3 * p4^e4)) by ring,
      sig_mul cp1, sig_mul cp2, sig_mul cp3,
      ← sig_pow_geo (by norm_num : Nat.Prime 5),
      ← sig_pow_geo (by norm_num : Nat.Prime 23),
      ← sig_pow_geo hp3P]
  ring

private lemma excl_even_B47 {e5 e23 e47 R E : ℕ} (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he47 : 1 ≤ e47)
    (hR : Rest 3 53 R) (hRge_p : 53 * 59 * 61 * 67 ≤ R) (hE : E = 2 ∨ E = 22)
    (hcop : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) R)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * R < 10^21)
    (heq : 2 * (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R) + E = sig (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R))
    (hdef : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 47^e47 * R).properDivisors, sig d < 2*d) : False := by
  have hsig_pre := sig_pre_eq (Or.inl rfl) e5 e23 e47
  have d3_c : 3 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (by norm_num : 3 ∣ 9) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have d5_c : 5 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have d23_c : 23 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 23 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have d29_c : 29 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (by norm_num : 29 ∣ 841) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d47_c : 47 ∣ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
    dvd_trans (dvd_pow_self 47 (by omega)) (dvd_mul_left _ _)
  have hokm : okm 47 (13 * geo 5 e5 * geo 23 e23 * 871 * geo 47 e47) = true := by
    rw [sig_mul hcop, hsig_pre] at heq
    exact okm_true (dvd_mul_of_dvd_left d3_c R) (dvd_mul_of_dvd_left d5_c R) (dvd_mul_of_dvd_left d23_c R)
      (dvd_mul_of_dvd_left d29_c R) (dvd_mul_of_dvd_left d47_c R) (Or.inl rfl) heq.symm hE
  have hRge4 : 53^4 ≤ R := rest_ge 3 53 R hR
  have he5_ub : e5 ≤ 9 := by
    by_contra hc; have hc' : 10 ≤ e5 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^10 * 23 * 841 * 47 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 47) he47)
    have : 9 * 5^10 * 23 * 841 * 47 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he23_ub : e23 ≤ 5 := by
    by_contra hc; have hc' : 6 ≤ e23 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23^6 * 841 * 47 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (Nat.pow_le_pow_right (by norm_num) hc')))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 47) he47)
    have : 9 * 5^2 * 23^6 * 841 * 47 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he47_ub : e47 ≤ 4 := by
    by_contra hc; have hc' : 5 ≤ e47 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23 * 841 * 47^5 ≤ 9 * 5^e5 * 23^e23 * 841 * 47^e47 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (Nat.pow_le_pow_right (by norm_num) hc')
    have : 9 * 5^2 * 23 * 841 * 47^5 * (53 * 59 * 61 * 67) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  interval_cases e5 <;> interval_cases e23 <;> interval_cases e47
  all_goals try (exfalso; revert hokm; decide +kernel)
  all_goals try (have hbad : _ < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hRge_p) hlt; norm_num at hbad)
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) (Or.inl rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_2_2_2_E2
    · exact srchG_sound (Or.inl rfl) (Or.inr rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_2_2_2_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inl rfl) (Or.inl rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_4_2_2_E2
    · exact srchG_sound (Or.inl rfl) (Or.inr rfl) 3 _ _ 53 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d47_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b47_4_2_2_E22

private lemma excl_even_B61 {e5 e23 e61 R E : ℕ} (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he61 : 1 ≤ e61)
    (hR : Rest 3 67 R) (hRge_p : 67 * 71 * 73 * 79 ≤ R) (hE : E = 2 ∨ E = 22)
    (hcop : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) R)
    (hlt : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * R < 10^21)
    (heq : 2 * (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R) + E = sig (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R))
    (hdef : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 61^e61 * R).properDivisors, sig d < 2*d) : False := by
  have hsig_pre := sig_pre_eq (Or.inr rfl) e5 e23 e61
  have d3_c : 3 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (by norm_num : 3 ∣ 9) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have d5_c : 5 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 5 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have d23_c : 23 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 23 (by omega)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have d29_c : 29 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (by norm_num : 29 ∣ 841) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d61_c : 61 ∣ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
    dvd_trans (dvd_pow_self 61 (by omega)) (dvd_mul_left _ _)
  have hokm : okm 61 (13 * geo 5 e5 * geo 23 e23 * 871 * geo 61 e61) = true := by
    rw [sig_mul hcop, hsig_pre] at heq
    exact okm_true (dvd_mul_of_dvd_left d3_c R) (dvd_mul_of_dvd_left d5_c R) (dvd_mul_of_dvd_left d23_c R)
      (dvd_mul_of_dvd_left d29_c R) (dvd_mul_of_dvd_left d61_c R) (Or.inr rfl) heq.symm hE
  have hRge4 : 67^4 ≤ R := rest_ge 3 67 R hR
  have he5_ub : e5 ≤ 9 := by
    by_contra hc; have hc' : 10 ≤ e5 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^10 * 23 * 841 * 61 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) hc'))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 61) he61)
    have : 9 * 5^10 * 23 * 841 * 61 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he23_ub : e23 ≤ 4 := by
    by_contra hc; have hc' : 5 ≤ e23 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23^5 * 841 * 61 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (Nat.pow_le_pow_right (by norm_num) hc')))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 61) he61)
    have : 9 * 5^2 * 23^5 * 841 * 61 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  have he61_ub : e61 ≤ 3 := by
    by_contra hc; have hc' : 4 ≤ e61 := Nat.lt_of_not_ge hc
    have hpre : 9 * 5^2 * 23 * 841 * 61^4 ≤ 9 * 5^e5 * 23^e23 * 841 * 61^e61 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 841 (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by norm_num) he5))
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 23) he23)))
        (Nat.pow_le_pow_right (by norm_num) hc')
    have : 9 * 5^2 * 23 * 841 * 61^4 * (67 * 71 * 73 * 79) < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul hpre hRge_p) hlt
    norm_num at this
  interval_cases e5 <;> interval_cases e23 <;> interval_cases e61
  all_goals try (exfalso; revert hokm; decide +kernel)
  all_goals try (have hbad : _ < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hRge_p) hlt; norm_num at hbad)
  · exact b61_221_sound hE hR (by norm_num at hlt ⊢; exact hlt)
      (by rw [sig_mul hcop, hsig_pre] at heq; norm_num [geo] at heq ⊢; exact heq) hdef
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_2_3_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_2_3_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_4_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_2_4_1_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_4_2_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_4_2_1_E22
  · rcases hE with rfl | rfl
    · exact srchG_sound (Or.inr rfl) (Or.inl rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_6_2_1_E2
    · exact srchG_sound (Or.inr rfl) (Or.inr rfl) 3 _ _ 67 _ (by omega) (by decide) hR
        d3_c d5_c d23_c d29_c d61_c hcop (by rw [hsig_pre]; decide +kernel) hlt
        (by rw [sig_mul hcop, hsig_pre] at heq; exact heq) hdef b61_6_2_1_E22

private lemma close_B47 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(47,1,false)] 49 4 (10^21) := by
  intro closes xs ys ⟨hslots, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x23, x29, x47], .cons h3 (.cons h5 (.cons h23 (.cons h29 (.cons h47 .nil)))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, _, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h23 with ⟨_, h23p, h23e, _⟩
      rcases h29 with ⟨_, h29p, _, h29f⟩
      rcases h47 with ⟨_, h47p, h47e, _⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have h29e' : x29.2 = 2 := (h29f rfl).symm
      have hp1g : 53 ≤ y1.1 := by
        by_contra hc; interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have hp2g : 59 ≤ y2.1 := by
        by_contra hc; interval_cases y2.1 <;> try omega
        all_goals norm_num at P2
      have hp3g : 61 ≤ y3.1 := by
        by_contra hc; interval_cases y3.1 <;> try omega
        all_goals norm_num at P3
      have hp4g : 67 ≤ y4.1 := by
        by_contra hc; interval_cases y4.1 <;> try omega
        all_goals norm_num at P4
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p.symm, h3e', h5p.symm, h23p.symm,
        h29p.symm, h29e', h47p.symm] at hlt hweird hdef
      set e5 := x5.2; set e23 := x23.2; set e47 := x47.2
      change 2 ≤ e5 at h5e; change 1 ≤ e23 at h23e; change 1 ≤ e47 at h47e
      set p1 := y1.1; set p2 := y2.1; set p3 := y3.1; set p4 := y4.1
      set e1 := y1.2; set e2 := y2.2; set e3 := y3.2; set e4 := y4.2
      change p1 + 2 ≤ p2 at h2lo; change p2 + 2 ≤ p3 at h3lo; change p3 + 2 ≤ p4 at h4lo
      change 0 < e1 at e1pos; change 0 < e2 at e2pos; change 0 < e3 at e3pos; change 0 < e4 at e4pos
      set M := 5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3 with hMdef
      have heq_n : 204552225 * M * p4^e4 =
          3^2 * (5^e5 * (23^e23 * (29^2 * (47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))))))) := by
        have h1 : 5^2 * 5^(e5-2) = 5^e5 := by rw [← pow_add]; congr 1; omega
        have h2 : 23^1 * 23^(e23-1) = 23^e23 := by rw [← pow_add]; congr 1; omega
        have h3 : 47^1 * 47^(e47-1) = 47^e47 := by rw [← pow_add]; congr 1; omega
        rw [hMdef]
        calc 204552225 * (5^(e5-2) * 23^(e23-1) * 47^(e47-1) * p1^e1 * p2^e2 * p3^e3) * p4^e4
            = 3^2 * (5^2 * 5^(e5-2)) * (23^1 * 23^(e23-1)) * 29^2 * (47^1 * 47^(e47-1)) * (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hdef' : ∀ d ∈ (204552225 * M * p4^e4).properDivisors, d.Deficient := by
        intro d hd; apply hdef d; rw [heq_n] at hd; exact hd
      have hMpos : 0 < M := by rw [hMdef]; positivity
      have hMge : 53 * 59 * 61 ≤ M := by
        rw [hMdef]
        have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 47^(e47-1) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
        calc 53 * 59 * 61 = 1 * 53 * 59 * 61 := by ring
          _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
              (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
              (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
              (le_trans hp3g (Nat.le_self_pow (by omega) p3))
      have hlt' : 204552225 * M * p4^e4 < 10^21 := by rwa [heq_n]
      have hbig : (p4 + 2) * 23 ≤ 199814751 * M := by
        have h1 : 204552225 * (53 * 59 * 61) * p4 < 10^21 :=
          lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) p4)) hlt'
        have hp4_ub : p4 < 26000000 := by
          by_contra hc; push Not at hc
          have : 204552225 * (53 * 59 * 61) * 26000000 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h1
          norm_num at this
        have hS_lo : 38114064308997 ≤ 199814751 * M :=
          le_trans (by norm_num) (Nat.mul_le_mul_left 199814751 hMge)
        calc (p4 + 2) * 23 ≤ 26000002 * 23 := Nat.mul_le_mul_right 23 (by omega)
          _ ≤ 38114064308997 := by norm_num
          _ ≤ 199814751 * M := hS_lo
      have hW_bd : bounded 7992588 M := by
        have hpr_ub : p3 < 7992588 := by
          by_contra hc; push Not at hc
          have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 47^(e47-1) :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hm : 53 * 59 * 7992588 ≤ M := by
            rw [hMdef]
            calc 53 * 59 * 7992588 = 1 * 53 * 59 * 7992588 := by ring
              _ ≤ (5^(e5-2) * 23^(e23-1) * 47^(e47-1)) * p1^e1 * p2^e2 * p3^e3 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                  (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                  (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                  (le_trans hc (Nat.le_self_pow (by omega) p3))
          have hbad : 204552225 * (53 * 59 * 7992588) * 7992590 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4))) hlt'
          norm_num at hbad
        rw [hMdef]
        exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
          (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
          (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _))
          (bound_pwr P2 (by omega) _)) (bound_pwr P3 (by omega) _)
      have hcop4 : Nat.Coprime (204552225 * M) p4 := by
        have cp : ∀ q, q.Prime → q < p4 → Nat.Coprime q p4 := fun q hq hqlt =>
          (Nat.coprime_primes hq P4).mpr (by omega)
        rw [hMdef, show (204552225 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 47 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 3 (by norm_num) (by omega)).pow_left 2) ((cp 5 (by norm_num) (by omega)).pow_left 2))
            (cp 23 (by norm_num) (by omega))) ((cp 29 (by norm_num) (by omega)).pow_left 2))
            (cp 47 (by norm_num) (by omega)))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 5 (by norm_num) (by omega)).pow_left _) ((cp 23 (by norm_num) (by omega)).pow_left _))
            ((cp 47 (by norm_num) (by omega)).pow_left _)) ((cp p1 P1 (by omega)).pow_left _))
            ((cp p2 P2 (by omega)).pow_left _)) ((cp p3 P3 (by omega)).pow_left _))
      have hoddM : Odd (204552225 * M) := by
        rw [hMdef]
        exact odd_pow_mul (by decide : Odd 204552225)
          (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul
            ((by decide : Odd 5).pow) ((by decide : Odd 23).pow))
            ((by decide : Odd 47).pow))
            ((Nat.Prime.odd_of_ne_two P1 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P2 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P3 (by omega)).pow))
      have hsmall : ∀ E : ℕ, 0 < E → E < 23 → 2 * (204552225 * M * p4^e4) + E = sig (204552225 * M * p4^e4) →
          sig (204552225 * M) < 2 * (204552225 * M) → hits start0 E := by
        intro E hE0 hE1 heq _
        by_contra hnh
        have hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
          by_contra hc; exact hnh (small_hits0 E hE0 hE1 hc)
        have heq_fac : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * p2^e2 * p3^e3 * p4^e4) = 204552225 * M * p4^e4 := by
          rw [heq_n]; ring
        have hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by
          have cp : ∀ q, q.Prime → q < 53 → Nat.Coprime q (p1^e1 * p2^e2 * p3^e3 * p4^e4) := fun q hq hqlt =>
            Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (((Nat.coprime_primes hq P1).mpr (by omega)).pow_right _)
              (((Nat.coprime_primes hq P2).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P3).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P4).mpr (by omega)).pow_right _)
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (by simpa using (cp 3 (by norm_num) (by omega)).pow_left 2)
            ((cp 5 (by norm_num) (by omega)).pow_left e5))
            ((cp 23 (by norm_num) (by omega)).pow_left e23))
            (by simpa using (cp 29 (by norm_num) (by omega)).pow_left 2))
            ((cp 47 (by norm_num) (by omega)).pow_left e47)
        have hR3 : Rest 3 53 (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) :=
          rest_succ P1 hp1g e1pos (rest_succ P2 (by omega) e2pos (rest_succ P3 (by omega) e3pos (rest_zero P4 (by omega) e4pos)))
        have hcop_R' : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 47^e47) (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) := by
          rwa [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring]
        have hlt_f : 9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) < 10^21 := by
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact hlt'
        have hdef_f : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 47^e47 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4)))).properDivisors, sig d < 2*d := by
          intro d hd; apply deficient_sig; apply hdef' d
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac] at hd; exact hd
        have hRge_p47 : 53 * 59 * 61 * 67 ≤ p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) := by
          rw [mul_assoc, mul_assoc]
          exact Nat.mul_le_mul (le_trans hp1g (Nat.le_self_pow (Nat.ne_of_gt e1pos) p1))
            (Nat.mul_le_mul (le_trans hp2g (Nat.le_self_pow (Nat.ne_of_gt e2pos) p2))
              (Nat.mul_le_mul (le_trans hp3g (Nat.le_self_pow (Nat.ne_of_gt e3pos) p3))
                (le_trans hp4g (Nat.le_self_pow (Nat.ne_of_gt e4pos) p4))))
        rcases hE with rfl | rfl | rfl | rfl
        · exact excl_even_B47 h5e h23e h47e hR3 hRge_p47 (Or.inl rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) hp1g hp2g hp3g hp4g h5e h23e h47e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨204552225 * M * p4^e4 + 3, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inl rfl) e5 e23 e47 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) hp1g hp2g hp3g hp4g h5e h23e h47e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨204552225 * M * p4^e4 + 5, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inl rfl) e5 e23 e47 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact excl_even_B47 h5e h23e h47e hR3 hRge_p47 (Or.inr rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
      exact concludeTopGen (B:=204552225) (K:=25) (L:=23) (S:=199814751) (M:=M) (s:=p4) (h:=e4)
        P4 hcop4 e4pos (by omega) hMpos hoddM (by omega)
        (by rw [sig_B47]) (by norm_num) (by norm_num) hbig
        (fun z hinit hcl => extendChain hcl hinit (by norm_num) [1,3,5,9,15,23,25,29,45,47,69,75,87,115,141,145,207,225,235,261,345,423,435,575,667,705,725,841,1035,1081,1175,1305,1363,1725,2001,2115,2175,2523,3243,3335,3525,4089,4205,5175,5405,6003,6525,6815,7569,9729,10005,10575,12267,12615,16215,16675,19343,20445,21025,27025,30015,31349,34075,37845,39527,48645,50025,58029,61335,63075,81075,94047,96715,102225,118581,150075,156745,174087,189225,197635,243225,282141,290145,306675,355743,470235,483575,592905,783725,870435,909121,988175,1410705,1450725,1778715,2351175,2727363,2964525,4352175,4545605,7053525,8182089,8893575,13636815,22728025,40910445,68184075] chain_B47_ok hW_bd hMpos)
        start0
        (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
        init0 (by decide) hsmall (by rwa [heq_n]) hdef'

private lemma close_B61 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(61,1,false)] 63 4 (10^21) := by
  intro closes xs ys ⟨hslots, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  match xs, hslots with
  | [x3, x5, x23, x29, x61], .cons h3 (.cons h5 (.cons h23 (.cons h29 (.cons h61 .nil)))) =>
    match ys, hlen, hys with
    | [y1, y2, y3, y4], _, hy =>
      simp only [List.foldr_cons, List.foldr_nil] at hy
      obtain ⟨h1lo, _, P1, _, e1pos, h2lo, _, P2, _, e2pos, h3lo, _, P3, _, e3pos,
              h4lo, _, P4, _, e4pos, _⟩ := hy
      rcases h3 with ⟨_, h3p, _, h3f⟩
      rcases h5 with ⟨_, h5p, h5e, _⟩
      rcases h23 with ⟨_, h23p, h23e, _⟩
      rcases h29 with ⟨_, h29p, _, h29f⟩
      rcases h61 with ⟨_, h61p, h61e, _⟩
      have h3e' : x3.2 = 2 := (h3f rfl).symm
      have h29e' : x29.2 = 2 := (h29f rfl).symm
      have hp1g : 67 ≤ y1.1 := by
        by_contra hc; interval_cases y1.1 <;> try omega
        all_goals norm_num at P1
      have hp2g : 71 ≤ y2.1 := by
        by_contra hc; interval_cases y2.1 <;> try omega
        all_goals norm_num at P2
      have hp3g : 73 ≤ y3.1 := by
        by_contra hc; interval_cases y3.1 <;> try omega
        all_goals norm_num at P3
      have hp4g : 79 ≤ y4.1 := by
        by_contra hc; interval_cases y4.1 <;> try omega
        all_goals norm_num at P4
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p.symm, h3e', h5p.symm, h23p.symm,
        h29p.symm, h29e', h61p.symm] at hlt hweird hdef
      set e5 := x5.2; set e23 := x23.2; set e61 := x61.2
      change 2 ≤ e5 at h5e; change 1 ≤ e23 at h23e; change 1 ≤ e61 at h61e
      set p1 := y1.1; set p2 := y2.1; set p3 := y3.1; set p4 := y4.1
      set e1 := y1.2; set e2 := y2.2; set e3 := y3.2; set e4 := y4.2
      change p1 + 2 ≤ p2 at h2lo; change p2 + 2 ≤ p3 at h3lo; change p3 + 2 ≤ p4 at h4lo
      change 0 < e1 at e1pos; change 0 < e2 at e2pos; change 0 < e3 at e3pos; change 0 < e4 at e4pos
      set M := 5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3 with hMdef
      have heq_n : 265482675 * M * p4^e4 =
          3^2 * (5^e5 * (23^e23 * (29^2 * (61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))))))) := by
        have h1 : 5^2 * 5^(e5-2) = 5^e5 := by rw [← pow_add]; congr 1; omega
        have h2 : 23^1 * 23^(e23-1) = 23^e23 := by rw [← pow_add]; congr 1; omega
        have h3 : 61^1 * 61^(e61-1) = 61^e61 := by rw [← pow_add]; congr 1; omega
        rw [hMdef]
        calc 265482675 * (5^(e5-2) * 23^(e23-1) * 61^(e61-1) * p1^e1 * p2^e2 * p3^e3) * p4^e4
            = 3^2 * (5^2 * 5^(e5-2)) * (23^1 * 23^(e23-1)) * 29^2 * (61^1 * 61^(e61-1)) * (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hdef' : ∀ d ∈ (265482675 * M * p4^e4).properDivisors, d.Deficient := by
        intro d hd; apply hdef d; rw [heq_n] at hd; exact hd
      have hMpos : 0 < M := by rw [hMdef]; positivity
      have hMge : 67 * 71 * 73 ≤ M := by
        rw [hMdef]
        have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 61^(e61-1) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
        calc 67 * 71 * 73 = 1 * 67 * 71 * 73 := by ring
          _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
              (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
              (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
              (le_trans hp3g (Nat.le_self_pow (by omega) p3))
      have hlt' : 265482675 * M * p4^e4 < 10^21 := by rwa [heq_n]
      have hbig : (p4 + 2) * 23 ≤ 256824669 * M := by
        have h1 : 265482675 * (67 * 71 * 73) * p4 < 10^21 :=
          lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hMge) (Nat.le_self_pow (by omega) p4)) hlt'
        have hp4_ub : p4 < 11000000 := by
          by_contra hc; push Not at hc
          have : 265482675 * (67 * 71 * 73) * 11000000 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h1
          norm_num at this
        have hS_lo : 89185191381609 ≤ 256824669 * M :=
          le_trans (by norm_num) (Nat.mul_le_mul_left 256824669 hMge)
        calc (p4 + 2) * 23 ≤ 11000002 * 23 := Nat.mul_le_mul_right 23 (by omega)
          _ ≤ 89185191381609 := by norm_num
          _ ≤ 256824669 * M := hS_lo
      have hW_bd : bounded 10272984 M := by
        have hpr_ub : p3 < 10272984 := by
          by_contra hc; push Not at hc
          have f1 : 1 ≤ 5^(e5-2) * 23^(e23-1) * 61^(e61-1) :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
          have hm : 67 * 71 * 10272984 ≤ M := by
            rw [hMdef]
            calc 67 * 71 * 10272984 = 1 * 67 * 71 * 10272984 := by ring
              _ ≤ (5^(e5-2) * 23^(e23-1) * 61^(e61-1)) * p1^e1 * p2^e2 * p3^e3 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1
                  (le_trans hp1g (Nat.le_self_pow (by omega) p1)))
                  (le_trans hp2g (Nat.le_self_pow (by omega) p2)))
                  (le_trans hc (Nat.le_self_pow (by omega) p3))
          have hbad : 265482675 * (67 * 71 * 10272984) * 10272986 < 10^21 :=
            lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4))) hlt'
          norm_num at hbad
        rw [hMdef]
        exact bound_prod (bound_prod (bound_prod (bound_prod (bound_prod
          (bound_pwr (by norm_num) (by omega) _) (bound_pwr (by norm_num) (by omega) _))
          (bound_pwr (by norm_num) (by omega) _)) (bound_pwr P1 (by omega) _))
          (bound_pwr P2 (by omega) _)) (bound_pwr P3 (by omega) _)
      have hcop4 : Nat.Coprime (265482675 * M) p4 := by
        have cp : ∀ q, q.Prime → q < p4 → Nat.Coprime q p4 := fun q hq hqlt =>
          (Nat.coprime_primes hq P4).mpr (by omega)
        rw [hMdef, show (265482675 : ℕ) = 3^2 * 5^2 * 23 * 29^2 * 61 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 3 (by norm_num) (by omega)).pow_left 2) ((cp 5 (by norm_num) (by omega)).pow_left 2))
            (cp 23 (by norm_num) (by omega))) ((cp 29 (by norm_num) (by omega)).pow_left 2))
            (cp 61 (by norm_num) (by omega)))
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            ((cp 5 (by norm_num) (by omega)).pow_left _) ((cp 23 (by norm_num) (by omega)).pow_left _))
            ((cp 61 (by norm_num) (by omega)).pow_left _)) ((cp p1 P1 (by omega)).pow_left _))
            ((cp p2 P2 (by omega)).pow_left _)) ((cp p3 P3 (by omega)).pow_left _))
      have hoddM : Odd (265482675 * M) := by
        rw [hMdef]
        exact odd_pow_mul (by decide : Odd 265482675)
          (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul (odd_pow_mul
            ((by decide : Odd 5).pow) ((by decide : Odd 23).pow))
            ((by decide : Odd 61).pow))
            ((Nat.Prime.odd_of_ne_two P1 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P2 (by omega)).pow))
            ((Nat.Prime.odd_of_ne_two P3 (by omega)).pow))
      have hsmall : ∀ E : ℕ, 0 < E → E < 23 → 2 * (265482675 * M * p4^e4) + E = sig (265482675 * M * p4^e4) →
          sig (265482675 * M) < 2 * (265482675 * M) → hits start0 E := by
        intro E hE0 hE1 heq _
        by_contra hnh
        have hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
          by_contra hc; exact hnh (small_hits0 E hE0 hE1 hc)
        have heq_fac : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * p2^e2 * p3^e3 * p4^e4) = 265482675 * M * p4^e4 := by
          rw [heq_n]; ring
        have hcop_R : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) (p1^e1 * p2^e2 * p3^e3 * p4^e4) := by
          have cp : ∀ q, q.Prime → q < 67 → Nat.Coprime q (p1^e1 * p2^e2 * p3^e3 * p4^e4) := fun q hq hqlt =>
            Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (((Nat.coprime_primes hq P1).mpr (by omega)).pow_right _)
              (((Nat.coprime_primes hq P2).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P3).mpr (by omega)).pow_right _))
              (((Nat.coprime_primes hq P4).mpr (by omega)).pow_right _)
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (by simpa using (cp 3 (by norm_num) (by omega)).pow_left 2)
            ((cp 5 (by norm_num) (by omega)).pow_left e5))
            ((cp 23 (by norm_num) (by omega)).pow_left e23))
            (by simpa using (cp 29 (by norm_num) (by omega)).pow_left 2))
            ((cp 61 (by norm_num) (by omega)).pow_left e61)
        have hR3 : Rest 3 67 (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) :=
          rest_succ P1 hp1g e1pos (rest_succ P2 (by omega) e2pos (rest_succ P3 (by omega) e3pos (rest_zero P4 (by omega) e4pos)))
        have hcop_R' : Nat.Coprime (9 * 5^e5 * 23^e23 * 841 * 61^e61) (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) := by
          rwa [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring]
        have hlt_f : 9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4))) < 10^21 := by
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact hlt'
        have hdef_f : ∀ d ∈ (9 * 5^e5 * 23^e23 * 841 * 61^e61 * (p1^e1 * (p2^e2 * (p3^e3 * p4^e4)))).properDivisors, sig d < 2*d := by
          intro d hd; apply deficient_sig; apply hdef' d
          rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac] at hd; exact hd
        have hRge_p61 : 67 * 71 * 73 * 79 ≤ p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) := by
          rw [mul_assoc, mul_assoc]
          exact Nat.mul_le_mul (le_trans hp1g (Nat.le_self_pow (Nat.ne_of_gt e1pos) p1))
            (Nat.mul_le_mul (le_trans hp2g (Nat.le_self_pow (Nat.ne_of_gt e2pos) p2))
              (Nat.mul_le_mul (le_trans hp3g (Nat.le_self_pow (Nat.ne_of_gt e3pos) p3))
                (le_trans hp4g (Nat.le_self_pow (Nat.ne_of_gt e4pos) p4))))
        rcases hE with rfl | rfl | rfl | rfl
        · exact excl_even_B61 h5e h23e h61e hR3 hRge_p61 (Or.inl rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) (by omega) h5e h23e h61e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨265482675 * M * p4^e4 + 3, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inr rfl) e5 e23 e61 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact odd_exp_contra P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) (by omega) h5e h23e h61e e1pos e2pos e3pos e4pos
            (by rwa [heq_fac]) ⟨265482675 * M * p4^e4 + 5, by rw [heq_fac, ← heq]; omega⟩
            (sig_full_eq (Or.inr rfl) e5 e23 e61 p1 p2 p3 p4 e1 e2 e3 e4 P1 P2 P3 P4 (by omega) (by omega) (by omega) (by omega) hcop_R)
            (by norm_num)
        · exact excl_even_B61 h5e h23e h61e hR3 hRge_p61 (Or.inr rfl) hcop_R' hlt_f
            (by rw [show p1^e1 * (p2^e2 * (p3^e3 * p4^e4)) = p1^e1 * p2^e2 * p3^e3 * p4^e4 by ring, heq_fac]; exact heq) hdef_f
      exact concludeTopGen (B:=265482675) (K:=25) (L:=23) (S:=256824669) (M:=M) (s:=p4) (h:=e4)
        P4 hcop4 e4pos (by omega) hMpos hoddM (by omega)
        (by rw [sig_B61]) (by norm_num) (by norm_num) hbig
        (fun z hinit hcl => extendChain hcl hinit (by norm_num) [1,3,5,9,15,23,25,29,45,61,69,75,87,115,145,183,207,225,261,305,345,435,549,575,667,725,841,915,1035,1305,1403,1525,1725,1769,2001,2175,2523,2745,3335,4205,4209,4575,5175,5307,6003,6525,7015,7569,8845,10005,12615,12627,13725,15921,16675,19343,21025,21045,26535,30015,35075,37845,40687,44225,50025,51301,58029,63075,63135,79605,96715,105225,122061,132675,150075,153903,174087,189225,203435,256505,290145,315675,366183,398025,461709,483575,610305,769515,870435,1017175,1179923,1282525,1450725,1830915,2308545,3051525,3539769,3847575,4352175,5899615,9154575,10619307,11542725,17698845,29498075,53096535,88494225] chain_B61_ok hW_bd hMpos)
        start0
        (by intro d hd; simp only [start0, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
        init0 (by decide) hsmall (by rwa [heq_n]) hdef'

theorem prove_H3 : (
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(47,1,false)] 49 4 (10^21) ∧
    closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true),(61,1,false)] 63 4 (10^21)) := ⟨close_B47, close_B61⟩
end ProveH3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Reused band/chain/extendChain/concludeTopGen' framework for closes [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] 91 5 (10^21).

namespace ProveH4
open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_pow_ge_mul (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sig (p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hne : p ^ (k + 1) ≠ 0 := by have := hp.pos; positivity
  have hmem1 : p ^ (k + 1) ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hne⟩
  have hmem2 : p ^ k ∈ (p ^ (k + 1)).divisors := Nat.mem_divisors.mpr ⟨⟨p, by rw [pow_succ]⟩, hne⟩
  have hne_d : p ^ (k + 1) ≠ p ^ k := by
    have : p ^ k < p ^ k * p := by
      have hp1 : 1 < p := hp.one_lt
      have hpos : 0 < p ^ k := pow_pos hp.pos k
      nlinarith
    rw [pow_succ]; omega
  have hsub : ({p ^ (k + 1), p ^ k} : Finset ℕ) ⊆ (p ^ (k + 1)).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hge : p ^ (k + 1) + p ^ k ≤ sig (p ^ (k + 1)) := by
    unfold sig
    calc p ^ (k + 1) + p ^ k
        = ∑ x ∈ ({p ^ (k + 1), p ^ k} : Finset ℕ), x := (Finset.sum_pair (f := fun x => x) hne_d).symm
      _ ≤ ∑ x ∈ (p ^ (k + 1)).divisors, x := Finset.sum_le_sum_of_subset hsub
  have hmul : p * (p ^ (k + 1) + p ^ k) ≤ p * sig (p ^ (k + 1)) := Nat.mul_le_mul_left p hge
  have heq : p * (p ^ (k + 1) + p ^ k) = (p + 1) * p ^ (k + 1) := by rw [pow_succ]; ring
  rw [← heq]; exact hmul

private lemma sig_pow_ge_mul_k (p k e : ℕ) (hp : p.Prime) (he : k ≤ e) :
    sig (p ^ k) * p ^ e ≤ p ^ k * sig (p ^ e) := by
  induction he with
  | refl => rw [mul_comm]
  | @step m hm ih =>
    have hstep : sig (p ^ m) * p ^ (m + 1) ≤ p ^ m * sig (p ^ (m + 1)) := by
      rw [sig_pow_succ hp m, pow_succ]
      have hge : sig (p ^ m) ≤ p * sig (p ^ m) := Nat.le_mul_of_pos_left _ hp.pos
      calc sig (p ^ m) * (p ^ m * p) = p ^ m * (p * sig (p ^ m)) := by ring
        _ ≤ p ^ m * (1 + p * sig (p ^ m)) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < p ^ m := pow_pos hp.pos m
    have h1 : sig (p ^ k) * p ^ m * p ^ (m + 1) ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) :=
      Nat.mul_le_mul_right _ ih
    have h2 : p ^ k * (sig (p ^ m) * p ^ (m + 1)) ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) :=
      Nat.mul_le_mul_left _ hstep
    have h3 : p ^ m * (sig (p ^ k) * p ^ (m + 1)) ≤ p ^ m * (p ^ k * sig (p ^ (m + 1))) := by
      calc p ^ m * (sig (p ^ k) * p ^ (m + 1)) = sig (p ^ k) * p ^ m * p ^ (m + 1) := by ring
        _ ≤ p ^ k * sig (p ^ m) * p ^ (m + 1) := h1
        _ = p ^ k * (sig (p ^ m) * p ^ (m + 1)) := by ring
        _ ≤ p ^ k * (p ^ m * sig (p ^ (m + 1))) := h2
        _ = p ^ m * (p ^ k * sig (p ^ (m + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpos

private lemma concludeTopGen' {B K L S M s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 53 ≤ s)
    (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 54*L ≤ 52*S)
    (big : (s+2)*L ≤ S*M)
    (getFull : ∀ z : Finset ℕ, K+2*L ≤ wt z →
      (∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z) → S*M ≤ wt z)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) →
      sig (B*M) < 2*(B*M) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := getFull z (wi.trans (maxz b hmc)) closed
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have dm_mem : B*M ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨s^(h'+1), by rw [hn]⟩, mn⟩
  have dm_def : sig (B*M) < 2*(B*M) := by
    have d := defi (B*M) dm_mem
    unfold Nat.Deficient at d
    rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have E1_lt : E1 < P + m := by
    have : sig n ≤ sig (B*M) + 2*n - s := by
      have hss : s * sig n' + s ≤ 2*n := by
        have := Nat.mul_le_mul_left s sign'
        rw [mul_add, mul_one] at this
        have h2n : s * (2 * n') = 2 * n := by rw [nn]; ring
        omega
      omega
    have hsm' : sig (B*M) = P + m := hsm
    omega
  have mdvd : m ∣ n := ⟨s^(h'+1), rfl⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm dm_def
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    push Not at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have m_le : B*M + 54*L ≤ 52*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (54*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 54*L)*M = B*M + 54*L*M := by ring
          have : 52*S*M = 52*(S*M) := by ring
          omega
        by_contra hc
        push Not at hc
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 : s * (P - L + 1) ≤ s * y0 := Nat.mul_le_mul_left s hc'
        have k2 : s * (P - L) + s = s * (P - L + 1) := by ring
        have k3 : s * (P - L) ≤ T - 1 := by omega
        have k4 : 53 * (P - L) ≤ s * (P - L) := Nat.mul_le_mul_right _ hs
        have hT_ub : T ≤ B * M + L - 1 := by omega
        have hPL : L ≤ P := by omega
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega


private def start91L : List ℕ := [1,3,5,9,15,23,25,29]
private def start91 : Finset ℕ := {1,3,5,9,15,23,25,29}

private def canSumList : List ℕ → ℕ → Bool
  | [], 0 => true
  | [], _ + 1 => false
  | d :: ds, t => if d ≤ t then canSumList ds (t - d) || canSumList ds t else canSumList ds t

private lemma canSumList_sound : ∀ (l : List ℕ) (t : ℕ),
    l.Nodup → (∀ x ∈ l, x ∈ start91) →
    canSumList l t = true → hits l.toFinset t := by
  intro l
  induction l with
  | nil =>
    intro t _ _ h
    cases t with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp [wt]⟩
    | succ _ => simp [canSumList] at h
  | cons d ds ih =>
    intro t hnd hsub h
    have hd_nd : d ∉ ds := (List.nodup_cons.mp hnd).1
    have hds_nd : ds.Nodup := (List.nodup_cons.mp hnd).2
    have hsub_ds : ∀ x ∈ ds, x ∈ start91 := fun x hx => hsub x (List.mem_cons_of_mem d hx)
    have hd_nf : d ∉ ds.toFinset := by simpa [List.mem_toFinset] using hd_nd
    rw [List.toFinset_cons]
    unfold canSumList at h
    by_cases hle : d ≤ t
    · simp only [hle, ↓reduceIte, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · have hh := add_hit hd_nf (ih (t - d) hds_nd hsub_ds h1)
        rwa [show d + (t - d) = t by omega] at hh
      · exact old_hit (ih t hds_nd hsub_ds h2)
    · simp only [hle, ↓reduceIte] at h
      exact old_hit (ih t hds_nd hsub_ds h)

private lemma hits_start91_of_chk {t : ℕ} (h : canSumList start91L t = true) : hits start91 t := by
  have heq : start91L.toFinset = start91 := by decide
  rw [← heq]
  exact canSumList_sound start91L t (by decide) (by decide) h

private lemma band91_chk : (List.range 61).all (fun k => canSumList start91L (25 + k)) = true := by
  decide

private lemma band91 : band start91 25 := by
  intro i hi hu
  have hw : wt start91 = 110 := by decide
  rw [hw] at hu
  have hmem : i - 25 ∈ List.range 61 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp band91_chk (i - 25) hmem
  rw [show 25 + (i - 25) = i by omega] at hok
  exact hits_start91_of_chk hok

private lemma small_hits91_chk : (List.range 25).all (fun k =>
    if k == 0 || k == 2 || k == 7 || k == 11 || k == 22 then true
    else canSumList start91L k) = true := by decide

private lemma small_hits91 (E : ℕ) (h0 : 0 < E) (h1 : E < 25)
    (h2 : E ≠ 2) (h7 : E ≠ 7) (h11 : E ≠ 11) (h22 : E ≠ 22) : hits start91 E := by
  have hok := List.all_eq_true.mp small_hits91_chk E (List.mem_range.mpr h1)
  have hne : (E == 0 || E == 2 || E == 7 || E == 11 || E == 22) = false := by
    simp [show E ≠ 0 by omega, h2, h7, h11, h22]
  simp only [hne] at hok
  exact hits_start91_of_chk hok

private lemma chain91_ok : testChain 4352175 25 25 4072137 0 0 [1,3,5,9,15,23,25,29,45,69,75,87,115,145,207,225,261,345,435,575,667,725,841,1035,1305,1725,2001,2175,2523,3335,4205,5175,6003,6525,7569,10005,12615,16675,19343,21025,30015,37845,50025,58029,63075,96715,150075,174087,189225,290145,483575,870435,1450725] = true := by
  decide +kernel

private lemma sig_pow_mod2 (p e : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    sig (p ^ e) % 2 = (e + 1) % 2 := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hp]
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod, hp2, one_pow]; simp
    rw [this]; omega

private lemma sig_pow_mod3_2 (p e : ℕ) (hp : p.Prime) (h3 : p % 3 = 2) :
    (e % 2 = 0 → sig (p ^ e) % 3 = 1) ∧ (e % 2 = 1 → sig (p ^ e) % 3 = 0) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (k + 1) % 3 = if (k + 1) % 2 = 0 then 1 else 2 := by
      rw [Nat.pow_mod, h3]
      by_cases hk : (k + 1) % 2 = 0
      · simp only [hk, ↓reduceIte]
        obtain ⟨m, hm⟩ : ∃ m, k + 1 = 2 * m := ⟨(k + 1) / 2, by omega⟩
        rw [hm, pow_mul]; norm_num [Nat.pow_mod]
      · simp only [hk, ↓reduceIte]
        obtain ⟨m, hm⟩ : ∃ m, k + 1 = 2 * m + 1 := ⟨(k + 1) / 2, by omega⟩
        rw [hm, pow_succ, pow_mul]
        rw [Nat.mul_mod, Nat.pow_mod]
        norm_num
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      constructor
      · intro h; omega
      · intro _; rw [Nat.add_mod, ih.1 hk, hpow]; simp [hk1]
    · have hk' : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      constructor
      · intro _; rw [Nat.add_mod, ih.2 hk', hpow]; simp [hk1]
      · intro h; omega

private lemma sig_pow_mod3_1 (p e : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    sig (p ^ e) % 3 = (e + 1) % 3 := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (k + 1) % 3 = 1 := by rw [Nat.pow_mod, h3, one_pow]; simp
    rw [this]; omega

private lemma not_dvd3_of_sig_pow {p e : ℕ} (hp : p.Prime) (hd : ¬ 3 ∣ sig (p ^ e)) :
    (p % 3 = 2 → Even e) ∧ (p % 3 = 1 → e % 3 ≠ 2) := by
  constructor
  · intro hp2
    have h := sig_pow_mod3_2 p e hp hp2
    by_contra he
    have ho : e % 2 = 1 := by rwa [Nat.not_even_iff] at he
    exact hd (Nat.dvd_of_mod_eq_zero (h.2 ho))
  · intro hp1 he2
    have h := sig_pow_mod3_1 p e hp hp1
    exact hd (Nat.dvd_of_mod_eq_zero (by omega))

private lemma prime_mod3_cases {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : p % 3 ≠ 0 := by
    intro h0
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0) with rfl
    exact h3 rfl
  omega

private lemma prime_mod6_1 {p : ℕ} (hodd : Odd p) (h1 : p % 3 = 1) : p % 6 = 1 := by
  rcases hodd with ⟨k, rfl⟩; omega

private lemma prime_ge_97 {p : ℕ} (hp : p.Prime) (h91 : 91 ≤ p) : 97 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma prime_2m3_ge_101 {p : ℕ} (hp : p.Prime) (h91 : 91 ≤ p) (h2 : p % 3 = 2) : 101 ≤ p := by
  by_contra hlt
  interval_cases p
  all_goals first | omega | (exact False.elim (by norm_num at hp))

private def p1m3 : List ℕ := [97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997,1009,1021,1033,1039,1051,1063,1069,1087]

private def isPrimeSmall (n : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let d := i + 2
    if d * d > n then true else n % d != 0

private lemma isPrimeSmall_of_prime {n : ℕ} (hp : n.Prime) (hlo : 97 ≤ n) : isPrimeSmall n = true := by
  unfold isPrimeSmall
  simp only [List.all_eq_true, List.mem_range]
  intro i _
  by_cases hgt : (i + 2) * (i + 2) > n
  · simp [hgt]
  · simp only [hgt, ↓reduceIte, bne_iff_ne, ne_eq]
    intro h0
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0) with h1 | hs
    · omega
    · nlinarith

private def chkPrimesIn (cur hi : ℕ) (ps : List ℕ) : Bool :=
  if cur > hi then true
  else match ps with
    | [] => !isPrimeSmall cur && chkPrimesIn (cur + 6) hi []
    | q :: qs =>
      if q == cur then chkPrimesIn (cur + 6) hi qs
      else !isPrimeSmall cur && chkPrimesIn (cur + 6) hi (q :: qs)
termination_by hi + 1 - cur

private lemma chkPrimesIn_ok : chkPrimesIn 97 1087 p1m3 = true := by decide +kernel

private lemma mem_of_chkPrimesIn : ∀ (k cur hi : ℕ) (ps : List ℕ),
    hi + 1 - cur = k →
    chkPrimesIn cur hi ps = true →
    ∀ p : ℕ, cur ≤ p → p ≤ hi → p % 6 = cur % 6 → isPrimeSmall p = true → p ∈ ps := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro cur hi ps hk hchk p hlo hhi hmod hpr
    have hng : ¬ cur > hi := by omega
    unfold chkPrimesIn at hchk
    simp only [hng, ↓reduceIte] at hchk
    by_cases heq : p = cur
    · subst heq
      cases ps with
      | nil =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        rw [hchk.1] at hpr; exact absurd hpr (by decide)
      | cons q qs =>
        dsimp only at hchk
        by_cases hq : (q == p) = true
        · have hqp : q = p := beq_iff_eq.mp hq
          rw [hqp]; exact List.mem_cons_self
        · have hqf : (q == p) = false := Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hchk
          rw [hchk.1] at hpr; exact absurd hpr (by decide)
    · have hlo' : cur + 6 ≤ p := by omega
      have hsub : hi + 1 - (cur + 6) < k := by omega
      have hmod' : p % 6 = (cur + 6) % 6 := by omega
      cases ps with
      | nil =>
        simp only [Bool.and_eq_true] at hchk
        exact ih _ hsub (cur + 6) hi [] rfl hchk.2 p hlo' hhi hmod' hpr
      | cons q qs =>
        dsimp only at hchk
        by_cases hq : (q == cur) = true
        · simp only [hq, ↓reduceIte] at hchk
          exact List.mem_cons_of_mem q (ih _ hsub (cur + 6) hi qs rfl hchk p hlo' hhi hmod' hpr)
        · have hqf : (q == cur) = false := Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
          exact ih _ hsub (cur + 6) hi (q :: qs) rfl hchk.2 p hlo' hhi hmod' hpr

private lemma mem_p1m3_or_ge {p : ℕ} (hp : p.Prime) (hlo : 97 ≤ p) (h6 : p % 6 = 1) :
    p ∈ p1m3 ∨ 1093 ≤ p := by
  by_cases hhi : p ≤ 1087
  · exact Or.inl (mem_of_chkPrimesIn _ 97 1087 p1m3 rfl chkPrimesIn_ok p hlo hhi (by omega)
      (isPrimeSmall_of_prime hp hlo))
  · exact Or.inr (by omega)

private lemma p1m3_sorted : p1m3.Pairwise (· < ·) := by decide
private lemma p1m3_ge2 : ∀ p ∈ p1m3, 2 ≤ p := by decide
private lemma p1m3_le1093 : ∀ p ∈ p1m3, p ≤ 1093 := by decide

private def prodK : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, x :: xs => x * prodK k xs

private def prodKm1 : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, x :: xs => (x - 1) * prodKm1 k xs

private def padCap (cap : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, [] => cap :: padCap cap k []
  | k + 1, x :: xs => x :: padCap cap k xs

private def chkLast (n s prev : ℕ) : Bool :=
  if 2 * n ≤ s then true
  else
    let d := 2 * n - s
    let okE (E : ℕ) : Bool :=
      if s < E then true
      else if (s - E) % d != 0 then true
      else
        let p := (s - E) / d
        !(prev < p && p % 6 == 1 && n * p < 10^21)
    okE 2 && okE 22

private def chkRec (rem n s prev : ℕ) (ps : List ℕ) (cap : ℕ) : Bool :=
  match rem with
  | 0 => true
  | 1 => chkLast n s prev
  | r + 2 =>
    match ps with
    | [] => decide (10^21 ≤ n * cap ^ (r + 2) ∨ s * cap ^ (r + 2) ≤ 2 * n * (cap - 1) ^ (r + 2))
    | p :: rest =>
      let pad := padCap cap (r + 2) (p :: rest)
      if 10^21 ≤ n * prodK (r + 2) pad then true
      else if s * prodK (r + 2) pad ≤ 2 * n * prodKm1 (r + 2) pad then true
      else chkRec (r + 1) (n * p) (s * (p + 1)) p rest cap &&
           chkRec (r + 2) n s prev rest cap

private lemma chkRec_step {r n s prev p cap : ℕ} {rest : List ℕ}
    (h1 : chkRec (r + 1) (n * p) (s * (p + 1)) p rest cap = true)
    (h2 : chkRec (r + 2) n s prev rest cap = true) :
    chkRec (r + 2) n s prev (p :: rest) cap = true := by
  unfold chkRec
  dsimp only
  split_ifs <;> simp [h1, h2]

private lemma mul_ratio_le {p q : ℕ} (hq : 1 ≤ q) (h : q ≤ p) :
    (p + 1) * (q - 1) ≤ p * q := by
  have h1 : (p + 1) * (q - 1) + (p + 1) = (p + 1) * q := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
  nlinarith

private lemma prod_ratio_le_pad : ∀ (ys ps : List ℕ) (cap : ℕ),
    ys.Pairwise (· < ·) →
    ps.Pairwise (· < ·) →
    (∀ y ∈ ys, y ∈ ps ∨ cap ≤ y) →
    (∀ p ∈ ps, 2 ≤ p) →
    2 ≤ cap →
    (∀ p ∈ ps, p ≤ cap) →
    (ys.map (· + 1)).prod * prodKm1 ys.length (padCap cap ys.length ps) ≤
      ys.prod * prodK ys.length (padCap cap ys.length ps) ∧
    prodK ys.length (padCap cap ys.length ps) ≤ ys.prod ∧
    0 < prodKm1 ys.length (padCap cap ys.length ps) := by
  intro ys
  induction ys with
  | nil =>
    intro ps cap _ _ _ _ _ _
    simp [prodK, prodKm1, padCap]
  | cons y ys ih =>
    intro ps cap hys hps hmem hp2 hcap2 hple
    have hy_lt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hys).1
    have hys' : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hys).2
    cases ps with
    | nil =>
      have hy_ge : cap ≤ y := (hmem y List.mem_cons_self).resolve_left (by simp)
      have hsub := ih [] cap hys' List.Pairwise.nil
        (fun z hz => Or.inr (le_trans hy_ge (le_of_lt (hy_lt z hz))))
        (by simp) hcap2 (by simp)
      simp only [List.length_cons, padCap, prodK, prodKm1, List.map_cons, List.prod_cons]
      have hr : (y + 1) * (cap - 1) ≤ y * cap := mul_ratio_le (by omega) hy_ge
      refine ⟨?_, Nat.mul_le_mul hy_ge hsub.2.1, Nat.mul_pos (by omega) hsub.2.2⟩
      calc (y + 1) * (ys.map (· + 1)).prod * ((cap - 1) * prodKm1 ys.length (padCap cap ys.length []))
          = ((y + 1) * (cap - 1)) * ((ys.map (· + 1)).prod * prodKm1 ys.length (padCap cap ys.length [])) := by ring
        _ ≤ (y * cap) * (ys.prod * prodK ys.length (padCap cap ys.length [])) := Nat.mul_le_mul hr hsub.1
        _ = y * ys.prod * (cap * prodK ys.length (padCap cap ys.length [])) := by ring
    | cons p rest =>
      have hp_lt : ∀ q ∈ rest, p < q := (List.pairwise_cons.mp hps).1
      have hrest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hps).2
      have hpy : p ≤ y := by
        rcases hmem y List.mem_cons_self with h | h
        · rcases List.mem_cons.mp h with rfl | hr
          · exact le_rfl
          · exact le_of_lt (hp_lt y hr)
        · exact le_trans (hple p List.mem_cons_self) h
      have hmem_rest : ∀ z ∈ ys, z ∈ rest ∨ cap ≤ z := by
        intro z hz
        rcases hmem z (List.mem_cons_of_mem y hz) with h | h
        · rcases List.mem_cons.mp h with rfl | hr
          · exact absurd (hy_lt z hz) (not_lt_of_ge hpy)
          · exact Or.inl hr
        · exact Or.inr h
      have hsub := ih rest cap hys' hrest hmem_rest
        (fun q hq => hp2 q (List.mem_cons_of_mem p hq)) hcap2
        (fun q hq => hple q (List.mem_cons_of_mem p hq))
      have hp2_0 : 2 ≤ p := hp2 p List.mem_cons_self
      have hr : (y + 1) * (p - 1) ≤ y * p := mul_ratio_le (by omega) hpy
      simp only [List.length_cons, padCap, prodK, prodKm1, List.map_cons, List.prod_cons]
      refine ⟨?_, Nat.mul_le_mul hpy hsub.2.1, Nat.mul_pos (by omega) hsub.2.2⟩
      calc (y + 1) * (ys.map (· + 1)).prod * ((p - 1) * prodKm1 ys.length (padCap cap ys.length rest))
          = ((y + 1) * (p - 1)) * ((ys.map (· + 1)).prod * prodKm1 ys.length (padCap cap ys.length rest)) := by ring
        _ ≤ (y * p) * (ys.prod * prodK ys.length (padCap cap ys.length rest)) := Nat.mul_le_mul hr hsub.1
        _ = y * ys.prod * (p * prodK ys.length (padCap cap ys.length rest)) := by ring

private lemma prodK_padCap_nil (cap k : ℕ) : prodK k (padCap cap k []) = cap ^ k := by
  induction k with
  | zero => simp [prodK]
  | succ k ih => simp [prodK, padCap, pow_succ', ih]

private lemma prodKm1_padCap_nil (cap k : ℕ) : prodKm1 k (padCap cap k []) = (cap - 1) ^ k := by
  induction k with
  | zero => simp [prodKm1]
  | succ k ih => simp [prodKm1, padCap, pow_succ', ih]

private lemma chkLast_sound {n s prev p E : ℕ} (hchk : chkLast n s prev = true)
    (hdef : s < 2 * n) (hE : E = 2 ∨ E = 22) (heq : s * (p + 1) = 2 * n * p + E)
    (hprev : prev < p) (h6 : p % 6 = 1) (hlt : n * p < 10^21) : False := by
  unfold chkLast at hchk
  have hnd : ¬ 2 * n ≤ s := by omega
  simp only [hnd, ↓reduceIte, Bool.and_eq_true] at hchk
  have check_one : ∀ E',
      (if s < E' then true else if (s - E') % (2 * n - s) != 0 then true
       else !(prev < (s - E') / (2 * n - s) && ((s - E') / (2 * n - s)) % 6 == 1 &&
              n * ((s - E') / (2 * n - s)) < 10^21)) = true →
      s * (p + 1) = 2 * n * p + E' → False := by
    intro E' hok heq'
    have hmul : (2 * n - s) * p + E' = s := by
      have hsp : s * p ≤ 2 * n * p := Nat.mul_le_mul_right p (le_of_lt hdef)
      rw [Nat.sub_mul]
      have heq1 : s * p + s = 2 * n * p + E' := by linarith [heq']
      omega
    have hE_le : E' ≤ s := by omega
    have hns : ¬ s < E' := by omega
    have hsub : s - E' = (2 * n - s) * p := by omega
    have hdpos : 0 < 2 * n - s := by omega
    have hmod0 : (s - E') % (2 * n - s) = 0 := by rw [hsub, Nat.mul_mod_right]
    have hdiv : (s - E') / (2 * n - s) = p := by rw [hsub, Nat.mul_div_cancel_left p hdpos]
    simp only [hns, ↓reduceIte, hmod0, bne_self_eq_false, hdiv] at hok
    have htrue : (decide (prev < p) && p % 6 == 1 && decide (n * p < 10^21)) = true := by
      simp [hprev, h6]; exact hlt
    rw [htrue] at hok
    exact absurd hok (by decide)
  rcases hE with rfl | rfl
  · exact check_one 2 hchk.1 heq
  · exact check_one 22 hchk.2 heq

private lemma chkRec_sound_aux : ∀ (fuel rem n s prev : ℕ) (ps : List ℕ) (cap : ℕ),
    rem + ps.length = fuel →
    chkRec rem n s prev ps cap = true →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, 2 ≤ p) →
    2 ≤ cap →
    (∀ p ∈ ps, p ≤ cap) →
    ∀ (ys : List ℕ) (E : ℕ),
      ys.length = rem →
      ys.Pairwise (· < ·) →
      (∀ y ∈ ys, prev < y) →
      (∀ y ∈ ys, y ∈ ps ∨ cap ≤ y) →
      (∀ y ∈ ys, y % 6 = 1) →
      n * ys.prod < 10^21 →
      (E = 2 ∨ E = 22) →
      s * (ys.map (· + 1)).prod = 2 * n * ys.prod + E →
      s * (ys.dropLast.map (· + 1)).prod < 2 * n * ys.dropLast.prod →
      False := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro rem n s prev ps cap hfuel hchk hps hp2 hcap2 hple ys E hlen hys hprev hmem h6 hlt hE heq hdef
    match rem with
    | 0 =>
      cases ys with
      | nil =>
        simp only [List.map_nil, List.prod_nil, mul_one, List.dropLast_nil] at heq hdef
        omega
      | cons _ _ => simp at hlen
    | 1 =>
      match ys with
      | [p] =>
        unfold chkRec at hchk
        simp only [List.map_singleton, List.prod_singleton, List.dropLast_singleton,
          List.map_nil, List.prod_nil, mul_one] at heq hlt hdef
        exact chkLast_sound hchk hdef hE heq (hprev p (by simp)) (h6 p (by simp)) hlt
    | r + 2 =>
      unfold chkRec at hchk
      have hpr := prod_ratio_le_pad ys ps cap hys hps hmem hp2 hcap2 hple
      have hpad_len : ys.length = r + 2 := hlen
      rw [hpad_len] at hpr
      cases ps with
      | nil =>
        simp only [decide_eq_true_eq] at hchk
        rw [prodK_padCap_nil, prodKm1_padCap_nil] at hpr
        rcases hchk with hbig | hlo
        · have : n * cap ^ (r + 2) ≤ n * ys.prod := Nat.mul_le_mul_left n hpr.2.1
          omega
        · have h3 : (s * (ys.map (· + 1)).prod) * (cap - 1) ^ (r + 2) ≤
              (2 * n * ys.prod) * (cap - 1) ^ (r + 2) := by
            calc (s * (ys.map (· + 1)).prod) * (cap - 1) ^ (r + 2)
                = s * ((ys.map (· + 1)).prod * (cap - 1) ^ (r + 2)) := by ring
              _ ≤ s * (ys.prod * cap ^ (r + 2)) := Nat.mul_le_mul_left s hpr.1
              _ = ys.prod * (s * cap ^ (r + 2)) := by ring
              _ ≤ ys.prod * (2 * n * (cap - 1) ^ (r + 2)) := Nat.mul_le_mul_left ys.prod hlo
              _ = (2 * n * ys.prod) * (cap - 1) ^ (r + 2) := by ring
          have hle_fin : s * (ys.map (· + 1)).prod ≤ 2 * n * ys.prod :=
            Nat.le_of_mul_le_mul_right h3 hpr.2.2
          rcases hE with rfl | rfl <;> omega
      | cons p rest =>
        dsimp only at hchk
        set pad := padCap cap (r + 2) (p :: rest)
        by_cases hbig : 10^21 ≤ n * prodK (r + 2) pad
        · have : n * prodK (r + 2) pad ≤ n * ys.prod := Nat.mul_le_mul_left n hpr.2.1
          omega
        · simp only [hbig, ↓reduceIte] at hchk
          by_cases hlo : s * prodK (r + 2) pad ≤ 2 * n * prodKm1 (r + 2) pad
          · have h3 : (s * (ys.map (· + 1)).prod) * prodKm1 (r + 2) pad ≤
                (2 * n * ys.prod) * prodKm1 (r + 2) pad := by
              calc (s * (ys.map (· + 1)).prod) * prodKm1 (r + 2) pad
                  = s * ((ys.map (· + 1)).prod * prodKm1 (r + 2) pad) := by ring
                _ ≤ s * (ys.prod * prodK (r + 2) pad) := Nat.mul_le_mul_left s hpr.1
                _ = ys.prod * (s * prodK (r + 2) pad) := by ring
                _ ≤ ys.prod * (2 * n * prodKm1 (r + 2) pad) := Nat.mul_le_mul_left ys.prod hlo
                _ = (2 * n * ys.prod) * prodKm1 (r + 2) pad := by ring
            have hle_fin : s * (ys.map (· + 1)).prod ≤ 2 * n * ys.prod :=
              Nat.le_of_mul_le_mul_right h3 hpr.2.2
            rcases hE with rfl | rfl <;> omega
          · simp only [hlo, ↓reduceIte, Bool.and_eq_true] at hchk
            have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hps).2
            have hp_lt : ∀ q ∈ rest, p < q := (List.pairwise_cons.mp hps).1
            have hrest_2 : ∀ q ∈ rest, 2 ≤ q := fun q hq => hp2 q (List.mem_cons_of_mem p hq)
            have hrest_le : ∀ q ∈ rest, q ≤ cap := fun q hq => hple q (List.mem_cons_of_mem p hq)
            cases ys with
            | nil => simp at hlen
            | cons y yt =>
              have hy_lt : ∀ z ∈ yt, y < z := (List.pairwise_cons.mp hys).1
              have hyt_pw : yt.Pairwise (· < ·) := (List.pairwise_cons.mp hys).2
              by_cases hyp : y = p
              · rw [hyp] at hlt heq hdef hmem h6 hy_lt hys
                have hyt_ne : yt ≠ [] := by intro h0; subst h0; simp at hlen
                have hdl : (p :: yt).dropLast = p :: yt.dropLast := List.dropLast_cons_of_ne_nil hyt_ne
                rw [hdl] at hdef
                simp only [List.map_cons, List.prod_cons] at hdef
                have hmem_t : ∀ z ∈ yt, z ∈ rest ∨ cap ≤ z := by
                  intro z hz
                  rcases hmem z (List.mem_cons_of_mem p hz) with h | h
                  · rcases List.mem_cons.mp h with rfl | hr
                    · exact absurd (hy_lt z hz) (lt_irrefl _)
                    · exact Or.inl hr
                  · exact Or.inr h
                exact ih ((r + 1) + rest.length) (by simp only [List.length_cons] at hfuel; omega)
                  (r + 1) (n * p) (s * (p + 1)) p rest cap rfl hchk.1
                  hrest_pw hrest_2 hcap2 hrest_le yt E (by simpa using hlen) hyt_pw hy_lt hmem_t
                  (fun z hz => h6 z (List.mem_cons_of_mem p hz))
                  (by simp only [List.prod_cons] at hlt; linarith) hE
                  (by simp only [List.map_cons, List.prod_cons] at heq; linarith)
                  (by linarith)
              · have hmem_all : ∀ z ∈ y :: yt, z ∈ rest ∨ cap ≤ z := by
                  intro z hz
                  rcases hmem z hz with h | h
                  · rcases List.mem_cons.mp h with hpz | hr
                    · rcases List.mem_cons.mp hz with hzy | hzt
                      · exact absurd (hzy.symm.trans hpz) hyp
                      · have hpy : p < y := by
                          rcases hmem y List.mem_cons_self with hy1 | hy2
                          · rcases List.mem_cons.mp hy1 with hyp' | hyr
                            · exact absurd hyp' hyp
                            · exact hp_lt y hyr
                          · exact lt_of_le_of_ne (le_trans (hple p List.mem_cons_self) hy2) (Ne.symm hyp)
                        exact absurd (hpz ▸ hy_lt z hzt) (not_lt_of_gt hpy)
                    · exact Or.inl hr
                  · exact Or.inr h
                exact ih ((r + 2) + rest.length) (by simp only [List.length_cons] at hfuel; omega)
                  (r + 2) n s prev rest cap rfl hchk.2
                  hrest_pw hrest_2 hcap2 hrest_le (y :: yt) E hlen hys hprev hmem_all h6 hlt hE heq hdef

private lemma chkRec_sound (rem n s prev : ℕ) (ps : List ℕ) (cap : ℕ)
    (hchk : chkRec rem n s prev ps cap = true)
    (hps : ps.Pairwise (· < ·)) (hp2 : ∀ p ∈ ps, 2 ≤ p) (hcap2 : 2 ≤ cap) (hple : ∀ p ∈ ps, p ≤ cap)
    (ys : List ℕ) (E : ℕ)
    (hlen : ys.length = rem) (hys : ys.Pairwise (· < ·)) (hprev : ∀ y ∈ ys, prev < y)
    (hmem : ∀ y ∈ ys, y ∈ ps ∨ cap ≤ y) (h6 : ∀ y ∈ ys, y % 6 = 1)
    (hlt : n * ys.prod < 10^21) (hE : E = 2 ∨ E = 22)
    (heq : s * (ys.map (· + 1)).prod = 2 * n * ys.prod + E)
    (hdef : s * (ys.dropLast.map (· + 1)).prod < 2 * n * ys.dropLast.prod) : False :=
  chkRec_sound_aux (rem + ps.length) rem n s prev ps cap rfl hchk hps hp2 hcap2 hple ys E hlen hys hprev hmem h6 hlt hE heq hdef

private theorem chk_22_p97 : chkRec 4 (100100025 * 97) (194110189 * 98) 97 (p1m3.drop 1) 1093 = true := by decide +kernel
private theorem chk_22_p103 : chkRec 4 (100100025 * 103) (194110189 * 104) 103 (p1m3.drop 2) 1093 = true := by decide +kernel
private theorem chk_22_p109 : chkRec 4 (100100025 * 109) (194110189 * 110) 109 (p1m3.drop 3) 1093 = true := by decide +kernel
private theorem chk_22_p127 : chkRec 4 (100100025 * 127) (194110189 * 128) 127 (p1m3.drop 4) 1093 = true := by decide +kernel
private theorem chk_22_p139 : chkRec 4 (100100025 * 139) (194110189 * 140) 139 (p1m3.drop 5) 1093 = true := by decide +kernel
private theorem chk_22_hi : chkRec 5 100100025 194110189 0 (p1m3.drop 5) 1093 = true := by decide +kernel
private theorem chk_42_p97 : chkRec 4 (2502500625 * 97) (4890324439 * 98) 97 (p1m3.drop 1) 1093 = true := by decide +kernel
private theorem chk_42_p103 : chkRec 4 (2502500625 * 103) (4890324439 * 104) 103 (p1m3.drop 2) 1093 = true := by decide +kernel
private theorem chk_42_p109 : chkRec 4 (2502500625 * 109) (4890324439 * 110) 109 (p1m3.drop 3) 1093 = true := by decide +kernel
private theorem chk_42_p127 : chkRec 4 (2502500625 * 127) (4890324439 * 128) 127 (p1m3.drop 4) 1093 = true := by decide +kernel
private theorem chk_42_p139 : chkRec 4 (2502500625 * 139) (4890324439 * 140) 139 (p1m3.drop 5) 1093 = true := by decide +kernel
private theorem chk_42_p151 : chkRec 4 (2502500625 * 151) (4890324439 * 152) 151 (p1m3.drop 6) 1093 = true := by decide +kernel
private theorem chk_42_p157 : chkRec 4 (2502500625 * 157) (4890324439 * 158) 157 (p1m3.drop 7) 1093 = true := by decide +kernel
private theorem chk_42_p163 : chkRec 4 (2502500625 * 163) (4890324439 * 164) 163 (p1m3.drop 8) 1093 = true := by decide +kernel
private theorem chk_42_p181 : chkRec 4 (2502500625 * 181) (4890324439 * 182) 181 (p1m3.drop 9) 1093 = true := by decide +kernel
private theorem chk_42_hi : chkRec 5 2502500625 4890324439 0 (p1m3.drop 9) 1093 = true := by decide +kernel
private theorem chk_22_q101 : chkRec 4 1021120355025 1999917277267 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q107 : chkRec 4 1146045186225 2243331454273 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q113 : chkRec 4 1278177219225 2500721564887 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q131 : chkRec 4 1717816529025 3356747498377 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q137 : chkRec 4 1878777369225 3670041343423 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q149 : chkRec 4 2222320655025 4338556834339 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q167 : chkRec 4 2791689597225 5446149572773 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q173 : chkRec 4 2995893648225 5843299019467 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q179 : chkRec 4 3207304901025 6254424399769 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q191 : chkRec 4 3651749012025 7118602961197 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q197 : chkRec 4 3884781870225 7571656142323 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q227 : chkRec 4 5158054188225 10046561052073 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q233 : chkRec 4 5434330257225 10583469834847 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q239 : chkRec 4 5717813528025 11134354551229 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q251 : chkRec 4 6306401675025 12278051784817 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q257 : chkRec 4 6611506551225 12870864302023 0 p1m3 1093 = true := by decide +kernel
private theorem chk_22_q263 : chkRec 4 6923818629225 13477652752837 0 p1m3 1093 = true := by decide +kernel

private lemma chk_22_ok : chkRec 5 100100025 194110189 0 p1m3 1093 = true :=
  chkRec_step chk_22_p97 (chkRec_step chk_22_p103 (chkRec_step chk_22_p109 (chkRec_step chk_22_p127 (chkRec_step chk_22_p139 chk_22_hi))))

private lemma chk_42_ok : chkRec 5 2502500625 4890324439 0 p1m3 1093 = true :=
  chkRec_step chk_42_p97 (chkRec_step chk_42_p103 (chkRec_step chk_42_p109 (chkRec_step chk_42_p127
    (chkRec_step chk_42_p139 (chkRec_step chk_42_p151 (chkRec_step chk_42_p157 (chkRec_step chk_42_p163 (chkRec_step chk_42_p181 chk_42_hi))))))))

private lemma chk_22_q_ok {q : ℕ} (hq : q ∈ ([101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263] : List ℕ)) :
    chkRec 4 (100100025 * (q * q)) (194110189 * (1 + q + q * q)) 0 p1m3 1093 = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chk_22_q101
  · exact chk_22_q107
  · exact chk_22_q113
  · exact chk_22_q131
  · exact chk_22_q137
  · exact chk_22_q149
  · exact chk_22_q167
  · exact chk_22_q173
  · exact chk_22_q179
  · exact chk_22_q191
  · exact chk_22_q197
  · exact chk_22_q227
  · exact chk_22_q233
  · exact chk_22_q239
  · exact chk_22_q251
  · exact chk_22_q257
  · exact chk_22_q263

private lemma mem_q2m3_chk : (List.range 163).all (fun i =>
    let x := 101 + i
    if x % 3 == 2 && isPrimeSmall x then
      x ∈ ([101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263] : List ℕ)
    else true) = true := by decide +kernel

private lemma mem_q2m3 {q : ℕ} (hq : q.Prime) (hlo : 101 ≤ q) (hhi : q ≤ 263) (h2 : q % 3 = 2) :
    q ∈ ([101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263] : List ℕ) := by
  have hok := List.all_eq_true.mp mem_q2m3_chk (q - 101) (List.mem_range.mpr (by omega))
  have hx : 101 + (q - 101) = q := by omega
  dsimp only at hok
  rw [hx] at hok
  have hp := isPrimeSmall_of_prime hq (by omega)
  simp only [h2, beq_self_eq_true, hp, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hok
  exact hok

private lemma sig_prime_sq {p : ℕ} (hp : p.Prime) : sig (p ^ 2) = 1 + p + p * p := by
  rw [sig_pow_succ hp 1, pow_one, sig_prime hp]; ring

private lemma sig_B_eq : sig 4352175 = 8424312 := by
  have h1 : (4352175 : ℕ) = 3^2 * 5^2 * 23 * 29^2 := by norm_num
  rw [h1, sig_mul (by norm_num), sig_mul (by norm_num), sig_mul (by norm_num)]
  have s3 : sig (3^2) = 13 := by rw [sig_prime_sq (by norm_num)]
  have s5 : sig (5^2) = 31 := by rw [sig_prime_sq (by norm_num)]
  have s23 : sig 23 = 24 := by rw [sig_prime (by norm_num)]
  have s29 : sig (29^2) = 871 := by rw [sig_prime_sq (by norm_num)]
  rw [s3, s5, s23, s29]

private lemma next_prime_101 {p q : ℕ} (hq : q.Prime) (hp : 97 ≤ p) (hlt : p < q) : 101 ≤ q := by
  have h98 : 98 ≤ q := by omega
  by_contra h; interval_cases q <;> norm_num at hq

private lemma next_prime_103 {p q : ℕ} (hq : q.Prime) (hp : 101 ≤ p) (hlt : p < q) : 103 ≤ q := by
  have h102 : 102 ≤ q := by omega
  by_contra h; interval_cases q; norm_num at hq

private lemma next_prime_107 {p q : ℕ} (hq : q.Prime) (hp : 103 ≤ p) (hlt : p < q) : 107 ≤ q := by
  have h104 : 104 ≤ q := by omega
  by_contra h; interval_cases q <;> norm_num at hq

private lemma next_prime_109 {p q : ℕ} (hq : q.Prime) (hp : 107 ≤ p) (hlt : p < q) : 109 ≤ q := by
  have h108 : 108 ≤ q := by omega
  by_contra h; interval_cases q; norm_num at hq

private lemma sig_S22_eq : sig (3^2) * sig (5^2) * sig (23^2) * sig (29^2) = 194110189 := by
  have s3 : sig (3^2) = 13 := by rw [sig_prime_sq (by norm_num)]
  have s5 : sig (5^2) = 31 := by rw [sig_prime_sq (by norm_num)]
  have s23 : sig (23^2) = 553 := by rw [sig_prime_sq (by norm_num)]
  have s29 : sig (29^2) = 871 := by rw [sig_prime_sq (by norm_num)]
  rw [s3, s5, s23, s29]

private lemma sig_S42_eq : sig (3^2) * sig (5^4) * sig (23^2) * sig (29^2) = 4890324439 := by
  have s3 : sig (3^2) = 13 := by rw [sig_prime_sq (by norm_num)]
  have s5 : sig (5^4) = 781 := by
    rw [sig_pow_succ (by norm_num) 3, sig_pow_succ (by norm_num) 2,
      sig_pow_succ (by norm_num) 1, pow_one, sig_prime (by norm_num)]
  have s23 : sig (23^2) = 553 := by rw [sig_prime_sq (by norm_num)]
  have s29 : sig (29^2) = 871 := by rw [sig_prime_sq (by norm_num)]
  rw [s3, s5, s23, s29]

private lemma next_1m3_103 {a b : ℕ} (hb : b.Prime) (ha : 97 ≤ a) (hab : a < b) (mb : b % 3 = 1) : 103 ≤ b := by
  have : 98 ≤ b := by omega
  by_contra h; interval_cases b
  all_goals first | omega | (exact False.elim (by norm_num at hb))

private lemma next_1m3_109 {a b : ℕ} (hb : b.Prime) (ha : 103 ≤ a) (hab : a < b) (mb : b % 3 = 1) : 109 ≤ b := by
  have : 104 ≤ b := by omega
  by_contra h; interval_cases b
  all_goals first | omega | (exact False.elim (by norm_num at hb))

private lemma next_1m3_127 {a b : ℕ} (hb : b.Prime) (ha : 109 ≤ a) (hab : a < b) (mb : b % 3 = 1) : 127 ≤ b := by
  have : 110 ≤ b := by omega
  by_contra h; interval_cases b
  all_goals first | omega | (exact False.elim (by norm_num at hb))

private lemma next_1m3_139 {a b : ℕ} (hb : b.Prime) (ha : 127 ≤ a) (hab : a < b) (mb : b % 3 = 1) : 139 ≤ b := by
  have : 128 ≤ b := by omega
  by_contra h; interval_cases b
  all_goals first | omega | (exact False.elim (by norm_num at hb))

private lemma dv_of_fac {x y z : ℕ} (h : z = x * y) : x ∣ z := ⟨y, h⟩

private lemma all_1m3_min (a b c d e : ℕ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (ha0 : 91 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (mb : b % 3 = 1) (mc : c % 3 = 1) (md : d % 3 = 1) (me : e % 3 = 1) :
    97 * 103 * 109 * 127 * 139 ≤ a * b * c * d * e := by
  have ha' : 97 ≤ a := prime_ge_97 ha ha0
  have hb' : 103 ≤ b := next_1m3_103 hb ha' hab mb
  have hc' : 109 ≤ c := next_1m3_109 hc hb' hbc mc
  have hd' : 127 ≤ d := next_1m3_127 hd hc' hcd md
  have he' : 139 ≤ e := next_1m3_139 he hd' hde me
  gcongr

private lemma sig_B22_eq : sig 100100025 = 194110189 := by
  have h1 : (100100025 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 := by norm_num
  rw [h1, sig_mul (by norm_num), sig_mul (by norm_num), sig_mul (by norm_num)]
  exact sig_S22_eq

private lemma kill_q_91 {n E : ℕ} (hlt : n < 10^21) (hE2 : E = 2 ∨ E = 22) (hEeq : 2 * n + E = sig n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (q a b c d : ℕ)
    (Pq : q.Prime) (Pa : a.Prime) (Pb : b.Prime) (Pc : c.Prime) (Pd : d.Prime)
    (Oa : Odd a) (Ob : Odd b) (Oc : Odd c) (Od : Odd d)
    (hq91 : 91 ≤ q) (ha91 : 91 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (mq : q % 3 = 2) (ma : a % 3 = 1) (mb : b % 3 = 1) (mc : c % 3 = 1) (md : d % 3 = 1)
    (hna : q ≠ a) (hnb : q ≠ b) (hnc : q ≠ c)
    (hn_q : n = 100100025 * (q * q) * (a * b * c * d))
    (hs_q : sig n = 194110189 * (1 + q + q * q) * ((a + 1) * (b + 1) * (c + 1) * (d + 1))) :
    False := by
  have hq101 : 101 ≤ q := prime_2m3_ge_101 Pq hq91 mq
  have ha97 : 97 ≤ a := prime_ge_97 Pa ha91
  have habcd_ge : 97 * 103 * 109 * 127 ≤ a * b * c * d := by
    have hb' : 103 ≤ b := next_1m3_103 Pb ha97 hab mb
    have hc' : 109 ≤ c := next_1m3_109 Pc hb' hbc mc
    have hd' : 127 ≤ d := next_1m3_127 Pd hc' hcd md
    gcongr
  have hq263 : q ≤ 263 := by
    by_contra hgt
    have h264 : 264 ≤ q := by omega
    have hq269 : 269 ≤ q := by
      by_contra hlt2; interval_cases q
      all_goals omega
    have hge : 100100025 * (269 * 269) * (97 * 103 * 109 * 127) ≤ n := by rw [hn_q]; gcongr
    have hbd : 10^21 ≤ 100100025 * (269 * 269) * (97 * 103 * 109 * 127) := by norm_num
    exact absurd (le_trans hbd hge) (not_le_of_gt hlt)
  have hchk := chk_22_q_ok (mem_q2m3 Pq hq101 hq263 mq)
  have h6a := prime_mod6_1 Oa ma
  have h6b := prime_mod6_1 Ob mb
  have h6c := prime_mod6_1 Oc mc
  have h6d := prime_mod6_1 Od md
  have hdef_3 : 194110189 * (1 + q + q * q) * ((a + 1) * (b + 1) * (c + 1)) <
      2 * (100100025 * (q * q) * (a * b * c)) := by
    have hd_mem : 100100025 * (q * q) * (a * b * c) ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨d, by rw [hn_q]; ring⟩, ?_⟩
      rw [hn_q]
      have hd1 : 1 < d := Pd.one_lt
      have hpos : 0 < 100100025 * (q * q) * (a * b * c) :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos Pq.pos Pq.pos))
          (Nat.mul_pos (Nat.mul_pos Pa.pos Pb.pos) Pc.pos)
      nlinarith
    have dd := hdef _ hd_mem
    unfold Nat.Deficient at dd
    have hsd : sig (100100025 * (q * q) * (a * b * c)) =
        194110189 * (1 + q + q * q) * ((a + 1) * (b + 1) * (c + 1)) := by
      have hcp_b : ∀ x : ℕ, x.Prime → 91 ≤ x → Nat.Coprime 100100025 x := by
        intro x hx hx91
        rw [show (100100025 : ℕ) = 3^2 * 5^2 * 23^2 * 29^2 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hx).mpr (by omega)))
              (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hx).mpr (by omega))))
            (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hx).mpr (by omega))))
          (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hx).mpr (by omega)))
      have cp_pq : ∀ x : ℕ, x.Prime → q ≠ x → Nat.Coprime (q * q) x :=
        fun x hx hne => (show q * q = q^2 by ring) ▸ Nat.Coprime.pow_left 2 ((Nat.coprime_primes Pq hx).mpr hne)
      have hqq : sig (q * q) = 1 + q + q * q := by
        rw [show q * q = q^2 by ring, sig_prime_sq Pq]; ring
      have hBqq : Nat.Coprime 100100025 (q * q) := by
        have := Nat.Coprime.pow_right 2 (hcp_b q Pq hq91)
        rwa [show q^2 = q * q by ring] at this
      have hBq_abc : Nat.Coprime (100100025 * (q * q)) (a * b * c) :=
        ((hcp_b a Pa ha91).mul_left (cp_pq a Pa hna)).mul_right
          ((hcp_b b Pb (by omega)).mul_left (cp_pq b Pb hnb)) |>.mul_right
          ((hcp_b c Pc (by omega)).mul_left (cp_pq c Pc hnc))
      have ha_bc : Nat.Coprime (a * b) c :=
        ((Nat.coprime_primes Pa Pc).mpr (by omega)).mul_left ((Nat.coprime_primes Pb Pc).mpr (by omega))
      have ha_b : Nat.Coprime a b := (Nat.coprime_primes Pa Pb).mpr (by omega)
      rw [sig_mul hBq_abc, sig_mul hBqq, sig_mul ha_bc, sig_mul ha_b,
        sig_B22_eq, hqq, sig_prime Pa, sig_prime Pb, sig_prime Pc]
      ring
    rw [sig_eq] at hsd
    omega
  exact chkRec_sound 4 (100100025 * (q * q)) (194110189 * (1 + q + q * q)) 0 p1m3 1093 hchk
    p1m3_sorted p1m3_ge2 (by omega) p1m3_le1093
    [a, b, c, d] E (by simp)
    (by simp [hab, hbc, hcd, lt_trans hab hbc, lt_trans (lt_trans hab hbc) hcd, lt_trans hbc hcd])
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl <;> omega)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl
        · exact mem_p1m3_or_ge Pa ha97 h6a
        · exact mem_p1m3_or_ge Pb (by omega) h6b
        · exact mem_p1m3_or_ge Pc (by omega) h6c
        · exact mem_p1m3_or_ge Pd (by omega) h6d)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl <;> assumption)
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; rw [hn_q] at hlt; linarith)
    hE2
    (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have : 194110189 * (1 + q + q * q) * ((a + 1) * ((b + 1) * ((c + 1) * (d + 1)))) = sig n := by
          rw [hs_q]; ring
        have : 2 * (100100025 * (q * q)) * (a * (b * (c * d))) = 2 * n := by
          rw [hn_q]; ring
        linarith [hEeq])
    (by simp only [List.dropLast, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        linarith)

private lemma all_e1_contra_91 {n E e5 p1 p2 p3 p4 p5 : ℕ}
    (hlt : n < 10^21) (hE2 : E = 2 ∨ E = 22) (hEeq : 2 * n + E = sig n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime)
    (O1 : Odd p1) (O2 : Odd p2) (O3 : Odd p3) (O4 : Odd p4) (O5 : Odd p5)
    (hp1_ge : 97 ≤ p1) (h12 : p1 < p2) (h23' : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (m1 : p1 % 3 = 1) (m2 : p2 % 3 = 1) (m3 : p3 % 3 = 1) (m4 : p4 % 3 = 1) (m5 : p5 % 3 = 1)
    (he5_c : e5 = 2 ∨ e5 = 4)
    (hn_e1 : n = 3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4 * p5)
    (hs_e1 : sig n = sig (3^2) * sig (5^e5) * sig (23^2) * sig (29^2) *
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) : False := by
  have h6_1 := prime_mod6_1 O1 m1
  have h6_2 := prime_mod6_1 O2 m2
  have h6_3 := prime_mod6_1 O3 m3
  have h6_4 := prime_mod6_1 O4 m4
  have h6_5 := prime_mod6_1 O5 m5
  have hdef_m4 : sig (3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4) <
      2 * (3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4) := by
    have hmem : 3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p5, by rw [hn_e1]⟩, ?_⟩
      rw [hn_e1]
      have hpos : 0 < 3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (by norm_num) (pow_pos (by norm_num) e5)) (by norm_num)) (by norm_num)) P1.pos) P2.pos) P3.pos) P4.pos
      have hp51 : 1 < p5 := P5.one_lt
      nlinarith
    have dd := hdef _ hmem
    unfold Nat.Deficient at dd
    rw [sig_eq]; omega
  have hsig_m4 : sig (3^2 * 5^e5 * 23^2 * 29^2 * p1 * p2 * p3 * p4) =
      sig (3^2) * sig (5^e5) * sig (23^2) * sig (29^2) *
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    have cp_pw : ∀ a b e f, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a^e) (b^f) :=
      fun a b e f ha hb hne => Nat.Coprime.pow e f ((Nat.coprime_primes ha hb).mpr hne)
    have hsp : ∀ q : ℕ, q.Prime → sig q = q + 1 := fun q hq => by rw [sig_prime hq]; ring
    have c_b : ∀ q : ℕ, q.Prime → 91 ≤ q → Nat.Coprime (3^2 * 5^e5 * 23^2 * 29^2) q := fun q hq hq91 =>
      (((Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hq).mpr (by omega))).mul_left
        (Nat.Coprime.pow_left e5 ((Nat.coprime_primes (by norm_num) hq).mpr (by omega)))).mul_left
        (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hq).mpr (by omega)))).mul_left
        (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by norm_num) hq).mpr (by omega)))
    rw [sig_mul (((c_b p4 P4 (by omega)).mul_left ((Nat.coprime_primes P1 P4).mpr (by omega))).mul_left
      ((Nat.coprime_primes P2 P4).mpr (by omega)) |>.mul_left ((Nat.coprime_primes P3 P4).mpr (by omega)))]
    rw [sig_mul (((c_b p3 P3 (by omega)).mul_left ((Nat.coprime_primes P1 P3).mpr (by omega))).mul_left
      ((Nat.coprime_primes P2 P3).mpr (by omega)))]
    rw [sig_mul ((c_b p2 P2 (by omega)).mul_left ((Nat.coprime_primes P1 P2).mpr (by omega)))]
    rw [sig_mul (c_b p1 P1 (by omega))]
    rw [sig_mul (((cp_pw 3 29 2 2 (by norm_num) (by norm_num) (by norm_num)).mul_left
      (cp_pw 5 29 e5 2 (by norm_num) (by norm_num) (by norm_num))).mul_left
      (cp_pw 23 29 2 2 (by norm_num) (by norm_num) (by norm_num)))]
    rw [sig_mul ((cp_pw 3 23 2 2 (by norm_num) (by norm_num) (by norm_num)).mul_left
      (cp_pw 5 23 e5 2 (by norm_num) (by norm_num) (by norm_num)))]
    rw [sig_mul (cp_pw 3 5 2 e5 (by norm_num) (by norm_num) (by norm_num))]
    rw [hsp p1 P1, hsp p2 P2, hsp p3 P3, hsp p4 P4]
  rcases he5_c with he5_2 | he5_4
  · have hB22_eq : 3^2 * 5^2 * 23^2 * 29^2 = 100100025 := by norm_num
    exact chkRec_sound 5 100100025 194110189 0 p1m3 1093 chk_22_ok p1m3_sorted p1m3_ge2 (by omega) p1m3_le1093
      [p1, p2, p3, p4, p5] E (by simp)
      (by simp [h12, h23', h34, h45, lt_trans h12 h23', lt_trans (lt_trans h12 h23') h34,
            lt_trans (lt_trans (lt_trans h12 h23') h34) h45,
            lt_trans h23' h34, lt_trans (lt_trans h23' h34) h45, lt_trans h34 h45])
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl <;> omega)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl
          · exact mem_p1m3_or_ge P1 hp1_ge h6_1
          · exact mem_p1m3_or_ge P2 (by omega) h6_2
          · exact mem_p1m3_or_ge P3 (by omega) h6_3
          · exact mem_p1m3_or_ge P4 (by omega) h6_4
          · exact mem_p1m3_or_ge P5 (by omega) h6_5)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [hn_e1, he5_2, hB22_eq] at hlt; simp only [List.prod_cons, List.prod_nil, mul_one]; linarith)
      hE2
      (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have h1s : 194110189 * ((p1 + 1) * ((p2 + 1) * ((p3 + 1) * ((p4 + 1) * (p5 + 1))))) = sig n := by
            rw [hs_e1, he5_2, sig_S22_eq]; ring
          have h1n : 2 * 100100025 * (p1 * (p2 * (p3 * (p4 * p5)))) = 2 * n := by
            rw [hn_e1, he5_2, hB22_eq]; ring
          linarith [hEeq])
      (by simp only [List.dropLast, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [hsig_m4, he5_2, sig_S22_eq, hB22_eq] at hdef_m4; linarith)
  · have hB42_eq : 3^2 * 5^4 * 23^2 * 29^2 = 2502500625 := by norm_num
    exact chkRec_sound 5 2502500625 4890324439 0 p1m3 1093 chk_42_ok p1m3_sorted p1m3_ge2 (by omega) p1m3_le1093
      [p1, p2, p3, p4, p5] E (by simp)
      (by simp [h12, h23', h34, h45, lt_trans h12 h23', lt_trans (lt_trans h12 h23') h34,
            lt_trans (lt_trans (lt_trans h12 h23') h34) h45,
            lt_trans h23' h34, lt_trans (lt_trans h23' h34) h45, lt_trans h34 h45])
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl <;> omega)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl
          · exact mem_p1m3_or_ge P1 hp1_ge h6_1
          · exact mem_p1m3_or_ge P2 (by omega) h6_2
          · exact mem_p1m3_or_ge P3 (by omega) h6_3
          · exact mem_p1m3_or_ge P4 (by omega) h6_4
          · exact mem_p1m3_or_ge P5 (by omega) h6_5)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [hn_e1, he5_4, hB42_eq] at hlt; simp only [List.prod_cons, List.prod_nil, mul_one]; linarith)
      hE2
      (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have h1s : 4890324439 * ((p1 + 1) * ((p2 + 1) * ((p3 + 1) * ((p4 + 1) * (p5 + 1))))) = sig n := by
            rw [hs_e1, he5_4, sig_S42_eq]; ring
          have h1n : 2 * 2502500625 * (p1 * (p2 * (p3 * (p4 * p5)))) = 2 * n := by
            rw [hn_e1, he5_4, hB42_eq]; ring
          linarith [hEeq])
      (by simp only [List.dropLast, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [hsig_m4, he5_4, sig_S42_eq, hB42_eq] at hdef_m4; linarith)

private lemma bd_56_232 : 10^21 ≤ 3^2 * 5^6 * 23^2 * 29^2 * (97 * 103 * 109 * 127 * 139) := by norm_num
private lemma bd_52_234 : 10^21 ≤ 3^2 * 5^2 * 23^4 * 29^2 * (97 * 103 * 109 * 127 * 139) := by norm_num
private lemma bd_54_ex : 10^21 ≤ 3^2 * 5^4 * 23^2 * 29^2 * (97 * (97 * 101 * 103 * 107 * 109)) := by norm_num
private lemma bd_52_22 : 10^21 ≤ 3^2 * 5^2 * 23^2 * 29^2 * (97 * 97 * (97 * 101 * 103 * 107 * 109)) := by norm_num


private lemma odd_contra_91 {n E e5 e23 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' : ℕ}
    (hlt : n < 10^21) (hEeq : 2 * n + E = sig n) (hEodd : Odd E)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime)
    (h5e : 2 ≤ e5) (h23e : 1 ≤ e23)
    (e1pos : 0 < e1) (e2pos : 0 < e2) (e3pos : 0 < e3) (e4pos : 0 < e4) (e5pos : 0 < e5')
    (hp1_ge : 97 ≤ p1) (hp2_ge : 101 ≤ p2) (hp3_ge : 103 ≤ p3) (hp4_ge : 107 ≤ p4) (h45 : p4 < p5)
    (hn_eq : n = 3^2 * 5^e5 * 23^e23 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')
    (hsig_n_fac : sig n = sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) *
      sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5')) : False := by
  have hsig_odd : sig n % 2 = 1 := by rw [← hEeq]; rcases hEodd with ⟨k, rfl⟩; omega
  have he_even : ∀ q e, q.Prime → q ≠ 2 → 0 < e → sig (q^e) ∣ sig n → 2 ≤ e := by
    intro q e hq hq2 hepos hdv
    have h1' : sig (q^e) % 2 = 1 := by
      obtain ⟨k, hk⟩ := hdv
      have hm : (sig (q^e) * k) % 2 = 1 := by rw [← hk]; exact hsig_odd
      rw [Nat.mul_mod] at hm
      rcases Nat.mod_two_eq_zero_or_one (sig (q^e)) with h0 | h1
      · rw [h0] at hm; simp at hm
      · exact h1
    rw [sig_pow_mod2 q e hq hq2] at h1'
    omega
  have dv_e5 : sig (5^e5) ∣ sig n := ⟨sig (3^2) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e23 : sig (23^e23) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e1 : sig (p1^e1) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e2 : sig (p2^e2) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e3 : sig (p3^e3) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e4 : sig (p4^e4) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e5' : sig (p5^e5') ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4), by rw [hsig_n_fac]; ring⟩
  have e5_2 : 2 ≤ e5 := h5e
  have e23_2 : 2 ≤ e23 := he_even 23 e23 (by norm_num) (by norm_num) h23e dv_e23
  have e1_2 : 2 ≤ e1 := he_even p1 e1 P1 (by omega) e1pos dv_e1
  have e2_2 : 2 ≤ e2 := he_even p2 e2 P2 (by omega) e2pos dv_e2
  have e3_2 : 2 ≤ e3 := he_even p3 e3 P3 (by omega) e3pos dv_e3
  have e4_2 : 2 ≤ e4 := he_even p4 e4 P4 (by omega) e4pos dv_e4
  have e5'_2 : 2 ≤ e5' := he_even p5 e5' P5 (by omega) e5pos dv_e5'
  have hge_sq : 3^2 * 5^2 * 23^2 * 29^2 * 97^2 * 101^2 * 103^2 * 107^2 * 109^2 ≤ n := by
    rw [hn_eq]
    have hp5_ge : 109 ≤ p5 := next_prime_109 P5 hp4_ge h45
    have f1 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by omega) e5_2
    have f2 : 23^2 ≤ 23^e23 := Nat.pow_le_pow_right (by omega) e23_2
    have g1 : 97^2 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right P1.pos e1_2)
    have g2 : 101^2 ≤ p2^e2 := le_trans (Nat.pow_le_pow_left hp2_ge 2) (Nat.pow_le_pow_right P2.pos e2_2)
    have g3 : 103^2 ≤ p3^e3 := le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right P3.pos e3_2)
    have g4 : 107^2 ≤ p4^e4 := le_trans (Nat.pow_le_pow_left hp4_ge 2) (Nat.pow_le_pow_right P4.pos e4_2)
    have g5 : 109^2 ≤ p5^e5' := le_trans (Nat.pow_le_pow_left hp5_ge 2) (Nat.pow_le_pow_right P5.pos e5'_2)
    gcongr
  have hbig_sq : 10^21 ≤ 3^2 * 5^2 * 23^2 * 29^2 * 97^2 * 101^2 * 103^2 * 107^2 * 109^2 := by norm_num
  exact absurd (le_trans hbig_sq hge_sq) (not_le_of_gt hlt)

private lemma mul5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5

private lemma mod3_contra_91 {n E e5 e23 p1 p2 p3 p4 p5 e1 e2 e3 e4 e5' : ℕ}
    (hlt : n < 10^21) (hEeq : 2 * n + E = sig n) (hE2 : E = 2 ∨ E = 22)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (P1 : p1.Prime) (P2 : p2.Prime) (P3 : p3.Prime) (P4 : p4.Prime) (P5 : p5.Prime)
    (O1 : Odd p1) (O2 : Odd p2) (O3 : Odd p3) (O4 : Odd p4) (O5 : Odd p5)
    (h5e : 2 ≤ e5) (h23e : 1 ≤ e23)
    (e1pos : 0 < e1) (e2pos : 0 < e2) (e3pos : 0 < e3) (e4pos : 0 < e4) (e5pos : 0 < e5')
    (hy1lo : 91 ≤ p1) (h12 : p1 < p2) (h23' : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp1_ge : 97 ≤ p1) (hp2_ge : 101 ≤ p2) (hp3_ge : 103 ≤ p3) (hp4_ge : 107 ≤ p4)
    (hn_eq : n = 3^2 * 5^e5 * 23^e23 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5')
    (hsig_n_fac : sig n = sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) *
      sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5')) : False := by
  have hnd3 : ¬ 3 ∣ sig n := by
    intro ⟨k, hk⟩
    have h0 : (2 * n + E) % 3 = 0 := by rw [hEeq, hk]; omega
    have hn3 : 3 ∣ n := ⟨3 * 5^e5 * 23^e23 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5', by rw [hn_eq]; ring⟩
    rcases hn3 with ⟨m, hm⟩
    rw [hm] at h0
    rcases hE2 with rfl | rfl <;> omega
  have nd3_of_dv : ∀ x, x ∣ sig n → ¬ 3 ∣ x := fun x hx h3x => hnd3 (dvd_trans h3x hx)
  have dv_e5 : sig (5^e5) ∣ sig n := ⟨sig (3^2) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e23 : sig (23^e23) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e1 : sig (p1^e1) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e2 : sig (p2^e2) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e3 : sig (p3^e3) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p4^e4) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e4 : sig (p4^e4) ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p5^e5'), by rw [hsig_n_fac]; ring⟩
  have dv_e5' : sig (p5^e5') ∣ sig n := ⟨sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) * sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4), by rw [hsig_n_fac]; ring⟩
  have h5_ev : Even e5 :=
    (not_dvd3_of_sig_pow (by norm_num) (nd3_of_dv _ dv_e5)).1 (by norm_num)
  have h23_ev : Even e23 :=
    (not_dvd3_of_sig_pow (by norm_num) (nd3_of_dv _ dv_e23)).1 (by norm_num)
  have h5_ev' : e5 % 2 = 0 := Nat.even_iff.mp h5_ev
  have h23_ev' : e23 % 2 = 0 := Nat.even_iff.mp h23_ev
  have h23_ge2 : 2 ≤ e23 := by omega
  have hp_cond : ∀ (q e : ℕ), q.Prime → sig (q^e) ∣ sig n →
      (q % 3 = 2 → Even e) ∧ (q % 3 = 1 → e % 3 ≠ 2) :=
    fun q e hq hd => not_dvd3_of_sig_pow hq (nd3_of_dv _ hd)
  have h1c := hp_cond p1 e1 P1 dv_e1
  have h2c := hp_cond p2 e2 P2 dv_e2
  have h3c := hp_cond p3 e3 P3 dv_e3
  have h4c := hp_cond p4 e4 P4 dv_e4
  have h5c := hp_cond p5 e5' P5 dv_e5'
  have h_m1 := prime_mod3_cases P1 (by omega)
  have h_m2 := prime_mod3_cases P2 (by omega)
  have h_m3 := prime_mod3_cases P3 (by omega)
  have h_m4 := prime_mod3_cases P4 (by omega)
  have h_m5 := prime_mod3_cases P5 (by omega)
  have prod5_ge_1m3 : 97 * 103 * 109 * 127 * 139 ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by
    by_cases hall1 : p1 % 3 = 1 ∧ p2 % 3 = 1 ∧ p3 % 3 = 1 ∧ p4 % 3 = 1 ∧ p5 % 3 = 1
    · rcases hall1 with ⟨_,m2,m3,m4,m5⟩
      have hbase := all_1m3_min p1 p2 p3 p4 p5 P1 P2 P3 P4 P5 hy1lo h12 h23' h34 h45 m2 m3 m4 m5
      have g1 : p1 ≤ p1^e1 := Nat.le_self_pow (by omega) p1
      have g2 : p2 ≤ p2^e2 := Nat.le_self_pow (by omega) p2
      have g3 : p3 ≤ p3^e3 := Nat.le_self_pow (by omega) p3
      have g4 : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
      have g5 : p5 ≤ p5^e5' := Nat.le_self_pow (by omega) p5
      exact le_trans hbase (by gcongr)
    · have extra : 97 * (97 * 101 * 103 * 107 * 109) ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by
        have hp5_ge : 109 ≤ p5 := next_prime_109 P5 hp4_ge h45
        have hsq : ∀ (e : ℕ), Even e → 0 < e → 2 ≤ e := fun _ hev hpos => by rcases hev with ⟨k, rfl⟩; omega
        by_cases hq1 : p1 % 3 = 2
        · have e1_2 := hsq e1 (h1c.1 hq1) e1pos
          have g1 : 97 * 97 ≤ p1^e1 := by
            calc 97 * 97 = 97^2 := by ring
              _ ≤ p1^2 := Nat.pow_le_pow_left hp1_ge 2
              _ ≤ p1^e1 := Nat.pow_le_pow_right P1.pos e1_2
          have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
          have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
          have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
          have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
          calc 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * 101 * 103 * 107 * 109 := by ring
            _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1 g2 g3 g4 g5
        · by_cases hq2 : p2 % 3 = 2
          · have e2_2 := hsq e2 (h2c.1 hq2) e2pos
            have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
            have g2 : 97 * 101 ≤ p2^e2 := by
              calc 97 * 101 ≤ 101^2 := by norm_num
                _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
                _ ≤ p2^e2 := Nat.pow_le_pow_right P2.pos e2_2
            have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
            have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
            have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
            calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 101) * 103 * 107 * 109 := by ring
              _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1 g2 g3 g4 g5
          · by_cases hq3 : p3 % 3 = 2
            · have e3_2 := hsq e3 (h3c.1 hq3) e3pos
              have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
              have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
              have g3 : 97 * 103 ≤ p3^e3 := by
                calc 97 * 103 ≤ 103^2 := by norm_num
                  _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
                  _ ≤ p3^e3 := Nat.pow_le_pow_right P3.pos e3_2
              have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
              have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
              calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * (97 * 103) * 107 * 109 := by ring
                _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1 g2 g3 g4 g5
            · by_cases hq4 : p4 % 3 = 2
              · have e4_2 := hsq e4 (h4c.1 hq4) e4pos
                have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
                have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
                have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
                have g4 : 97 * 107 ≤ p4^e4 := by
                  calc 97 * 107 ≤ 107^2 := by norm_num
                    _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
                    _ ≤ p4^e4 := Nat.pow_le_pow_right P4.pos e4_2
                have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
                calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * (97 * 107) * 109 := by ring
                  _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1 g2 g3 g4 g5
              · have hq5 : p5 % 3 = 2 := by omega
                have e5'_2 := hsq e5' (h5c.1 hq5) e5pos
                have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
                have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
                have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
                have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
                have g5 : 97 * 109 ≤ p5^e5' := by
                  calc 97 * 109 ≤ 109^2 := by norm_num
                    _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
                    _ ≤ p5^e5' := Nat.pow_le_pow_right P5.pos e5'_2
                calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * 107 * (97 * 109) := by ring
                  _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1 g2 g3 g4 g5
      exact le_trans (by norm_num : 97 * 103 * 109 * 127 * 139 ≤ 97 * (97 * 101 * 103 * 107 * 109)) extra
  have h23_eq2 : e23 = 2 := by
    by_contra hne
    have h4 : 4 ≤ e23 := by omega
    have hge : 3^2 * 5^2 * 23^4 * 29^2 * (97 * 103 * 109 * 127 * 139) ≤ n := by
      rw [hn_eq]
      have f1 : 5^2 ≤ 5^e5 := Nat.pow_le_pow_right (by omega) h5e
      have f2 : 23^4 ≤ 23^e23 := Nat.pow_le_pow_right (by omega) h4
      calc 3^2 * 5^2 * 23^4 * 29^2 * (97 * 103 * 109 * 127 * 139)
          = (3^2 * 5^2 * 23^4 * 29^2) * (97 * 103 * 109 * 127 * 139) := by ring
        _ ≤ (3^2 * 5^e5 * 23^e23 * 29^2) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ f1) f2)) prod5_ge_1m3
        _ = 3^2 * 5^e5 * 23^e23 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by ring
    exact absurd (le_trans bd_52_234 hge) (not_le_of_gt hlt)
  have he5_24 : e5 = 2 ∨ e5 = 4 := by
    by_contra hne
    have h6 : 6 ≤ e5 := by omega
    have hge : 3^2 * 5^6 * 23^2 * 29^2 * (97 * 103 * 109 * 127 * 139) ≤ n := by
      rw [hn_eq, h23_eq2]
      have f1 : 5^6 ≤ 5^e5 := Nat.pow_le_pow_right (by omega) h6
      calc 3^2 * 5^6 * 23^2 * 29^2 * (97 * 103 * 109 * 127 * 139)
          = (3^2 * 5^6 * 23^2 * 29^2) * (97 * 103 * 109 * 127 * 139) := by ring
        _ ≤ (3^2 * 5^e5 * 23^2 * 29^2) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f1))) prod5_ge_1m3
        _ = 3^2 * 5^e5 * 23^2 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by ring
    exact absurd (le_trans bd_56_232 hge) (not_le_of_gt hlt)
  by_cases hall_e1 : e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5' = 1
  · rcases hall_e1 with ⟨he1, he2, he3, he4, he5'⟩
    have m1 : p1 % 3 = 1 := by
      rcases h_m1 with h | h
      · exact h
      · rcases h1c.1 h with ⟨k, hk⟩; rw [he1] at hk; omega
    have m2 : p2 % 3 = 1 := by
      rcases h_m2 with h | h
      · exact h
      · rcases h2c.1 h with ⟨k, hk⟩; rw [he2] at hk; omega
    have m3 : p3 % 3 = 1 := by
      rcases h_m3 with h | h
      · exact h
      · rcases h3c.1 h with ⟨k, hk⟩; rw [he3] at hk; omega
    have m4 : p4 % 3 = 1 := by
      rcases h_m4 with h | h
      · exact h
      · rcases h4c.1 h with ⟨k, hk⟩; rw [he4] at hk; omega
    have m5 : p5 % 3 = 1 := by
      rcases h_m5 with h | h
      · exact h
      · rcases h5c.1 h with ⟨k, hk⟩; rw [he5'] at hk; omega
    exact all_e1_contra_91 hlt hE2 hEeq hdef P1 P2 P3 P4 P5 O1 O2 O3 O4 O5
      hp1_ge h12 h23' h34 h45 m1 m2 m3 m4 m5 he5_24
      (by rw [hn_eq, h23_eq2, he1, he2, he3, he4, he5']; ring)
      (by rw [hsig_n_fac, h23_eq2, he1, he2, he3, he4, he5',
            pow_one, pow_one, pow_one, pow_one, pow_one,
            sig_prime P1, sig_prime P2, sig_prime P3, sig_prime P4, sig_prime P5]; ring)
  · have he5_eq2 : e5 = 2 := by
      rcases he5_24 with h | h
      · exact h
      · exfalso
        have hp5_ge : 109 ≤ p5 := next_prime_109 P5 hp4_ge h45
        have hge1 : 97 * (97 * 101 * 103 * 107 * 109) ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by
          have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
          have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
          have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
          have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
          have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
          by_cases c1 : 2 ≤ e1
          · have g1' : 97 * 97 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1_ge 2) (Nat.pow_le_pow_right P1.pos c1)
            calc 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * 101 * 103 * 107 * 109 := by ring
              _ ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := mul5_le g1' g2 g3 g4 g5
          · by_cases c2 : 2 ≤ e2
            · have : 97 * 101 ≤ p2^e2 := by calc 97 * 101 ≤ 101^2 := by norm_num
                _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
                _ ≤ p2^e2 := Nat.pow_le_pow_right P2.pos c2
              calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 101) * 103 * 107 * 109 := by ring
                _ ≤ _ := mul5_le g1 this g3 g4 g5
            · by_cases c3 : 2 ≤ e3
              · have : 97 * 103 ≤ p3^e3 := by calc 97 * 103 ≤ 103^2 := by norm_num
                  _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
                  _ ≤ p3^e3 := Nat.pow_le_pow_right P3.pos c3
                calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * (97 * 103) * 107 * 109 := by ring
                  _ ≤ _ := mul5_le g1 g2 this g4 g5
              · by_cases c4 : 2 ≤ e4
                · have : 97 * 107 ≤ p4^e4 := by calc 97 * 107 ≤ 107^2 := by norm_num
                    _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
                    _ ≤ p4^e4 := Nat.pow_le_pow_right P4.pos c4
                  calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * (97 * 107) * 109 := by ring
                    _ ≤ _ := mul5_le g1 g2 g3 this g5
                · have c5 : 2 ≤ e5' := by omega
                  have : 97 * 109 ≤ p5^e5' := by calc 97 * 109 ≤ 109^2 := by norm_num
                    _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
                    _ ≤ p5^e5' := Nat.pow_le_pow_right P5.pos c5
                  calc 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * 107 * (97 * 109) := by ring
                    _ ≤ _ := mul5_le g1 g2 g3 g4 this
        have hge : 3^2 * 5^4 * 23^2 * 29^2 * (97 * (97 * 101 * 103 * 107 * 109)) ≤ n := by
          rw [hn_eq, h, h23_eq2]
          calc 3^2 * 5^4 * 23^2 * 29^2 * (97 * (97 * 101 * 103 * 107 * 109))
              = (3^2 * 5^4 * 23^2 * 29^2) * (97 * (97 * 101 * 103 * 107 * 109)) := by ring
            _ ≤ (3^2 * 5^4 * 23^2 * 29^2) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := Nat.mul_le_mul_left _ hge1
            _ = 3^2 * 5^4 * 23^2 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by ring
        exact absurd (le_trans bd_54_ex hge) (not_le_of_gt hlt)
    have hp5_ge : 109 ≤ p5 := next_prime_109 P5 hp4_ge h45
    have no_ge3 : ∀ (e : ℕ), e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 ∨ e = e5' → e ≤ 2 := by
      intro e he; by_contra hgt; have h3 : 3 ≤ e := by omega
      have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
      have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
      have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
      have hcube : 97 * 97 * (97 * 101 * 103 * 107 * 109) ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by
        rcases he with he'|he'|he'|he'|he'
        · have : 97 * 97 * 97 ≤ p1^e1 := le_trans (Nat.pow_le_pow_left hp1_ge 3) (Nat.pow_le_pow_right P1.pos (he' ▸ h3))
          calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97 * 97) * 101 * 103 * 107 * 109 := by ring
            _ ≤ _ := mul5_le this g2 g3 g4 g5
        · have : 97 * 97 * 101 ≤ p2^e2 := by calc 97 * 97 * 101 ≤ 101^3 := by norm_num
            _ ≤ p2^3 := Nat.pow_le_pow_left hp2_ge 3
            _ ≤ p2^e2 := Nat.pow_le_pow_right P2.pos (he' ▸ h3)
          calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 97 * 101) * 103 * 107 * 109 := by ring
            _ ≤ _ := mul5_le g1 this g3 g4 g5
        · have : 97 * 97 * 103 ≤ p3^e3 := by calc 97 * 97 * 103 ≤ 103^3 := by norm_num
            _ ≤ p3^3 := Nat.pow_le_pow_left hp3_ge 3
            _ ≤ p3^e3 := Nat.pow_le_pow_right P3.pos (he' ▸ h3)
          calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * (97 * 97 * 103) * 107 * 109 := by ring
            _ ≤ _ := mul5_le g1 g2 this g4 g5
        · have : 97 * 97 * 107 ≤ p4^e4 := by calc 97 * 97 * 107 ≤ 107^3 := by norm_num
            _ ≤ p4^3 := Nat.pow_le_pow_left hp4_ge 3
            _ ≤ p4^e4 := Nat.pow_le_pow_right P4.pos (he' ▸ h3)
          calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * (97 * 97 * 107) * 109 := by ring
            _ ≤ _ := mul5_le g1 g2 g3 this g5
        · have : 97 * 97 * 109 ≤ p5^e5' := by calc 97 * 97 * 109 ≤ 109^3 := by norm_num
            _ ≤ p5^3 := Nat.pow_le_pow_left hp5_ge 3
            _ ≤ p5^e5' := Nat.pow_le_pow_right P5.pos (he' ▸ h3)
          calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * 107 * (97 * 97 * 109) := by ring
            _ ≤ _ := mul5_le g1 g2 g3 g4 this
      have hge : 3^2 * 5^2 * 23^2 * 29^2 * (97 * 97 * (97 * 101 * 103 * 107 * 109)) ≤ n := by
        rw [hn_eq, he5_eq2, h23_eq2]
        calc 3^2 * 5^2 * 23^2 * 29^2 * (97 * 97 * (97 * 101 * 103 * 107 * 109))
            = (3^2 * 5^2 * 23^2 * 29^2) * (97 * 97 * (97 * 101 * 103 * 107 * 109)) := by ring
          _ ≤ (3^2 * 5^2 * 23^2 * 29^2) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := Nat.mul_le_mul_left _ hcube
          _ = 3^2 * 5^2 * 23^2 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by ring
      exact absurd (le_trans bd_52_22 hge) (not_le_of_gt hlt)
    have e1_le2 : e1 ≤ 2 := no_ge3 e1 (Or.inl rfl)
    have e2_le2 : e2 ≤ 2 := no_ge3 e2 (Or.inr (Or.inl rfl))
    have e3_le2 : e3 ≤ 2 := no_ge3 e3 (Or.inr (Or.inr (Or.inl rfl)))
    have e4_le2 : e4 ≤ 2 := no_ge3 e4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have e5'_le2 : e5' ≤ 2 := no_ge3 e5' (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have e_eq_2_iff : ∀ (q e : ℕ), q.Prime → 91 ≤ q → 0 < e → e ≤ 2 →
        ((q % 3 = 2 → Even e) ∧ (q % 3 = 1 → e % 3 ≠ 2)) → (e = 2 ↔ q % 3 = 2) := by
      intro q e hq hq91 hpos hle hc
      constructor
      · intro he2; rcases prime_mod3_cases hq (by omega) with h1 | h2
        · exact absurd (by omega) (hc.2 h1)
        · exact h2
      · intro h2; rcases hc.1 h2 with ⟨k, rfl⟩; omega
    have iff1 := e_eq_2_iff p1 e1 P1 hy1lo e1pos e1_le2 h1c
    have iff2 := e_eq_2_iff p2 e2 P2 (by omega) e2pos e2_le2 h2c
    have iff3 := e_eq_2_iff p3 e3 P3 (by omega) e3pos e3_le2 h3c
    have iff4 := e_eq_2_iff p4 e4 P4 (by omega) e4pos e4_le2 h4c
    have iff5 := e_eq_2_iff p5 e5' P5 (by omega) e5pos e5'_le2 h5c
    have kill_q : ∀ (q a b c d : ℕ),
        q.Prime → a.Prime → b.Prime → c.Prime → d.Prime →
        Odd a → Odd b → Odd c → Odd d →
        91 ≤ q → 91 ≤ a → a < b → b < c → c < d →
        q % 3 = 2 → a % 3 = 1 → b % 3 = 1 → c % 3 = 1 → d % 3 = 1 →
        q ≠ a → q ≠ b → q ≠ c → q ≠ d →
        n = 100100025 * (q * q) * (a * b * c * d) →
        sig n = 194110189 * (1 + q + q * q) * ((a + 1) * (b + 1) * (c + 1) * (d + 1)) →
        False := fun q a b c d Pq Pa Pb Pc Pd Oa Ob Oc Od hq91 ha91 hab hbc hcd mq ma mb mc md hna hnb hnc _ hn_q hs_q =>
      kill_q_91 hlt hE2 hEeq hdef q a b c d Pq Pa Pb Pc Pd Oa Ob Oc Od hq91 ha91 hab hbc hcd mq ma mb mc md hna hnb hnc hn_q hs_q
    have one_eq2 : (e1 = 2 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5' = 1) ∨
                   (e1 = 1 ∧ e2 = 2 ∧ e3 = 1 ∧ e4 = 1 ∧ e5' = 1) ∨
                   (e1 = 1 ∧ e2 = 1 ∧ e3 = 2 ∧ e4 = 1 ∧ e5' = 1) ∨
                   (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 2 ∧ e5' = 1) ∨
                   (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1 ∧ e5' = 2) := by
      have no22 : ¬ (97 * 97 * (97 * 101 * 103 * 107 * 109) ≤ p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := by
        intro hh
        have hge : 3^2 * 5^2 * 23^2 * 29^2 * (97 * 97 * (97 * 101 * 103 * 107 * 109)) ≤ n := by
          rw [hn_eq, he5_eq2, h23_eq2]
          calc 3^2 * 5^2 * 23^2 * 29^2 * (97 * 97 * (97 * 101 * 103 * 107 * 109))
              = (3^2 * 5^2 * 23^2 * 29^2) * (97 * 97 * (97 * 101 * 103 * 107 * 109)) := by ring
            _ ≤ (3^2 * 5^2 * 23^2 * 29^2) * (p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5') := Nat.mul_le_mul_left _ hh
            _ = 3^2 * 5^2 * 23^2 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by ring
        exact absurd (le_trans bd_52_22 hge) (not_le_of_gt hlt)
      have c1_2 : e1 = 2 → e2 = 2 → False := fun h1 h2 => no22 (by
        have g1 : 97 * 97 ≤ p1^e1 := by rw [h1]; exact Nat.pow_le_pow_left hp1_ge 2
        have g2 : 97 * 101 ≤ p2^e2 := by rw [h2]; calc 97 * 101 ≤ 101^2 := by norm_num
          _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * (97 * 101) * 103 * 107 * 109 := by ring
          _ ≤ _ := by gcongr)
      have c1_3 : e1 = 2 → e3 = 2 → False := fun h1 h3 => no22 (by
        have g1 : 97 * 97 ≤ p1^e1 := by rw [h1]; exact Nat.pow_le_pow_left hp1_ge 2
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 97 * 103 ≤ p3^e3 := by rw [h3]; calc 97 * 103 ≤ 103^2 := by norm_num
          _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * 101 * (97 * 103) * 107 * 109 := by ring
          _ ≤ _ := by gcongr)
      have c1_4 : e1 = 2 → e4 = 2 → False := fun h1 h4 => no22 (by
        have g1 : 97 * 97 ≤ p1^e1 := by rw [h1]; exact Nat.pow_le_pow_left hp1_ge 2
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 97 * 107 ≤ p4^e4 := by rw [h4]; calc 97 * 107 ≤ 107^2 := by norm_num
          _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * 101 * 103 * (97 * 107) * 109 := by ring
          _ ≤ _ := by gcongr)
      have c1_5 : e1 = 2 → e5' = 2 → False := fun h1 h5 => no22 (by
        have g1 : 97 * 97 ≤ p1^e1 := by rw [h1]; exact Nat.pow_le_pow_left hp1_ge 2
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 97 * 109 ≤ p5^e5' := by rw [h5]; calc 97 * 109 ≤ 109^2 := by norm_num
          _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = (97 * 97) * 101 * 103 * 107 * (97 * 109) := by ring
          _ ≤ _ := by gcongr)
      have c2_3 : e2 = 2 → e3 = 2 → False := fun h2 h3 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 97 * 101 ≤ p2^e2 := by rw [h2]; calc 97 * 101 ≤ 101^2 := by norm_num
          _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
        have g3 : 97 * 103 ≤ p3^e3 := by rw [h3]; calc 97 * 103 ≤ 103^2 := by norm_num
          _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 101) * (97 * 103) * 107 * 109 := by ring
          _ ≤ _ := by gcongr)
      have c2_4 : e2 = 2 → e4 = 2 → False := fun h2 h4 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 97 * 101 ≤ p2^e2 := by rw [h2]; calc 97 * 101 ≤ 101^2 := by norm_num
          _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 97 * 107 ≤ p4^e4 := by rw [h4]; calc 97 * 107 ≤ 107^2 := by norm_num
          _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 101) * 103 * (97 * 107) * 109 := by ring
          _ ≤ _ := by gcongr)
      have c2_5 : e2 = 2 → e5' = 2 → False := fun h2 h5 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 97 * 101 ≤ p2^e2 := by rw [h2]; calc 97 * 101 ≤ 101^2 := by norm_num
          _ ≤ p2^2 := Nat.pow_le_pow_left hp2_ge 2
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 97 * 109 ≤ p5^e5' := by rw [h5]; calc 97 * 109 ≤ 109^2 := by norm_num
          _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * (97 * 101) * 103 * 107 * (97 * 109) := by ring
          _ ≤ _ := by gcongr)
      have c3_4 : e3 = 2 → e4 = 2 → False := fun h3 h4 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 97 * 103 ≤ p3^e3 := by rw [h3]; calc 97 * 103 ≤ 103^2 := by norm_num
          _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
        have g4 : 97 * 107 ≤ p4^e4 := by rw [h4]; calc 97 * 107 ≤ 107^2 := by norm_num
          _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
        have g5 : 109 ≤ p5^e5' := le_trans hp5_ge (Nat.le_self_pow (by omega) p5)
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * (97 * 103) * (97 * 107) * 109 := by ring
          _ ≤ _ := by gcongr)
      have c3_5 : e3 = 2 → e5' = 2 → False := fun h3 h5 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 97 * 103 ≤ p3^e3 := by rw [h3]; calc 97 * 103 ≤ 103^2 := by norm_num
          _ ≤ p3^2 := Nat.pow_le_pow_left hp3_ge 2
        have g4 : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
        have g5 : 97 * 109 ≤ p5^e5' := by rw [h5]; calc 97 * 109 ≤ 109^2 := by norm_num
          _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * (97 * 103) * 107 * (97 * 109) := by ring
          _ ≤ _ := by gcongr)
      have c4_5 : e4 = 2 → e5' = 2 → False := fun h4 h5 => no22 (by
        have g1 : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have g2 : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have g3 : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have g4 : 97 * 107 ≤ p4^e4 := by rw [h4]; calc 97 * 107 ≤ 107^2 := by norm_num
          _ ≤ p4^2 := Nat.pow_le_pow_left hp4_ge 2
        have g5 : 97 * 109 ≤ p5^e5' := by rw [h5]; calc 97 * 109 ≤ 109^2 := by norm_num
          _ ≤ p5^2 := Nat.pow_le_pow_left hp5_ge 2
        calc 97 * 97 * (97 * 101 * 103 * 107 * 109) = 97 * 101 * 103 * (97 * 107) * (97 * 109) := by ring
          _ ≤ _ := by gcongr)
      have e1_12 : e1 = 1 ∨ e1 = 2 := by omega
      have e2_12 : e2 = 1 ∨ e2 = 2 := by omega
      have e3_12 : e3 = 1 ∨ e3 = 2 := by omega
      have e4_12 : e4 = 1 ∨ e4 = 2 := by omega
      have e5_12 : e5' = 1 ∨ e5' = 2 := by omega
      rcases e1_12 with h1|h1 <;> rcases e2_12 with h2|h2 <;> rcases e3_12 with h3|h3 <;>
        rcases e4_12 with h4|h4 <;> rcases e5_12 with h5|h5
      · exact absurd ⟨h1,h2,h3,h4,h5⟩ hall_e1
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1,h2,h3,h4,h5⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2,h3,h4,h5⟩)))
      · exact (c4_5 h4 h5).elim
      · exact Or.inr (Or.inr (Or.inl ⟨h1,h2,h3,h4,h5⟩))
      · exact (c3_5 h3 h5).elim
      · exact (c3_4 h3 h4).elim
      · exact (c3_4 h3 h4).elim
      · exact Or.inr (Or.inl ⟨h1,h2,h3,h4,h5⟩)
      · exact (c2_5 h2 h5).elim
      · exact (c2_4 h2 h4).elim
      · exact (c2_4 h2 h4).elim
      · exact (c2_3 h2 h3).elim
      · exact (c2_3 h2 h3).elim
      · exact (c2_3 h2 h3).elim
      · exact (c2_3 h2 h3).elim
      · exact Or.inl ⟨h1,h2,h3,h4,h5⟩
      · exact (c1_5 h1 h5).elim
      · exact (c1_4 h1 h4).elim
      · exact (c1_4 h1 h4).elim
      · exact (c1_3 h1 h3).elim
      · exact (c1_3 h1 h3).elim
      · exact (c1_3 h1 h3).elim
      · exact (c1_3 h1 h3).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
      · exact (c1_2 h1 h2).elim
    have hS22_eq : sig (3^2) * sig (5^2) * sig (23^2) * sig (29^2) = 194110189 := sig_S22_eq
    have h_m1_of_1 : ∀ (q e : ℕ), q.Prime → 91 ≤ q → e = 1 →
        ((q % 3 = 2 → Even e) ∧ (q % 3 = 1 → e % 3 ≠ 2)) → q % 3 = 1 := by
      intro q e hq hq91 he1 hc
      rcases prime_mod3_cases hq (by omega) with h | h
      · exact h
      · rcases hc.1 h with ⟨k, hk⟩; omega
    rcases one_eq2 with ⟨he1,he2,he3,he4,he5'⟩ | ⟨he1,he2,he3,he4,he5'⟩ |
      ⟨he1,he2,he3,he4,he5'⟩ | ⟨he1,he2,he3,he4,he5'⟩ | ⟨he1,he2,he3,he4,he5'⟩
    · exact kill_q p1 p2 p3 p4 p5 P1 P2 P3 P4 P5 O2 O3 O4 O5 hy1lo (by omega) h23' h34 h45
        (iff1.mp he1) (h_m1_of_1 _ _ P2 (by omega) he2 h2c) (h_m1_of_1 _ _ P3 (by omega) he3 h3c)
        (h_m1_of_1 _ _ P4 (by omega) he4 h4c) (h_m1_of_1 _ _ P5 (by omega) he5' h5c)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hn_eq, he5_eq2, h23_eq2, he1, he2, he3, he4, he5']; ring)
        (by rw [hsig_n_fac, he5_eq2, h23_eq2, he1, he2, he3, he4, he5', hS22_eq,
              pow_one, pow_one, pow_one, pow_one, sig_prime_sq P1, sig_prime P2, sig_prime P3, sig_prime P4, sig_prime P5]; ring)
    · exact kill_q p2 p1 p3 p4 p5 P2 P1 P3 P4 P5 O1 O3 O4 O5 (by omega) hy1lo (lt_trans h12 h23') h34 h45
        (iff2.mp he2) (h_m1_of_1 _ _ P1 hy1lo he1 h1c) (h_m1_of_1 _ _ P3 (by omega) he3 h3c)
        (h_m1_of_1 _ _ P4 (by omega) he4 h4c) (h_m1_of_1 _ _ P5 (by omega) he5' h5c)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hn_eq, he5_eq2, h23_eq2, he1, he2, he3, he4, he5']; ring)
        (by rw [hsig_n_fac, he5_eq2, h23_eq2, he1, he2, he3, he4, he5', hS22_eq,
              pow_one, pow_one, pow_one, pow_one, sig_prime P1, sig_prime_sq P2, sig_prime P3, sig_prime P4, sig_prime P5]; ring)
    · exact kill_q p3 p1 p2 p4 p5 P3 P1 P2 P4 P5 O1 O2 O4 O5 (by omega) hy1lo h12 (lt_trans h23' h34) h45
        (iff3.mp he3) (h_m1_of_1 _ _ P1 hy1lo he1 h1c) (h_m1_of_1 _ _ P2 (by omega) he2 h2c)
        (h_m1_of_1 _ _ P4 (by omega) he4 h4c) (h_m1_of_1 _ _ P5 (by omega) he5' h5c)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hn_eq, he5_eq2, h23_eq2, he1, he2, he3, he4, he5']; ring)
        (by rw [hsig_n_fac, he5_eq2, h23_eq2, he1, he2, he3, he4, he5', hS22_eq,
              pow_one, pow_one, pow_one, pow_one, sig_prime P1, sig_prime P2, sig_prime_sq P3, sig_prime P4, sig_prime P5]; ring)
    · exact kill_q p4 p1 p2 p3 p5 P4 P1 P2 P3 P5 O1 O2 O3 O5 (by omega) hy1lo h12 h23' (lt_trans h34 h45)
        (iff4.mp he4) (h_m1_of_1 _ _ P1 hy1lo he1 h1c) (h_m1_of_1 _ _ P2 (by omega) he2 h2c)
        (h_m1_of_1 _ _ P3 (by omega) he3 h3c) (h_m1_of_1 _ _ P5 (by omega) he5' h5c)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hn_eq, he5_eq2, h23_eq2, he1, he2, he3, he4, he5']; ring)
        (by rw [hsig_n_fac, he5_eq2, h23_eq2, he1, he2, he3, he4, he5', hS22_eq,
              pow_one, pow_one, pow_one, pow_one, sig_prime P1, sig_prime P2, sig_prime P3, sig_prime_sq P4, sig_prime P5]; ring)
    · exact kill_q p5 p1 p2 p3 p4 P5 P1 P2 P3 P4 O1 O2 O3 O4 (by omega) hy1lo h12 h23' h34
        (iff5.mp he5') (h_m1_of_1 _ _ P1 hy1lo he1 h1c) (h_m1_of_1 _ _ P2 (by omega) he2 h2c)
        (h_m1_of_1 _ _ P3 (by omega) he3 h3c) (h_m1_of_1 _ _ P4 (by omega) he4 h4c)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hn_eq, he5_eq2, h23_eq2, he1, he2, he3, he4, he5']; ring)
        (by rw [hsig_n_fac, he5_eq2, h23_eq2, he1, he2, he3, he4, he5', hS22_eq,
              pow_one, pow_one, pow_one, pow_one, sig_prime P1, sig_prime P2, sig_prime P3, sig_prime P4, sig_prime_sq P5]; ring)
lemma close_91 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(23,1,false),(29,2,true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 91) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩
  dsimp only
  intro hlt hweird hdef
  set n := ((xs ++ ys).map fun (p, e) => p ^ e).prod with hn_def
  match xs, hxs with
  | [x3, x5, x23, x29], .cons h3 (.cons h5 (.cons h23 (.cons h29 .nil))) =>
  rcases h3 with ⟨_, h3p, _, h3f⟩
  rcases h5 with ⟨_, h5p, h5e, _⟩
  rcases h23 with ⟨_, h23p, h23e, _⟩
  rcases h29 with ⟨_, h29p, _, h29f⟩
  have h3p' : x3.1 = 3 := h3p.symm
  have h3e' : x3.2 = 2 := (h3f rfl).symm
  have h5p' : x5.1 = 5 := h5p.symm
  have h23p' : x23.1 = 23 := h23p.symm
  have h29p' : x29.1 = 29 := h29p.symm
  have h29e' : x29.2 = 2 := (h29f rfl).symm
  dsimp only at h5e h23e
  match ys with
  | [y1, y2, y3, y4, y5] =>
    simp only [List.foldr] at hys
    rcases hys with ⟨hy1lo, _, P1, O1, e1pos, hy2lo, _, P2, O2, e2pos,
      hy3lo, _, P3, O3, e3pos, hy4lo, _, P4, O4, e4pos, hy5lo, _, P5, O5, e5pos, _⟩
    set e5 := x5.2
    set e23 := x23.2
    set p1 := y1.1; set e1 := y1.2
    set p2 := y2.1; set e2 := y2.2
    set p3 := y3.1; set e3 := y3.2
    set p4 := y4.1; set e4 := y4.2
    set p5 := y5.1; set e5' := y5.2
    have h1_97 : 97 ≤ p1 := prime_ge_97 P1 hy1lo
    have h12 : p1 < p2 := by omega
    have h23' : p2 < p3 := by omega
    have h34 : p3 < p4 := by omega
    have h45 : p4 < p5 := by omega
    have hn_eq : n = 3^2 * 5^e5 * 23^e23 * 29^2 * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5' := by
      rw [hn_def]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, h3p', h3e', h5p', h23p', h29p', h29e']
      ring
    set B : ℕ := 4352175
    set M : ℕ := 5^(e5 - 2) * 23^(e23 - 1) * p1^e1 * p2^e2 * p3^e3 * p4^e4
    have hBM_eq : B * M * p5^e5' = n := by
      rw [hn_eq]
      have he5_s : 5^e5 = 5^2 * 5^(e5 - 2) := by rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
      have he23_s : 23^e23 = 23^1 * 23^(e23 - 1) := by rw [← pow_add, show 1 + (e23 - 1) = e23 by omega]
      rw [he5_s, he23_s]; dsimp only [B, M]; ring
    have hMpos : 0 < M := by positivity
    have hcop_s : Nat.Coprime (B * M) p5 := by
      have cp_ne : ∀ {q : ℕ}, q.Prime → q < p5 → Nat.Coprime q p5 :=
        fun hq hlt' => (Nat.coprime_primes hq P5).mpr (by omega)
      refine Nat.Coprime.mul_left ?_ ?_
      · show Nat.Coprime 4352175 p5
        rw [show (4352175 : ℕ) = 3^2 * 5^2 * 23 * 29^2 by norm_num]
        exact Nat.Coprime.mul_left
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 (cp_ne (by norm_num) (by omega)))
              (Nat.Coprime.pow_left 2 (cp_ne (by norm_num) (by omega))))
            (cp_ne (by norm_num) (by omega)))
          (Nat.Coprime.pow_left 2 (cp_ne (by norm_num) (by omega)))
      · dsimp only [M]
        refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left
            (Nat.Coprime.pow_left _ (cp_ne (by norm_num) (by omega)))
            (Nat.Coprime.pow_left _ (cp_ne (by norm_num) (by omega))))
            (Nat.Coprime.pow_left _ (cp_ne P1 (by omega))))
            (Nat.Coprime.pow_left _ (cp_ne P2 (by omega))))
            (Nat.Coprime.pow_left _ (cp_ne P3 (by omega))))
            (Nat.Coprime.pow_left _ (cp_ne P4 (by omega)))
    have hoddBM : Odd (B * M) := by
      refine Odd.mul (by norm_num [B]) ?_
      dsimp only [M]
      exact (((((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow O1)).mul
        (Odd.pow O2)).mul (Odd.pow O3)).mul (Odd.pow O4)
    have hp1_ge : 97 ≤ p1 := h1_97
    have hp2_ge : 101 ≤ p2 := next_prime_101 P2 hp1_ge h12
    have hp3_ge : 103 ≤ p3 := next_prime_103 P3 hp2_ge h23'
    have hp4_ge : 107 ≤ p4 := next_prime_107 P4 hp3_ge h34
    have hM_ge : 97 * 101 * 103 * 107 ≤ M := by
      dsimp only [M]
      have h1' : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
      have h2' : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
      have h3' : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
      have h4' : 107 ≤ p4^e4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
      have h5' : 1 ≤ 5^(e5 - 2) := Nat.one_le_pow _ _ (by omega)
      have h23'' : 1 ≤ 23^(e23 - 1) := Nat.one_le_pow _ _ (by omega)
      calc 97 * 101 * 103 * 107 = 1 * 1 * 97 * 101 * 103 * 107 := by ring
        _ ≤ 5^(e5 - 2) * 23^(e23 - 1) * p1^e1 * p2^e2 * p3^e3 * p4^e4 := by gcongr
    have hlt_BM : B * M * p5^e5' < 10^21 := by rwa [hBM_eq]
    have hp5_le_sh : p5 ≤ p5^e5' := Nat.le_self_pow (by omega) p5
    have hp4_bd : p4 ≤ 160000 := by
      have h1' : 4352175 * (97 * 101 * 103) * (p4 * p4) ≤ B * M * p5^e5' := by
        dsimp only [B, M]
        have ha : 97 ≤ p1^e1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
        have hb : 101 ≤ p2^e2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
        have hc : 103 ≤ p3^e3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
        have hd : p4 ≤ p4^e4 := Nat.le_self_pow (by omega) p4
        have he : p4 ≤ p5^e5' := le_trans (le_of_lt h45) hp5_le_sh
        have hf : 1 ≤ 5^(e5 - 2) := Nat.one_le_pow _ _ (by omega)
        have hg : 1 ≤ 23^(e23 - 1) := Nat.one_le_pow _ _ (by omega)
        calc 4352175 * (97 * 101 * 103) * (p4 * p4) = 4352175 * (1 * 1 * 97 * 101 * 103 * p4) * p4 := by ring
          _ ≤ 4352175 * (5^(e5 - 2) * 23^(e23 - 1) * p1^e1 * p2^e2 * p3^e3 * p4^e4) * p5^e5' := by gcongr
      by_contra hgt
      have hp4_160 : 160001 ≤ p4 := by omega
      have h2' : 4352175 * (97 * 101 * 103) * (160001 * 160001) ≤ B * M * p5^e5' :=
        le_trans (by gcongr) h1'
      omega
    have hW_bd : bounded 160000 M := by
      dsimp only [M]
      refine bound_prod (bound_prod (bound_prod (bound_prod (bound_prod ?_ ?_) ?_) ?_) ?_) ?_
      · exact bound_pwr (by norm_num) (by omega) _
      · exact bound_pwr (by norm_num) (by omega) _
      · exact bound_pwr P1 (by omega) _
      · exact bound_pwr P2 (by omega) _
      · exact bound_pwr P3 (by omega) _
      · exact bound_pwr P4 hp4_bd _
    have hbig : (p5 + 2) * 25 ≤ 4072137 * M := by
      have hp5_lt_M : p5 < M := by
        by_contra hge
        have hM_le_p5 : M ≤ p5 := by omega
        have h1' : B * M * p5 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left (B * M) hp5_le_sh) hlt_BM
        have h2' : 4352175 * (97 * 101 * 103 * 107) * (97 * 101 * 103 * 107) ≤ B * M * p5 := by
          have hm1 : 97 * 101 * 103 * 107 ≤ p5 := le_trans hM_ge hM_le_p5
          exact Nat.mul_le_mul (Nat.mul_le_mul_left B hM_ge) hm1
        have h3' : 10^21 ≤ 4352175 * (97 * 101 * 103 * 107) * (97 * 101 * 103 * 107) := by norm_num
        exact absurd (le_trans h3' h2') (not_le_of_gt h1')
      have hp5_2 : p5 + 2 ≤ 2 * M := by linarith [hp5_lt_M, hMpos]
      calc (p5 + 2) * 25 ≤ (2 * M) * 25 := Nat.mul_le_mul_right 25 hp5_2
        _ = 50 * M := by ring
        _ ≤ 4072137 * M := Nat.mul_le_mul_right M (by norm_num)
    have hsig_B : sig B = 8424312 := sig_B_eq
    have hsig_n_fac : sig n = sig (3^2) * sig (5^e5) * sig (23^e23) * sig (29^2) *
        sig (p1^e1) * sig (p2^e2) * sig (p3^e3) * sig (p4^e4) * sig (p5^e5') := by
      rw [hn_eq]
      have cp : ∀ a b e f, a.Prime → b.Prime → a ≠ b → Nat.Coprime (a^e) (b^f) :=
        fun a b e f ha hb hne => Nat.Coprime.pow e f ((Nat.coprime_primes ha hb).mpr hne)
      have c3_5 := cp 3 5 2 e5 (by norm_num) (by norm_num) (by norm_num)
      have c3_23 := cp 3 23 2 e23 (by norm_num) (by norm_num) (by norm_num)
      have c3_29 := cp 3 29 2 2 (by norm_num) (by norm_num) (by norm_num)
      have c5_23 := cp 5 23 e5 e23 (by norm_num) (by norm_num) (by norm_num)
      have c5_29 := cp 5 29 e5 2 (by norm_num) (by norm_num) (by norm_num)
      have c23_29 := cp 23 29 e23 2 (by norm_num) (by norm_num) (by norm_num)
      have c_big : ∀ q e, q.Prime → 91 ≤ q →
          Nat.Coprime (3^2 * 5^e5 * 23^e23 * 29^2) (q^e) := fun q e hq hq91 =>
        (((cp 3 q 2 e (by norm_num) hq (by omega)).mul_left
          (cp 5 q e5 e (by norm_num) hq (by omega))).mul_left
          (cp 23 q e23 e (by norm_num) hq (by omega))).mul_left
          (cp 29 q 2 e (by norm_num) hq (by omega))
      rw [sig_mul ((((c_big p5 e5' P5 (by omega)).mul_left
        (cp p1 p5 e1 e5' P1 P5 (by omega))).mul_left
        (cp p2 p5 e2 e5' P2 P5 (by omega))).mul_left
        (cp p3 p5 e3 e5' P3 P5 (by omega)) |>.mul_left
        (cp p4 p5 e4 e5' P4 P5 (by omega)))]
      rw [sig_mul ((((c_big p4 e4 P4 (by omega)).mul_left
        (cp p1 p4 e1 e4 P1 P4 (by omega))).mul_left
        (cp p2 p4 e2 e4 P2 P4 (by omega))).mul_left
        (cp p3 p4 e3 e4 P3 P4 (by omega)))]
      rw [sig_mul (((c_big p3 e3 P3 (by omega)).mul_left
        (cp p1 p3 e1 e3 P1 P3 (by omega))).mul_left
        (cp p2 p3 e2 e3 P2 P3 (by omega)))]
      rw [sig_mul ((c_big p2 e2 P2 (by omega)).mul_left (cp p1 p2 e1 e2 P1 P2 (by omega)))]
      rw [sig_mul (c_big p1 e1 P1 (by omega))]
      rw [sig_mul ((c3_29.mul_left c5_29).mul_left c23_29)]
      rw [sig_mul (c3_23.mul_left c5_23)]
      rw [sig_mul c3_5]
    have hsmall : ∀ E : ℕ, 0 < E → E < 25 → 2 * (B * M * p5^e5') + E = sig (B * M * p5^e5') →
        sig (B * M) < 2 * (B * M) → hits start91 E := by
      intro E hE0 hE1 hEeq hBMdef
      by_cases hmem_bad : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22
      · exfalso
        rw [hBM_eq] at hEeq
        have odd_contra : Odd E → False := fun hEodd =>
          odd_contra_91 hlt hEeq hEodd P1 P2 P3 P4 P5 h5e h23e e1pos e2pos e3pos e4pos e5pos
            hp1_ge hp2_ge hp3_ge hp4_ge h45 hn_eq hsig_n_fac
        have mod3_contra : (E = 2 ∨ E = 22) → False := fun hE2 =>
          mod3_contra_91 hlt hEeq hE2 hdef P1 P2 P3 P4 P5 O1 O2 O3 O4 O5 h5e h23e
            e1pos e2pos e3pos e4pos e5pos hy1lo h12 h23' h34 h45 hp1_ge hp2_ge hp3_ge hp4_ge hn_eq hsig_n_fac
        rcases hmem_bad with rfl | rfl | rfl | rfl
        · exact mod3_contra (Or.inl rfl)
        · exact odd_contra ⟨3, by norm_num⟩
        · exact odd_contra ⟨5, by norm_num⟩
        · exact mod3_contra (Or.inr rfl)
      · push Not at hmem_bad
        exact small_hits91 E hE0 hE1 hmem_bad.1 hmem_bad.2.1 hmem_bad.2.2.1 hmem_bad.2.2.2
    exact concludeTopGen' (B := B) (K := 25) (L := 25) (S := 4072137) (M := M) (s := p5) (h := e5')
      P5 hcop_s e5pos (by omega) hMpos hoddBM (by norm_num)
      (by rw [hsig_B]; norm_num) (by norm_num) (by norm_num) hbig
      (fun z hinit hcl => extendChain hcl hinit (by norm_num) [1,3,5,9,15,23,25,29,45,69,75,87,115,145,207,225,261,345,435,575,667,725,841,1035,1305,1725,2001,2175,2523,3335,4205,5175,6003,6525,7569,10005,12615,16675,19343,21025,30015,37845,50025,58029,63075,96715,150075,174087,189225,290145,483575,870435,1450725] chain91_ok hW_bd hMpos)
      start91
      (by intro d hd; simp only [start91, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num⟩)
      band91 (by decide) hsmall (by rwa [hBM_eq]) (by rwa [hBM_eq])

end ProveH4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H4 :=
  prove_H1 ⟨ProveH2.prove_H2.1, ProveH2.prove_H2.2, ProveH3.prove_H3.1, ProveH3.prove_H3.2, ProveH4.close_91⟩
