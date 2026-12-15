import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-! Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2`.

Following Wenjie Fang (arXiv:2207.12906) and the subset-sum interval lifting method of prior
`@bdolan02` Erdős #470 proofs (PRs `#235310`, `#235023`, and sibling `315`-prefix certificates):
1. Both clauses have the form `N = 315 · p^a · q1^{f1} · q2^{f2} · q3^{f3} < 10^21` with
   `(p, a, lo) = (199, 2, 201)` (Clause 1) or `(211, 2, 213)` (Clause 2), from PR `#283563` (`@adammcarter`).
2. Both base products `315 · 199 = 62,685` and `315 · 211 = 66,465` satisfy `198 · A ≤ 100 · σ(A)`
   and cover the entire proper-divisor subset-sum interval `[3, s(A) - 3]` (`PP3 A`), certified
   directly via `decide +kernel` (zero `native_decide`).
3. Because `315.divisors` covers the contiguous run `[3, 306]` of length `304 ≥ 211 > 199`,
   prime-power bumping (`bump3`) lifts `PP3` from `315 · p` to `315 · p^a` for every `a ≥ 1`.
4. Because `315 · p^a ≥ 12,474,315` and `lo ≥ 201`, the size bound `N < 10^21` unconditionally
   forces `3 · q_i + 5 + A_{i-1} ≤ σ(A_{i-1})` at all three coprime tail steps (`q1, q2, q3`),
   so coprime prime-power growth (`grow3`) proves `PP3 N` without any tree search or case split.
5. Since `6 ∣ 624 = σ(315)` and `3 ∣ 315 ∣ N`, we have `6 ∣ σ(N) - 2N`. Thus for any abundant `N`,
   the excess `G = σ(N) - 2N` satisfies `6 ≤ G` (hence `3 ≤ G ≤ s(N) - 3`), so `PP3 N` represents
   `G` as a proper-divisor subset sum and its complement proves `N.Pseudoperfect`, contradicting
   `N.Weird`. -/

namespace Erdos470H2_315_199_211

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (e : ℕ) :
    ∑ d ∈ (A * q ^ e).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q e := by
  have hcop : Nat.Coprime A (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqA).symm).pow_right e
  have h1 : (ArithmeticFunction.sigma 1) (A * q ^ e) =
      (ArithmeticFunction.sigma 1) A * (ArithmeticFunction.sigma 1) (q ^ e) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have h2 : ∑ d ∈ (A * q ^ e).divisors, d = (∑ d ∈ A.divisors, d) * (∑ d ∈ (q ^ e).divisors, d) := by
    simpa [ArithmeticFunction.sigma_apply] using h1
  rw [h2, sum_divisors_prime_pow_eq_sigmaPE hq e]

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega

private lemma pseudoperfect_of_complement {N : ℕ} (hN : 0 < N)
    (hab : 2 * N < ∑ d ∈ N.divisors, d) {U : Finset ℕ}
    (hU : U ⊆ N.properDivisors) (hUs : ∑ d ∈ U, d = (∑ d ∈ N.divisors, d) - 2 * N) :
    N.Pseudoperfect := by
  refine ⟨hN, N.properDivisors \ U, Finset.sdiff_subset, ?_⟩
  have h1 := Finset.sum_sdiff (f := fun d : ℕ => d) hU
  have h2 := sum_div_split hN
  omega

private def PP3 (A : ℕ) : Prop :=
  ∀ t, 3 ≤ t → t + 3 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private lemma combine {A B q : ℕ} (_hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ W ⊆ (q * B).properDivisors, ∑ d ∈ W, d = (∑ d ∈ U, d) + q * ∑ d ∈ V, d := by
  have hq2 := hq.two_le
  have hqpos := hq.pos
  let V' := V.image (q * ·)
  have hdisj : Disjoint U V' := by
    rw [Finset.disjoint_left]
    intro x hxU hxV'
    rcases Finset.mem_image.mp hxV' with ⟨v, _, rfl⟩
    exact hqA (dvd_trans (dvd_mul_right q v) (Nat.dvd_of_mem_divisors (hU hxU)))
  have hUsub : U ⊆ (q * B).properDivisors := fun x hx => by
    have ⟨hd, _⟩ := Nat.mem_divisors.mp (hU hx)
    have hle := Nat.le_of_dvd hB (dvd_trans hd hAB)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_trans hd hAB) (dvd_mul_left B q), by nlinarith⟩
  have hVsub : V' ⊆ (q * B).properDivisors := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hV hv)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q hd, Nat.mul_lt_mul_of_pos_left hlt hqpos⟩
  refine ⟨U ∪ V', Finset.union_subset hUsub hVsub, ?_⟩
  rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hqpos h),
    ← Finset.mul_sum]

/- ### Interval certificate verifier (`decide +kernel`, zero `native_decide`) -/

private def insertIv (lo hi : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
    if hi + 1 < a then (lo, hi) :: (a, b) :: rest
    else if b + 1 < lo then (a, b) :: insertIv lo hi rest
    else insertIv (min lo a) (max hi b) rest

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | (a, b) :: xs, ys => mergeIvs xs (insertIv a b ys)

private def addElemIvs (d : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun p => (p.1 + d, p.2 + d)) ivs

private def subsetSumIvs (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.foldr addElemIvs [(0, 0)]

private def containedB (req ivs : List (ℕ × ℕ)) : Bool :=
  req.all fun p => ivs.any fun q => decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2)

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ivs, ∀ t, p.1 ≤ t → t ≤ p.2 → ∃ U ⊆ S, ∑ x ∈ U, x = t

private lemma validIvs_insert {S : Finset ℕ} {lo hi : ℕ} {ivs : List (ℕ × ℕ)}
    (h1 : ∀ t, lo ≤ t → t ≤ hi → ∃ U ⊆ S, ∑ x ∈ U, x = t) (h2 : ValidIvs S ivs) :
    ValidIvs S (insertIv lo hi ivs) := by
  induction ivs generalizing lo hi with
  | nil =>
    intro p hp t ht1 ht2
    simp only [insertIv, List.mem_singleton] at hp
    subst hp
    exact h1 t ht1 ht2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [insertIv]
    split_ifs with hlt1 hlt2
    · intro p hp t ht1 ht2
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1 t ht1 ht2
      · exact h2 p hp t ht1 ht2
    · intro p hp t ht1 ht2
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h2 (a, b) (List.mem_cons_self ..) t ht1 ht2
      · exact ih h1 (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) p hp t ht1 ht2
    · refine ih ?_ (fun q hq => h2 q (List.mem_cons_of_mem _ hq))
      intro t ht1 ht2
      by_cases htlo : t ≤ hi ∧ lo ≤ t
      · exact h1 t htlo.2 htlo.1
      · exact h2 (a, b) (List.mem_cons_self ..) t (by omega) (by omega)

private lemma validIvs_merge {S : Finset ℕ} : ∀ {xs ys : List (ℕ × ℕ)},
    ValidIvs S xs → ValidIvs S ys → ValidIvs S (mergeIvs xs ys)
  | [], _, _, hy => hy
  | (a, b) :: xs, _, hx, hy =>
    validIvs_merge (xs := xs) (fun q hq => hx q (List.mem_cons_of_mem _ hq))
      (validIvs_insert (hx (a, b) (List.mem_cons_self ..)) hy)

private lemma validIvs_subsetSumIvs : ∀ (ds : List ℕ), ds.Nodup →
    ValidIvs ds.toFinset (subsetSumIvs ds)
  | [], _ => by
    intro p hp t ht1 ht2
    simp only [subsetSumIvs, List.foldr_nil, List.mem_singleton] at hp
    subst hp
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]
    omega
  | d :: ds, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := validIvs_subsetSumIvs ds hnd.2
    simp only [subsetSumIvs, List.foldr_cons, addElemIvs]
    have hsub : ds.toFinset ⊆ (d :: ds).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact List.mem_cons_of_mem d hx
    refine validIvs_merge ?_ (fun p hp t ht1 ht2 => by
      obtain ⟨U, hU, hUs⟩ := ih p hp t ht1 ht2
      exact ⟨U, hU.trans hsub, hUs⟩)
    intro p hp t ht1 ht2
    rcases List.mem_map.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    simp only at ht1 ht2
    obtain ⟨U, hU, hUs⟩ := ih (a, b) hab (t - d) (by omega) (by omega)
    have hdU : d ∉ U := fun h => hnd.1 (List.mem_toFinset.mp (hU h))
    refine ⟨insert d U, Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..), hU.trans hsub⟩, ?_⟩
    rw [Finset.sum_insert hdU, hUs]
    omega

private lemma validIvs_sub {S T : Finset ℕ} {ivs : List (ℕ × ℕ)} (hST : S ⊆ T) (h : ValidIvs S ivs) :
    ValidIvs T ivs := fun p hp t ht1 ht2 => by
  obtain ⟨U, hU, hUs⟩ := h p hp t ht1 ht2
  exact ⟨U, hU.trans hST, hUs⟩

private lemma validIvs_contained {S : Finset ℕ} {req ivs : List (ℕ × ℕ)}
    (hv : ValidIvs S ivs) (hc : containedB req ivs = true) : ValidIvs S req := by
  intro p hp t ht1 ht2
  have h1 := List.all_eq_true.mp hc p hp
  rcases List.any_eq_true.mp h1 with ⟨q, hq, hq12⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq12
  exact hv q hq t (le_trans hq12.1 ht1) (le_trans ht2 hq12.2)

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK3 (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  containedB [(3, S - P - 3)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) &&
  decide (198 * P ≤ 100 * S)

private lemma pp3_of_baseOK3 {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK3 P S fs = true) : PP3 P ∧ 198 * P ≤ 100 * ∑ d ∈ P.divisors, d := by
  unfold baseOK3 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) s h1 h2

private lemma run315 : ∀ s, 3 ≤ s → s ≤ 306 → ∃ U ⊆ (315 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]) (by norm_num) (by decide +kernel)

/- ### Prime-power bumping for `315 · p^a` (`p ∈ {199, 211}`) and coprime growth -/

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma ndvd_315 {q : ℕ} (hq : q.Prime) (h7 : 7 < q) : ¬ q ∣ 315 := by
  rw [show (315 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by norm_num]
  exact ndvd_mul2 hq (ndvd_mul2 hq
    (ndvd_pow hq (by norm_num) (by omega))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega))

private lemma sig315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide +kernel

private lemma sig_315_pow {p : ℕ} (hp : p.Prime) (h7 : 7 < p) (a : ℕ) :
    ∑ d ∈ (315 * p ^ a).divisors, d = 624 * sigmaPE p a := by
  rw [sig_mul_pow hp (ndvd_315 hp h7) a, sig315]

private lemma bump3 {p a : ℕ} (hp : p.Prime) (hp199 : 199 ≤ p) (hp211 : p ≤ 211)
    (hP : PP3 (315 * p ^ a)) (hr : 198 * (315 * p ^ a) ≤ 100 * ∑ d ∈ (315 * p ^ a).divisors, d)
    (hA : 62685 ≤ 315 * p ^ a) :
    PP3 (315 * p ^ (a + 1)) ∧ 198 * (315 * p ^ (a + 1)) ≤ 100 * ∑ d ∈ (315 * p ^ (a + 1)).divisors, d := by
  have hpnd : ¬ p ∣ 315 := ndvd_315 hp (by omega)
  have hApos : 0 < 315 * p ^ a := by omega
  have hN : 315 * p ^ (a + 1) = p * (315 * p ^ a) := by rw [pow_succ]; ring
  have hσA : ∑ d ∈ (315 * p ^ a).divisors, d = 624 * sigmaPE p a := sig_315_pow hp (by omega) a
  have hσN : ∑ d ∈ (p * (315 * p ^ a)).divisors, d =
      624 + p * ∑ d ∈ (315 * p ^ a).divisors, d := by
    rw [← hN, sig_315_pow hp (by omega) (a + 1), sigmaPE_succ_eq, hσA]; ring
  have hsN := sum_div_split (Nat.mul_pos hp.pos hApos)
  have hsub : (315 * p ^ a).properDivisors ⊆ (p * (315 * p ^ a)).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hp.pos)⟩
  have hM : 624 + 6 * p + p * (315 * p ^ a) ≤ p * ∑ d ∈ (315 * p ^ a).divisors, d := by
    have k1 : p * (198 * (315 * p ^ a)) ≤ p * (100 * ∑ d ∈ (315 * p ^ a).divisors, d) :=
      Nat.mul_le_mul_left p hr
    have k2 : p * 62685 ≤ p * (315 * p ^ a) := Nat.mul_le_mul_left p hA
    have e1 : p * (198 * (315 * p ^ a)) = 198 * (p * (315 * p ^ a)) := by ring
    have e2 : p * (100 * ∑ d ∈ (315 * p ^ a).divisors, d) =
        100 * (p * ∑ d ∈ (315 * p ^ a).divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  have low : ∀ t, 3 ≤ t → 2 * t + p * (315 * p ^ a) ≤ 624 + p * ∑ d ∈ (315 * p ^ a).divisors, d →
      ∃ U ⊆ (p * (315 * p ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 3 + 315 * p ^ a ≤ ∑ d ∈ (315 * p ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - 3) p
      have hmod := Nat.mod_lt (t - 3) hp.pos
      obtain ⟨U, hU, hUs⟩ := run315 (3 + (t - 3) % p) (by omega) (by omega)
      have hs1lo : 3 ≤ (t - 3) / p := by
        rw [Nat.le_div_iff_mul_le hp.pos]; omega
      have hs1hi : (t - 3) / p + 3 + 315 * p ^ a ≤ ∑ d ∈ (315 * p ^ a).divisors, d := by
        have e1 : p * ((t - 3) / p + 3 + 315 * p ^ a) =
            p * ((t - 3) / p) + 3 * p + p * (315 * p ^ a) := by ring
        have k1 : p * ((t - 3) / p + 3 + 315 * p ^ a) ≤ p * ∑ d ∈ (315 * p ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hp.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine (by norm_num) hp hpnd (dvd_mul_right 315 _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  refine ⟨?_, ?_⟩
  · intro t ht htle
    rw [hN] at htle ⊢
    rw [hσN] at htle hsN
    by_cases hh : 2 * t + p * (315 * p ^ a) ≤ 624 + p * ∑ d ∈ (315 * p ^ a).divisors, d
    · exact low t ht hh
    · obtain ⟨U, hU, hUs⟩ := low (624 + p * (∑ d ∈ (315 * p ^ a).divisors, d) - p * (315 * p ^ a) - t)
        (by omega) (by omega)
      refine ⟨(p * (315 * p ^ a)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega
  · rw [hN, hσN]
    have k1 : p * (198 * (315 * p ^ a)) ≤ p * (100 * ∑ d ∈ (315 * p ^ a).divisors, d) :=
      Nat.mul_le_mul_left p hr
    have e1 : p * (198 * (315 * p ^ a)) = 198 * (p * (315 * p ^ a)) := by ring
    have e2 : p * (100 * ∑ d ∈ (315 * p ^ a).divisors, d) =
        100 * (p * ∑ d ∈ (315 * p ^ a).divisors, d) := by ring
    rw [e1, e2] at k1
    omega

private lemma pp_base_199 :
    PP3 (315 * 199 ^ 1) ∧ 198 * (315 * 199 ^ 1) ≤ 100 * ∑ d ∈ (315 * 199 ^ 1).divisors, d :=
  pp3_of_baseOK3 (sig_315_pow (by norm_num) (by norm_num) 1)
    (fs := [(3, 2), (5, 1), (7, 1), (199, 1)]) (by decide +kernel)

private lemma pp_base_211 :
    PP3 (315 * 211 ^ 1) ∧ 198 * (315 * 211 ^ 1) ≤ 100 * ∑ d ∈ (315 * 211 ^ 1).divisors, d :=
  pp3_of_baseOK3 (sig_315_pow (by norm_num) (by norm_num) 1)
    (fs := [(3, 2), (5, 1), (7, 1), (211, 1)]) (by decide +kernel)

private lemma pp_prefix {p a : ℕ} (hp_cases : p = 199 ∨ p = 211) (ha : 1 ≤ a) :
    PP3 (315 * p ^ a) ∧ 198 * (315 * p ^ a) ≤ 100 * ∑ d ∈ (315 * p ^ a).divisors, d := by
  induction a, ha using Nat.le_induction with
  | base =>
    rcases hp_cases with rfl | rfl
    · exact pp_base_199
    · exact pp_base_211
  | succ n hn ih =>
    have hp : p.Prime := by rcases hp_cases with rfl | rfl <;> norm_num
    have h199 : 199 ≤ p := by rcases hp_cases with rfl | rfl <;> omega
    have h211 : p ≤ 211 := by rcases hp_cases with rfl | rfl <;> omega
    have hA : 62685 ≤ 315 * p ^ n := by
      have hp1 : 199 ≤ p ^ n := le_trans h199 (Nat.le_self_pow (by omega) p)
      calc (62685 : ℕ) = 315 * 199 := by norm_num
        _ ≤ 315 * p ^ n := Nat.mul_le_mul_left 315 hp1
    exact bump3 hp h199 h211 ih.1 ih.2 hA

private lemma half_core3 {A B q : ℕ} (hA : 62685 ≤ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hAleB : A ≤ B) (hPA : PP3 A) (hPB : PP3 B)
    (h1 : 3 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A) :
    ∀ t, 3 ≤ t → 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d →
      ∃ W ⊆ (q * B).properDivisors, ∑ d ∈ W, d = t := by
  have hq2 := hq.two_le
  have hsub : B.properDivisors ⊆ (q * B).properDivisors := fun x hx => by
    have ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd (dvd_mul_left B q),
      lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left B hq.pos)⟩
  intro t ht3 hle
  by_cases hlow : t + 3 + B ≤ ∑ d ∈ B.divisors, d
  · obtain ⟨U, hU, hs⟩ := hPB t ht3 hlow
    exact ⟨U, hU.trans hsub, hs⟩
  · have hdm := Nat.div_add_mod (t - 3) q
    have hmod := Nat.mod_lt (t - 3) hq.pos
    obtain ⟨U, hU, hUs⟩ := hPA (3 + (t - 3) % q) (by omega) (by omega)
    have hs1lo : 3 ≤ (t - 3) / q := by
      rw [Nat.le_div_iff_mul_le hq.pos]; omega
    have hs1hi : (t - 3) / q + 3 + B ≤ ∑ d ∈ B.divisors, d := by
      have kq : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at kq
      have e1 : q * ((t - 3) / q + 3 + B) = q * ((t - 3) / q) + 3 * q + q * B := by ring
      have k1 : q * ((t - 3) / q + 3 + B) ≤ q * ∑ d ∈ B.divisors, d := by
        rw [e1]; omega
      exact Nat.le_of_mul_le_mul_left k1 hq.pos
    obtain ⟨V, hV, hVs⟩ := hPB _ hs1lo hs1hi
    obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
      (hU.trans Nat.properDivisors_subset_divisors) hV
    exact ⟨W, hW, by rw [hWs, hUs, hVs]; omega⟩

private lemma step3 {A q : ℕ} (hA : 62685 ≤ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP3 A)
    (h1 : 3 * q + 5 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP3 (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core3 hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core3 hA hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

private lemma grow3 {A q : ℕ} (hA : 62685 ≤ A) (hP : PP3 A)
    (hr : 198 * A ≤ 100 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 199 ≤ q) (hs : 4 * q + 10 ≤ A) (e : ℕ) :
    PP3 (A * q ^ e) ∧ 198 * (A * q ^ e) ≤ 100 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h1 : 3 * q + 5 + A ≤ ∑ d ∈ A.divisors, d := by omega
  have h2 : (∑ d ∈ A.divisors, d) + 6 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (198 * A) ≤ q * (100 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 199 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 62685 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (198 * A) = 198 * (q * A) := by ring
    have e2 : q * (100 * ∑ d ∈ A.divisors, d) = 100 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step3 hA hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 198 * (A * q ^ e) = (198 * A) * q ^ e := by ring
    _ ≤ (100 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (100 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 100 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma size_ok4 {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 10 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 10 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma close_clause {p a q1 q2 q3 f1 f2 f3 : ℕ}
    (hp_cases : p = 199 ∨ p = 211) (hA0 : 12474315 ≤ 315 * p ^ a) (ha : 1 ≤ a)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime)
    (hpq1 : p < q1) (hq1_201 : 201 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3)
    (hlt : 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21)
    (hw : (315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird) : False := by
  have hp : p.Prime := by rcases hp_cases with rfl | rfl <;> norm_num
  have hp7 : 7 < p := by rcases hp_cases with rfl | rfl <;> omega
  have k1 := Nat.le_self_pow hf1.ne' q1
  have k2 := Nat.le_self_pow hf2.ne' q2
  have k3 := Nat.le_self_pow hf3.ne' q3
  have M1 : 2507337315 ≤ 315 * p ^ a * q1 ^ f1 := by
    have := Nat.mul_le_mul hA0 (show 201 ≤ q1 ^ f1 by omega); omega
  have M2 : 508989474945 ≤ 315 * p ^ a * q1 ^ f1 * q2 ^ f2 := by
    have := Nat.mul_le_mul M1 (show 203 ≤ q2 ^ f2 by omega); omega
  have sz1 : 315 * p ^ a * q1 ^ 3 < 10 ^ 21 := by
    calc 315 * p ^ a * q1 ^ 3 = 315 * p ^ a * (q1 * q1 * q1) := by ring
      _ ≤ 315 * p ^ a * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
      _ = 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : 315 * p ^ a * q1 ^ f1 * q2 ^ 2 < 10 ^ 21 := by
    calc 315 * p ^ a * q1 ^ f1 * q2 ^ 2 = 315 * p ^ a * q1 ^ f1 * (q2 * q2) := by ring
      _ ≤ 315 * p ^ a * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ 1 < 10 ^ 21 := by
    calc 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ 1 = 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 := by ring
      _ ≤ 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul_left _ k3
      _ < 10 ^ 21 := hlt
  have nd1 : ¬ q1 ∣ 315 * p ^ a :=
    ndvd_mul2 hp1 (ndvd_315 hp1 (by omega)) (ndvd_pow hp1 hp (by omega))
  have nd2 : ¬ q2 ∣ 315 * p ^ a * q1 ^ f1 :=
    ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_315 hp2 (by omega)) (ndvd_pow hp2 hp (by omega)))
      (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ 315 * p ^ a * q1 ^ f1 * q2 ^ f2 :=
    ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_315 hp3 (by omega)) (ndvd_pow hp3 hp (by omega)))
      (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  obtain ⟨P0, R0⟩ := pp_prefix hp_cases ha
  have G1 := grow3 (by omega) P0 R0 hp1 nd1 (by omega)
    (size_ok4 (QB := 43119) sz1 hA0 (by norm_num) (by norm_num)) f1
  have G2 := grow3 (by omega) G1.1 G1.2 hp2 nd2 (by omega)
    (size_ok4 (QB := 631530) sz2 M1 (by norm_num) (by norm_num)) f2
  have G3 := grow3 (by omega) G2.1 G2.2 hp3 nd3 (by omega)
    (size_ok4 (QB := 1964677168) sz3 M2 (by norm_num) (by norm_num)) f3
  set N := 315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
  have hN3 : 3 ≤ N := by
    have := Nat.mul_le_mul M2 (show 205 ≤ q3 ^ f3 by omega); omega
  have hNpos : 0 < N := by omega
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by
    have h1 := hw.1
    unfold Nat.Abundant at h1
    have hs := sum_div_split hNpos
    omega
  have h6sig : 6 ∣ ∑ d ∈ N.divisors, d := by
    change 6 ∣ ∑ d ∈ (315 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).divisors, d
    rw [sig_mul_pow hp3 nd3 f3, sig_mul_pow hp2 nd2 f2, sig_mul_pow hp1 nd1 f1, sig_315_pow hp hp7 a]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      ⟨104, by norm_num⟩ _) _) _) _
  have h6N : 6 ∣ 2 * N := by
    refine ⟨105 * p ^ a * q1 ^ f1 * q2 ^ f2 * q3 ^ f3, ?_⟩
    simp only [N]; ring
  have h6G : 6 ∣ (∑ d ∈ N.divisors, d) - 2 * N := Nat.dvd_sub h6sig h6N
  have hGge3 : 3 ≤ (∑ d ∈ N.divisors, d) - 2 * N := by
    have h6le : 6 ≤ (∑ d ∈ N.divisors, d) - 2 * N := Nat.le_of_dvd (by omega) h6G
    omega
  obtain ⟨U, hU, hUs⟩ := G3.1 ((∑ d ∈ N.divisors, d) - 2 * N) hGge3 (by omega)
  exact hw.2 (pseudoperfect_of_complement hNpos hab hU hUs)

end Erdos470H2_315_199_211

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2]
  constructor
  · intro xs ys _ hm _
    obtain ⟨hs, ht, hl⟩ := hm
    rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
    obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
    subst hb0; subst hb1; subst hb2; subst hb3
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨y4, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at ht
    obtain ⟨hc1, -, hp1, -, hf1, hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, -⟩ := ht
    suffices H : ∀ N : ℕ,
        N = 315 * 199 ^ 2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 →
        N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil]
        ring)
    rintro N rfl hlt hw _
    exact Erdos470H2_315_199_211.close_clause (Or.inl rfl) (by norm_num) (by omega)
      hp1 hp2 hp3 (by omega) hc1 hc2 hc3 hf1 hf2 hf3 hlt hw
  · intro xs ys _ hm _
    obtain ⟨hs, ht, hl⟩ := hm
    rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
    obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨-, rfl, -, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
    subst hb0; subst hb1; subst hb2; subst hb3
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨y4, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at ht
    obtain ⟨hc1, -, hp1, -, hf1, hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, -⟩ := ht
    suffices H : ∀ N : ℕ,
        N = 315 * 211 ^ 2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 →
        N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil]
        ring)
    rintro N rfl hlt hw _
    exact Erdos470H2_315_199_211.close_clause (Or.inr rfl) (by norm_num) (by omega)
      hp1 hp2 hp3 (by omega) (by omega) hc2 hc3 hf1 hf2 hf3 hlt hw
