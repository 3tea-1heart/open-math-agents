import OMAReductions.R_oeis_a002620_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A002620
-- Credit: @PythonProgrammer77

-- Repeated squaring with an explicit budget of bits.
private def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e => ((mpow p a n (e/2))^2 * a^(e%2)) % p

private lemma mpow_eq (p a n e : ℕ) (h : e < 2^n) :
    (a : ZMod p)^e = ↑(mpow p a n e) := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero] at h
    simp [mpow, show e = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at h
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← ih (e/2) (by omega), ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

private def lucasOK (p a : ℕ) : Bool :=
  decide (1 < p ∧ p < 2^40 ∧ mpow p a 40 (p-1) = 1 ∧
    ∀ q ∈ (p-1).primeFactors, mpow p a 40 ((p-1)/q) % p ≠ 1)

private lemma certified (p a : ℕ) (hc : lucasOK p a = true) : p.Prime := by
  simp only [lucasOK, decide_eq_true_eq] at hc
  obtain ⟨hp, hu, hpow, hf⟩ := hc
  refine lucas_primality p a ?_ ?_
  · rw [mpow_eq p a 40 _ (by omega), hpow, Nat.cast_one]
  intro q hq hd he
  have he' : (p-1)/q < 2^40 := (Nat.div_le_self _ _).trans_lt (by omega)
  rw [mpow_eq p a 40 _ he'] at he
  apply hf q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩)
  exact (ZMod.val_natCast _ _).symm.trans
    ((congrArg ZMod.val he).trans (by simpa using ZMod.val_natCast_of_lt hp))

private def covers (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,a) :: xs =>
    decide (m*m+m < p ∧ p < (m+1)*(m+1)) && lucasOK p a && covers (m+2) xs

private lemma covers_sound {m : ℕ} {xs : List (ℕ × ℕ)}
    (h : covers m xs = true) (n : ℕ) (lo : m ≤ n)
    (hi : n < m+2*xs.length) (par : n % 2 = m % 2) :
    ∃ p : ℕ, p.Prime ∧ n*n+n < p ∧ p < (n+1)*(n+1) := by
  induction xs generalizing m with
  | nil => simp at hi; omega
  | cons row xs ih =>
    obtain ⟨p,a⟩ := row
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lo.eq_or_lt with he | hlt
    · subst n
      exact ⟨p, certified p a h.1.2, h.1.1⟩
    · simp only [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega) (by omega)

-- Each pair is a prime candidate and its Lucas witness. The first index is 1000002.
private def witnesses : List (ℕ × ℕ) :=
  [(1000005932033, 3), (1000009600001, 3), (1000013572097, 5), (1000017620993, 3),
   (1000021209601, 17), (1000025084417, 3), (1000029880321, 11), (1000033520641, 19),
   (1000037127169, 7), (1000041707521, 11), (1000045929473, 3), (1000049420801, 3),
   (1000053964801, 7), (1000057036801, 23), (1000061902337, 3), (1000065595393, 5),
   (1000069203457, 5), (1000073454593, 3), (1000077705217, 7), (1000081145857, 5),
   (1000085879297, 3), (1000089166337, 3), (1000093900801, 29), (1000097536001, 3),
   (1000101593089, 29), (1000105167361, 29), (1000109395969, 7), (1000113952769, 3),
   (1000117567489, 7), (1000121399297, 3), (1000125273601, 7), (1000129638401, 3),
   (1000133337089, 3), (1000137701377, 23), (1000141502977, 5), (1000145879041, 19),
   (1000149030401, 3), (1000153262081, 11), (1000157956097, 3), (1000161312769, 7),
   (1000165318657, 11), (1000169280001, 19), (1000173721601, 3), (1000177202177, 3),
   (1000181760001, 11), (1000185071617, 5), (1000189375489, 7), (1000193205761, 11),
   (1000197538817, 3), (1000201651201, 29), (1000205320193, 3), (1000209186817, 5),
   (1000213566977, 3), (1000217175553, 11), (1000221281281, 23), (1000225218049, 11),
   (1000229068801, 11), (1000233971713, 13), (1000237708801, 13), (1000241528833, 11),
   (1000245408769, 7), (1000249049089, 17), (1000253145601, 7), (1000257415169, 3),
   (1000262011393, 5), (1000265227777, 11), (1000269316097, 3), (1000273887233, 3),
   (1000277567489, 3), (1000281600001, 11), (1000285459457, 3), (1000289271809, 3),
   (1000293672449, 3), (1000297569281, 3), (1000301962753, 5), (1000305940481, 3),
   (1000309180417, 5), (1000313273857, 11), (1000317982721, 11), (1000321830401, 3),
   (1000325325313, 5), (1000329917441, 3), (1000333442561, 3), (1000337688577, 11),
   (1000341050369, 3), (1000345344001, 29), (1000349057537, 3), (1000353226753, 19),
   (1000357678081, 19), (1000361856001, 11), (1000365316609, 11), (1000369152001, 13),
   (1000373575681, 23), (1000377978881, 11), (1000381238273, 5), (1000385781761, 3),
   (1000389206017, 5), (1000393670657, 3), (1000397946881, 3), (1000401093121, 7),
   (1000406039041, 7), (1000409464321, 19), (1000413923329, 11), (1000417876481, 3),
   (1000421959681, 23), (1000425797633, 3), (1000429815809, 11), (1000433794049, 3),
   (1000437055489, 29), (1000442032129, 13), (1000445976577, 5), (1000449141761, 3),
   (1000453696513, 5), (1000457996801, 3), (1000461353473, 17), (1000465920001, 13),
   (1000469294593, 13), (1000473085441, 13), (1000477274113, 5), (1000481061889, 19),
   (1000485250561, 7), (1000489482241, 11), (1000493162497, 5), (1000498032641, 3),
   (1000501805057, 3), (1000505958401, 17), (1000509414913, 11), (1000513769473, 23),
   (1000517419009, 7), (1000521280001, 7), (1000525201409, 3), (1000529846273, 3),
   (1000533979649, 17), (1000537292801, 3), (1000541414401, 17), (1000545779201, 3),
   (1000549171201, 19), (1000553369089, 11), (1000557674497, 5), (1000561351681, 7),
   (1000565662721, 3), (1000569642497, 3), (1000573096961, 3), (1000577982977, 3),
   (1000581769217, 3), (1000585545217, 5), (1000590082049, 3), (1000594037249, 3),
   (1000598012929, 13), (1000601156609, 3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem covered : covers 1000002 witnesses = true := by decide +kernel

private theorem interval_result (m : ℕ) (lo : 1000000 < m) (hi : m ≤ 1000300)
    (hod : m % 2 = 0) : ∃ p : ℕ, p.Prime ∧ m*m+m < p ∧ p < (m+1)*(m+1) := by

  apply covers_sound covered m (by omega) _ (by omega)
  rw [show witnesses.length = 150 by decide +kernel]
  omega

theorem OMA.solution : OMA.R_oeis_a002620_R1_H2_R1_H3_R1.H1 := by
  exact interval_result
