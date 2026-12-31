import OMAReductions.R_oeis_a002620_R1_H1_R1_H4_R1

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
    decide (m*m < p ∧ p < m*m+m) && lucasOK p a && covers (m+2) xs

private lemma covers_sound {m : ℕ} {xs : List (ℕ × ℕ)}
    (h : covers m xs = true) (n : ℕ) (lo : m ≤ n)
    (hi : n < m+2*xs.length) (par : n % 2 = m % 2) :
    ∃ p : ℕ, p.Prime ∧ n*n < p ∧ p < n*n+n := by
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

-- Each pair is a prime candidate and its Lucas witness. The first index is 1000001.
private def witnesses : List (ℕ × ℕ) :=
  [(1000002866689, 11), (1000006753793, 3), (1000010948609, 3), (1000014704641, 29),
   (1000018160129, 3), (1000022161409, 3), (1000026734593, 5), (1000030720001, 3),
   (1000034795521, 7), (1000038472193, 7), (1000042862081, 3), (1000046689793, 3),
   (1000050063361, 7), (1000054720001, 3), (1000058692609, 17), (1000062443521, 13),
   (1000066122241, 17), (1000070217217, 13), (1000074191873, 3), (1000078006273, 5),
   (1000082055169, 13), (1000086028289, 3), (1000090009601, 3), (1000094894593, 17),
   (1000098562049, 3), (1000102848001, 7), (1000106569729, 17), (1000110791681, 29),
   (1000114418689, 29), (1000118542337, 3), (1000122304001, 11), (1000126396417, 5),
   (1000130183681, 3), (1000134823937, 3), (1000138733569, 7), (1000142407681, 11),
   (1000146382849, 7), (1000150474753, 5), (1000154428417, 5), (1000158044161, 31),
   (1000162304513, 3), (1000166688769, 31), (1000170268673, 3), (1000174509569, 19),
   (1000178405377, 5), (1000182269953, 5), (1000186576897, 5), (1000190625793, 11),
   (1000194048001, 13), (1000198929409, 17), (1000202743297, 31), (1000206979073, 3),
   (1000210083841, 19), (1000214831617, 5), (1000218648577, 5), (1000222638593, 5),
   (1000226807809, 7), (1000230359041, 17), (1000234541057, 3), (1000238699521, 29),
   (1000242825217, 7), (1000246272001, 19), (1000250726401, 7), (1000254210049, 7),
   (1000258661377, 11), (1000262912513, 5), (1000266448897, 19), (1000270083073, 5),
   (1000274139649, 19), (1000278371329, 31), (1000282226689, 17), (1000286197249, 7),
   (1000290805249, 13), (1000294276609, 7), (1000298024449, 7), (1000302865409, 29),
   (1000306026497, 3), (1000310784001, 17), (1000314356737, 7), (1000318804993, 11),
   (1000322048513, 3), (1000326768641, 3), (1000330321409, 3), (1000334244353, 3),
   (1000338209281, 7), (1000342227457, 19), (1000346745857, 3), (1000350176257, 5),
   (1000354195457, 3), (1000359023617, 11), (1000362848257, 13), (1000366689281, 13),
   (1000370552833, 13), (1000374497281, 17), (1000378137601, 11), (1000382853121, 13),
   (1000386521089, 11), (1000390410241, 19), (1000394833409, 3), (1000398922753, 7),
   (1000402265089, 11), (1000406843393, 3), (1000410808321, 23), (1000415030273, 3),
   (1000418181121, 11), (1000422162433, 19), (1000426871809, 11), (1000430839297, 5),
   (1000434880001, 3), (1000438976513, 3), (1000442167297, 7), (1000446137857, 7),
   (1000450498561, 7), (1000454999041, 31), (1000458649601, 3), (1000462652929, 7),
   (1000466605057, 5), (1000470396929, 3), (1000474822657, 11), (1000478756353, 7),
   (1000482866689, 7), (1000486355969, 3), (1000490846209, 11), (1000494939137, 3),
   (1000498470401, 3), (1000502366209, 7), (1000506529793, 3), (1000510543873, 19),
   (1000514099201, 23), (1000518289921, 23), (1000522383361, 11), (1000526856193, 5),
   (1000530344449, 7), (1000534712321, 3), (1000538419201, 7), (1000542105601, 19),
   (1000546692097, 5), (1000550760449, 3), (1000555061761, 11), (1000558136321, 3),
   (1000562999297, 3), (1000566581761, 11), (1000570675201, 13), (1000574488577, 3),
   (1000578588673, 7), (1000582727681, 3), (1000586635777, 23), (1000590547457, 3),
   (1000594931201, 3), (1000598133761, 3)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem covered : covers 1000001 witnesses = true := by decide +kernel

private theorem interval_result (m : ℕ) (lo : 1000000 < m) (hi : m ≤ 1000300)
    (hod : Odd m) : ∃ p : ℕ, p.Prime ∧ m*m < p ∧ p < m*m+m := by
  obtain ⟨t, ht⟩ := hod
  apply covers_sound covered m (by omega) _ (by omega)
  rw [show witnesses.length = 150 by decide +kernel]
  omega

theorem OMA.solution : OMA.R_oeis_a002620_R1_H1_R1_H4_R1.H1 := by
  exact interval_result
