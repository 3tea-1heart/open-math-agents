import OMAReductions.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A234429
-- Credit: @PythonProgrammer77
-- Binary powering adapted from my Lucas certificates in #387809.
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

-- Each row represents p = u * 2^r + 1 with u prime.
private def valid (p u r a : ℕ) : Prop :=
  1 < p ∧ p < 2^224 ∧ p-1 = u * 2^r ∧ u.Prime ∧
    mpow p a 224 (p-1) = 1 ∧ mpow p a 224 ((p-1)/2) % p ≠ 1 ∧
    mpow p a 224 ((p-1)/u) % p ≠ 1

private instance (p u r a : ℕ) : Decidable (valid p u r a) := by
  unfold valid
  infer_instance

private theorem primeOfRow {p u r a : ℕ} (h : valid p u r a) : p.Prime := by
  obtain ⟨hp,hu,he,hp',hpow,h2,ho⟩ := h
  refine lucas_primality p a ?_ ?_
  · rw [mpow_eq p a 224 _ (by omega), hpow, Nat.cast_one]
  intro q hq hd heq
  rw [mpow_eq p a 224 _ ((Nat.div_le_self _ _).trans_lt (by omega))] at heq
  have hv : mpow p a 224 ((p-1)/q) % p = 1 := (ZMod.val_natCast _ _).symm.trans
    ((congrArg ZMod.val heq).trans (by simpa using ZMod.val_natCast_of_lt hp))
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp').mp hd] at hv
    exact ho hv
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)] at hv
    exact h2 hv

private def decimal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n % 10 + decimal k (n/10)

private theorem decimal_eq (k n : ℕ) (h : n < 10^k) :
    (Nat.digits 10 n).sum = decimal k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [show n = 0 by omega, decimal]
  | succ k ih =>
    rw [pow_succ] at h
    by_cases hz : n = 0
    · subst n
      simp [decimal, ← ih 0 (by omega)]
    rw [Nat.digits_eq_cons_digits_div (by decide) hz, List.sum_cons, decimal, ih _ (by omega)]

private def row : ℕ → ℕ × ℕ × ℕ × ℕ
  | 112 => (175019917313, 163, 30, 3)
  | 121 => (6597069766657, 3, 41, 5)
  | 130 => (7881299347898369, 7, 50, 6)
  | 139 => (98406290685953, 179, 39, 3)
  | 148 => (180143985094819841, 5, 55, 6)
  | 157 => (12947848928690177, 23, 49, 3)
  | 166 => (2936346957045563393, 163, 54, 3)
  | 175 => (110104003689953886209, 191, 59, 3)
  | 184 => (2287828610704211969, 127, 54, 3)
  | 193 => (193428131138340667952988161, 5, 85, 3)
  | 202 => (217228858212003679830017, 23, 73, 3)
  | 211 => (4382356096103030758309889, 29, 77, 3)
  | 220 => (62864142619960717084721153, 13, 82, 3)
  | 229 => (715684085211860471426056193, 37, 84, 3)
  | 238 => (227854182798460381560833, 193, 70, 3)
  | 247 => (524886576657001236557228670977, 53, 93, 3)
  | 256 => (34662321099990647697175478273, 7, 92, 3)
  | 265 => (2149935417987077064938408636317697, 53, 105, 3)
  | 274 => (20757778578737256449508514988033, 131, 97, 3)
  | 283 => (4001022206970349048473969491969, 101, 95, 3)
  | 292 => (872143612957021828229731805298689, 43, 104, 3)
  | 301 => (244656565844048274488863718637569, 193, 100, 3)
  | 310 => (13627243952453466066089559457793, 43, 98, 3)
  | 319 => (5301335092564059008729636752133718017, 1021, 112, 3)
  | 328 => (24881486546098893995918138409622700033, 599, 115, 3)
  | 337 => (467888254516290387262140085218681290753, 11, 125, 3)
  | 346 => (464710568838867072753479421465198593, 179, 111, 3)
  | 355 => (850705917302346158658436518579420528641, 5, 127, 17)
  | 364 => (2637686804135692435293492135243808769, 127, 114, 3)
  | 373 => (13866506452028242386132515252844554616833, 163, 126, 3)
  | 382 => (323360805378694035552267914953401241836716033, 29, 143, 3)
  | 391 => (3635021467360491572070322078441682925474807809, 163, 144, 3)
  | 400 => (3032901347000164747248857685080177164813336577, 17, 147, 3)
  | 409 => (175415560147743777915369610131076513005569, 1031, 127, 3)
  | _ => (0, 0, 0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem rows : ∀ m ∈ List.range 413, 112 ≤ m → m % 9 = 4 →
    let t := row m
    valid t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1^2 < 10^140 ∧ decimal 140 (t.1^2) = m := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi hm
  obtain ⟨hp,hs,hv⟩ := rows m (List.mem_range.mpr (by omega)) lo hm
  exact ⟨m, le_rfl, by omega, hm, (row m).1, primeOfRow hp, (decimal_eq _ _ hs).trans hv⟩
