import OMAReductions.R_oeis_a079390_R1_H2_R1

-- Reduction oeis-a079390.R1.H2.R1.H2.R2 of step oeis-a079390.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A079390, an earlier twin for a composite left endpoint.

Write w(n) = minFac(n) * (n+2). It suffices to go down once to any earlier m
with m+2 prime and w(m) ≥ w(n). If m is composite the descent continues.
For example, 737 can descend to 731 = 17 * 43 before reaching a twin.

Twelve overlapping intervals handle the entire unsigned 64-bit range.
The larger prime pairs use Lucas certificates checked by the kernel.
Above that range the three hypotheses address different local questions.

* With least factor 3, an ordinary prime in the class 1 mod 3 suffices.
  For an analytic route see Bennett, Martin, O'Bryant and Rechnitzer,
  Explicit bounds for primes in arithmetic progressions, arXiv 1802.00085.
* Up to the cube root, a shifted prime need only survive a variable sieve.
  The cofactor itself works whenever it is sufficiently rough and its shift is prime.
* Above the cube root the two factors are distinct primes. A local replacement
  can be either prime or semiprime, as proved in predecessor_shapes.

The interval certificates are unconditional. The three distribution
statements below are hypotheses.
-/

namespace OMA.R_oeis_a079390_R1_H2_R1_H2_R2

/-- One ordinary prime in a fixed relative interval, in the other reduced class mod 3. -/
def H1 : Prop :=
  ∀ x : ℕ, 2^64 ≤ x → x.Prime → x % 3 = 2 →
    ∃ s : ℕ, s.Prime ∧ s % 3 = 1 ∧ s < x ∧ 3*x ≤ 5*s

/-- Small initial factor. Sift the shift of just one earlier prime.
The primorial excludes precisely the primes below the weighted cutoff. -/
def H2 : Prop :=
  ∀ p c : ℕ, 5 ≤ p → p.Prime → p^2 ≤ c → p ≤ c.minFac →
    2^64 ≤ p*c → (p*c+2).Prime → ((c+2).Prime → c.minFac < p^2) →
    ∃ s : ℕ, 4 < s ∧ s < p*c+2 ∧ s.Prime ∧
      Nat.Coprime (s-2) (primorial ((p*(p*c+2)-1)/s))

/-- Large initial factor. Only products of two distinct primes occur.
A replacement with a larger first prime can still have a second prime factor. -/
def H3 : Prop :=
  ∀ p q : ℕ, 5 ≤ p → p.Prime → q.Prime → p < q → q < p^2 →
    2^64 ≤ p*q → (p*q+2).Prime →
    ∃ a b : ℕ, p < a ∧ a.Prime ∧ (b = 1 ∨ (a ≤ b ∧ b.Prime)) ∧
      a*b < p*q ∧ (a*b+2).Prime ∧ p*(p*q+2) ≤ a*(a*b+2)

lemma cover_band {n r b : ℕ} (hr : 2 < r) (pr : r.Prime) (pr' : (r+2).Prime)
    (room : b * (b+2)^2 ≤ (r*(r+2))^2)
    (comp : ¬ n.Prime) (lo : r < n) (hi : n ≤ b) :
      (∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)) := by
  refine ⟨r, hr, lo, pr, pr', ?_⟩
  have cmp : (n.minFac*(n+2))^2 ≤ (r*(r+2))^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul ((Nat.minFac_sq_le_self (by omega : 0 < n) comp).trans hi)
      (Nat.pow_le_pow_left (by omega) 2)).trans room
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _) cmp

lemma initial_cover {n : ℕ} (hn : 2 < n) (odd : n % 2 = 1) (comp : ¬ n.Prime)
    (hi : n ≤ 812490010) :
      (∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)) := by
  have lo : 5 < n := by
    by_contra! h
    rcases (show n = 3 ∨ n = 5 by omega) with rfl | rfl <;> exact comp (by norm_num)
  by_cases h9 : n ≤ 9
  · exact cover_band (r := 5) (b := 9) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h9
  have h11 : n ≠ 11 := fun e => comp (e.symm ▸ (by norm_num : Nat.Prime 11))
  by_cases h26 : n ≤ 26
  · exact cover_band (r := 11) (b := 26) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h26
  by_cases h45 : n ≤ 45
  · exact cover_band (r := 17) (b := 45) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h45
  by_cases h144 : n ≤ 144
  · exact cover_band (r := 41) (b := 144) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h144
  by_cases h711 : n ≤ 711
  · exact cover_band (r := 137) (b := 711) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h711
  by_cases h5745 : n ≤ 5745
  · exact cover_band (r := 659) (b := 5745) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h5745
  by_cases h102820 : n ≤ 102820
  · exact cover_band (r := 5741) (b := 102820) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h102820
  by_cases h4813303 : n ≤ 4813303
  · exact cover_band (r := 102761) (b := 4813303) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) h4813303
  exact cover_band (r := 4812419) (b := 812490010) (by decide) (by norm_num) (by norm_num)
      (by decide) comp (by omega) hi

/-- Binary powering with enough steps for each certificate exponent. -/
lemma residue_eq (a n k e : ℕ) (h : e < 2^k) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % n)
      (fun _ f j => (f (j/2)^2 * a^(j%2)) % n) k e) = a^e % n := by
  induction k generalizing e with
  | zero =>
    have eq : e = 0 := by simp at h; omega
    subst e
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    change ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % n)
      (fun _ f j => (f (j/2)^2 * a^(j%2)) % n) k (e/2))^2 * a^(e%2)) % n = _
    rw [ih _ (by omega)]
    have aux : a^e = (a^(e/2))^2 * a^(e%2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [aux]
    calc
      _ = ((a^(e/2) % n)^2 % n * (a^(e%2) % n)) % n := Nat.mul_mod _ _ _
      _ = ((a^(e/2))^2 % n * (a^(e%2) % n)) % n := by rw [← Nat.pow_mod]
      _ = _ := (Nat.mul_mod _ _ _).symm

lemma check_lucas (n a : ℕ) (hn : 1 < n) (small : n < 2^50) :
    let r := (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % n)
      (fun _ f j => (f (j/2)^2 * a^(j%2)) % n) 50)
    r (n-1) = 1 → (∀ q : ℕ, q.Prime → q ∣ n-1 → r ((n-1)/q) ≠ 1) → n.Prime := by
  intro r yes no
  have iffmod (e : ℕ) (he : e < 2^50) : (a : ZMod n)^e = 1 ↔ r e = 1 := by
    unfold r
    rw [residue_eq a n 50 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n),
      ZMod.natCast_eq_natCast_iff]
    change a^e % n = 1 % n ↔ _
    rw [Nat.mod_eq_of_lt hn]
  apply lucas_primality n (a : ZMod n)
  · exact (iffmod _ (by omega)).mpr yes
  · intro q hq dq
    exact fun eq => no q hq dq ((iffmod _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mp eq)

lemma prime_799998371 : Nat.Prime 799998371 := by
  apply check_lucas 799998371 2 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 5 ∨ q = 6529 ∨ q = 12253 := by
    rw [show 799998371 - 1 = 2 * (5 * (6529 * (12253))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 5) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 6529) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 12253) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel

lemma prime_799998373 : Nat.Prime 799998373 := by
  apply check_lucas 799998373 2 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 3 ∨ q = 2819 ∨ q = 7883 := by
    rw [show 799998373 - 1 = 2 * (2 * (3 * (3 * (2819 * (7883))))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 3) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 2819) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 7883) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel

lemma prime_589999952951 : Nat.Prime 589999952951 := by
  apply check_lucas 589999952951 17 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 5 ∨ q = 167 ∨ q = 239 ∨ q = 1237 := by
    rw [show 589999952951 - 1 = 2 * (5 * (5 * (167 * (239 * (239 * (1237)))))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 5) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 167) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 239) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 1237) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma prime_589999952953 : Nat.Prime 589999952953 := by
  apply check_lucas 589999952953 5 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 5569 ∨ q = 27763 := by
    rw [show 589999952953 - 1 = 2 * (2 * (2 * (3 * (3 * (53 * (5569 * (27763))))))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 3) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 53) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 5569) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 27763) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma prime_319999999590707 : Nat.Prime 319999999590707 := by
  apply check_lucas 319999999590707 2 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 449 ∨ q = 1877 ∨ q = 4691 ∨ q = 40471 := by
    rw [show 319999999590707 - 1 = 2 * (449 * (1877 * (4691 * (40471)))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 449) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 1877) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 4691) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 40471) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma prime_319999999590709 : Nat.Prime 319999999590709 := by
  apply check_lucas 319999999590709 2 (by decide) (by decide) (by decide +kernel)
  intro q pq d
  have cases : q = 2 ∨ q = 3 ∨ q = 467 ∨ q = 971 ∨ q = 1699 ∨ q = 34613 := by
    rw [show 319999999590709 - 1 = 2 * (2 * (3 * (467 * (971 * (1699 * (34613)))))) by decide] at d
    simp only [pq.dvd_mul, (Nat.dvd_prime (by norm_num : Nat.Prime 2) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 3) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 467) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 971) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 1699) (m := q)),
      (Nat.dvd_prime (by norm_num : Nat.Prime 34613) (m := q)), pq.ne_one, false_or] at d
    tauto
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every odd composite in the unsigned 64-bit range is covered, irrespective
of the primality of its right endpoint. -/
lemma unsigned_cover (n : ℕ) (hn : 2 < n) (odd : n % 2 = 1) (comp : ¬ n.Prime)
    (hi : n ≤ 18446744073709551615) :
      (∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)) := by
  by_cases h : n ≤ 812490010
  · exact initial_cover hn odd comp h
  by_cases ha : n ≤ 600000000000
  · exact cover_band (r := 799998371) (b := 600000000000) (by decide)
      prime_799998371 prime_799998373 (by decide) comp (by omega) ha
  by_cases hb : n ≤ 4000000000000000
  · exact cover_band (r := 589999952951) (b := 4000000000000000) (by decide)
      prime_589999952951 prime_589999952953 (by decide) comp (by omega) hb
  exact cover_band (r := 319999999590707) (b := 18446744073709551615) (by decide)
    prime_319999999590707 prime_319999999590709 (by decide) comp (by omega) hi

/-- A composite predecessor can be used again, preserving the lower bound. -/
lemma descend {b : ℕ} (first : ∀ n : ℕ, 2 < n → n % 2 = 1 → ¬ n.Prime → n ≤ b →
      (∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)))
    (localStep : ∀ n : ℕ, b < n → 2 < n → n % 2 = 1 → ¬ n.Prime → (n+2).Prime →
      (∃ m : ℕ, 2 < m ∧ m < n ∧ (m+2).Prime ∧ n.minFac * (n+2) ≤ m.minFac * (m+2))) :
    ∀ n : ℕ, 2 < n → n % 2 = 1 → ¬ n.Prime → (n+2).Prime →
      (∃ r : ℕ, 2 < r ∧ r < n ∧ r.Prime ∧ (r+2).Prime ∧ n.minFac*(n+2) ≤ r*(r+2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn odd comp right
    by_cases low : n ≤ b
    · exact first n hn odd comp low
    obtain ⟨m, hm, lt, qp, val⟩ := localStep n (by omega) hn odd comp right
    by_cases mp : m.Prime
    · exact ⟨m, hm, lt, mp, qp, by rwa [mp.minFac_eq] at val⟩
    have mo : m % 2 = 1 := by
      rcases qp.eq_two_or_odd with he|ho <;> omega
    obtain ⟨r, hr, hrm, rp, rq, bound⟩ := ih m lt hm mo mp qp
    exact ⟨r, hr, hrm.trans lt, rp, rq, val.trans bound⟩

lemma cofactor_local {p c : ℕ} (pp : 2 ≤ p) (hc : 2 < c) (ml : (p*c).minFac = p)
    (cp : (c+2).Prime) (rough : p^2 ≤ c.minFac) :
      (∃ m : ℕ, 2 < m ∧ m < (p*c) ∧ (m+2).Prime ∧ (p*c).minFac * ((p*c)+2) ≤ m.minFac * (m+2)) := by
  refine ⟨c, hc, by nlinarith, cp, ?_⟩
  rw [ml]
  calc
    p * (p*c+2) ≤ p^2 * (c+2) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ rough

lemma cofactor_prime {n p c : ℕ} (hn : 2 < n) (np : ¬n.Prime)
    (hp : n.minFac = p) (eq : p*c = n) (small : n < p^3) : c.Prime := by
  have pp := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have pc : p ≤ c := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < n) np
    rw [hp, sq, ← eq] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  by_contra nc
  have low : p ≤ c.minFac := by
    have cd : c ∣ n := ⟨p, by rw [mul_comm, eq]⟩
    rw [← hp]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd _) cd)
  have sqc : p^2 ≤ c := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self (by omega) nc)
  have contra := Nat.mul_le_mul_left p sqc
  rw [eq, show p*p^2=p^3 by ring] at contra
  omega

lemma factor_order {n : ℕ} (hn : 2 < n) (np : ¬ n.Prime) :
    n.minFac ≤ (n / n.minFac).minFac := by
  have lo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have pc := Nat.minFac_le_div (by omega : 0 < n) np
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
    (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))

lemma at_least_five {m : ℕ} (lo : 2 < m) (odd : m % 2 = 1) (nd : m % 3 ≠ 0) :
    5 ≤ m.minFac := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  have ge := prime.two_le
  have neither : m.minFac ≠ 4 := fun e => (by norm_num : ¬ Nat.Prime 4) (e ▸ prime)
  have fact := Nat.minFac_dvd m
  have ne2 : m.minFac ≠ 2 := fun h => by
    rw [h, Nat.dvd_iff_mod_eq_zero] at fact
    omega
  have ne3 : m.minFac ≠ 3 := fun h => by
    rw [h, Nat.dvd_iff_mod_eq_zero] at fact
    omega
  omega

lemma from_progression {n s : ℕ} (min3 : n.minFac = 3) (sp : s.Prime)
    (s3 : s % 3 = 1) (lo : 4 < s) (hi : s < n+2) (lb : 3*(n+2) ≤ 5*s) :
      (∃ m : ℕ, 2 < m ∧ m < n ∧ (m+2).Prime ∧ n.minFac * (n+2) ≤ m.minFac * (m+2)) := by
  have so := sp.eq_two_or_odd.resolve_left (by omega)
  have aux := at_least_five (m := s-2) (by omega) (by omega) (by omega)
  refine ⟨s-2, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega : 2 ≤ s)], ?_⟩
  rw [min3, Nat.sub_add_cancel (by omega : 2 ≤ s)]
  exact lb.trans (Nat.mul_le_mul_right _ aux)

/-- The subtraction of one preserves equality at the required endpoint. -/
lemma sieve_iff {m v : ℕ} (hm : 2 < m) (hv : 0 < v) :
    Nat.Coprime m (primorial ((v-1)/(m+2))) ↔ v ≤ m.minFac*(m+2) := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  constructor
  · intro h
    by_contra! lt
    have dvd := prime.dvd_primorial_iff.mpr
      ((Nat.le_div_iff_mul_le (by omega : 0 < m+2)).mpr
        (show m.minFac*(m+2) ≤ v-1 by omega))
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨m.minFac, prime, Nat.minFac_dvd m, dvd⟩ h
  · intro lb
    by_contra contra
    obtain ⟨d, pd, md, dd⟩ := Nat.Prime.not_coprime_iff_dvd.mp contra
    have low := Nat.minFac_le_of_dvd pd.two_le md
    have small := (Nat.le_div_iff_mul_le (by omega : 0 < m+2)).mp
      (low.trans (pd.dvd_primorial_iff.mp dd))
    omega

lemma from_sieve {n s : ℕ} (hn : 2 < n) (sp : s.Prime)
    (lo : 4 < s) (hi : s < n+2)
    (ok : Nat.Coprime (s-2) (primorial ((n.minFac*(n+2)-1)/s))) :
      (∃ m : ℕ, 2 < m ∧ m < n ∧ (m+2).Prime ∧ n.minFac * (n+2) ≤ m.minFac * (m+2)) := by
  have eq : s-2+2 = s := by omega
  have pos := (Nat.minFac_prime (by omega : n ≠ 1)).pos
  refine ⟨s-2, by omega, by omega, by rwa [eq], ?_⟩
  apply (sieve_iff (by omega : 2 < s-2) (by positivity : 0 < n.minFac*(n+2))).mp
  rwa [eq]

lemma least_at_product {a b : ℕ} (pa : a.Prime) (hb : b = 1 ∨ (a ≤ b ∧ b.Prime)) :
    (a*b).minFac = a := by
  rcases hb with rfl | ⟨le, pb⟩
  · simpa using pa.minFac_eq
  have lo := pa.two_le
  have pp := Nat.minFac_prime (by nlinarith : a*b ≠ 1)
  apply le_antisymm (Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b))
  rcases pp.dvd_mul.mp (Nat.minFac_dvd _) with l | r
  · exact (pa.dvd_iff_eq pp.ne_one).mp l |>.le
  · exact le.trans ((pb.dvd_iff_eq pp.ne_one).mp r).le

/-- When n < p^3 the two allowed shapes of m lose no possible local predecessor.
The weight forces m.minFac > p. Three factors would already exceed n. -/
lemma predecessor_shapes {n p : ℕ} (hp : 5 ≤ p) (tight : n < p^3) :
    (∃ m : ℕ, 2 < m ∧ m < n ∧ (m+2).Prime ∧ p*(n+2) ≤ m.minFac*(m+2)) ↔
    (∃ a b : ℕ, p < a ∧ a.Prime ∧ (b = 1 ∨ (a ≤ b ∧ b.Prime)) ∧
      a*b < n ∧ (a*b+2).Prime ∧ p*(n+2) ≤ a*(a*b+2)) := by
  constructor
  · rintro ⟨m, hm, lt, rq, cmp⟩
    have gt : p < m.minFac := by
      by_contra! le
      have bad : m.minFac*(m+2) < p*(n+2) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      omega
    have meq := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have prime := Nat.minFac_prime (by omega : m ≠ 1)
    have small : m < m.minFac^3 := (lt_trans lt tight).trans_le (Nat.pow_le_pow_left gt.le 3)
    refine ⟨m.minFac, m / m.minFac, gt, prime, ?_, by rwa [meq], by rwa [meq], by rwa [meq]⟩
    by_cases mp : m.Prime
    · exact Or.inl (by rw [mp.minFac_eq, Nat.div_self (by omega)])
    exact Or.inr ⟨Nat.minFac_le_div (by omega) mp, cofactor_prime hm mp rfl meq small⟩
  · rintro ⟨a,b,gt,ap,bp,sm,pair,prod⟩
    refine ⟨a*b, ?_, sm, pair, ?_⟩
    · rcases bp with rfl | ⟨ab,_⟩
      · rw [mul_one]; omega
      · nlinarith
    · rwa [least_at_product ap bp]

lemma no_square {p : ℕ} (p5 : 5 ≤ p) (pp : p.Prime) (right : (p*p+2).Prime) : False := by
  have ndiv : ¬ 3 ∣ p := by
    intro h
    have hp := (pp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at ndiv
  have d : 3 ∣ p*p+2 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with h | h <;> rw [h]
  have e := (right.dvd_iff_eq (by decide : 3 ≠ 1)).mp d
  nlinarith

lemma local_step (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ)
    (big : 18446744073709551615 < n) (hn : 2 < n) (odd : n % 2 = 1)
    (np : ¬ n.Prime) (right : (n+2).Prime) :
      (∃ m : ℕ, 2 < m ∧ m < n ∧ (m+2).Prime ∧ n.minFac * (n+2) ≤ m.minFac * (m+2)) := by
  have high : 2^64 ≤ n := by norm_num; omega
  by_cases hd : n % 3 = 0
  · have min3 : n.minFac = 3 := by
      have le := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_iff_mod_eq_zero.mpr hd)
      have lo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      have ne : n.minFac ≠ 2 := fun e => by
        have eq := (Nat.minFac_eq_two_iff _).mp e
        omega
      omega
    obtain ⟨s, sp, s3, hi, lb⟩ := h1 (n+2) (by omega) right (by omega)
    exact from_progression min3 sp s3 (by omega) hi lb
  let p := n.minFac
  let c := n / p
  have hp : n.minFac = p := rfl
  have eq : p*c = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have p5 : 5 ≤ p := at_least_five hn odd hd
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pc : p ≤ c := Nat.minFac_le_div (by omega) np
  have cp : (p*c+2).Prime := by rwa [eq]
  have bound : 2^64 ≤ p*c := by rwa [eq]
  by_cases wide : p^2 ≤ c
  · by_cases easy : (c+2).Prime ∧ p^2 ≤ c.minFac
    · have ml : (p*c).minFac = p := by rw [eq, hp]
      rw [← eq]
      exact cofactor_local (by omega) (by omega) ml easy.1 easy.2
    have rem : (c+2).Prime → c.minFac < p^2 := fun h => lt_of_not_ge fun le => easy ⟨h,le⟩
    obtain ⟨s, lo, hi, sp, cop⟩ := h2 p c p5 pp wide (factor_order hn np) bound cp rem
    rw [eq] at hi cop
    exact from_sieve hn sp lo hi (by rw [hp]; exact cop)
  · have small : n < p^3 := by
      calc n = p*c := eq.symm
           _ < p*p^2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
           _ = p^3 := by ring
    have cq := cofactor_prime hn np hp eq small
    have lt : p < c := lt_of_le_of_ne pc fun he =>
      no_square p5 pp (by rw [he] at cp ⊢; exact cp)
    have pair := h3 p c p5 pp cq lt (by omega) bound cp
    rw [eq] at pair
    exact (predecessor_shapes p5 small).mpr pair

theorem main : H1 → H2 → H3 → OMA.R_oeis_a079390_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact descend unsigned_cover (local_step h1 h2 h3)

end OMA.R_oeis_a079390_R1_H2_R1_H2_R2
