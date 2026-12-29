import OMAReductions.R_oeis_a254576_R1_H1_R1

-- Reduction oeis-a254576.R1.H1.R1.H2.R2 of step oeis-a254576.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R2

open Finset


/- The four-factor bound used in atLeast follows lower_totient
in oeis-a254576.R1.H1.R1.H2.R1. Here an exhaustive weighted sieve
raises the uniform minimum to 1025 distinct prime factors.
It uses only the incompatibility r does not divide q-1 among prime
factors, and an exact arithmetic certificate for each permitted pattern
of the primes from 5 through at most 23.

Remove the two largest primes x < y, leaving a cofactor a. Writing
b = 3 phi(a), d = b-a, the equation becomes a divisor-pair condition
on a*b+d. The smaller divisor u is congruent to -a modulo d and
determines both remaining primes. Minimality rules out u = 1. Coprimality rules out 2, 3, 4 and d.

The first residue representative gives a test of a single candidate
per cofactor. Later representatives require only divisors in (d,a).
Neither test refers to the totient of the reconstructed number. -/
def H1 : Prop := ∀ a : ℕ, Squarefree a → 1023 ≤ a.primeFactors.card →
  (∀ q ∈ a.primeFactors, 5 ≤ q) →
  (∀ r ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ r ∣ q-1) →
  let b := 3*a.totient
  let d := b-a
  0 < d →
  let x := a/d + 2
  let u := d*(x-1)-a
  5 ≤ u → u < d → u < a → u.Coprime (6*a*b*d) → u ∣ a*b+d →
  (∀ q ∈ a.primeFactors, q < x) → x.Prime →
  u ∣ a*x+1 → let y := (a*x+1)/u + 1
  x < y → y.Prime → ¬ (a*x*y+2).Prime

def H2 : Prop := ∀ a : ℕ, Squarefree a → 1023 ≤ a.primeFactors.card →
  (∀ q ∈ a.primeFactors, 5 ≤ q) →
  (∀ r ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ r ∣ q-1) →
  let b := 3*a.totient
  let d := b-a
  0 < d →
  ∀ u : ℕ, d < u → 5 ≤ u → u < a → u.Coprime (6*a*b*d) → u ∣ a*b+d → d ∣ a+u →
  let x := (a+u)/d + 1
  (∀ q ∈ a.primeFactors, q < x) → x.Prime →
  u ∣ a*x+1 → let y := (a*x+1)/u + 1
  x < y → y.Prime → ¬ (a*x*y+2).Prime


lemma incompatible {n u v : ℕ} (ht : n + 1 = 3 * n.totient)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors) : ¬ u ∣ v-1 := by
  intro h
  obtain ⟨hup,hu',-⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp,hv',-⟩ := Nat.mem_primeFactors.mp hv
  have he : u ∣ n.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hv')
    rwa [Nat.totient_prime hvp]
  have hd : u ∣ n+1 := ht.symm ▸ dvd_mul_of_dvd_right he 3
  exact hup.not_dvd_one (by simpa using Nat.dvd_sub hd hu')


lemma minimum {n : ℕ} (hn : n % 2 = 1) (h3 : ¬3 ∣ n)
    (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hq
  have h2 := hp.two_le
  by_contra h
  have : q ≤ 4 := by omega
  interval_cases q
  · omega
  · exact h3 hd
  · exact (by decide : ¬ Nat.Prime 4) hp


lemma atLeast {n : ℕ} (hn : 5 ≤ n) (hsf : Squarefree n)
    (h5 : ∀ q ∈ n.primeFactors, 5 ≤ q)
    (ht : n + 1 = 3*n.totient) : 3125 ≤ n := by
  by_cases h : 5 ≤ n.primeFactors.card
  · calc
      3125 = 5^5 := by decide
      _ ≤ 5^n.primeFactors.card := Nat.pow_le_pow_right (by decide) h
      _ = ∏ _ ∈ n.primeFactors, (5:ℕ) := (prod_const _).symm
      _ ≤ ∏ q ∈ n.primeFactors, q := prod_le_prod (by intros; omega) h5
      _ = n := Nat.prod_primeFactors_of_squarefree hsf
  exfalso
  have hp : (4/5:ℚ)^n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, (1 - (q:ℚ)⁻¹) := by
    rw [← prod_const]
    apply prod_le_prod (by intros; norm_num)
    intro q hq
    have hq' : (5:ℚ) ≤ q := by exact_mod_cast h5 q hq
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) hq'
    rw [one_div] at hi
    linarith
  have hc : (4/5:ℚ)^4 ≤ (4/5:ℚ)^n.primeFactors.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he : (n:ℚ) + 1 = 3*(n.totient:ℚ) := by exact_mod_cast ht
  rw [Nat.totient_eq_mul_prod_factors] at he
  have he' := mul_le_mul_of_nonneg_left (hc.trans hp) (show (0:ℚ) ≤ n by positivity)
  have hn' : (5:ℚ) ≤ n := by exact_mod_cast hn
  linarith


/- A certificate for an exhaustive pool avoids testing every integer
up to the cutoff. Any prime at most N must divide N factorial.
The divisibility below is verified just once for the whole list. -/
lemma pool {L : List ℕ} {N : ℕ}
    (hl : L.all (fun q => decide q.Prime) = true)
    (h : (L.map (fun q => q^(N/(q-1)))).prod % N.factorial = 0)
    {p : ℕ} (hp : p.Prime) (hpN : p ≤ N) : p ∈ L := by
  have hd := ((Nat.Prime.dvd_factorial hp).mpr hpN).trans (Nat.dvd_of_mod_eq_zero h)
  suffices h' : ∃ q ∈ L, p ∣ q by
    obtain ⟨q,hq,hpq⟩ := h'
    have hpr : Nat.Prime q := of_decide_eq_true ((List.all_eq_true.mp hl) q hq)
    rwa [(Nat.prime_dvd_prime_iff_eq hp hpr).mp hpq]
  clear h hl
  induction L with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons, hp.dvd_mul] at hd
    rcases hd with ht|ht
    · exact ⟨q,by simp,hp.dvd_of_dvd_pow ht⟩
    · obtain ⟨r,hr,hrd⟩ := ih ht
      exact ⟨r,by simp [hr],hrd⟩

/- Extra factors in the pool, including any repetitions, can only
decrease the product. A term omitted from the pool must have weight 1. -/
lemma listBelow (w : ℕ → ℚ) (w0 : ∀ q, 0 ≤ w q) (w1 : ∀ q, w q ≤ 1)
    (L : List ℕ) (S : Finset ℕ)
    (hout : ∀ q ∈ S, q ∉ L → w q = 1) :
    (L.map w).prod ≤ ∏ q ∈ S, w q := by
  induction L generalizing S with
  | nil =>
    rw [Finset.prod_eq_one (fun q hq => hout q hq (by simp))]
    simp
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hr : r ∈ S
    · rw [← Finset.mul_prod_erase S w hr]
      apply mul_le_mul_of_nonneg_left _ (w0 r)
      apply ih
      intro q hq hqL
      exact hout q (mem_erase.mp hq).2 (by simp [hqL,(mem_erase.mp hq).1])
    · have hS : ∀ q ∈ S, q ∉ L → w q = 1 := by
        intro q hq hn
        exact hout q hq (by simp [hn,show q ≠ r by rintro rfl; contradiction])
      have hpos : 0 ≤ ∏ q ∈ S, w q := prod_nonneg fun q _ => w0 q
      exact (mul_le_mul_of_nonneg_left (ih S hS) (w0 r)).trans
        (mul_le_of_le_one_left hpos (w1 r))

lemma weightedProd (L : List ℕ) (f g : ℕ → ℕ) :
    (L.map (fun q => (f q : ℚ) / g q)).prod =
      ((L.map f).prod : ℚ) / (L.map g).prod := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]
    exact div_mul_div_comm _ _ _ _


lemma testPrimes {L : List ℕ}
    (h : L.all (fun q => decide (2 ≤ q) && decide (q ≤ 10883) &&
      [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103].all (fun r => q == r || q % r != 0)) = true) :
    L.all (fun q => decide q.Prime) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  have hh := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨hlo,hhi⟩,hr⟩ := hh
  by_contra hn
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := (Nat.le_div_iff_mul_le hp.pos).mp
    (Nat.minFac_le_div (show 0 < q by omega) hn)
  have hb : q.minFac ≤ 104 := by
    by_contra ht
    have ha : 105 * 105 ≤ q.minFac * q.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hm := pool (L := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]) (N := 104)
    (by decide +kernel) (by decide +kernel) hp hb
  have hj := List.all_eq_true.mp hr q.minFac hm
  have he : q ≠ q.minFac := fun e => hn (e.symm ▸ hp)
  simp [he,Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd q)] at hj


lemma scaledRatio (q t : ℕ) (ht : 2 ≤ t) (h : 2 ≤ q) :
    (((q-1)*t : ℕ) : ℚ) / ((q*(t-1) : ℕ) : ℚ) *
      (((t-1 : ℕ) : ℚ) / (t : ℚ)) = 1 - (q:ℚ)⁻¹ := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast h
  have ht' : (2:ℚ) ≤ t := by exact_mod_cast ht
  have hq0 : (0:ℚ) < q := by linarith
  have ht0 : (0:ℚ) < t := by linarith
  have ht1 : (0:ℚ) < (t:ℚ)-1 := by linarith
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ t by omega),
    Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  field_simp

lemma listPositive (L : List ℕ) (g : ℕ → ℕ) (hg : ∀ j, 0 < g j) :
    0 < (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simpa only [List.map_cons, List.prod_cons] using Nat.mul_pos (hg a) ih

lemma compareInteger {t A B M : ℕ} (ht : 2 ≤ t) (hb : 0 < B)
    (h : 3001*B*t^M < 9000*A*(t-1)^M) :
    (3001/9000:ℚ) < (A:ℚ)/B * (((t-1:ℕ) : ℚ) / (t:ℚ))^M := by
  have hq : (3001:ℚ)*B*(t:ℚ)^M < 9000*A*((t-1:ℕ):ℚ)^M := by exact_mod_cast h
  have ht' : 0 < t := by omega
  rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/- Normalize each small Euler factor by (t-1)/t. Above t the Euler
factor is at least this baseline. Below t we can insert all permitted
primes, as all of their normalized factors are at most one. -/
lemma weightWindow (S : Finset ℕ) (L : List ℕ) (t M : ℕ) (G : ℕ → Bool)
    (ht : 2 ≤ t) (hm : S.card ≤ M) (lo : ∀ q ∈ S, 5 ≤ q)
    (hc : ∀ q ∈ S, q < t → q ∈ L) (hg : ∀ q ∈ S, G q = true)
    (hcpt :
      let P := fun u : ℕ → ℕ =>
        (L.map (fun q => if 2 ≤ q ∧ q < t ∧ G q then u q else 1)).prod
      3001 * P (fun q => q*(t-1)) * t^M < 9000 * P (fun q => (q-1)*t) * (t-1)^M) :
    (3001/9000:ℚ) < ∏ q ∈ S, (1 - (q:ℚ)⁻¹) := by
  let f := fun q => if 2 ≤ q ∧ q < t ∧ G q then (q-1)*t else 1
  let g := fun q => if 2 ≤ q ∧ q < t ∧ G q then q*(t-1) else 1
  let w := fun q => (f q : ℚ) / g q
  let b : ℚ := ((t-1:ℕ):ℚ) / t
  have hg0 (q : ℕ) : 0 < g q := by
    unfold g
    split
    · exact Nat.mul_pos (by omega) (by omega)
    · decide
  have h0 (q : ℕ) : 0 ≤ w q := by unfold w; positivity
  have h1 (q : ℕ) : w q ≤ 1 := by
    apply (div_le_one (show (0:ℚ) < g q by exact_mod_cast hg0 q)).mpr
    apply Nat.cast_le.mpr
    unfold f g
    split
    · rw [Nat.sub_mul,Nat.mul_sub]
      simp only [one_mul,mul_one]
      omega
    · exact le_rfl
  have hout : ∀ q ∈ S, q ∉ L → w q = 1 := by
    intro q hq he
    have hn : ¬ q < t := fun h => he (hc q hq h)
    simp [w,f,g,hn]
  have hle := listBelow w h0 h1 L S hout
  have ht0 : 0 < t := by omega
  have hb : 0 ≤ b := by unfold b; positivity
  have hb1 : b ≤ 1 := (div_le_one (by positivity : (0:ℚ) < t)).mpr
    (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hw : (3001/9000:ℚ) < (L.map w).prod * b^M := by
    rw [show (L.map w).prod = ((L.map f).prod:ℚ) / (L.map g).prod from weightedProd L f g]
    exact compareInteger ht (listPositive L g hg0) hcpt
  have hsmall (q : ℕ) (hs : q ∈ S) : w q * b ≤ 1 - (q:ℚ)⁻¹ := by
    have hq := lo q hs
    by_cases hu : q < t
    · have hif : 2 ≤ q ∧ q < t ∧ G q := ⟨by omega, hu, hg q hs⟩
      simp only [w,f,g,if_pos hif]
      exact (scaledRatio q t ht (by omega)).le
    · have htq : (t:ℚ) ≤ q := Nat.cast_le.mpr (by omega)
      have hi := one_div_le_one_div_of_le (by positivity : (0:ℚ)<t) htq
      simp only [w,f,g,hu, and_false, false_and, if_false, Nat.cast_one, div_one, one_mul]
      unfold b
      rw [Nat.cast_sub (by omega),Nat.cast_one, sub_div, div_self (by positivity)]
      simp only [one_div] at hi ⊢
      exact sub_le_sub_left hi 1
  have hs0 : 0 ≤ ∏ q ∈ S, w q := prod_nonneg (fun q _ => h0 q)
  refine hw.trans_le (le_trans (mul_le_mul hle
    (pow_le_pow_of_le_one hb hb1 hm) (pow_nonneg hb _) hs0) ?_)
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_le_prod (fun q _ => mul_nonneg (h0 q) hb) hsmall


lemma limitWindow {n : ℕ} (hn : 5 ≤ n) (hsf : Squarefree n)
    (h5 : ∀ q ∈ n.primeFactors, 5 ≤ q)
    (ht : n + 1 = 3*n.totient)
    (hw : (3001/9000:ℚ) < ∏ q ∈ n.primeFactors, (1 - (q:ℚ)⁻¹)) : False := by
  have hn' : (3125:ℚ) ≤ n := by exact_mod_cast atLeast hn hsf h5 ht
  have hp := mul_lt_mul_of_pos_left hw (show (0:ℚ)<n by linarith)
  have he : (n:ℚ)+1=3*(n.totient:ℚ) := by exact_mod_cast ht
  rw [Nat.totient_eq_mul_prod_factors] at he
  linarith


/- Branch on the small primes. If a prime r occurs then no q in the
support is 1 modulo r. Otherwise r itself is unavailable. A cutoff for
each admissible pattern was chosen by exact product comparison. -/
set_option maxRecDepth 42000 in
set_option maxHeartbeats 30000000 in
lemma dense {n : ℕ} (ht : n + 1 = 3*n.totient)
    (h5 : ∀ q ∈ n.primeFactors, 5 ≤ q)
    (hm : n.primeFactors.card ≤ 1024) :
    (3001/9000:ℚ) < ∏ q ∈ n.primeFactors, (1 - (q:ℚ)⁻¹) := by
  let L : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
     61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
     149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
     239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
     347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
     443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
     563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
     659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
     773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
     887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
     1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117,
     1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
     1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
     1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
     1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
     1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
     1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
     1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
     2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
     2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
     2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399,
     2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551,
     2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
     2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
     2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953,
     2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089,
     3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253,
     3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373,
     3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529,
     3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643,
     3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793,
     3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
     3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073,
     4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219,
     4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
     4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513,
     4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651,
     4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799,
     4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957,
     4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
     5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237,
     5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
     5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527,
     5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683,
     5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
     5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981,
     5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131,
     6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
     6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
     6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571,
     6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719,
     6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
     6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001,
     7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187,
     7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333,
     7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517,
     7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639,
     7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789,
     7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937,
     7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111,
     8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269,
     8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429,
     8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599,
     8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
     8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863,
     8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029,
     9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187,
     9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341,
     9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467,
     9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631,
     9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787,
     9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929,
     9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103,
     10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259,
     10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427,
     10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597,
     10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733,
     10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883]
  have valid := testPrimes (L := L) (by decide +kernel)
  have complete : (L.map (fun q => q^(10883/(q-1)))).prod % Nat.factorial 10883 = 0 := by
    decide +kernel
  have cover (t : ℕ) (hb : t ≤ 10883) (q : ℕ) (hq : q ∈ n.primeFactors) (he : q < t) : q ∈ L :=
    pool (L := L) (N := 10883) valid complete (Nat.prime_of_mem_primeFactors hq) (he.le.trans hb)
  have pos {r q : ℕ} (hr : r ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
      (q-1)%r ≠ 0 := fun h => incompatible ht hr hq (Nat.dvd_of_mod_eq_zero h)
  have neg {r q : ℕ} (hr : r ∉ n.primeFactors) (hq : q ∈ n.primeFactors) :
      q ≠ r := fun e => hr (e ▸ hq)
  by_cases b5 : 5 ∈ n.primeFactors
  · by_cases b7 : 7 ∈ n.primeFactors
    · by_cases b11 : 11 ∈ n.primeFactors
      · exact (incompatible ht b5 b11 (by decide)).elim
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · by_cases b19 : 19 ∈ n.primeFactors
            · by_cases b23 : 23 ∈ n.primeFactors
              · refine weightWindow _ L 8537 1024
                  (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0 && (q-1)%19 != 0 && (q-1)%23 != 0)
                  (by decide) hm h5 (cover _ (by decide)) ?_ ?_
                · intro q hq
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                  exact ⟨⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩, pos b19 hq⟩, pos b23 hq⟩
                · decide +kernel
              · refine weightWindow _ L 7607 1024
                  (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0 && (q-1)%19 != 0 && q != 23)
                  (by decide) hm h5 (cover _ (by decide)) ?_ ?_
                · intro q hq
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                  exact ⟨⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩, pos b19 hq⟩, neg b23 hq⟩
                · decide +kernel
            · refine weightWindow _ L 8039 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0 && q != 19)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩, neg b19 hq⟩
              · decide +kernel
          · by_cases b19 : 19 ∈ n.primeFactors
            · refine weightWindow _ L 9677 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && q != 17 && (q-1)%19 != 0)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩, pos b19 hq⟩
              · decide +kernel
            · refine weightWindow _ L 5507 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && q != 17 && q != 19)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩, neg b19 hq⟩
              · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · by_cases b19 : 19 ∈ n.primeFactors
            · refine weightWindow _ L 10883 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && q != 13 && (q-1)%17 != 0 && (q-1)%19 != 0)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩, pos b19 hq⟩
              · decide +kernel
            · refine weightWindow _ L 5623 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && q != 13 && (q-1)%17 != 0 && q != 19)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩, neg b19 hq⟩
              · decide +kernel
          · refine weightWindow _ L 7823 1024
              (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && (q-1)%7 != 0 && q != 11 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel
    · by_cases b11 : 11 ∈ n.primeFactors
      · exact (incompatible ht b5 b11 (by decide)).elim
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · by_cases b19 : 19 ∈ n.primeFactors
            · refine weightWindow _ L 8069 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && q != 7 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0 && (q-1)%19 != 0)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩, pos b19 hq⟩
              · decide +kernel
            · refine weightWindow _ L 4919 1024
                (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && q != 7 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0 && q != 19)
                (by decide) hm h5 (cover _ (by decide)) ?_ ?_
              · intro q hq
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩, neg b19 hq⟩
              · decide +kernel
          · refine weightWindow _ L 6763 1024
              (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && q != 7 && q != 11 && (q-1)%13 != 0 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩
            · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 6637 1024
              (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && q != 7 && q != 11 && q != 13 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 5059 1024
              (fun q : ℕ => decide (5 ≤ q) && (q-1)%5 != 0 && q != 7 && q != 11 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, pos b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel
  · by_cases b7 : 7 ∈ n.primeFactors
    · by_cases b11 : 11 ∈ n.primeFactors
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 6947 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && (q-1)%11 != 0 && (q-1)%13 != 0 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, pos b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4969 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && (q-1)%11 != 0 && (q-1)%13 != 0 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, pos b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩
            · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 5483 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && (q-1)%11 != 0 && q != 13 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, pos b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4289 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && (q-1)%11 != 0 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, pos b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 8053 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 5171 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && q != 11 && (q-1)%13 != 0 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩
            · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 5927 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && q != 11 && q != 13 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4441 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && (q-1)%7 != 0 && q != 11 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, pos b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel
    · by_cases b11 : 11 ∈ n.primeFactors
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 5623 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && (q-1)%11 != 0 && (q-1)%13 != 0 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, pos b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4409 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && (q-1)%11 != 0 && (q-1)%13 != 0 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, pos b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩
            · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 4729 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && (q-1)%11 != 0 && q != 13 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, pos b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 3919 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && (q-1)%11 != 0 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, pos b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel
      · by_cases b13 : 13 ∈ n.primeFactors
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 6599 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && q != 11 && (q-1)%13 != 0 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4751 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && q != 11 && (q-1)%13 != 0 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, pos b13 hq⟩, neg b17 hq⟩
            · decide +kernel
        · by_cases b17 : 17 ∈ n.primeFactors
          · refine weightWindow _ L 5261 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && q != 11 && q != 13 && (q-1)%17 != 0)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, pos b17 hq⟩
            · decide +kernel
          · refine weightWindow _ L 4157 1024
              (fun q : ℕ => decide (5 ≤ q) && q != 5 && q != 7 && q != 11 && q != 13 && q != 17)
              (by decide) hm h5 (cover _ (by decide)) ?_ ?_
            · intro q hq
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨⟨⟨⟨h5 q hq, neg b5 hq⟩, neg b7 hq⟩, neg b11 hq⟩, neg b13 hq⟩, neg b17 hq⟩
            · decide +kernel


lemma many {n : ℕ} (hn : 5 ≤ n) (hsf : Squarefree n)
    (h5 : ∀ q ∈ n.primeFactors, 5 ≤ q)
    (ht : n + 1 = 3*n.totient) : 1025 ≤ n.primeFactors.card := by
  by_contra! hm
  exact limitWindow hn hsf h5 ht (dense ht h5 (by omega))


/- Complete a product in the two largest primes. Here a is the
remaining cofactor and b is three times its totient. No estimates
for the distribution of primes are involved in this identity. -/
lemma lastPair {a b x y : ℕ} (ha : 1 < a) (hx : 5 ≤ x)
    (hy : x+2 ≤ y)
    (he : a*x*y+1 = b*(x-1)*(y-1)) :
    let d := b-a
    let u := d*(x-1)-a
    let v := d*(y-1)-a
    a < b ∧ 0 < u ∧ u < a ∧ d*(x-1) = a+u ∧ d*(y-1) = a+v ∧
      u*v = a*b+d ∧ u*(y-1) = a*x+1 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
  simp only [Nat.add_sub_cancel_left] at he ⊢
  have hax : a*(1+w) < b*w := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right z h]
  have hb : a < b := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right w h]
  obtain ⟨d,hb'⟩ := Nat.exists_eq_add_of_le hb.le
  subst b
  simp only [Nat.add_sub_cancel_left]
  have hd : 0 < d := by omega
  have hu : a < d*w := by nlinarith
  have hv : a < d*z := by exact hu.trans_le (Nat.mul_le_mul_left d (by omega))
  let u := d*w-a
  let v := d*z-a
  have ueq : d*w = a+u := by unfold u; omega
  have veq : d*z = a+v := by unfold v; omega
  have huv : u*v = a*(a+d)+d := by
    nlinarith [congrArg (fun n => d*n) he, congrArg (fun n => a*n) ueq,
      congrArg (fun n => a*n) veq, congrArg₂ (· * ·) ueq veq]
  have hsmall : u < a := by
    by_contra! hun
    have hv' : a+2*d ≤ v := by
      have hz : w+2 ≤ z := by omega
      nlinarith [Nat.mul_le_mul_left d hz]
    have he' := Nat.mul_le_mul hun hv'
    nlinarith
  have uz : u*z = a*(1+w)+1 := by nlinarith [congrArg (fun n => n*z) ueq]
  exact ⟨hb, Nat.sub_pos_of_lt hu, hsmall, ueq, veq, huv, uz⟩


lemma largest {n : ℕ} (hsf : Squarefree n) (hc : 1 ≤ n.primeFactors.card) :
    ∃ m y : ℕ, n = m*y ∧ y ∈ n.primeFactors ∧ Squarefree m ∧
      m.primeFactors ⊆ n.primeFactors ∧ m.primeFactors.card+1 = n.primeFactors.card ∧
      (∀ q ∈ m.primeFactors, q < y) ∧ n.totient = m.totient * (y-1) := by
  let S := n.primeFactors
  have hn : S.Nonempty := Finset.card_pos.mp hc
  let y := S.max' hn
  have hy : y ∈ S := Finset.max'_mem S hn
  have hp := Nat.prime_of_mem_primeFactors hy
  let m := ∏ q ∈ S.erase y, q
  have hprod : n = m*y :=
    (Nat.prod_primeFactors_of_squarefree hsf).symm.trans (prod_erase_mul S id hy).symm
  have hfac : m.primeFactors = S.erase y :=
    Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)
  have hs : Squarefree (m*y) := hprod ▸ hsf
  refine ⟨m,y,hprod,hy,Squarefree.squarefree_of_dvd (dvd_mul_right m y) hs,?_,?_,?_,?_⟩
  · rw [hfac]
    exact erase_subset y S
  · rw [hfac]
    exact Finset.card_erase_add_one hy
  · intro q hq
    rw [hfac] at hq
    exact lt_of_le_of_ne (Finset.le_max' S q (mem_erase.mp hq).2) (mem_erase.mp hq).1
  · calc
      n.totient = (m*y).totient := congrArg Nat.totient hprod
      _ = _ := by rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs), Nat.totient_prime hp]

lemma recover {a d u x y : ℕ} (hx : 5 ≤ x) (hy : x+2 ≤ y)
    (hd : 0 < d) (hu : 0 < u)
    (hux : d*(x-1) = a+u) (huy : u*(y-1) = a*x+1) :
    x = (a+u)/d + 1 ∧ y = (a*x+1)/u + 1 ∧ (u ≤ d → x = a/d + 2) := by
  refine ⟨?_,?_,?_⟩
  · rw [← hux, Nat.mul_div_cancel_left _ hd]
    omega
  · rw [← huy, Nat.mul_div_cancel_left _ hu]
    omega
  intro hud
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
  rw [show 2+k-1=k+1 by omega] at hux
  have he : a/d = k := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  omega


lemma sieveDivisor {a b d u x : ℕ} (hx : 5 ≤ x) (hp : x.Prime)
    (hb : b = 3*a.totient) (hbd : b = a+d)
    (hux : d*(x-1)=a+u) (hdx : u ∣ a*x+1) (hu1 : 1 < u) :
    5 ≤ u ∧ u ≠ d ∧ u.Coprime (6*a*b*d) := by
  have hbase : u.Coprime (a*x) := Nat.Coprime.of_dvd_left hdx
    (Nat.coprime_self_add_left.mpr (by simp))
  have ha : u.Coprime a := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hbase
  have hd : u.Coprime d :=
    Nat.Coprime.of_dvd_right (show d ∣ a+u from ⟨x-1,hux.symm⟩)
      (Nat.coprime_add_self_right.mpr ha)
  have he : b*(x-1) = a*x+u := by
    rw [hbd,add_mul,hux,Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right a (show 0 < x by omega)
    omega
  have htotal : u.Coprime (b*(x-1)) := by
    rw [he]
    exact Nat.coprime_add_self_right.mpr hbase
  have huB := Nat.Coprime.of_dvd_right (dvd_mul_right b (x-1)) htotal
  have h6 : 6 ∣ b*(x-1) := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    obtain ⟨w,hw⟩ := (show 2 ∣ x-1 by omega)
    rw [hb,hw]
    exact ⟨a.totient*w,by ring⟩
  have hu6 := Nat.Coprime.of_dvd_right h6 htotal
  refine ⟨?_,fun e => hu1.ne' (hd.eq_one_of_dvd (e ▸ dvd_refl _)),
    ((hu6.mul_right ha).mul_right huB).mul_right hd⟩
  by_contra! h
  interval_cases u <;> exact (by decide : ¬ Nat.Coprime _ 6) hu6


lemma eliminate (h₁ : H1) (h₂ : H2) {a x y : ℕ} (ha : 1 < a)
    (hsf : Squarefree a) (hc : 1023 ≤ a.primeFactors.card)
    (h5 : ∀ q ∈ a.primeFactors, 5 ≤ q)
    (hind : ∀ r ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ r ∣ q-1)
    (htop : ∀ q ∈ a.primeFactors, q < x) (hp : x.Prime) (hx : 5 ≤ x)
    (hq : y.Prime) (hy : x+2 ≤ y)
    (he : a*x*y+1 = 3*a.totient*(x-1)*(y-1))
    (hn : (a*x*y+2).Prime)
    (hmin : (a*x+2).Prime → a*x+1 ≠ 3*a.totient*(x-1)) : False := by
  let b := 3*a.totient
  let d := b-a
  let u := d*(x-1)-a
  let v := d*(y-1)-a
  obtain ⟨hb,hu,hua,hux,_,hpair,huy⟩ := lastPair ha hx hy he
  have hd : 0 < d := Nat.sub_pos_of_lt hb
  have huv : u ∣ a*b+d := ⟨v,hpair.symm⟩
  have hdv : d ∣ a+u := ⟨x-1,hux.symm⟩
  have hdx : u ∣ a*x+1 := ⟨y-1,huy.symm⟩
  have hu1 : 1 < u := by
    have h1 : 0 < u := hu
    by_contra! h
    have hone : u = 1 := by omega
    have heq : u*(y-1) = a*x+1 := huy
    rw [hone,one_mul] at heq
    have hy' : y = a*x+2 := by omega
    apply hmin (hy' ▸ hq)
    have hbd : 3*a.totient = a+d := Nat.add_sub_of_le hb.le |>.symm
    have hdu : d*(x-1) = a+1 := hux.trans (congrArg (a + ·) hone)
    rw [hbd,add_mul,Nat.mul_sub,mul_one,hdu]
    have := Nat.le_mul_of_pos_right a (show 0 < x by omega)
    omega
  obtain ⟨hu5,hud,hcop⟩ := sieveDivisor (b := b) (d := d) (u := u) hx hp rfl
    (Nat.add_sub_of_le hb.le).symm hux hdx hu1
  obtain ⟨r,s,t⟩ := recover hx hy hd hu hux huy
  have hxy : x < y := by omega
  rcases le_or_gt u d with hu'|hu'
  · have hs := h₁ a hsf hc h5 hind hd
    dsimp only at hs
    rw [← t hu', ← s] at hs
    exact hs hu5 (lt_of_le_of_ne hu' hud) hua hcop huv htop hp hdx hxy hq hn
  · have hs := h₂ a hsf hc h5 hind hd u hu' hu5 hua hcop huv hdv
    dsimp only at hs
    rw [← r, ← s] at hs
    exact hs htop hp hdx hxy hq hn


lemma atSeven {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p-2)
    (he : p-1 = (p-2).totient*3) : 7 ≤ p := by
  by_contra! h
  have hl := hp.two_le
  interval_cases p
  · exact h3 (by decide)
  · exact (by decide : ¬(3-1 = Nat.totient (3-2)*3)) he
  · exact (by decide : ¬Nat.Prime 4) hp
  · exact h3 (by decide)
  · exact (by decide : ¬Nat.Prime 6) hp


lemma descent (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 5 ≤ n)
    (hp : (n+2).Prime) (hsf : Squarefree n) (h3 : ¬3 ∣ n)
    (he : n+1 = 3*n.totient) : False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ho : n % 2 = 1 := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    have h5 := minimum ho h3
    have hbig := many hn hsf h5 he
    obtain ⟨m,y,hmy,hyN,hmSF,hmN,hmc,hyTop,hphiN⟩ := largest hsf (by omega)
    obtain ⟨a,x,hax,hxM,haSF,haM,hac,hxTop,hphiM⟩ := largest hmSF (by omega)
    have hac' : 1023 ≤ a.primeFactors.card := by omega
    have ha : 1 < a := by
      by_contra! h
      have ht := Nat.primeFactors_eq_empty.mpr (show a=0 ∨ a=1 by omega)
      rw [ht, card_empty] at hac'
      omega
    have hx := h5 x (hmN hxM)
    have hy := h5 y hyN
    have px := Nat.prime_of_mem_primeFactors hxM
    have py := Nat.prime_of_mem_primeFactors hyN
    have hxy : x+2 ≤ y := by
      have := hyTop x hxM
      have ox := Nat.odd_iff.mp (px.odd_of_ne_two (by omega))
      have oy := Nat.odd_iff.mp (py.odd_of_ne_two (by omega))
      omega
    have hsup : a.primeFactors ⊆ n.primeFactors := fun _ h => hmN (haM h)
    have hma : n = a*x*y := by rw [hmy,hax]
    apply eliminate h₁ h₂ ha haSF hac' (fun q hq => h5 q (hsup hq))
      (fun _ hr _ hq => incompatible he (hsup hr) (hsup hq)) hxTop px hx py hxy
    · rw [← hma, he, hphiN, hphiM]
      ring
    · rwa [← hma]
    · intro hp' he'
      have hm : 5 ≤ a*x := by nlinarith [Nat.le_mul_of_pos_left x (by omega : 0 < a)]
      have hlt : a*x < n := by rw [hma]; nlinarith
      have h3' : ¬3 ∣ a*x := fun h => h3 (hma.symm ▸ dvd_mul_of_dvd_left h y)
      apply ih _ hlt hm hp' (hax ▸ hmSF) h3'
      rw [← hax,hphiM,hax,← mul_assoc]
      exact he'


theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1.H2 := by
  intro h₁ h₂ p hp hsf h3 he
  have h7 := atSeven hp h3 he
  apply descent h₁ h₂ (p-2) (by omega) (by rwa [Nat.sub_add_cancel hp.two_le]) hsf h3
  rwa [show p-2+1 = p-1 by omega, mul_comm]

end OMA.R_oeis_a254576_R1_H1_R1_H2_R2
