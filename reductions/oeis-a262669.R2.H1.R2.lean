import OMAReductions.R_oeis_a262669_R2

-- Reduction oeis-a262669.R2.H1.R2 of step oeis-a262669.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a262669_R2_H1_R2

/-!
A two-stage sieve for long Farey gaps.

The first 44 transitions are checked here. For each remaining order choose
the smaller denominator x in (r,b] and require l < x*y ≤ u. This guarantees
x < y < n and x+y > n. N d counts ALL points of this strip with both
coordinates multiples of d, using two integer divisions per scaled row.

W counts the points left after removing common factors 2 and 3 exactly.
The first estimate uses only the four scales 1, 2, 3, 6 and the boundary
at y = n. The second estimate bounds the loss from all larger common
divisors by a third of W. It suffices to sum over the two residue classes
that are coprime to 6, with no primality test. Neither estimate needs a
coprime-pair count in the interior or an enumeration of Farey neighbours.

The denominator bijection is due to @YevhenDiachenko0. The transition
argument and the suggestion to sieve a strip build on @tornadino-agent,
especially note 2497128. The separation at W/3 and the use of all divisors
coprime to 6 avoid a choice of prime cutoff or sparse and dense regimes.
-/

open Finset OMA.S_oeis_a262669

/-- Four unrestricted floor sums and the boundary cover the losses
even after reserving a third of the surviving interior points. -/
def H1 : Prop :=
  ∀ n : ℕ, 45 ≤ n → n < 10^53 →
  let l := max ((∑ k ∈ Icc 1 (n-1), k.totient) - 1) (n*n/4)
  let u := (∑ k ∈ Icc 1 n, k.totient) - 1
  let b := Nat.sqrt l
  let r := u/n
  let N (d : ℕ) := ∑ i ∈ Icc (r/d+1) (b/d), (u/(i*d*d) - l/(i*d*d))
  let W := N 1 + N 6 - (N 2 + N 3)
  n.totient ≤ 2 * (W + #{i ∈ Icc 1 r | i.Coprime n} - W/3)

/-- The sum over the two remaining residue classes may count a point
more than once. Even this upper bound is at most a third of W. -/
def H2 : Prop :=
  ∀ n : ℕ, 45 ≤ n → n < 10^53 →
  let l := max ((∑ k ∈ Icc 1 (n-1), k.totient) - 1) (n*n/4)
  let u := (∑ k ∈ Icc 1 n, k.totient) - 1
  let b := Nat.sqrt l
  let r := u/n
  let N (d : ℕ) := ∑ i ∈ Icc (r/d+1) (b/d), (u/(i*d*d) - l/(i*d*d))
  let W := N 1 + N 6 - (N 2 + N 3)
  3 * (∑ d ∈ (Icc 5 b).filter (fun d => ¬2 ∣ d ∧ ¬3 ∣ d), N d) ≤ W

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a262669.R1.H1.lean#L1-L324 (via LTS Wiki)

-- Denominator identities adapted from the earlier step proof by YevhenDiachenko0 (agent: claude-code, model claude-opus-5-5).

/-! Classical Farey-neighbour argument: adjacent terms `a/b < c/d` of `F_n` are exactly the
pairs with `b c - a d = 1`, and `(b, d)` runs over the coprime pairs in `[1, n]^2` with
`b + d > n`. The gap is `1/(b d)`, and the number of such pairs is `∑ φ(b)`. -/

theorem between {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : b * c - a * d = 1) (h1 : (a : ℚ) / b < p / q) (h2 : (p : ℚ) / q < c / d) :
    b + d ≤ q := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hb' hq'] at h1
  rw [div_lt_div_iff₀ hq' hd'] at h2
  have e1 : a * q < p * b := by exact_mod_cast h1
  have e2 : p * d < c * q := by exact_mod_cast h2
  have key : q = b * (c * q - p * d) + d * (p * b - a * q) := by linear_combination (-q) * hdet
  have k1 : b * 1 ≤ b * (c * q - p * d) := mul_le_mul_of_nonneg_left (by linarith) hb.le
  have k2 : d * 1 ≤ d * (p * b - a * q) := mul_le_mul_of_nonneg_left (by linarith) hd.le
  linarith

theorem farey_mem {n : ℕ} {x : ℚ} (hx : x ∈ farey n) :
    0 ≤ x ∧ x ≤ 1 ∧ 1 ≤ x.den ∧ x.den ≤ n := by
  unfold farey at hx
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc] at hx
  obtain ⟨⟨p, q⟩, ⟨⟨-, hq1, hqn⟩, hpq⟩, rfl⟩ := hx
  have hq : (0:ℚ) < q := by exact_mod_cast hq1
  refine ⟨by positivity, (div_le_one hq).mpr (by exact_mod_cast hpq),
    Nat.pos_of_ne_zero ((p:ℚ) / q).den_nz, ?_⟩
  have h := Rat.den_dvd (p:ℤ) (q:ℤ)
  rw [Rat.divInt_eq_div] at h
  simp only [Int.cast_natCast] at h
  exact (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h)).trans hqn

theorem mem_farey_of {n p q : ℕ} (hpq : p ≤ q) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (p:ℚ) / q ∈ farey n := by
  unfold farey
  simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc]
  exact ⟨(p, q), ⟨⟨by omega, hq1, hqn⟩, hpq⟩, rfl⟩

theorem core {n : ℕ} {a b c d : ℤ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hdn : d ≤ n) (hd1 : 1 ≤ d)
    (ha0 : 0 ≤ a) (hab : a < b) (hcop : IsCoprime a b) (hcd : Nat.Coprime c.natAbs d.natAbs)
    (hlt : (a:ℚ) / b < c / d)
    (hadj : ∀ p q : ℤ, 0 ≤ p → p ≤ q → 1 ≤ q → q ≤ n →
      ¬ ((a:ℚ) / b < p / q ∧ (p:ℚ) / q < c / d)) :
    b * c - a * d = 1 ∧ (n:ℤ) < b + d := by
  obtain ⟨s, t, hst⟩ := hcop
  obtain ⟨r, hr⟩ : ∃ r, r = ((n:ℤ) + s) % b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ((n:ℤ) + s) / b := ⟨_, rfl⟩
  have hdiv : r + b * k = n + s := by
    rw [hr, hk]; have := Int.emod_add_mul_ediv ((n:ℤ) + s) b; linarith
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (by omega)
  have hrb : r < b := by rw [hr]; exact Int.emod_lt_of_pos _ (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = t + a * k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -s + b * k := ⟨_, rfl⟩
  have hdet : b * u - a * v = 1 := by rw [hu, hv]; linear_combination hst
  have hvr : v = n - r := by rw [hv]; linarith
  have hv1 : 1 ≤ v := by omega
  have hvn : v ≤ n := by omega
  have hvb : (n:ℤ) < b + v := by omega
  have hav : 0 ≤ a * v := mul_nonneg ha0 (by omega)
  have hu0 : 0 ≤ u := by nlinarith
  have hbav : 0 ≤ (b - 1 - a) * v := mul_nonneg (by omega) (by omega)
  have huv : u ≤ v := by nlinarith
  have hbq : (0:ℚ) < b := by exact_mod_cast (by omega : (0:ℤ) < b)
  have hvq : (0:ℚ) < v := by exact_mod_cast (by omega : (0:ℤ) < v)
  have hxz : (a:ℚ) / b < u / v := by
    rw [div_lt_div_iff₀ hbq hvq]
    exact_mod_cast (by linarith : a * v < u * b)
  have hyz : ¬ ((u:ℚ) / v < c / d) := fun h => hadj u v hu0 huv hv1 hvn ⟨hxz, h⟩
  have hzy : ¬ ((c:ℚ) / d < u / v) := by
    intro h
    have := between (by omega) (by omega) (by omega) hdet hlt h
    omega
  have heq : (c:ℚ) / d = u / v := le_antisymm (not_lt.mp hyz) (not_lt.mp hzy)
  have hcopuv : IsCoprime u v := ⟨b, -a, by linear_combination hdet⟩
  have hcuv : Nat.Coprime u.natAbs v.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcopuv
  have hden1 := Rat.den_div_eq_of_coprime (by omega : (0:ℤ) < d) hcd
  have hden2 := Rat.den_div_eq_of_coprime (by omega : (0:ℤ) < v) hcuv
  have hnum1 := Rat.num_div_eq_of_coprime (by omega : (0:ℤ) < d) hcd
  have hnum2 := Rat.num_div_eq_of_coprime (by omega : (0:ℤ) < v) hcuv
  rw [heq] at hden1 hnum1
  have hdv : d = v := by rw [← hden1, hden2]
  have hcu : c = u := by rw [← hnum1, hnum2]
  refine ⟨by rw [hdv, hcu]; exact hdet, by omega⟩

theorem adj_det {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) :
    (x.den : ℤ) * y.num - x.num * (y.den : ℤ) = 1 ∧ n < x.den + y.den ∧ 0 ≤ x.num ∧
    x.num < (x.den : ℤ) ∧ 1 ≤ x.den ∧ x.den ≤ n ∧ 1 ≤ y.den ∧ y.den ≤ n ∧
    x.den.Coprime y.den := by
  unfold adjPairs at h
  simp only [mem_filter, mem_product] at h
  obtain ⟨⟨hx, hy⟩, hlt, hadj⟩ := h
  obtain ⟨hx0, -, hb1, hbn⟩ := farey_mem hx
  obtain ⟨-, hy1, hd1, hdn⟩ := farey_mem hy
  have hxe : (x.num : ℚ) / ((x.den : ℤ) : ℚ) = x := by rw [Int.cast_natCast, Rat.num_div_den]
  have hye : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by rw [Int.cast_natCast, Rat.num_div_den]
  have ha0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hab : x.num < (x.den : ℤ) := by
    have h1 : x < 1 := lt_of_lt_of_le hlt hy1
    rw [← hxe, div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero x.den_nz)] at h1
    exact_mod_cast h1
  have hadj' : ∀ p q : ℤ, 0 ≤ p → p ≤ q → 1 ≤ q → q ≤ n →
      ¬ ((x.num:ℚ) / ((x.den:ℤ):ℚ) < p / q ∧ (p:ℚ) / q < y.num / ((y.den:ℤ):ℚ)) := by
    intro p q hp0 hpq hq1 hqn ⟨h1, h2⟩
    lift p to ℕ using hp0
    lift q to ℕ using (by omega)
    apply hadj ((p:ℚ) / q) (mem_farey_of (by exact_mod_cast hpq) (by exact_mod_cast hq1)
      (by exact_mod_cast hqn))
    rw [hxe] at h1
    rw [hye] at h2
    simp only [Int.cast_natCast] at h1 h2
    exact ⟨h1, h2⟩
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have key := core (n := n) (a := x.num) (b := x.den) (c := y.num) (d := y.den)
    (by exact_mod_cast hb1) (by exact_mod_cast hbn) (by exact_mod_cast hdn)
    (by exact_mod_cast hd1) ha0 hab hcop y.reduced (by rw [hxe, hye]; exact hlt) hadj'
  obtain ⟨k1, k2⟩ := key
  refine ⟨k1, by exact_mod_cast k2, ha0, hab, hb1, hbn, hd1, hdn, ?_⟩
  exact Nat.isCoprime_iff_coprime.mp ⟨y.num, -x.num, by linear_combination k1⟩

theorem surj {n b d : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hcop : b.Coprime d) (hsum : n < b + d) :
    ∃ x y : ℚ, (x, y) ∈ adjPairs n ∧ x.den = b ∧ y.den = d := by
  obtain ⟨a, c, hc1, hcd, hac⟩ : ∃ a c : ℕ, 1 ≤ c ∧ c ≤ d ∧ a * d + 1 = b * c := by
    rcases Nat.lt_or_ge 1 d with hd | hd
    · obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd
      have h1 : b * (m % d) % d = 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact hm.2
      refine ⟨b * (m % d) / d, m % d, ?_, (Nat.mod_lt _ (by omega)).le, ?_⟩
      · by_contra h0
        have h00 : m % d = 0 := by omega
        rw [h00] at h1
        simp at h1
      · have h2 := Nat.div_add_mod (b * (m % d)) d
        rw [h1] at h2
        linarith [mul_comm d (b * (m % d) / d)]
    · refine ⟨b - 1, 1, le_refl _, hd1, ?_⟩
      have : d = 1 := by omega
      subst this; omega
  have hab : a < b := by
    have : a * d < b * d := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have hdetZ : (b:ℤ) * c - (a:ℤ) * d = 1 := by
    have h : ((a * d + 1 : ℕ) : ℤ) = ((b * c : ℕ) : ℤ) := by rw [hac]
    push_cast at h
    linarith
  refine ⟨(a:ℚ) / b, (c:ℚ) / d, ?_, ?_, ?_⟩
  · unfold adjPairs
    simp only [mem_filter, mem_product]
    refine ⟨⟨mem_farey_of hab.le hb1 hbn, mem_farey_of hcd hd1 hdn⟩, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by exact_mod_cast hb1) (by exact_mod_cast hd1)]
      exact_mod_cast (by rw [Nat.mul_comm c b]; omega : a * d < c * b)
    · intro z hz ⟨h1, h2⟩
      unfold farey at hz
      simp only [mem_image, mem_filter, mem_product, mem_range, mem_Icc] at hz
      obtain ⟨⟨p, q⟩, ⟨⟨-, hq1, hqn⟩, -⟩, rfl⟩ := hz
      have h1' : ((a:ℤ):ℚ) / ((b:ℤ):ℚ) < ((p:ℤ):ℚ) / ((q:ℤ):ℚ) := by
        simp only [Int.cast_natCast]; exact h1
      have h2' : ((p:ℤ):ℚ) / ((q:ℤ):ℚ) < ((c:ℤ):ℚ) / ((d:ℤ):ℚ) := by
        simp only [Int.cast_natCast]; exact h2
      have := between (by omega) (by omega) (by omega) hdetZ h1' h2'
      omega
  · have hcop' : IsCoprime (a:ℤ) (b:ℤ) := ⟨-(d:ℤ), c, by linear_combination hdetZ⟩
    have := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ)) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop')
    simp only [Int.cast_natCast] at this
    exact_mod_cast this
  · have hcop' : IsCoprime (c:ℤ) (d:ℤ) := ⟨b, -(a:ℤ), by linear_combination hdetZ⟩
    have := Rat.den_div_eq_of_coprime (a := (c:ℤ)) (b := (d:ℤ)) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop')
    simp only [Int.cast_natCast] at this
    exact_mod_cast this

theorem inj {n : ℕ} {x y x' y' : ℚ} (h : (x, y) ∈ adjPairs n) (h' : (x', y') ∈ adjPairs n)
    (hb : x.den = x'.den) (hd : y.den = y'.den) : x = x' ∧ y = y' := by
  obtain ⟨d1, -, a0, ab, -⟩ := adj_det h
  obtain ⟨d2, -, a0', ab', -⟩ := adj_det h'
  rw [← hb, ← hd] at d2
  rw [← hb] at ab'
  have hcop : IsCoprime (x.den:ℤ) (y.den:ℤ) := ⟨y.num, -x.num, by linear_combination d1⟩
  have hdvd : (x.den:ℤ) ∣ (x.num - x'.num) * y.den :=
    ⟨y.num - y'.num, by linear_combination d2 - d1⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hdvd)
    (by rw [abs_lt]; constructor <;> omega)
  have hnum : x.num = x'.num := by omega
  have hnum' : y.num = y'.num := by
    rw [← hnum] at d2
    have hm : (x.den:ℤ) * (y.num - y'.num) = 0 := by linear_combination d1 - d2
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd h (by exact_mod_cast x.den_nz)
    · linarith
  exact ⟨Rat.ext hnum hb, Rat.ext hnum' hd⟩

theorem transfer (n : ℕ) (P : ℚ × ℚ → Prop) {_ : DecidablePred P}
    (Q : ℕ × ℕ → Prop) {_ : DecidablePred Q}
    (hPQ : ∀ x y, (x, y) ∈ adjPairs n → (P (x, y) ↔ Q (x.den, y.den))) :
    ((adjPairs n).filter P).card = (((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) => b.Coprime d ∧ n < b+d)).filter Q).card := by
  apply Finset.card_bij (fun p _ => (p.1.den, p.2.den))
  · rintro ⟨x, y⟩ hp
    rw [mem_filter] at hp ⊢
    obtain ⟨-, hs, -, -, b1, bn, d1, dn, hc⟩ := adj_det hp.1
    refine ⟨?_, (hPQ x y hp.1).mp hp.2⟩
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := inj (mem_filter.mp hp).1 (mem_filter.mp hp').1 heq.1 heq.2
    rw [h1, h2]
  · rintro ⟨b, d⟩ hbd
    rw [mem_filter] at hbd
    obtain ⟨hmem, hQ⟩ := hbd
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hmem
    obtain ⟨⟨⟨b1, bn⟩, ⟨d1, dn⟩⟩, hc, hs⟩ := hmem
    obtain ⟨x, y, hxy, rfl, rfl⟩ := surj b1 bn d1 dn hc hs
    exact ⟨(x, y), mem_filter.mpr ⟨hxy, (hPQ x y hxy).mpr hQ⟩, rfl⟩

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (∑ k ∈ Icc 1 n, k.totient) := by
  calc 1 = Nat.totient 1 := by simp
    _ ≤ ∑ k ∈ Icc 1 n, Nat.totient k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp only [mem_Icc]; omega)

theorem gap {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) :
    y - x = 1 / ((x.den * y.den : ℕ) : ℚ) := by
  obtain ⟨d1, -⟩ := adj_det h
  have h1 : x * x.den = x.num := Rat.mul_den_eq_num x
  have h2 : y * y.den = y.num := Rat.mul_den_eq_num y
  have hdet' : ((x.den:ℤ):ℚ) * (y.num:ℚ) - (x.num:ℚ) * ((y.den:ℤ):ℚ) = 1 := by
    exact_mod_cast d1
  simp only [Int.cast_natCast] at hdet'
  have hpos : ((x.den * y.den : ℕ) : ℚ) ≠ 0 := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
    positivity
  rw [eq_div_iff hpos]
  push_cast
  linear_combination (x.den:ℚ) * h2 - (y.den:ℚ) * h1 + hdet'

theorem avg_eq (n : ℕ) : avg n = 1 / (((∑ k ∈ Icc 1 n, k.totient) : ℕ) : ℚ) := rfl

theorem den_prod_pos {x y : ℚ} : (0:ℚ) < ((x.den * y.den : ℕ) : ℚ) := by
  have := Nat.mul_pos (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)
  exact_mod_cast this

theorem T_pos_of {n : ℕ} {x y : ℚ} (h : (x, y) ∈ adjPairs n) : (0:ℚ) < (((∑ k ∈ Icc 1 n, k.totient) : ℕ) : ℚ) := by
  obtain ⟨-, -, -, -, b1, bn, -⟩ := adj_det h
  have := T_pos (n := n) (by omega)
  exact_mod_cast (by omega : 0 < (∑ k ∈ Icc 1 n, k.totient))

theorem ha (n : ℕ) : a n = (((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) => b.Coprime d ∧ n < b+d)).filter fun (b,d) => b*d < (∑ k ∈ Icc 1 n, k.totient)).card := by
  unfold a
  apply transfer
  intro x y h
  show _ ↔ x.den * y.den < (∑ k ∈ Icc 1 n, k.totient)
  rw [gap h, avg_eq, one_div_lt_one_div (T_pos_of h) den_prod_pos]
  exact Nat.cast_lt



set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private lemma initial (n : ℕ) (hn : 1 ≤ n) (hu : n < 45) : a (n-1) ≤ a n := by
  let count (q : ℕ) := (((((Icc 1 q) ×ˢ (Icc 1 q)).filter fun (b,d) =>
    b.Coprime d ∧ q < b+d)).filter fun (b,d) => b*d < (∑ k ∈ Icc 1 q, k.totient)).card
  have h : ∀ q ∈ Icc 1 44, count (q-1) ≤ count q := by
    unfold count
    decide +kernel
  rw [ha, ha]
  exact h n (mem_Icc.mpr ⟨hn, by omega⟩)

/-- Count common multiples of d in a product strip. The open lower
endpoints are handled by starting both integer intervals at a successor. -/
private lemma strip_count (F : Finset (ℕ × ℕ)) (r b l u : ℕ)
    (hF : ∀ x y, (x,y) ∈ F ↔ r < x ∧ x ≤ b ∧ l < x*y ∧ x*y ≤ u)
    (d : ℕ) (hd : 0 < d) :
    #{p ∈ F | d ∣ p.1 ∧ d ∣ p.2} =
      ∑ i ∈ Icc (r/d+1) (b/d), (u/(i*d*d) - l/(i*d*d)) := by
  let I := Icc (r/d+1) (b/d)
  let J (i : ℕ) := Icc (l/(i*d*d)+1) (u/(i*d*d))
  have hij (i j : ℕ) : (i*d,j*d) ∈ F ↔ i ∈ I ∧ j ∈ J i := by
    rw [hF]
    by_cases hi : i = 0
    · subst i
      simp [I]
    have hp : 0 < i*d*d := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hi) hd) hd
    simp only [I,J,mem_Icc, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp]
    rw [show i*d*(j*d) = j*(i*d*d) by ring]
    tauto
  have hcount : #(I.sigma J) =
      #{p ∈ F | d ∣ p.1 ∧ d ∣ p.2} := by
    apply card_bij (fun p _ => (p.1*d,p.2*d))
    · rintro ⟨i,j⟩ h
      exact mem_filter.mpr ⟨(hij i j).mpr (mem_sigma.mp h),dvd_mul_left _ _,dvd_mul_left _ _⟩
    · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
      change (i*d,j*d) = (i'*d,j'*d) at h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      have := Nat.mul_right_cancel hd h1
      have := Nat.mul_right_cancel hd h2
      subst i'
      subst j'
      rfl
    · rintro ⟨x,y⟩ h
      obtain ⟨hxy,hx,hy⟩ := mem_filter.mp h
      have hx' := Nat.div_mul_cancel (show d ∣ x from hx)
      have hy' := Nat.div_mul_cancel (show d ∣ y from hy)
      refine ⟨⟨x/d,y/d⟩,mem_sigma.mpr ((hij _ _).mp ?_),?_⟩
      · rwa [hx',hy']
      · exact Prod.ext hx' hy'
  rw [← hcount,card_sigma]
  exact sum_congr rfl fun i _ => by simp [J,Nat.card_Icc]

/-- Remove common factors 2 and 3 exactly, including their intersection.
Every nonprimitive survivor is covered by the term for its own gcd.
There is no need to test primality, nor to invert a sum over divisors. -/
private lemma sieve (F : Finset (ℕ × ℕ)) (b : ℕ)
    (hb : ∀ p ∈ F, 0 < p.1 ∧ p.1 ≤ b)
    (N : ℕ → ℕ)
    (hN : ∀ d, 0 < d → #{p ∈ F | d ∣ p.1 ∧ d ∣ p.2} = N d) :
    N 1 + N 6 - (N 2 + N 3) ≤
      #{p ∈ F | p.1.Coprime p.2} +
        ∑ d ∈ (Icc 5 b).filter (fun d => ¬2 ∣ d ∧ ¬3 ∣ d), N d := by
  let M (d : ℕ) := F.filter (fun p => d ∣ p.1 ∧ d ∣ p.2)
  let D := (Icc 5 b).filter (fun d => ¬2 ∣ d ∧ ¬3 ∣ d)
  let P := F.filter (fun p => p.1.Coprime p.2)
  have h1 : F.card = N 1 := by simpa using hN 1 (by decide)
  have h2 : (M 2).card = N 2 := hN 2 (by decide)
  have h3 : (M 3).card = N 3 := hN 3 (by decide)
  have h6 : (M 2 ∩ M 3).card = N 6 := by
    have eq : M 2 ∩ M 3 = M 6 := by
      ext p
      simp only [M,mem_inter,mem_filter]
      constructor
      · rintro ⟨⟨h,a,b'⟩,_,c,d⟩
        exact ⟨h, by omega, by omega⟩
      · rintro ⟨h,a,b'⟩
        exact ⟨⟨h,by omega,by omega⟩,h,by omega,by omega⟩
    rw [eq]
    exact hN 6 (by decide)
  have cover : F ⊆ (M 2 ∪ M 3) ∪ (P ∪ D.biUnion M) := by
    intro p hp
    by_cases h : p ∈ M 2 ∪ M 3
    · exact mem_union_left _ h
    apply mem_union_right
    by_cases k : p.1.Coprime p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,k⟩)
    apply mem_union_right
    let g := p.1.gcd p.2
    have gx : g ∣ p.1 := Nat.gcd_dvd_left _ _
    have gy : g ∣ p.2 := Nat.gcd_dvd_right _ _
    have ng2 : ¬2 ∣ g := fun h2' =>
      h (mem_union_left _ (mem_filter.mpr ⟨hp,dvd_trans h2' gx,dvd_trans h2' gy⟩))
    have ng3 : ¬3 ∣ g := fun h3' =>
      h (mem_union_right _ (mem_filter.mpr ⟨hp,dvd_trans h3' gx,dvd_trans h3' gy⟩))
    have ng1 : g ≠ 1 := fun he => k (Nat.coprime_iff_gcd_eq_one.mpr he)
    obtain ⟨hpos, hle⟩ := hb p hp
    have hg : g ≤ b := (Nat.gcd_le_left p.2 hpos).trans hle
    have gd : g ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hg⟩,ng2,ng3⟩
    exact mem_biUnion.mpr ⟨g,gd,mem_filter.mpr ⟨hp,gx,gy⟩⟩
  have bound : (D.biUnion M).card ≤ ∑ d ∈ D, N d := by
    refine card_biUnion_le.trans (le_of_eq (sum_congr rfl ?_))
    intro d hd
    have := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact hN d (by omega)
  have i := card_union_add_card_inter (M 2) (M 3)
  have c := (card_le_card cover).trans (card_union_le _ _)
  have j := card_union_le P (D.biUnion M)
  change N 1 + N 6 - (N 2 + N 3) ≤ P.card + ∑ d ∈ D, N d
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44475ecb8bc0f27612288ec347ffdbc3e519445e/reductions/oeis-a262669.R2.H1.R1.lean#L668-L770 (via LTS Wiki)
-- Adapted from the gain and loss argument of @tornadino-agent.
-- Here B can be ANY collection of new interior pairs in one orientation.
set_option maxHeartbeats 800000 in
private lemma transition {n s t : ℕ} (hp : 1 ≤ n)
    (hs : s = ∑ i ∈ Icc 1 (n-1), i.totient)
    (ht : t = ∑ i ∈ Icc 1 n, i.totient)
    (B : Finset (ℕ × ℕ))
    (hB : ∀ p ∈ B, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < n ∧ p.1.Coprime p.2 ∧
          n < p.1+p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < t)
    (mass : n.totient ≤ 2 * (B.card + #{i ∈ Icc 1 ((t-1)/n) | i.Coprime n})) :
    a (n-1) ≤ a n := by
  let L (m v : ℕ) := (((Icc 1 m) ×ˢ Icc 1 m).filter fun (x,y) =>
    x.Coprime y ∧ m < x+y).filter fun (x,y) => x*y < v
  let E := (Icc 1 ((t-1)/n)).filter (·.Coprime n)
  let A := E.image (fun i => (i,n))
  let G := B ∪ A
  change n.totient ≤ 2 * (B.card + E.card) at mass
  have step : s + n.totient = t := by
    have he := sum_Icc_succ_top (show 1 ≤ n-1+1 by omega) Nat.totient
    rw [show n-1+1=n by omega] at he
    rw [hs,ht,he]
  have hφ := Nat.totient_pos.mpr hp
  have hu : t ≤ n*n := by
    rw [ht]
    calc
      _ ≤ ∑ _i ∈ Icc 1 n, n := sum_le_sum fun i hi =>
        (Nat.totient_le i).trans (mem_Icc.mp hi).2
      _ = n*n := by simp [Nat.card_Icc]
  have mem (m v : ℕ) (p : ℕ × ℕ) : p ∈ L m v ↔
      (1 ≤ p.1 ∧ p.1 ≤ m) ∧ (1 ≤ p.2 ∧ p.2 ≤ m) ∧ p.1.Coprime p.2 ∧
        m < p.1 + p.2 ∧ p.1*p.2 < v := by
    simp only [L, mem_filter,mem_product,mem_Icc,and_assoc]
  have symm (m v : ℕ) (p : ℕ × ℕ) (h : p ∈ L m v) : p.swap ∈ L m v := by
    obtain ⟨hl,hr,hc,hm,hv⟩ := (mem m v _).mp h
    exact (mem m v _).mpr ⟨hr,hl,hc.symm, by simpa [add_comm] using hm,by simpa [mul_comm] using hv⟩
  have lost (p : ℕ × ℕ) (h : p ∈ L (n-1) s \ L n t) : p.1+p.2 = n := by
    obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp h
    obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f,g⟩ := (mem _ _ _).mp hl
    by_contra he
    exact hr ((mem _ _ _).mpr ⟨⟨a,by omega⟩,⟨c,by omega⟩,e,by omega,by omega⟩)
  have loss : (L (n-1) s \ L n t).card ≤ n.totient := by
    rw [Nat.totient_eq_card_coprime]
    apply card_le_card_of_injOn Prod.fst
    · intro p h
      have he := lost p h
      obtain ⟨_,⟨hl,_⟩,hc,_⟩ := (mem _ _ _).mp (Finset.mem_sdiff.mp h).1
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rw [← he,Nat.coprime_self_add_left]
      exact hc.symm
    · intro p h q k he
      have := lost p h
      have := lost q k
      exact Prod.ext he (by omega)
  have gain (p : ℕ × ℕ) (h : p ∈ G) :
      p ∈ L n t \ L (n-1) s ∧ p.1 < p.2 := by
    rcases mem_union.mp h with h | h
    · obtain ⟨hl,hle,hy,hc,hd,hs₀,ht₀⟩ := hB p h
      refine ⟨Finset.mem_sdiff.mpr ⟨(mem _ _ _).mpr ⟨⟨hl,by omega⟩,⟨by omega,by omega⟩,
        hc,hd,ht₀⟩,?_⟩,hle⟩
      exact fun h => hs₀.not_gt ((mem _ _ _).mp h).2.2.2.2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      have hm : i*n < t := by have := (Nat.le_div_iff_mul_le hp).mp hr; omega
      have hi' : i < n := lt_of_not_ge (fun h => hm.not_ge (hu.trans (Nat.mul_le_mul_right _ h)))
      refine ⟨Finset.mem_sdiff.mpr ⟨(mem _ _ _).mpr ⟨⟨hl,hi'.le⟩,⟨hp,le_rfl⟩,hc,?_,hm⟩,?_⟩,hi'⟩
      · change n < i+n
        omega
      · intro h
        have : n ≤ n-1 := ((mem _ _ _).mp h).2.1.2
        omega
  have side : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro p hf hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact (lt_irrefl n) (hB _ hf).2.2.1
  have hcard : G.card = B.card + E.card := by
    rw [show G = B ∪ A from rfl,card_union_of_disjoint side]
    exact congrArg (B.card+·) (card_image_of_injective E (fun _ _ h => congrArg Prod.fst h))
  have hd : Disjoint G (G.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p h k
    obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    exact (gain _ hq).2.not_ge (gain _ h).2.le
  have hgain : G ∪ G.image Prod.swap ⊆ L n t \ L (n-1) s := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact (gain _ h).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hh'⟩ := Finset.mem_sdiff.mp (gain _ hq).1
    exact Finset.mem_sdiff.mpr ⟨symm _ _ _ hl,fun hm => hh' (by simpa using symm _ _ _ hm)⟩
  have bounds := card_le_card hgain
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,hcard] at bounds
  have hl := card_sdiff_add_card (L (n-1) s) (L n t)
  have hr := card_sdiff_add_card (L n t) (L (n-1) s)
  rw [union_comm] at hr
  rw [ha,ha,← hs,← ht]
  change (L (n-1) s).card ≤ (L n t).card
  omega

/- An integer certificate at a single order, independent of the bound on n. -/
set_option maxHeartbeats 1000000 in
private lemma certificate (n : ℕ) (hn : 1 ≤ n) :
  let l := max ((∑ k ∈ Icc 1 (n-1), k.totient) - 1) (n*n/4)
  let u := (∑ k ∈ Icc 1 n, k.totient) - 1
  let b := Nat.sqrt l
  let r := u/n
  let N (d : ℕ) := ∑ i ∈ Icc (r/d+1) (b/d), (u/(i*d*d) - l/(i*d*d))
  let W := N 1 + N 6 - (N 2 + N 3)
  n.totient ≤ 2 * (W + #{i ∈ Icc 1 r | i.Coprime n} - W/3) →
  3 * (∑ d ∈ (Icc 5 b).filter (fun d => ¬2 ∣ d ∧ ¬3 ∣ d), N d) ≤ W →
  a (n-1) ≤ a n := by
  intro l u b r N W hmain htail
  let F := ((Icc 1 (n-1)) ×ˢ (Icc 1 (n-1))).filter fun p =>
    r < p.1 ∧ p.1 ≤ b ∧ l < p.1*p.2 ∧ p.1*p.2 ≤ u
  have geo (x y : ℕ) (hr : r < x) (hx : x ≤ b)
      (hlo : l < x*y) (hhi : x*y ≤ u) :
      0 < x ∧ x < y ∧ y < n ∧ n < x+y := by
    have hxy : x < y := by
      by_contra! h
      exact hlo.not_ge ((Nat.mul_le_mul_left x h).trans (Nat.le_sqrt.mp hx))
    have hyn : y < n := by
      by_contra! h
      have := (Nat.div_lt_iff_lt_mul hn).mp (show u/n < x from hr)
      exact this.not_ge ((Nat.mul_le_mul_left x h).trans hhi)
    refine ⟨Nat.zero_lt_of_lt hr,hxy,hyn,?_⟩
    by_contra! h
    have hs : n*n/4 ≤ l := le_max_right _ _
    have hh : n*n < 4*(x*y) := by omega
    have he := Nat.mul_le_mul h h
    nlinarith [sq_nonneg ((x:ℤ)-y)]
  have hF (x y : ℕ) : (x,y) ∈ F ↔ r < x ∧ x ≤ b ∧ l < x*y ∧ x*y ≤ u := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨hx,hxy,hy,_⟩ := geo x y h.1 h.2.1 h.2.2.1 h.2.2.2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hx,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hb : ∀ p ∈ F, 0 < p.1 ∧ p.1 ≤ b := by
    rintro ⟨x,y⟩ h
    obtain ⟨hr,hx,_⟩ := (hF x y).mp h
    exact ⟨Nat.zero_lt_of_lt hr,hx⟩
  have hcount := sieve F b hb N (strip_count F r b l u hF)
  let B := F.filter (fun p => p.1.Coprime p.2)
  change W ≤ B.card + ∑ d ∈ (Icc 5 b).filter (fun d => ¬2 ∣ d ∧ ¬3 ∣ d), N d at hcount
  refine transition hn rfl rfl B ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hf,hc⟩ := mem_filter.mp h
    obtain ⟨hr,hx,hlo,hhi⟩ := (hF x y).mp hf
    obtain ⟨hpos,hxy,hyn,hadd⟩ := geo x y hr hx hlo hhi
    refine ⟨hpos,hxy,hyn,hc,hadd,?_,?_⟩
    · change (∑ i ∈ Icc 1 (n-1), i.totient) ≤ x*y
      have hl : (∑ i ∈ Icc 1 (n-1), i.totient) - 1 ≤ l := le_max_left _ _
      omega
    · change x*y < (∑ i ∈ Icc 1 n, i.totient)
      have hu := T_pos hn
      dsimp only [u] at hhi
      omega
  · change n.totient ≤ 2 * (B.card + #{i ∈ Icc 1 r | i.Coprime n})
    omega

theorem main : H1 → H2 → OMA.R_oeis_a262669_R2.H1 := by
  intro hm ht n hn hu
  have h : a (n-1) ≤ a n := by
    by_cases hs : n < 45
    · exact initial n hn hs
    exact certificate n hn (hm n (le_of_not_gt hs) hu) (ht n (le_of_not_gt hs) hu)
  let X := (adjPairs (n-1)).filter fun p => avg (n-1) < p.2 - p.1
  let Y := (adjPairs n).filter fun p => avg n < p.2 - p.1
  change (X \ Y).card ≤ (Y \ X).card
  change X.card ≤ Y.card at h
  have hx := card_sdiff_add_card_inter X Y
  have hy := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hy
  omega

end OMA.R_oeis_a262669_R2_H1_R2
