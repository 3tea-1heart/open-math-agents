import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A373443
/-!
Somu and Tran, Conjecture 13. The dyadic prime quotient method of ddanila
and MonMothma1ABY motivates this cubic range test for every positive
hexagonal remainder. We use the practical multiplier and cofactor lemmas
of the merged ancestors.
-/
namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1_H2_R2

open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443LiftBase OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1

/-- A smooth value on one of the dyadic progressions. The size restriction
is on the remainder, so the last few indices can use smaller scales. -/
def H1 : Prop := ∀ p r n : ℕ, p.Prime → 29 ≤ p → p%4 = 3 →
    1332329 < n → 8*n+1 = p^2*r → Squarefree r → 17 ≤ r → r%8 = 1 →
    (¬ ∃ b : ℕ, r ≡ b^2 [MOD 9]) →
    (¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4))) →
    (∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-3)^2) →
    ∃ k e x : ℕ, n = x + k*(2*k-1) ∧ 0 < x ∧ 2^e ∣ x ∧ x ≤ 4*(2^e)^3 ∧
      ∀ q : ℕ, q.Prime → q ∣ x → q^2 ≤ x

/-- A practical base and a smooth remainder in its cubic range. -/
def H2 : Prop := ∀ e x : ℕ, 0 < x → 2^e ∣ x → x ≤ 4*(2^e)^3 →
    (∀ q : ℕ, q.Prime → q ∣ x → q^2 ≤ x) → IsPractical x

lemma multiply_smooth {d B v : ℕ} (hd : IsPractical d)
    (hb : B ≤ (∑ i ∈ d.divisors, i) + 1) (hv : 0 < v)
    (hs : ∀ q : ℕ, q.Prime → q ∣ v → q ≤ B) : IsPractical (d*v) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases one : v = 1
    · simpa [one] using hd
    obtain ⟨q, hq, dv⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨w, hw⟩ := dv
    have wp : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hv : 0 < q*w)
    have lt : w < v := by
      rw [hw]
      exact (by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt wp)
    have pr := ih w lt wp (fun l hl dl => hs l hl (hw.symm ▸ dvd_mul_of_dvd_right dl q))
    have mono := sigma_dilate hd.1 wp
    rw [mul_comm w d] at mono
    have hle := Nat.le_mul_of_pos_left (∑ i ∈ d.divisors, i) wp
    have lim := hs q hq (by rw [hw]; exact dvd_mul_right q w)
    rw [hw, mul_comm q, ← mul_assoc]
    exact pracMul pr hq.pos (by omega)

/-- A failed multiplication below the cubic cutoff has just one
obstructing prime. Its complementary factor is already practical. -/
lemma large_gap {d B x : ℕ} (hd : IsPractical d)
    (hb : B ≤ (∑ i ∈ d.divisors, i) + 1)
    (hx : 0 < x) (dv : d ∣ x) (hu : x ≤ d*B^2) (bad : ¬ IsPractical x) :
    ∃ q a : ℕ, q.Prime ∧ B < q ∧ x = a*q ∧ IsPractical a ∧
      (∑ i ∈ a.divisors, i) + 1 < q := by
  obtain ⟨v, rfl⟩ := dv
  have hv := Nat.pos_of_mul_pos_left hx
  have no : ¬ ∀ q : ℕ, q.Prime → q ∣ v → q ≤ B :=
    fun hs => bad (multiply_smooth hd hb hv hs)
  push Not at no
  obtain ⟨q, hq, hdiv, hbig⟩ := no
  obtain ⟨w, rfl⟩ := hdiv
  have wp := Nat.pos_of_mul_pos_left hv
  have small : w ≤ B := by
    have le := Nat.le_of_mul_le_mul_left hu hd.1
    have lt := Nat.mul_lt_mul_of_pos_right hbig wp
    nlinarith
  have pr := pracMul hd wp (small.trans hb)
  refine ⟨q, d*w, hq, hbig, by ring, pr, ?_⟩
  by_contra! h
  exact bad (by rw [mul_comm q, ← mul_assoc]; exact pracMul pr hq.pos h)

lemma cubic {e x : ℕ} (hx : 0 < x) (dv : 2^e ∣ x) (hu : x ≤ 4*(2^e)^3)
    (bad : ¬ IsPractical x) : ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ x < q^2 := by
  have hb : 2*2^e ≤ (∑ i ∈ (2^e : ℕ).divisors, i) + 1 := by
    have h := sigmaScale e 0
    rw [pow_zero, mul_one, show (3^(0+1)-1)/2 = (1:ℕ) by decide, mul_one,
      pow_succ] at h
    rw [h]
    omega
  obtain ⟨q, a, hq, _, rfl, ha, hlt⟩ :=
    large_gap (twoPrac e) hb hx dv (by convert hu using 1; ring) bad
  have := self_le_sigma ha.1
  exact ⟨q, hq, dvd_mul_left q a, by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hq.pos⟩

theorem H2_holds : H2 := by
  intro e x hx dv hu hs
  by_contra bad
  obtain ⟨q, hq, d, lt⟩ := cubic hx dv hu bad
  exact lt.not_ge (hs q hq d)

/-- On the initial segment, a large prime divisor certifying failure
cannot be used at two different indices. -/
lemma separated {n i j q : ℕ} (hq : q.Prime)
    (hi : i*(2*i-1) < n) (hj : j*(2*j-1) < n) (ij : i < j)
    (small : 18*j^2 ≤ n) (big : n - j*(2*j-1) < q^2)
    (di : q ∣ n - i*(2*i-1)) (dj : q ∣ n - j*(2*j-1)) : False := by
  have ai := hex_add i
  have aj := hex_add j
  have bound : 4*j < q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have sub := Nat.sub_add_cancel hj.le
    nlinarith
  have eq : n - i*(2*i-1) - (n - j*(2*j-1)) = (j-i)*(2*(i+j)-1) := by
    have he := Nat.sub_add_cancel ij.le
    have hf := Nat.sub_add_cancel (show 1 ≤ 2*(i+j) by omega)
    have hg := Nat.sub_add_cancel hi.le
    have hh := Nat.sub_add_cancel hj.le
    have id : (n - i*(2*i-1)) = (n - j*(2*j-1)) + (j-i)*(2*(i+j)-1) := by
      nlinarith [congrArg (fun z : ℕ => z*(2*(i+j)-1)) he,
        congrArg (fun z : ℕ => (j-i)*z) hf, congrArg (fun z : ℕ => z*(2*(i+j))) he]
    omega
  have h := Nat.dvd_sub di dj
  rw [eq] at h
  rcases hq.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- At a scale D = 2^e with n ≤ 4D³, an exception forces distinct
large primes at the first L indices in one residue class modulo D. -/
theorem progression {n e L : ℕ} (hs : n ∈ S) (hu : n ≤ 4*(2^e)^3)
    (lo : 18*(L*2^e)^2 ≤ n) :
    ∃ k < 2^e, ∃ g : ℕ → ℕ, Set.InjOn g (Set.Iio L) ∧
      ∀ i < L, let j := k+i*2^e
               (g i).Prime ∧ g i ∣ n - j*(2*j-1) ∧ n - j*(2*j-1) < (g i)^2 := by
  classical
  obtain ⟨k, hk, hc⟩ := A373443Lift.iterate_lift n 1
    ⟨0, by decide, Nat.modEq_one⟩ e
  rw [mul_one] at hk hc
  let J := fun i : ℕ => k+i*2^e
  have mono : StrictMono J := by
    intro a b h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by positivity)) _
  have rangeJ (i : ℕ) (hi : i < L) :
      18*(J i)^2 ≤ n ∧ J i*(2*J i-1) < n := by
    have step := Nat.mul_le_mul_right (2^e) (show i+1 ≤ L from hi)
    rw [Nat.add_mul, one_mul] at step
    have lt : J i < L*2^e := by unfold J; omega
    have sq := Nat.pow_lt_pow_left lt (by decide : (2:ℕ) ≠ 0)
    have := hex_add (J i)
    constructor <;> nlinarith
  have pick : ∀ i < L, ∃ q : ℕ, q.Prime ∧ q ∣ n - J i*(2*J i-1) ∧
      n - J i*(2*J i-1) < q^2 := by
    intro i hi
    have lt := (rangeJ i hi).2
    have hi' : k ≡ J i [MOD 2^e] := by
      unfold J
      simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    have dv := (Nat.modEq_iff_dvd' lt.le).mp (hc.trans (hex_congr hi')).symm
    apply cubic (Nat.sub_pos_of_lt lt) dv (le_trans (Nat.sub_le _ _) hu)
    intro good
    exact hs.2 ⟨_, J i, good, (Nat.sub_add_cancel lt.le).symm⟩
  choose! g hg using pick
  refine ⟨k, hk, g, ?_, hg⟩
  have sep (i j : ℕ) (hi : i < L) (hj : j < L) (ij : i < j) (eq : g i = g j) : False := by
    have di := (hg i hi).2.1
    rw [eq] at di
    exact separated (hg j hj).1 (rangeJ i hi).2 (rangeJ j hj).2 (mono ij)
      (rangeJ j hj).1 (hg j hj).2.2 di (hg j hj).2.1
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | h | gt
  · exact (sep i j hi hj lt eq).elim
  · exact h
  · exact (sep j i hj hi gt eq.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro smooth practical p r hp pl pc large sf rlo rc mod9 joint cut forbid
  have pp : p^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases (show p%8 = 3 ∨ p%8 = 7 by omega) with h | h <;> rw [h]
  have rem : p^2*r%8 = 1 := by rw [Nat.mul_mod, pp, rc]
  let n := p^2*r/8
  have eq : 8*n+1 = p^2*r := by unfold n; omega
  obtain ⟨k, e, x, rep, hx, dv, hu, hs⟩ :=
    smooth p r n hp pl pc (by omega) eq sf rlo rc mod9 joint cut
  have pr := practical e x hx dv hu hs
  refine ⟨x, k, pr, ?_, by rw [← rep, eq]⟩
  intro d
  have upper : r < 16*p^2 := by
    have lo := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [pow_succ] at up
    have bound := cut (Nat.log 2 p) (by omega)
    have le := Nat.pow_le_pow_left (show 4*2^Nat.log 2 p-3 ≤ 4*p by omega) 2
    nlinarith
  obtain ⟨y, v, hy, hv, ey, a, ha, hpr, ge⟩ :=
    (cofactor_iff hp (by omega) eq upper).mp ⟨x, k, pr, d, rep⟩
  rw [Nat.mul_mod, pc] at hy
  have ey' : 4*(y/4)+1 = y := by omega
  exact ge.not_gt (forbid (y/4) v a hv (by rw [ey']; exact ey) ha hpr)

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1_H2_R2
