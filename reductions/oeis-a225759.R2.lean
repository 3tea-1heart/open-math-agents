import OMAStatements.S_oeis_a225759
import Mathlib

-- Credit: @jdehorty
-- Source: https://oeis.org/A225759
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/295738
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264644
-- Number Rosettes, https://doi.org/10.5281/zenodo.24490947

/-!
Young's cycle tests. This reduction separates a structural lemma, an upper
bound on composite hits, growth of the entire hit set and a local obstruction.

The first two steps have constructive proof routes. The count scale and the
last real-valued estimate below adapt @para1lel's PR 295738. The lower bound
only asks that the total number of hits dominate N log log N / log² N by
an unbounded factor tending to infinity. It imposes no fixed order index.

For the decimal test each full prime power in n must have a decimal period
dividing both p-1 and the cofactor minus one. This follows by descending the
period, removing its p-part and subtracting (p-1)(n/p) from n-1.
-/

namespace OMA.R_oeis_a225759_R2
open OMA.S_oeis_a225759 Finset Filter Classical

/-- Structure of a composite hit. Only the plus sign needs the decimal hypothesis. -/
def H1 : Prop := ∀ n x : ℕ, n.Coprime 10 → ¬n.Prime →
  (n-1 = 2^x*cyc n ∨
    (1 < n ∧ orderOf (10 : ZMod n) ∣ n-1 ∧ n+1 = 2^x*cyc n)) →
  5 ≤ x ∧ 2 ≤ n.primeFactors.card ∧
  (orderOf (10 : ZMod n) ∣ n-1 → 131072 < n) ∧
  cyc n = (Nat.digits 2 (2^(orderOf (2 : ZMod n))/n)).sum

/-- An upper bound valid for all large cutoffs, including those between powers. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
  let k := Nat.log 2 N / 64 + 1
  (((range (N+1)).filter S).filter (fun n => ¬n.Prime)).card * k^2 ≤
    (1004*2^64) * (Nat.log 2 k + 1) * N

/-- A growth condition on the whole set, with no primality or order restrictions. -/
def H3 : Prop := ∀ L : ℕ, ∀ᶠ N : ℕ in atTop,
  let k := Nat.log 2 N / 64 + 1
  L * (Nat.log 2 k + 1) * N ≤ ((range (N+1)).filter S).card * k^2

/-- One prime power violating the two local divisibilities suffices. -/
def H4 : Prop := ∀ n x : ℕ, 131072 < n → n.Coprime 10 → 2 ≤ n.primeFactors.card → 5 ≤ x →
  (let c := (Nat.digits 2 (2^(orderOf (2 : ZMod n))/n)).sum
   n-1 = 2^x*c ∨ n+1 = 2^x*c) →
  ∃ p ∈ n.primeFactors, ¬ orderOf (10 : ZMod (p^(n.factorization p))) ∣
    Nat.gcd (p-1) (n/p-1)

lemma ten_period (m k : ℕ) :
    orderOf (10 : ZMod m) ∣ k ↔ 10^k ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_ofNat (R := ZMod m) (n := 10),
    ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]

theorem local_period {n p : ℕ} (hn : 1 < n) (co : n.Coprime 10)
    (h : orderOf (10 : ZMod n) ∣ n-1) (hp : p ∈ n.primeFactors) :
    orderOf (10 : ZMod (p^(n.factorization p))) ∣ Nat.gcd (p-1) (n/p-1) := by
  obtain ⟨pp,dp,nz⟩ := Nat.mem_primeFactors.mp hp
  let q := p^(n.factorization p)
  let a := orderOf (10 : ZMod q)
  have dq : q ∣ n := Nat.ordProj_dvd n p
  have d : a ∣ n-1 := (ten_period q _).mpr (((ten_period n _).mp h).of_dvd dq)
  have dt : a ∣ q.totient :=
    (ten_period q _).mpr (Nat.ModEq.pow_totient (co.symm.of_dvd_right dq))
  have e := pp.factorization_pos_of_dvd nz dp
  change a ∣ (p^(n.factorization p)).totient at dt
  rw [Nat.totient_prime_pow pp e] at dt
  have ca : a.Coprime p :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ n)).mpr (Nat.coprime_one_left n)).of_dvd_left d
      |>.of_dvd_right dp
  have first : a ∣ p-1 := (ca.pow_right _).dvd_of_dvd_mul_left dt
  have second : a ∣ n/p-1 := by
    have eq : n/p-1 = (n-1) - (p-1)*(n/p) := by
      rw [Nat.sub_mul, Nat.mul_div_cancel' dp, one_mul]
      have := Nat.div_le_self n p
      omega
    rw [eq]
    exact Nat.dvd_sub d (dvd_mul_of_dvd_left first _)
  exact Nat.dvd_gcd first second

theorem density_of_growth (upper : H2) (growth : H3) :
    Tendsto (fun N : ℕ => (((range (N+1)).filter (fun n => S n ∧ n.Prime)).card : ℝ) /
      (((range (N+1)).filter S).card : ℝ)) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  have hpos : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have lp : 0 < L := by exact_mod_cast hpos
  unfold H2 at upper
  unfold H3 at growth
  filter_upwards [upper, growth (L * (1004*2^64)), eventually_gt_atTop 0] with N hu hl hn
  let k := Nat.log 2 N / 64 + 1
  let A := (range (N+1)).filter S
  let P := (range (N+1)).filter (fun n => S n ∧ n.Prime)
  let B := A.filter (fun n => ¬n.Prime)
  have split : P.card + B.card = A.card := by
    have e : P = A.filter Nat.Prime := (filter_filter _ _ _).symm
    rw [e];exact card_filter_add_card_filter_not _
  change B.card*k^2 ≤ (1004*2^64)*(Nat.log 2 k+1)*N at hu
  change L*(1004*2^64)*(Nat.log 2 k+1)*N ≤ A.card*k^2 at hl
  have ap : 0 < A.card := by
    have v : 0 < A.card*k^2 := lt_of_lt_of_le (by positivity) hl
    exact Nat.pos_of_mul_pos_right v
  have kp : 0 < k := Nat.succ_pos _
  have b : L*B.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k^2)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left L hu).trans ?_
    simpa only [mul_assoc] using hl
  have x : (P.card:ℝ) + B.card = A.card := by exact_mod_cast split
  have y : (L:ℝ)*B.card ≤ A.card := by exact_mod_cast b
  have z : 0 < (A.card:ℝ) := by exact_mod_cast ap
  have w : (B.card:ℝ) < ε*A.card := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    exact y.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hL) z])
  change dist ((P.card:ℝ)/A.card) 1 < ε
  rw [Real.dist_eq,div_sub_one z.ne',abs_div,abs_of_pos z,abs_of_nonpos (by linarith : (P.card:ℝ)-A.card ≤ 0),
    div_lt_iff₀ z]
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a225759.main := by
  intro small upper growth local_test
  refine ⟨?_,density_of_growth upper growth,?_⟩
  · intro n x co hx h
    by_contra np
    exact hx.not_ge (small n x co np (.inl h)).1
  · intro n x hn co dec h
    by_contra np
    obtain ⟨hx,support,big,bin⟩ := small n x co np
      (h.imp_right fun eq => ⟨hn,dec,eq⟩)
    obtain ⟨p,hp,bad⟩ := local_test n x (big dec) co support hx (by
      dsimp only
      rwa [← bin])
    exact bad (local_period hn co dec hp)

end OMA.R_oeis_a225759_R2
