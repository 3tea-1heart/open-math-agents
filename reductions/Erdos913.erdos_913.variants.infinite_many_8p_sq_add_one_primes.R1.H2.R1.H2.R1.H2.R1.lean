import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos913.erdos_913.variants.infinite_many_8p_sq_add_one_primes.R1.H2.R1.H2.R1.H2.R1 of step Erdos913.erdos_913.variants.infinite_many_8p_sq_add_one_primes.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1_H2_R1

/-!
A Selberg upper bound on the integer points of 8p² - ab = 1.

We enlarge the count by forgetting the residue classes and map each
prime witness to a point with a,b < 32X. The sieve tests divisibility
of the product pab. For an odd prime q, the split case has two roots
of 8p² = 1 modulo q. The fibers over those two roots have size 2q-1
and the remaining fibers have size q-1. The local fraction with
q dividing pab is therefore (5q-3)/(q(q+1)). In the nonsplit case
only p = 0 contributes and the fraction is 1/q.

H1 concerns the distribution of the unsifted points. H2 concerns a
positive sum of products of the explicit local factors alone. The
proof constructs the weights by divisor inversion, evaluates their
quadratic form using Mathlib, and absorbs the full error from all
pairs of indices. A cubic saving in k+1 gives the strict bound.
-/

open Finset
open scoped Classical

/-- A level of distribution for an unsifted box on the affine quadric.
All variables here range over integers in positive intervals. There are
no primality conditions on the points. For a sufficiently small exponential
level L, a power saving uniform up to polynomial losses in d would suffice. -/
def H1 : Prop :=
  ∃ (r : ℕ) (C : ℝ) (K : ℕ), 2 ≤ r ∧ ∀ k : ℕ, K ≤ k →
    let L : ℕ := 2^(k/r)
    let X : ℕ := 2^k
    let A := ((Ico X (2^(k+1))) ×ˢ (Ico (X+1) (32*X)) ×ˢ (Ico (X+1) (32*X))).filter
      fun x : ℕ × ℕ × ℕ => 8*x.1^2-1 = x.2.1*x.2.2
    let F := fun x : ℕ × ℕ × ℕ => x.1*x.2.1*x.2.2
    let P := (Icc 3 L).filter Nat.Prime
    let N := ∏ p ∈ P, p
    let f := fun p : ℕ => if p%8 = 1 ∨ p%8 = 7 then (5*(p:ℝ)-3)/(p*(p+1:ℝ)) else (p:ℝ)⁻¹
    ((A.card:ℝ) ≤ C * (2:ℝ)^k) ∧
    (∀ d ∈ N.divisors, d ≤ L^2 →
      |((A.filter fun x => d ∣ F x).card : ℝ) - A.card * (∏ p ∈ d.primeFactors, f p)| *
        ((k:ℝ)+1)^3 * (L:ℝ)^4 ≤ (2:ℝ)^k)

/-- A truncated Euler sum with explicit local factors. There are no
quadric-point counts in this statement. The split odd primes have
factor asymptotic to 5/p, the remaining odd primes to 1/p. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (B : ℝ) (K : ℕ), 0 ≤ B ∧ ∀ k : ℕ, K ≤ k →
    let L : ℕ := 2^(k/r)
    let P := (Icc 3 L).filter Nat.Prime
    let N := ∏ p ∈ P, p
    let f := fun p : ℕ => if p%8 = 1 ∨ p%8 = 7 then (5*(p:ℝ)-3)/(p*(p+1:ℝ)) else (p:ℝ)⁻¹
    (((k:ℝ)+1)^3 ≤ B * ∑ d ∈ N.divisors.filter (· ≤ L),
      ∏ p ∈ d.primeFactors, f p / (1 - f p))

open Finset
open scoped Classical

namespace QuadricCount

lemma survives {p a b d X : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : X ≤ p) (u : X < a) (v : X < b) (small : d < X)
    (dv : d ∣ p*a*b) : d = 1 := by
  by_contra ne
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd ne
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dv (Nat.mul_pos (Nat.mul_pos hp.pos ha.pos) hb.pos)
  have below := (Nat.le_of_dvd dp hdiv).trans_lt small
  have qd := hdiv.trans dv
  rcases hq.dvd_mul.mp qd with t|t
  · rcases hq.dvd_mul.mp t with s|s
    · exact (not_lt_of_ge h) (by rwa [← ((Nat.dvd_prime hp).mp s).resolve_left hq.ne_one])
    · exact (not_lt_of_ge u.le) (by rwa [← ((Nat.dvd_prime ha).mp s).resolve_left hq.ne_one])
  · exact (not_lt_of_ge v.le) (by rwa [← ((Nat.dvd_prime hb).mp t).resolve_left hq.ne_one])

lemma box {p a b X : ℕ} (h : p < X*2)
    (u : X < a) (v : X < b) (eq : 8*p^2-1 = a*b) :
    a < 32*X ∧ b < 32*X := by
  have ab : a*b < 32*X*X := by
    have q := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    have le := Nat.sub_le (8*p^2) 1
    rw [eq] at le
    nlinarith only [q,le]
  constructor
  · exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left a v.le).trans_lt ab)
  · have t := (Nat.mul_le_mul_right b u.le).trans_lt ab
    rw [mul_comm X b] at t
    exact Nat.lt_of_mul_lt_mul_right t

lemma map_count {W : Type} [DecidableEq W] (A : Finset W) (F π : W → ℕ)
    (S D : Finset ℕ) (hd : 1 ∈ D) (w : ℕ → ℝ) (hw : w 1 = 1)
    (cover : ∀ p ∈ S, ∃ x ∈ A, π x = p ∧ ∀ d ∈ D, d ∣ F x → d = 1) :
    (S.card : ℝ) ≤ ∑ x ∈ A, (∑ d ∈ D, if d ∣ F x then w d else 0)^2 := by
  let T := A.filter fun x => ∀ d ∈ D, d ∣ F x → d = 1
  have sub : S ⊆ T.image π := by
    intro p hp
    obtain ⟨x,hx,e,h⟩ := cover p hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,e⟩
  have count : S.card ≤ T.card := (card_le_card sub).trans card_image_le
  let f := fun x => (∑ d ∈ D, if d ∣ F x then w d else 0)^2
  have one (x) (hx : x ∈ T) : f x = 1 := by
    unfold f
    rw [sum_eq_single_of_mem 1 hd]
    · simp [hw]
    intro d h n
    exact if_neg (fun t => n ((mem_filter.mp hx).2 d h t))
  calc
    _ ≤ (T.card : ℝ) := by exact_mod_cast count
    _ = ∑ x ∈ T, f x := by rw [sum_congr rfl one]; simp
    _ ≤ ∑ x ∈ A, f x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => sq_nonneg _)


lemma expand {W : Type} (A : Finset W) (F : W → ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ A, (∑ d ∈ D, if d ∣ F x then w d else 0)^2) =
    ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((A.filter fun x => Nat.lcm d e ∣ F x).card : ℝ) := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  calc
    _ = ∑ x ∈ A, if Nat.lcm d e ∣ F x then w d * w e else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases a : d ∣ F x <;> by_cases b : e ∣ F x <;> simp [Nat.lcm_dvd_iff,a,b]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma majorant (D : Finset ℕ) (A g w : ℕ → ℝ) (M X K B H : ℝ)
    (m : 0 ≤ M) (k : 0 ≤ K)
    (one : 1 ∈ D) (size : (D.card : ℝ) ≤ H) (bd : ∀ d ∈ D, |w d| ≤ H)
    (err : ∀ d ∈ D, ∀ e ∈ D, |A (Nat.lcm d e) - M*g (Nat.lcm d e)| *
      K * H^4 ≤ X)
    (main : (∑ d ∈ D, ∑ e ∈ D, w d*w e*g (Nat.lcm d e))*K ≤ B) :
    (∑ d ∈ D, ∑ e ∈ D, w d*w e*A (Nat.lcm d e))*K ≤ M*B+X := by
  let q : ℝ := (D.card : ℝ)^2
  have qp : 0 < q := by
    have hp : 0 < D.card := card_pos.mpr ⟨1,one⟩
    unfold q
    positivity
  let E (d e) := w d*w e*(A (Nat.lcm d e) - M*g (Nat.lcm d e))
  have small (d) (hd : d ∈ D) (e) (he : e ∈ D) : E d e * K ≤ X / q := by
    have hp : 0 ≤ H := (Nat.cast_nonneg _).trans size
    have a : |w d*w e| ≤ H^2 := by
      rw [abs_mul]
      exact (mul_le_mul (bd d hd) (bd e he) (abs_nonneg _) hp).trans (sq H).symm.le
    have t : E d e ≤ H^2 * |A (Nat.lcm d e) - M*g (Nat.lcm d e)| := by
      apply le_trans (le_abs_self _)
      unfold E
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
    apply (le_div_iff₀ qp).mpr
    have z : q ≤ H^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) size 2
    calc
      _ ≤ (H^2 * |A (Nat.lcm d e) - M*g (Nat.lcm d e)| * K) * H^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right t k) z qp.le (by positivity)
      _ = |A (Nat.lcm d e) - M*g (Nat.lcm d e)| * K * H^4 := by ring
      _ ≤ X := err d hd e he
  have bound : (∑ d ∈ D, ∑ e ∈ D, E d e * K) ≤ X := by
    apply le_trans (sum_le_sum (fun d hd => sum_le_sum (small d hd)))
    simp only [sum_const,nsmul_eq_mul]
    rw [← mul_assoc,← sq]
    exact le_of_eq (mul_div_cancel₀ X qp.ne')
  have split (d e) :
      w d*w e*A (Nat.lcm d e)*K = M*(w d*w e*g (Nat.lcm d e)*K) + E d e*K := by
    unfold E
    ring
  have ub := mul_le_mul_of_nonneg_left main m
  simp_rw [sum_mul] at ub ⊢
  simp_rw [mul_sum] at ub
  simp_rw [split,sum_add_distrib]
  exact add_le_add ub bound


lemma cubic_strict {C : ℝ} {n k : ℕ} (large : 4*C^2 < (k:ℝ)+1)
    (h : (n : ℝ) * ((k:ℝ)+1)^3 ≤ C * (2:ℝ)^k) :
    4*(k+1)^5*n^2 < 4^k := by
  have sqbound := pow_le_pow_left₀ (by positivity) h 2
  have rise := mul_lt_mul_of_pos_right large (show 0 < ((2:ℝ)^k)^2 by positivity)
  have final : (4:ℝ) * ((k:ℝ)+1)^5 * (n:ℝ)^2 < (4:ℝ)^k := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (k:ℝ)+1 by positivity)
    calc
      _ = 4 * ((n:ℝ) * ((k:ℝ)+1)^3)^2 := by ring
      _ ≤ 4 * (C * (2:ℝ)^k)^2 := mul_le_mul_of_nonneg_left sqbound (by norm_num)
      _ = (4*C^2) * ((2:ℝ)^k)^2 := by ring
      _ < ((k:ℝ)+1) * ((2:ℝ)^k)^2 := rise
      _ = (4:ℝ)^k * ((k:ℝ)+1) := by
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        norm_num
        ring
  exact_mod_cast final

lemma lift_count (k : ℕ)
    (D : Finset ℕ) (one : 1 ∈ D) (small : ∀ d ∈ D, d < 2^k)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    let X := 2^k
    let T := (Ico X (2^(k+1)) |>.filter Nat.Prime).filter fun p : ℕ =>
      ∃ a ∈ range (8*p^2), ∃ b ∈ range (8*p^2),
        a.Prime ∧ b.Prime ∧ X < a ∧ X < b ∧ 8*p^2-1 = a*b ∧
        a%24 = 17 ∧ b%24 = 23
    let A := ((Ico X (2^(k+1))) ×ˢ (Ico (X+1) (32*X)) ×ˢ (Ico (X+1) (32*X))).filter
      fun x : ℕ × ℕ × ℕ => 8*x.1^2-1 = x.2.1*x.2.2
    let F := fun x : ℕ × ℕ × ℕ => x.1*x.2.1*x.2.2
    (T.card : ℝ) ≤ ∑ d ∈ D, ∑ e ∈ D,
        w d * w e * ((A.filter fun x => Nat.lcm d e ∣ F x).card : ℝ) := by
  intro X T A F
  rw [← expand]
  apply map_count A F Prod.fst T D one w hw
  intro p hp
  obtain ⟨hp, a, _, b, _, ha, hb, u, v, eq, _⟩ := mem_filter.mp hp
  obtain ⟨hI,pr⟩ := mem_filter.mp hp
  obtain ⟨lb,ub⟩ := mem_Ico.mp hI
  rw [pow_succ] at ub
  obtain ⟨atop,btop⟩ := box ub u v eq
  have ma : a ∈ Ico (X+1) (32*X) := mem_Ico.mpr ⟨u,atop⟩
  have mb : b ∈ Ico (X+1) (32*X) := mem_Ico.mpr ⟨v,btop⟩
  exact ⟨(p,a,b),mem_filter.mpr ⟨mem_product.mpr ⟨hI,mem_product.mpr ⟨ma,mb⟩⟩,eq⟩,rfl,
    fun d hd h => survives pr ha hb lb u v (small d hd) h⟩

end QuadricCount

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace SiftWeights

lemma delta (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have a : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta]
    simp [one_apply]
  rw [← Int.cast_sum,a]
  split <;> simp

lemma interval {P L j : ℕ} (hj : j ∈ P.divisors.filter (· ≤ L)) (l : ℕ) :
    (∑ d ∈ P.divisors.filter (· ≤ L),
      if l ∣ d ∧ d ∣ j then (μ (j / d) : ℝ) else 0) = if l = j then 1 else 0 := by
  obtain ⟨mem,le⟩ := mem_filter.mp hj
  obtain ⟨dv,np⟩ := Nat.mem_divisors.mp mem
  have nj : j ≠ 0 := (Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero np)).ne'
  by_cases h : l ∣ j
  · have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nj) h)
      (Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero nj))
    have iff : j / l = 1 ↔ l = j := by
      constructor
      · intro r
        have e := Nat.mul_div_cancel' h
        rwa [r,mul_one] at e
      · rintro rfl
        exact Nat.div_self (Nat.pos_of_ne_zero nj)
    rw [← sum_filter]
    have rhs : (if l = j then (1:ℝ) else 0) = ∑ d ∈ (j/l).divisors, (μ d : ℝ) := by
      simp only [delta,iff]
    rw [rhs]
    refine sum_bij' (fun d _ => j/d) (fun d _ => j/d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨_,ld,dj⟩ := mem_filter.mp hd
      exact mem_divisors.mpr ⟨Nat.div_dvd_div_left dj ld,pos.ne'⟩
    · intro d hd
      have u := (mem_divisors.mp hd).1
      have v := u.trans (Nat.div_dvd_of_dvd h)
      have t := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd h) u
      rw [Nat.div_div_self h nj] at t
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_divisors.mpr
        ⟨(Nat.div_dvd_of_dvd v).trans dv,np⟩,(Nat.div_le_self _ _).trans le⟩,t,Nat.div_dvd_of_dvd v⟩
    · intro d hd
      exact Nat.div_div_self (mem_filter.mp hd).2.2 nj
    · intro d hd
      exact Nat.div_div_self ((mem_divisors.mp hd).1.trans (Nat.div_dvd_of_dvd h)) nj
    · intros; rfl
  · rw [if_neg (show l ≠ j by rintro rfl; exact h dvd_rfl)]
    exact sum_eq_zero (fun d _ => if_neg (fun q => h (q.1.trans q.2)))

lemma invert {P L : ℕ} (y : ℕ → ℝ) (l : ℕ) :
    let D := P.divisors.filter (· ≤ L)
    let z := fun d => ∑ j ∈ D, if d ∣ j then (μ (j/d):ℝ) * y j else 0
    (∑ d ∈ D, if l ∣ d then z d else 0) = if l ∈ D then y l else 0 := by
  intro D z
  have expand (d) : (if l ∣ d then z d else 0) =
      ∑ j ∈ D, (if l ∣ d ∧ d ∣ j then (μ (j/d):ℝ) else 0)*y j := by
    by_cases h : l ∣ d <;> simp [z,h,ite_mul]
  simp_rw [expand]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [← sum_mul]
  rw [sum_congr rfl (fun j hj => congrArg (fun u => u * y j) (interval hj l))]
  simp [ite_mul,D]


open BoundingSieve

lemma lcm_form (s : BoundingSieve) (w : ℕ → ℝ) :
    (∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors, w d*w e*s.nu (d.lcm e)) =
      ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0)^2 := by
  rw [← s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w,
    s.mainSum_lambdaSquared_eq_sum_sum_mul w]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e _
  have v := (s.nu_pos_of_dvd_prodPrimes
    ((Nat.gcd_dvd_left d e).trans (dvd_of_mem_divisors hd))).ne'
  rw [s.nu_mult.map_lcm v,div_eq_mul_inv]
  ring

lemma small_form (s : BoundingSieve) (L : ℕ) (w : ℕ → ℝ) :
    let D := s.prodPrimes.divisors.filter (· ≤ L)
    (∑ d ∈ D, ∑ e ∈ D, w d*w e*s.nu (d.lcm e)) =
      ∑ l ∈ D, (s.selbergTerms l)⁻¹ * (∑ d ∈ D, if l ∣ d then s.nu d*w d else 0)^2 := by
  intro D
  let T := s.prodPrimes.divisors
  let a := fun d => if d ≤ L then w d else 0
  have cut (l : ℕ) :
      (∑ d ∈ T, if l ∣ d then s.nu d * a d else 0) =
      ∑ d ∈ D, if l ∣ d then s.nu d*w d else 0 := by
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : d ≤ L <;> simp [a,h]
  have lhs : (∑ d ∈ D, ∑ e ∈ D, w d*w e*s.nu (d.lcm e)) =
      ∑ d ∈ T, ∑ e ∈ T, a d*a e*s.nu (d.lcm e) := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d ≤ L
    · rw [if_pos h, sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases v : e ≤ L <;> simp [a,h,v]
    · simp [a,h]
  rw [lhs,lcm_form]
  symm
  apply Eq.trans (b := ∑ l ∈ T, (s.selbergTerms l)⁻¹ *
    (∑ d ∈ D, if l ∣ d then s.nu d*w d else 0)^2)
  · apply sum_subset (filter_subset _ _)
    intro l hl notin
    have h : ¬l ≤ L := fun h => notin (mem_filter.mpr ⟨hl,h⟩)
    have zero (d) (hd : d ∈ D) : (if l ∣ d then s.nu d*w d else 0) = 0 := by
      have pos := Nat.pos_of_dvd_of_pos (dvd_of_mem_divisors (mem_filter.mp hd).1)
        (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
      exact if_neg (fun t => h ((Nat.le_of_dvd pos t).trans (mem_filter.mp hd).2))
    rw [sum_eq_zero zero]
    simp
  · exact sum_congr rfl (fun l _ => by rw [← cut l])

lemma mu2 {n : ℕ} (hsq : Squarefree n) : (μ n : ℝ)^2 = 1 := by
  exact_mod_cast (show (μ n)^2 = 1 by rw [moebius_sq, if_pos hsq])

lemma weight {s : BoundingSieve} {L : ℕ} (hL : 1 ≤ L) :
    let D := s.prodPrimes.divisors.filter (· ≤ L)
    let G := ∑ d ∈ D, s.selbergTerms d
    0 < G ∧ ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d ∈ D, |w d| ≤ (s.nu d)⁻¹) ∧
      (∑ d ∈ D, ∑ e ∈ D, w d*w e*s.nu (d.lcm e)) = G⁻¹ := by
  intro D G
  have one : 1 ∈ D := mem_filter.mpr ⟨mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,hL⟩
  have dv (j) (hj : j ∈ D) : j ∣ s.prodPrimes := dvd_of_mem_divisors (mem_filter.mp hj).1
  have gp : 0 < G := sum_pos (fun j hj => s.selbergTerms_pos (dv j hj)) ⟨1,one⟩
  let y := fun j => (μ j : ℝ) * s.selbergTerms j
  let z := fun d => ∑ j ∈ D, if d ∣ j then (μ (j/d):ℝ) * y j else 0
  let w := fun d => z d / (s.nu d * G)
  refine ⟨gp,w,?_,?_,?_⟩
  · have eq : z 1 = G := by
      refine sum_congr rfl fun j hj => ?_
      rw [if_pos (one_dvd j),Nat.div_one]
      unfold y
      rw [← mul_assoc,← sq,mu2 (s.squarefree_of_dvd_prodPrimes (dv j hj)),one_mul]
    simp only [w,eq,s.nu_mult.map_one,one_mul,div_self gp.ne']
  · intro d hd
    have nn := s.nu_pos_of_dvd_prodPrimes (dv d hd)
    have bz : |z d| ≤ G := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have tj := s.selbergTerms_pos (dv j hj)
      have u (k : ℕ) : |(μ k:ℝ)| ≤ 1 := by
        exact_mod_cast (abs_moebius_le_one (n:=k))
      by_cases hjd : d ∣ j
      · rw [if_pos hjd,abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (u _)).trans ?_
        unfold y
        rw [abs_mul,abs_of_pos tj]
        exact mul_le_of_le_one_left tj.le (u _)
      · rw [if_neg hjd,abs_zero]
        exact tj.le
    unfold w
    rw [abs_div,abs_of_pos (mul_pos nn gp),div_le_iff₀ (mul_pos nn gp),← mul_assoc,inv_mul_cancel₀ nn.ne',one_mul]
    exact bz
  · rw [small_form s L w]
    have eq (l) (hl : l ∈ D) :
        (∑ d ∈ D, if l ∣ d then s.nu d * w d else 0) = y l / G := by
      have h := invert (P:=s.prodPrimes) (L:=L) y l
      change (∑ d ∈ D, if l ∣ d then z d else 0) = if l ∈ D then y l else 0 at h
      rw [if_pos hl] at h
      rw [← h,sum_div]
      apply sum_congr rfl
      intro d hd
      have a := s.nu_pos_of_dvd_prodPrimes (dv d hd)
      by_cases ld : l ∣ d
      · rw [if_pos ld,if_pos ld]
        unfold w
        field_simp
      · simp [ld]
    have term (l) (hl : l ∈ D) :
        (s.selbergTerms l)⁻¹ * (∑ d ∈ D, if l ∣ d then s.nu d*w d else 0)^2 =
          s.selbergTerms l / G^2 := by
      rw [eq l hl]
      unfold y
      rw [div_pow,mul_pow,mu2 (s.squarefree_of_dvd_prodPrimes (dv l hl)),one_mul]
      have a := s.selbergTerms_pos (dv l hl)
      field_simp
    rw [sum_congr rfl term,← sum_div]
    change G/G^2 = G⁻¹
    field_simp

end SiftWeights

open Finset Nat ArithmeticFunction
namespace LocalFactors

lemma create (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℝ) (pos : ∀ p ∈ P, 0 < f p) (lt : ∀ p ∈ P, f p < 1) :
    ∃ s : BoundingSieve, s.prodPrimes = (∏ p ∈ P, p) ∧ s.nu = prodPrimeFactors f := by
  have sqf : Squarefree (∏ p ∈ P, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp x hx) (hp y hy)).mpr ne)
    · exact fun p h => (hp p h).squarefree
  have prime (p : ℕ) (pr : Nat.Prime p) (dv : p ∣ ∏ q ∈ P, q) : p ∈ P := by
    rw [← Nat.primeFactors_prod hp]
    exact pr.mem_primeFactors dv sqf.ne_zero
  have ev (p : ℕ) (pr : Nat.Prime p) : prodPrimeFactors f p = f p := by
    rw [prodPrimeFactors_apply pr.ne_zero, pr.primeFactors,prod_singleton]
  refine ⟨⟨∅,(∏ p ∈ P, p),sqf,fun _ => 0,fun _ => le_rfl,0,
    prodPrimeFactors f,IsMultiplicative.prodPrimeFactors f,?_,?_⟩,rfl,rfl⟩
  · intro p pr dv
    rw [ev p pr]
    exact pos p (prime p pr dv)
  · intro p pr dv
    rw [ev p pr]
    exact lt p (prime p pr dv)

lemma coefficient (s : BoundingSieve)
    (localBound : ∀ p, Nat.Prime p → p ∣ s.prodPrimes → (p:ℝ)⁻¹ ≤ s.nu p)
    (d : ℕ) (hd : d ∣ s.prodPrimes) : (s.nu d)⁻¹ ≤ d := by
  have lower : (d:ℝ)⁻¹ ≤ s.nu d := by
    rw [← s.prod_primeFactors_nu hd]
    have eq : (d:ℝ)⁻¹ = ∏ p ∈ d.primeFactors, (p:ℝ)⁻¹ := by
      rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
        (s.squarefree_of_dvd_prodPrimes hd)]
    rw [eq]
    exact prod_le_prod (fun _ _ => by positivity) (fun p hp =>
      localBound _ (prime_of_mem_primeFactors hp) ((dvd_of_mem_primeFactors hp).trans hd))
  have dp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
  have u : 0 < (d:ℝ) := by exact_mod_cast dp
  simpa using one_div_le_one_div_of_le (inv_pos.mpr u) lower

lemma shape (p : ℕ) (h : 3 ≤ p) :
    let g : ℝ := if p%8 = 1 ∨ p%8 = 7 then (5*(p:ℝ)-3)/(p*(p+1:ℝ)) else (p:ℝ)⁻¹
    (p:ℝ)⁻¹ ≤ g ∧ g < 1 := by
  have z : 3 ≤ (p:ℝ) := by exact_mod_cast h
  have t : 0 < (p:ℝ) := by linarith
  intro g
  unfold g
  split
  · next m =>
    have u : 7 ≤ (p:ℝ) := by exact_mod_cast (show 7 ≤ p by omega)
    constructor
    · rw [inv_eq_one_div]
      apply (div_le_div_iff₀ t (by positivity)).mpr
      nlinarith
    · apply (div_lt_one (by positivity)).mpr
      nlinarith
  · exact ⟨le_rfl,inv_lt_one_of_one_lt₀ (by linarith)⟩

end LocalFactors

open LocalFactors QuadricCount
lemma transfer (k L : ℕ) (hl : 1 ≤ L) (hlx : L < 2^k)
    (B C : ℝ) (hb : 0 ≤ B) (large : 4*(C*B+1)^2 < (k:ℝ)+1) :
    let X : ℕ := 2^k
    let A := ((Ico X (2^(k+1))) ×ˢ (Ico (X+1) (32*X)) ×ˢ (Ico (X+1) (32*X))).filter
      fun x : ℕ × ℕ × ℕ => 8*x.1^2-1 = x.2.1*x.2.2
    let F := fun x : ℕ × ℕ × ℕ => x.1*x.2.1*x.2.2
    let P := (Icc 3 L).filter Nat.Prime
    let N := ∏ p ∈ P, p
    let f := fun p : ℕ => if p%8 = 1 ∨ p%8 = 7 then (5*(p:ℝ)-3)/(p*(p+1:ℝ)) else (p:ℝ)⁻¹
    ((A.card:ℝ) ≤ C * (2:ℝ)^k) →
    (∀ d ∈ N.divisors, d ≤ L^2 →
      |((A.filter fun x => d ∣ F x).card : ℝ) - A.card * (∏ p ∈ d.primeFactors, f p)| *
        ((k:ℝ)+1)^3 * (L:ℝ)^4 ≤ (2:ℝ)^k) →
    (((k:ℝ)+1)^3 ≤ B * ∑ d ∈ N.divisors.filter (· ≤ L),
      ∏ p ∈ d.primeFactors, f p / (1 - f p)) →
    4*(k+1)^5 *
      (((Ico (2^k) (2^(k+1))).filter Nat.Prime).filter fun p : ℕ =>
        ∃ a ∈ range (8*p^2), ∃ b ∈ range (8*p^2),
          a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b ∧
          a%24 = 17 ∧ b%24 = 23).card^2 < 4^k := by
  intro X A F P N f mass err main
  have pr (p) (hp : p ∈ P) := (mem_filter.mp hp).2
  have facts (p) (hp : p ∈ P) : (p:ℝ)⁻¹ ≤ f p ∧ f p < 1 :=
    shape p (mem_Icc.mp (mem_filter.mp hp).1).1
  have pos (p) (hp : p ∈ P) : 0 < f p := by
    have v := (pr p hp).pos
    exact lt_of_lt_of_le (by positivity) (facts p hp).1
  obtain ⟨s,sp,sfactors⟩ := create P pr f pos (fun p hp => (facts p hp).2)
  let D := s.prodPrimes.divisors.filter (· ≤ L)
  let G := ∑ d ∈ D, s.selbergTerms d
  have eqN : s.prodPrimes = N := sp
  have pv (p) (pp : Nat.Prime p) (dv : p ∣ s.prodPrimes) : p ∈ P := by
    have h := pp.mem_primeFactors dv s.prodPrimes_ne_zero
    rwa [sp,primeFactors_prod pr] at h
  have nu (d) (hd : d ∈ s.prodPrimes.divisors) : s.nu d = ∏ p ∈ d.primeFactors, f p := by
    rw [sfactors,prodPrimeFactors_apply (pos_of_mem_divisors hd).ne']
  have peq (p) (pp : Nat.Prime p) : s.nu p = f p := by
    rw [sfactors,prodPrimeFactors_apply pp.ne_zero,pp.primeFactors,prod_singleton]
  have formula (d) (hd : d ∈ D) :
      s.selbergTerms d = ∏ p ∈ d.primeFactors, f p / (1-f p) := by
    have e (p) (h : p ∈ d.primeFactors) : (1-s.nu p)⁻¹ = (1-f p)⁻¹ := by
      rw [peq p (prime_of_mem_primeFactors h)]
    rw [BoundingSieve.selbergTerms_apply,nu d (mem_filter.mp hd).1,prod_congr rfl e]
    simp_rw [div_eq_mul_inv,prod_mul_distrib]
  have low : ((k:ℝ)+1)^3 ≤ B * G := by
    unfold G
    rw [sum_congr rfl formula]
    unfold D
    rw [eqN]
    exact main
  obtain ⟨gp,w,unit,bd,form⟩ := SiftWeights.weight (s:=s) hl
  have one : 1 ∈ D := mem_filter.mpr ⟨mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,hl⟩
  have coef (d) (hd : d ∈ D) : |w d| ≤ (L:ℝ) := by
    have e (p) (pp : Nat.Prime p) (dv : p ∣ s.prodPrimes) : (p:ℝ)⁻¹ ≤ s.nu p := by
      rw [peq p pp]
      exact (facts p (pv p pp dv)).1
    exact ((bd d hd).trans (coefficient s e d (dvd_of_mem_divisors (mem_filter.mp hd).1))).trans
      (by exact_mod_cast (mem_filter.mp hd).2)
  have size : (D.card : ℝ) ≤ L := by
    have sub : D ⊆ Icc 1 L :=
      fun _ h => mem_Icc.mpr ⟨pos_of_mem_divisors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have sc := card_le_card sub
    rw [Nat.card_Icc] at sc
    exact_mod_cast (show D.card ≤ L by omega)
  let H := fun d : ℕ => ((A.filter fun x => d ∣ F x).card : ℝ)
  have errs (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      |H (d.lcm e) - A.card * s.nu (d.lcm e)| *
        ((k:ℝ)+1)^3 * (L:ℝ)^4 ≤ (2:ℝ)^k := by
    obtain ⟨u,x⟩ := mem_filter.mp hd
    obtain ⟨v,y⟩ := mem_filter.mp he
    have mem : d.lcm e ∈ s.prodPrimes.divisors := mem_divisors.mpr
      ⟨Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors u,dvd_of_mem_divisors v⟩,s.prodPrimes_ne_zero⟩
    rw [nu _ mem]
    rw [eqN] at mem
    exact err _ mem ((Nat.lcm_le_mul (pos_of_mem_divisors u) (pos_of_mem_divisors v)).trans
      (by rw [sq]; exact Nat.mul_le_mul x y))
  have gain : (∑ d ∈ D, ∑ e ∈ D, w d*w e*s.nu (d.lcm e))*((k:ℝ)+1)^3 ≤ B := by
    rw [form,inv_mul_eq_div]
    exact (div_le_iff₀ gp).mpr low
  have lim := majorant D H s.nu w A.card ((2:ℝ)^k) (((k:ℝ)+1)^3) B L
    (by positivity) (by positivity) one size coef errs gain
  have ct := lift_count k D one (fun d hd => (mem_filter.mp hd).2.trans_lt hlx) w unit
  apply cubic_strict large
  refine (mul_le_mul_of_nonneg_right ct (by positivity)).trans (lim.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right mass hb]


theorem main : H1 → H2 → OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨r,C,J,hr,geometry⟩ arithmetic
  obtain ⟨B,K,hb,sums⟩ := arithmetic r hr
  obtain ⟨M,hM⟩ := exists_nat_gt (4*(C*B+1)^2)
  refine ⟨max 1 (max M (max J K)),?_⟩
  intro k hk
  have bound : 4*(C*B+1)^2 < (k:ℝ)+1 := by
    have q : (M:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show M ≤ k by omega)
    linarith
  have strict : (2:ℕ)^(k/r) < 2^k :=
    Nat.pow_lt_pow_right (by decide) (Nat.div_lt_self (by omega) hr)
  obtain ⟨mass,errors⟩ := geometry k (by omega)
  exact transfer k (2^(k/r)) (Nat.one_le_pow _ _ (by decide)) strict B C hb bound
    mass errors (sums k (by omega))

end OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1_H2_R1
