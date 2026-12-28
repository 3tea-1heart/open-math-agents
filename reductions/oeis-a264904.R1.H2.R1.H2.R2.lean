import OMAReductions.R_oeis_a264904_R1_H2_R1

-- Reduction oeis-a264904.R1.H2.R1.H2.R2 of step oeis-a264904.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a264904_R1_H2_R1_H2_R2

/-!
## A264904. A short-divisor criterion on the line x + y = m

Write N = x² + (m−x)² for 0 < x < m−x and let

    W(N) = ∑_{ab=N, a<b} μ(a) (log b − log a).

Every a in this sum lies strictly below m and divides m² + (m−2x)².
Möbius inversion gives 2Λ(N) for the sum over all ordered factor pairs.
When N is squarefree, swapping the two factors multiplies the summand by
−μ(N). For all N > 1 this leads to the exact identity

    μ(N)² W(N) − μ(N) W(N) = 2 · 1_{N prime} · log N.

The squarefree weight removes even the higher prime powers. H1 is a
lower bound on the squarefree average summed along one line. H2 asks for
a one-sided cancellation estimate with a Möbius sign at the full norm.
Both are open. The common comparison scale is the totient of m, counting
the reduced residue classes modulo m.

Unconditionally, every prime p ≡ 1 mod 4 gives a witness on some odd
line with p ≤ m² ≤ 2p. This yields arbitrarily large such lines and an
interval bound. The number in (B,X] times floor(X/2) is at least the
number of these primes in (B²,X²/2].

Source: Thomas Ordowski's conjecture in https://oeis.org/A264904.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
/-- Evaluate the ordered sum by the logarithm and Möbius convolution identity. -/
lemma factor_sum {n : ℕ} (hn : 1 < n) :
    ∑ e ∈ n.divisorsAntidiagonal, (μ e.1 : ℝ) * (Real.log e.2 - Real.log e.1) =
      2 * vonMangoldt n := by
  have zero : ∑ e ∈ n.divisorsAntidiagonal, (μ e.1 : ℝ) = 0 := by
    rw [← one_apply_ne (R:=ℝ) hn.ne', ← coe_moebius_mul_coe_zeta,mul_apply]
    apply sum_congr rfl
    intro e he
    have q := Nat.mem_divisorsAntidiagonal.mp he
    have b : e.2 ≠ 0 := by intro h; rw [h,mul_zero] at q; omega
    simp [zeta_apply,b]
  have conv : ∑ e ∈ n.divisorsAntidiagonal, (μ e.1 : ℝ) * Real.log e.2 = vonMangoldt n := by
    rw [← moebius_mul_log_eq_vonMangoldt,mul_apply]
    simp [log_apply]
  calc
    _ = ∑ e ∈ n.divisorsAntidiagonal,
        (2*((μ e.1 : ℝ)*Real.log e.2) - (μ e.1 : ℝ)*Real.log n) := by
      apply sum_congr rfl
      intro e he
      have q := Nat.mem_divisorsAntidiagonal.mp he
      have a : e.1 ≠ 0 := by intro h; rw [h,zero_mul] at q;omega
      have b : e.2 ≠ 0 := by intro h; rw [h,mul_zero] at q;omega
      rw [←q.1,Nat.cast_mul,Real.log_mul (by exact_mod_cast a) (by exact_mod_cast b)]
      ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,←sum_mul,zero,conv];ring

/-- Complementary factors of a squarefree integer have related Möbius signs. -/
lemma complements {i j n : ℕ} (e : i*j=n) (hs : Squarefree n) :
    (μ j : ℝ) = (μ n : ℝ)*μ i := by
  have c := Nat.coprime_of_squarefree_mul (show Squarefree (i*j) from e.symm ▸ hs)
  have si := Squarefree.squarefree_of_dvd (show i ∣ n from ⟨j,e.symm⟩) hs
  have q : μ i^2=1 := by rw [moebius_sq,if_pos si]
  have h : μ n=μ i*μ j := by rw [←e,isMultiplicative_moebius.map_mul_of_coprime c]
  exact_mod_cast (show μ j=μ n*μ i by rw [h];linear_combination -μ j*q)

/-- A squarefree prime power must be prime. -/
lemma prime_on_squarefree {n : ℕ} (hs : Squarefree n) (h : IsPrimePow n) : n.Prime := by
  obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff n).mp h
  by_cases a : k=1
  · rw [a,pow_one] at e
    exact e ▸ hp
  have t := hs.pow_dvd_of_pow_dvd (show p^2 ∣ n by rw [←e];exact pow_dvd_pow p (by omega))
  have u := Nat.le_of_dvd hp.pos t
  nlinarith [hp.two_le]

/-- The difference between the two short sums detects primes with logarithmic weight. -/
lemma prime_weight {n : ℕ} (hn : 1 < n) :
    let W := ∑ e ∈ n.divisorsAntidiagonal with e.1 < e.2,
      (μ e.1 : ℝ)*(Real.log e.2 - Real.log e.1)
    (μ n : ℝ)^2 * W - (μ n : ℝ)*W = if n.Prime then 2*Real.log n else 0 := by
  intro W
  by_cases hs : Squarefree n
  · let F (e : ℕ × ℕ) : ℝ := if e.1 < e.2 then
      (μ e.1 : ℝ)*(Real.log e.2 - Real.log e.1) else 0
    have one : (μ n : ℝ)^2 = 1 := by
      exact_mod_cast (show μ n ^ 2 = 1 by rw [moebius_sq, if_pos hs])
    have keep : ∑ e ∈ n.divisorsAntidiagonal, F e = W := by unfold W; rw [sum_filter]
    have swap : ∑ e ∈ n.divisorsAntidiagonal, F e.swap = W := by
      rw [←keep]
      conv_rhs => rw [← Nat.map_swap_divisorsAntidiagonal, sum_map]
      rfl
    calc
      _ = ∑ e ∈ n.divisorsAntidiagonal, (F e - (μ n : ℝ)*F e.swap) := by
        rw [sum_sub_distrib,←mul_sum,keep,swap,one,one_mul]
      _ = ∑ e ∈ n.divisorsAntidiagonal, (μ e.1 : ℝ)*(Real.log e.2 - Real.log e.1) := by
        apply sum_congr rfl
        rintro ⟨i,j⟩ he
        have q : i*j=n := (Nat.mem_divisorsAntidiagonal.mp he).1
        dsimp only [F,Prod.swap]
        rcases lt_trichotomy i j with lt|eq|gt
        · rw [if_pos lt,if_neg lt.not_gt,mul_zero,sub_zero]
        · simp [eq]
        · rw [if_neg gt.not_gt,if_pos gt, complements (i:=j) ((mul_comm j i).trans q) hs]
          ring
      _ = _ := by
        rw [factor_sum hn]
        split_ifs with hp
        · rw [vonMangoldt_apply_prime hp]
        · have z : vonMangoldt n = 0 := by
            by_contra w
            exact hp (prime_on_squarefree hs (vonMangoldt_ne_zero_iff.mp w))
          rw [z,mul_zero]
  · have z : μ n = 0 := by by_contra w; exact hs (moebius_ne_zero_iff_squarefree.mp w)
    have non : ¬ n.Prime := fun hp => hs hp.squarefree
    simp [z,non]

/-- Each prime congruent to one modulo four gives a witness in a controlled interval. -/
lemma from_prime {p : ℕ} (hp : p.Prime) (r : p%4=1) :
    ∃ m x : ℕ, Odd m ∧ 0 < x ∧ x < m-x ∧ x^2+(m-x)^2=p ∧ p ≤ m^2 ∧ m^2 ≤ 2*p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have notsq (z : ℕ) : z^2 ≠ p := by
    intro h
    have w := hp.eq_one_or_self_of_dvd z ⟨z,by rw [←pow_two,h]⟩
    have big := hp.two_le
    rcases w with e|e <;> nlinarith
  have u : 0 < a := by
    by_contra! h;apply notsq b;simpa [show a=0 by omega] using e
  have v : 0 < b := by
    by_contra! h;apply notsq a;simpa [show b=0 by omega] using e
  have o : Odd (a+b) := by
    have t : Odd (a^2+b^2) := Nat.odd_iff.mpr (by omega)
    rw [Nat.odd_add,←Nat.not_even_iff_odd,Nat.even_pow,Nat.even_pow] at t
    rw [Nat.odd_add,←Nat.not_even_iff_odd]
    simpa using t
  have ne : a ≠ b := by
    intro h
    rw [h,Nat.odd_iff] at o
    omega
  obtain ⟨x,hx,lt,eq⟩ : ∃ x, 0 < x ∧ x < a+b-x ∧ x^2+(a+b-x)^2=p := by
    rcases lt_or_gt_of_ne ne with k|k
    · exact ⟨a,u,by omega,by rwa [show a+b-a=b by omega]⟩
    · exact ⟨b,v,by omega,by rwa [show a+b-b=a by omega,add_comm]⟩
  exact ⟨a+b,x,o,hx,lt,eq,by nlinarith,by nlinarith [sq_nonneg (a-b : ℤ)]⟩

/-- The conclusion holds unconditionally on an unbounded set of odd lines. -/
lemma cofinal (B : ℕ) :
    ∃ m > B, Odd m ∧ ∃ x : ℕ, 0 < x ∧ x < m-x ∧ (x^2+(m-x)^2).Prime := by
  obtain ⟨p,hp,h,r⟩ := Nat.exists_prime_gt_modEq_one (B^2) (by decide : 4≠0)
  obtain ⟨m,x,o,a,b,e,u,_⟩ := from_prime hp r
  exact ⟨m,by nlinarith,o,x,a,b,by rwa [e]⟩

/-- Bound the number of represented primes by the number of possible pairs on good lines. -/
lemma line_count (B X : ℕ) :
    let P := (Ioc (B^2) (X^2/2)).filter (fun p => p.Prime ∧ p%4=1)
    let S := (Ioc B X).filter fun m => m%2=1 ∧
      ∃ x ∈ Icc 1 (X/2), x < m-x ∧ (x^2+(m-x)^2).Prime
    P.card ≤ S.card*(X/2) := by
  intro P S
  have sub : P ⊆ (S ×ˢ Icc 1 (X/2)).image (fun q => q.2^2+(q.1-q.2)^2) := by
    intro p hp
    obtain ⟨i,pr,r⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_Ioc.mp i
    obtain ⟨m,x,o,l,k,e,u,v⟩ := from_prime pr r
    have lo : B < m := by nlinarith
    have hi : m ≤ X := by
      have : m^2 ≤ X^2 := by omega
      nlinarith
    have hx : x ∈ Icc 1 (X/2) := mem_Icc.mpr ⟨l,by omega⟩
    have hm : m ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,Nat.odd_iff.mp o,
      x,hx,k,by rwa [e]⟩
    exact mem_image.mpr ⟨(m,x),mem_product.mpr ⟨hm,hx⟩,e⟩
  simpa [card_product,Nat.card_Icc] using (card_le_card sub).trans card_image_le

/-- All small factors in the sums lie below m and satisfy a quadratic congruence. -/
lemma short_side {x m : ℕ} (hx : 0 < x) (lt : x < m-x) {e : ℕ × ℕ}
    (h : e ∈ (x^2+(m-x)^2).divisorsAntidiagonal) (s : e.1 < e.2) :
    0 < e.1 ∧ e.1 < m ∧ e.1 ∣ x^2+(m-x)^2 ∧ e.1 ∣ m^2+(m-2*x)^2 := by
  obtain ⟨q,nz⟩ := Nat.mem_divisorsAntidiagonal.mp h
  have pos : 0 < e.1 := by
    by_contra! u
    rw [show e.1=0 by omega,zero_mul] at q
    omega
  have eq : m = x+(m-x) := by omega
  have low : x^2+(m-x)^2 < m^2 := by
    conv_rhs => rw [eq]
    nlinarith
  have dv : e.1 ∣ x^2+(m-x)^2 := ⟨e.2,q.symm⟩
  refine ⟨pos,by nlinarith,dv,?_⟩
  have w : m^2+(m-2*x)^2=2*(x^2+(m-x)^2) := by
    let y := m-2*x
    have a : m-x=y+x := by unfold y;omega
    change m^2+y^2=_
    rw [a]
    conv_lhs => rw [show m=y+2*x by unfold y;omega]
    ring
  rw [w]
  exact dvd_mul_of_dvd_right dv 2

/-- A lower bound for the short divisor sum restricted to squarefree values. -/
def H1 : Prop :=
  ∀ m : ℕ, 151 < m → Odd m →
    let W (N : ℕ) := ∑ e ∈ N.divisorsAntidiagonal with e.1 < e.2,
      (μ e.1 : ℝ)*(Real.log e.2 - Real.log e.1)
    (m.totient : ℝ) < ∑ x ∈ Icc 1 ((m-1)/2),
      let N := x^2+(m-x)^2
      (μ N : ℝ)^2 * W N

/-- An upper bound for the short divisor sum twisted by the full Möbius sign. -/
def H2 : Prop :=
  ∀ m : ℕ, 151 < m → Odd m →
    let W (N : ℕ) := ∑ e ∈ N.divisorsAntidiagonal with e.1 < e.2,
      (μ e.1 : ℝ)*(Real.log e.2 - Real.log e.1)
    (∑ x ∈ Icc 1 ((m-1)/2),
        let N := x^2+(m-x)^2
        (μ N : ℝ)*W N) ≤ (m.totient : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a264904_R1_H2_R1.H2 := by
  intro lower upper m hm ho
  have h := lt_of_le_of_lt (upper m hm ho) (lower m hm ho)
  have pos := sub_pos.mpr h
  rw [←sum_sub_distrib] at pos
  by_contra! miss
  refine (not_lt_of_ge (le_of_eq (sum_eq_zero ?_))) pos
  intro x hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have lt : x < m-x := by omega
  have big : 1 < x^2+(m-x)^2 := by nlinarith
  have v := prime_weight big
  rw [if_neg (miss x lo lt)] at v
  exact v
end OMA.R_oeis_a264904_R1_H2_R1_H2_R2
