import OMAReductions.R_Green43_green_43_variants_general_exponent_R2

-- Reduction Green43.green_43.variants.general_exponent.R2.H2.R2 of step Green43.green_43.variants.general_exponent.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Green43_green_43_variants_general_exponent_R2_H2_R2

/-
For each fixed exponent α the first two estimates prove the lower bound for
ε > min (2α−1) (3α/7). This includes all ε > 0 at α = 1/2. The second
estimate applies the four-slice argument of Katz and Tao (1999), Section 4.

For the remaining losses choose d once, then k = floor(N^(α/d)) and
n = floor(N^α). A failure yields a common set A of size at most n/k^12
containing k entries from every prime step in (n,2n]. If a row has at least
n/k^4 steps in fibers of size above sqrt n, their centers must satisfy the
simultaneous congruence constraints of H1. Otherwise we can discard all
oversized fibers at every row. Deleting entire deficient groups from the
remaining table leaves precisely the obstruction to H2.

Both finite incidence estimates below remain conditional.
-/

open Finset Filter
open scoped BigOperators

/- Supply of directions. In the central binomial coefficient, powers of primes up to
sqrt(2n) cost at most 2n each. Larger primes occur at most once, and those in (2n/3,n]
do not occur. -/
private lemma dyUnit {n : ℕ} (hn : 2 < n) (p : ℕ) :
    p ^ n.centralBinom.factorization p ≤
    (if p ≤ Nat.sqrt (2*n) then 2*n else 1) *
    (if p ≤ 2*n/3 ∧ Nat.Prime p then p else 1) *
    (if n < p ∧ Nat.Prime p then 2*n else 1) := by
  have hh : p ^ n.centralBinom.factorization p ≤ 2*n :=
    Nat.pow_factorization_choose_le (by omega)
  have hu : 1 ≤ (if p ≤ 2*n/3 ∧ Nat.Prime p then p else 1) := by
    split
    · next h => exact h.2.pos
    · exact le_rfl
  have hv : 1 ≤ (if n < p ∧ Nat.Prime p then 2*n else 1) := by split <;> omega
  by_cases hs : p ≤ Nat.sqrt (2*n)
  · rw [if_pos hs]
    exact hh.trans ((Nat.le_mul_of_pos_right _ hu).trans (Nat.le_mul_of_pos_right _ hv))
  rw [if_neg hs, one_mul]
  by_cases hp : Nat.Prime p
  · by_cases hb : n < p
    · rw [if_pos (And.intro hb hp)]
      exact hh.trans (Nat.le_mul_of_pos_left _ hu)
    by_cases hc : p ≤ 2*n/3
    · have hm : 2*n < p^2 := by rw [sq]; exact Nat.sqrt_lt.mp (lt_of_not_ge hs)
      rw [if_pos (And.intro hc hp)]
      have ht : n.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hm
      exact (Nat.pow_le_pow_right hp.pos ht).trans (by rw [pow_one]; exact Nat.le_mul_of_pos_right _ hv)
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) (by omega),pow_zero]
    exact one_le_mul_of_one_le_of_one_le hu hv
  rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  exact one_le_mul_of_one_le_of_one_le hu hv

private lemma dyProd {n : ℕ} (hn : 2 < n) :
    4 ^ n ≤ (2*n) ^ (Nat.sqrt (2*n) + ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card + 2) * 4 ^ (2*n/3) := by
  have h := Finset.prod_le_prod (s := range (2*n+1)) (fun p _ => Nat.zero_le _)
    (fun p _ => dyUnit hn p)
  have hsm : ((range (2*n+1)).filter fun p => p ≤ Nat.sqrt (2*n)).card ≤ Nat.sqrt (2*n) + 1 := by
    apply le_trans (b := (range (Nat.sqrt (2*n) + 1)).card) _ (by simp)
    exact card_le_card fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hmid : ((range (2*n+1)).filter fun p => p ≤ 2*n/3 ∧ Nat.Prime p) =
      ((range (2*n/3+1)).filter Nat.Prime) := by
    ext p
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,hp,h⟩; exact ⟨by omega,h⟩
    · rintro ⟨hp,h⟩; exact ⟨by omega,by omega,h⟩
  rw [Nat.prod_pow_factorization_centralBinom,prod_mul_distrib,prod_mul_distrib,
    ← prod_filter, ← prod_filter, ← prod_filter,prod_const,prod_const,hmid] at h
  refine (Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)).trans ?_
  have h' := (Nat.mul_le_mul_left (2*n) h).trans
    (Nat.mul_le_mul_left (2*n) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 2*n) hsm)
        (primorial_le_four_pow (2*n/3)))))
  exact h'.trans (by ring_nf; exact le_rfl)

private lemma dyLog {n : ℕ} (hn : 2 < n) : (n : ℝ) ≤
    3 * ((Nat.sqrt (2*n) : ℝ) + (((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card : ℝ) + 2) * Real.log (2*(n:ℝ)) := by
  have h := dyProd hn
  have hh : (4:ℝ) ^ n ≤ (2*(n:ℝ)) ^ (Nat.sqrt (2*n) + ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card + 2) *
      4 ^ (2*n/3) := by exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  have h3 : 3 * ((↑(2*n/3 : ℕ)) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (by omega : 3*(2*n/3) ≤ 2*n)
  have h4 : 1 ≤ Real.log 4 := by
    have hz := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at hz
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num at *
    linarith
  nlinarith only [hl,mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ Real.log 4),
    mul_le_mul_of_nonneg_left h4 hn'.le]

private lemma dyMem {n : ℕ} {X : ℝ} (hn : 2 < n) (hx : ↑n ≤ X) (hy : X < ↑n+1)
    {p : ℕ} (hp : p ∈ ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p))) : Nat.Prime p ∧ X ≤ (p:ℝ) ∧ (p:ℝ) < 2*X := by
  rw [mem_filter, mem_range] at hp
  obtain ⟨hl,hm,hp⟩ := hp
  have ht : p < 2*n := by have := hp.eq_two_or_odd; omega
  refine ⟨hp,hy.le.trans ?_, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))⟩
  · exact_mod_cast hm
  · exact_mod_cast ht

private lemma logTame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, 100 * Real.log x ≤ x ^ d := by
  have he : 0 < d / 2 := half_pos hd
  filter_upwards [eventually_ge_atTop (1:ℝ),
      (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (100 / (d / 2)))] with x hx h
  have hx' : 0 < x := by linarith
  calc
    100 * Real.log x ≤ 100 * (x^(d/2) / (d/2)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx'.le he) (by norm_num)
    _ = x^(d/2) * (100/(d/2)) := by ring
    _ ≤ x^(d/2) * x^(d/2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = x^d := by rw [← Real.rpow_add hx',add_halves]

private lemma dySize {N α d : ℝ} (hN : 2 ≤ N) (ha : 1/2 ≤ α) (ha' : α < 1)
    (hd : 0 < d) (hd' : d ≤ 1/4) (hl : 100 * Real.log N ≤ N^d)
    {n : ℕ} (hn : 2 < n) (hX : (n:ℝ) ≤ N^α) (hn' : N^α < ↑n+1) :
    N^(α-d) ≤ (((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card:ℝ) := by
  have h1 : 1 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have hx : 1 ≤ N^(α-d) := Real.one_le_rpow h1 (by linarith)
  have hy : N^α ≤ (N^(α-d)) ^ 2 := by
    rw [← Real.rpow_two,← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hr : (Nat.sqrt (2*n) : ℝ) ≤ 2*N^(α-d) := by
    have hq : (Nat.sqrt (2*n) : ℝ) * (Nat.sqrt (2*n) : ℝ) ≤ 2*(n:ℝ) := by
      exact_mod_cast Nat.sqrt_le (2*n)
    nlinarith
  have hn2 : (2:ℝ) < n := by exact_mod_cast hn
  have hu : Real.log (2*(n:ℝ)) ≤ 2 * Real.log N := by
    rw [show 2 * Real.log N = Real.log (N^2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have hnN := hX.trans (Real.rpow_le_rpow_of_exponent_le h1 ha'.le)
    rw [Real.rpow_one] at hnN
    nlinarith
  by_contra! hbad
  have hb := dyLog hn
  have hz : (n:ℝ) ≤ 3 * (5 * N^(α-d)) * (2 * Real.log N) := by
    apply hb.trans
    gcongr
    · exact Real.log_nonneg (by linarith)
    · linarith
  have hm := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ N^(α-d))
  rw [← Real.rpow_add h0,sub_add_cancel] at hm
  nlinarith only [hz, hm, hn', hn2]

/- Finite overlap bound. Add one progression at a time, losing at most one point per
previously added prime. -/
private lemma greedy (k : ℕ) (P : Finset ℕ) (F : ℕ → Finset ℤ)
    (hl : ∀ p ∈ P, k + P.card ≤ (F p).card)
    (hi : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (F p ∩ F q).card ≤ 1) :
    P.card * k ≤ (P.biUnion F).card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [card_insert_of_notMem hp] at hl ⊢
    have hc : (F p ∩ P.biUnion F).card ≤ P.card := by
      have he : F p ∩ P.biUnion F = P.biUnion (fun q => F p ∩ F q) := by
        ext a
        simp only [mem_inter,mem_biUnion]
        grind
      rw [he]
      calc
        _ ≤ ∑ q ∈ P, (F p ∩ F q).card := card_biUnion_le
        _ ≤ ∑ _q ∈ P, 1 := by
          apply sum_le_sum
          intro q hq
          exact hi p (mem_insert_self _ _) q (mem_insert_of_mem hq)
            (by rintro rfl; contradiction)
        _ = P.card := by simp
    have hb := ih (fun q h => le_trans (by omega) (hl q (mem_insert_of_mem h)))
      (fun q h r g => hi q (mem_insert_of_mem h) r (mem_insert_of_mem g))
    have hu := card_union_add_card_inter (F p) (P.biUnion F)
    have hs := hl p (mem_insert_self _ _)
    rw [biUnion_insert,add_mul,one_mul]
    omega

private lemma meet {p q N : ℕ} {a b : ℤ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : p ≠ q) (hn : N ≤ p*q) {F G : Finset ℤ}
    (hf : ∀ x ∈ F, 1 ≤ x ∧ x ≤ (N:ℤ) ∧ (p:ℤ) ∣ x-a)
    (hg : ∀ x ∈ G, 1 ≤ x ∧ x ≤ (N:ℤ) ∧ (q:ℤ) ∣ x-b) :
    (F ∩ G).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxl,hxr,hxp⟩ := hf x (mem_inter.mp hx).1
  obtain ⟨hyl,hyr,hyp⟩ := hf y (mem_inter.mp hy).1
  have hxq := (hg x (mem_inter.mp hx).2).2.2
  have hyq := (hg y (mem_inter.mp hy).2).2.2
  have hu : p ∣ (x-y).natAbs := Int.natCast_dvd.mp (by simpa using dvd_sub hxp hyp)
  have hv : q ∣ (x-y).natAbs := Int.natCast_dvd.mp (by simpa using dvd_sub hxq hyq)
  have ht := ((Nat.coprime_primes hp hq).mpr hd).mul_dvd_of_dvd_of_dvd hu hv
  by_contra hxy
  have hm := Nat.le_of_dvd (by omega : 0 < (x-y).natAbs) ht
  omega

private lemma mark_spec (a : ℕ → ℤ) {N p L i : ℕ} (hp : Nat.Prime p)
    (hn : L*p ≤ N) (hi : i < L) :
    1 ≤ ((a p - 1) % (p:ℤ) + 1 + (i:ℤ) * p) ∧ ((a p - 1) % (p:ℤ) + 1 + (i:ℤ) * p) ≤ N ∧ (p:ℤ) ∣ ((a p - 1) % (p:ℤ) + 1 + (i:ℤ) * p) - a p := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have h1 := Int.emod_nonneg (a p - 1) hp'.ne'
  have h2 := Int.emod_lt_of_pos (a p - 1) hp'
  have h3 : ((i:ℤ)+1) * p ≤ N := by exact_mod_cast (Nat.mul_le_mul_right p hi).trans hn
  have h4 : 0 ≤ (i:ℤ)*p := by positivity
  refine ⟨by omega, by linarith, ?_⟩
  refine ⟨(i:ℤ) - (a p - 1) / (p:ℤ), ?_⟩
  rw [Int.emod_def]
  ring

private lemma blockBound {P : Finset ℕ} {k N : ℕ} {X : ℝ} (a : ℕ → ℤ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ X ≤ (p:ℝ) ∧ (p:ℝ) < 2*X)
    (hk : P.card = k) (hx : 0 ≤ X)
    (hm : (N:ℝ) ≤ X^2) (hL : 4*(k:ℝ)*X ≤ N) :
    k^2 ≤ Green43.sievedCard N a X (2*X) := by
  classical
  let mark := fun p i : ℕ => (a p - 1) % (p:ℤ) + 1 + (i:ℤ) * p
  let F := fun p => (range (2*k)).image (mark p)
  have hf : ∀ p ∈ P, ∀ x ∈ F p, 1 ≤ x ∧ x ≤ (N:ℤ) ∧ (p:ℤ) ∣ x - a p := by
    intro p hp x hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    have hpin := (hP p hp).2.2
    have hnl : (2:ℝ)*k*p ≤ N := by nlinarith
    exact mark_spec a (hP p hp).1 (by exact_mod_cast hnl : 2*k*p ≤ N) (mem_range.mp hi)
  have hl : ∀ p ∈ P, k + P.card ≤ (F p).card := by
    intro p hp
    have hpp : (p:ℤ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
    have hinj : Function.Injective (mark p) := by
      intro i j h
      unfold mark at h
      have hh := mul_right_cancel₀ hpp (add_left_cancel h)
      exact_mod_cast hh
    unfold F
    rw [hk,card_image_of_injective _ hinj,card_range]
    omega
  have hi : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (F p ∩ F q).card ≤ 1 := by
    intro p hp q hq hne
    have hn : (N:ℝ) ≤ (p:ℝ)*q := by
      rw [sq] at hm
      exact hm.trans (mul_le_mul (hP p hp).2.1 (hP q hq).2.1 hx (by positivity))
    exact meet (hP p hp).1 (hP q hq).1 hne (by exact_mod_cast hn) (hf p hp) (hf q hq)
  have hsub : P.biUnion F ⊆ Green43.sievedSet N a X (2*X) := by
    intro x hx'
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hx'
    obtain ⟨hb,he,hd⟩ := hf p hp x hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,he⟩, p,(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2,hd⟩
  have h := (greedy k P F hl hi).trans (card_le_card hsub)
  rw [hk,← sq] at h
  exact h

private lemma eventuallyDy {α d : ℝ} (ha : 1/2 ≤ α) (ha' : α < 1)
    (hd : 0 < d) (hd' : d ≤ 1/4) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ) ∧ 8 ≤ (N:ℝ)^d ∧
      2 < ⌊(N:ℝ)^α⌋₊ ∧ (N:ℝ)^(α-d) ≤ ((((range (2*⌊(N:ℝ)^α⌋₊+1)).filter (fun p => ⌊(N:ℝ)^α⌋₊ < p ∧ Nat.Prime p))).card : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop hd).comp ht).eventually (eventually_ge_atTop 8),
    ((tendsto_rpow_atTop (show 0 < α by linarith)).comp ht).eventually (eventually_ge_atTop 3),
    ht.eventually (logTame hd)] with N hn he hα hl
  change 3 ≤ (N:ℝ)^α at hα
  have ha0 : 2 < ⌊(N:ℝ)^α⌋₊ := Nat.le_floor (by simpa using hα)
  exact ⟨hn,he,ha0,dySize hn ha ha' hd hd' hl ha0 (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one _)⟩

/- This covers every positive loss at the square root and losses above 2α−1 elsewhere. -/
private lemma endpoint {α ε : ℝ} (ha : 1/2 ≤ α) (ha' : α < 1)
    (he : 2*α-1 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    (N:ℝ)^(1-ε) ≤ Green43.sievedCard N a ((N:ℝ)^α) (2*(N:ℝ)^α) := by
  let d := min ((1-α)/3) ((ε-(2*α-1))/5)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hda : d ≤ (1-α)/3 := min_le_left _ _
  have hde : d ≤ (ε-(2*α-1))/5 := min_le_right _ _
  filter_upwards [eventuallyDy ha ha' hd (by linarith)] with N hN a
  obtain ⟨hN,hdN,hn,hP⟩ := hN
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have h0 : 0 < (N:ℝ) := by linarith
  let x := (N:ℝ)
  let b := 1-α-2*d
  have hb : 0 ≤ b := by unfold b; linarith
  let k := ⌈x^b⌉₊
  have hk : (k:ℝ) ≤ 2*x^b := by
    have h := Real.one_le_rpow h1 hb
    have hm := Nat.ceil_lt_add_one (show 0 ≤ x^b by positivity)
    unfold k
    change 1 ≤ x^b at h
    linarith
  have ht : k ≤ (((range (2*⌊x^α⌋₊+1)).filter (fun p => ⌊x^α⌋₊ < p ∧ Nat.Prime p))).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ hP
    calc
      (k:ℝ) ≤ 2*x^b := hk
      _ ≤ x^d*x^b := mul_le_mul_of_nonneg_right (by change 8 ≤ x^d at hdN; linarith) (by positivity)
      _ = x^(d+b) := (Real.rpow_add h0 _ _).symm
      _ ≤ x^(α-d) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold b; linarith)
  obtain ⟨P,hsub,hcard⟩ := exists_subset_card_eq ht
  have hp : ∀ p ∈ P, Nat.Prime p ∧ x^α ≤ (p:ℝ) ∧ (p:ℝ) < 2*x^α :=
    fun p h => dyMem hn (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _) (hsub h)
  have hsq : x ≤ (x^α)^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul h0.le]
    exact (Real.rpow_one x).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hL : 4*(k:ℝ)*x^α ≤ x := by
    change 8 ≤ x^d at hdN
    calc
      4*(k:ℝ)*x^α ≤ 4*(2*x^b)*x^α := by gcongr
      _ = 8*x^b*x^α := by ring
      _ ≤ x^d*x^b*x^α := by gcongr
      _ = x^(d+b+α) := by rw [← Real.rpow_add h0,← Real.rpow_add h0]
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le h1
        (show d+b+α ≤ 1 by unfold b; linarith)).trans (Real.rpow_one x).le
  have hpref := blockBound a hp hcard (by positivity) hsq hL
  calc
    x^(1-ε) ≤ x^(b*2) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold b; linarith)
    _ = (x^b)^2 := by rw [Real.rpow_mul h0.le,Real.rpow_two]
    _ ≤ (k:ℝ)^2 := by have := Nat.le_ceil (x^b); unfold k; gcongr
    _ ≤ _ := by exact_mod_cast hpref

/- Delete a whole nonempty fiber smaller than D. Its label will never be seen again, so
each possible label costs at most D deletions. -/
private lemma peel {β : Type} [DecidableEq β] (D : ℕ) (P : Finset ℕ) (U : Finset β)
    (R : ℕ → β → Prop) [∀ p u, Decidable (R p u)] :
    ∃ T ⊆ P, P.card ≤ T.card + D * U.card ∧
      ∀ u ∈ U, ∀ p ∈ T, R p u → D ≤ (T.filter (fun q => R q u)).card := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases h : ∀ u ∈ U, ∀ p ∈ P, R p u → D ≤ (P.filter (fun q => R q u)).card
    · exact ⟨P,Subset.rfl,Nat.le_add_right _ _,h⟩
    push Not at h
    obtain ⟨u,hu,p,hp,hr,hm⟩ := h
    let B := P.filter (fun q => R q u)
    obtain ⟨T,ht,hsize,hfull⟩ := ih (U.erase u) (erase_ssubset hu) (P \ B)
    have hkeep := ht.trans sdiff_subset
    refine ⟨T,hkeep,?_,?_⟩
    · have he := card_sdiff_add_card_eq_card (show B ⊆ P from filter_subset _ _)
      have hj := card_erase_add_one hu
      change B.card < D at hm
      rw [← hj,mul_add,mul_one]
      omega
    · intro v hv q hq he
      by_cases hn : v = u
      · subst v
        exact False.elim ((mem_sdiff.mp (ht hq)).2 (mem_filter.mpr ⟨hkeep hq,he⟩))
      · exact hfull v (mem_erase.mpr ⟨hn,hv⟩) q hq he

private lemma window {A : Finset ℤ} {B W : ℕ} (hb : 0 < B) :
    ∃ t < B, B * ((A.filter (fun z => (↑(t*W) : ℤ) < z ∧ z ≤ ↑((t+1)*W)))).card ≤ A.card := by
  let S := fun j => (A.filter (fun z => (↑(j*W) : ℤ) < z ∧ z ≤ ↑((j+1)*W)))
  have hdis : (↑(range B) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have ci := (mem_filter.mp hi).2
    have cj := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne h with hij|hji
    · have hh : (i+1)*W ≤ j*W := Nat.mul_le_mul_right W hij
      omega
    · have hh : (j+1)*W ≤ i*W := Nat.mul_le_mul_right W hji
      omega
  have hs : ∑ j ∈ range B, (S j).card ≤ A.card := by
    rw [← card_biUnion hdis]
    apply card_le_card
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  by_contra! hn
  have hh : (∑ _j ∈ range B, A.card) < ∑ j ∈ range B, B * (S j).card := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hb.ne')
    intro j hj
    exact hn j (mem_range.mp hj)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at hh
  exact hh.not_ge (Nat.mul_le_mul_left B hs)

private lemma fit {n k N B M : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hB : B = N / (2*n*k)) (hN : 2*n*k ≤ N)
    (hM : 4*k^13*M ≤ N) :
    0 < B ∧ B*(2*n*k) ≤ N ∧ ∀ m : ℕ, B*m ≤ M → k^12*m ≤ n := by
  subst B
  let w := 2*n*k
  have hw : 0 < w := by unfold w; positivity
  have ha : 0 < N/w := Nat.div_pos hN hw
  refine ⟨ha,Nat.div_mul_le_self _ _,?_⟩
  intro m hm
  have hx : N ≤ 2 * (N/w) * w := by
    have hl : N < N/w*w + w := Nat.lt_div_mul_add hw
    have hle : w ≤ N/w*w := Nat.le_mul_of_pos_left w ha
    linarith
  have hz : 4*k^13*(N/w*m) ≤ 2*(N/w)*w :=
    (Nat.mul_le_mul_left _ hm).trans (hM.trans hx)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k*(N/w) by positivity)
  calc
    _ = 4*k^13*(N/w*m) := by ring
    _ ≤ 2*(N/w)*w := hz
    _ = _ := by unfold w; ring

/- Translate a least populated block of length 2nk to start at 1. Each prime step has its
first k terms in the translated block. -/
private lemma project {N n k B : ℕ} {X : ℝ} (a : ℕ → ℤ) (hn : 2 < n)
    (hx : (n:ℝ) ≤ X) (hy : X < (n:ℝ)+1) (hb : 0 < B) (hbw : B*(2*n*k) ≤ N) :
    ∃ (A : Finset ℤ) (b : ℕ → ℤ), B*A.card ≤ Green43.sievedCard N a X (2*X) ∧
      (∀ p ∈ ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)), 1 ≤ b p ∧ b p ≤ p) ∧
      (∀ p ∈ ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)), ∀ i < k, b p + (i:ℤ)*p ∈ A) := by
  classical
  let W := 2*n*k
  let S := Green43.sievedSet N a X (2*X)
  obtain ⟨t,ht,hclip⟩ := window (A:=S) (W:=W) hb
  let m := ((t*W:ℕ):ℤ)
  let A := ((S.filter (fun z => (↑(t*W) : ℤ) < z ∧ z ≤ ↑((t+1)*W)))).image (fun z => z - m)
  let b := fun p : ℕ => (a p - m - 1) % (p:ℤ) + 1
  have hh : ∀ p ∈ ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)), 1 ≤ b p ∧ b p ≤ p := by
    intro p hp
    have hpos : 0 < (p:ℤ) := by exact_mod_cast (dyMem hn hx hy hp).1.pos
    have h1 := Int.emod_nonneg (a p - m - 1) hpos.ne'
    have h2 := Int.emod_lt_of_pos (a p - m - 1) hpos
    unfold b
    omega
  have hs : ∀ p ∈ ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)), ∀ i < k, b p + (i:ℤ)*p ∈ A := by
    intro p hp i hi
    obtain ⟨hp1,hp2,hp3⟩ := dyMem hn hx hy hp
    have hpn : p ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have hiw : k*p ≤ W := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpn
    have htw : (t+1)*W ≤ N := (Nat.mul_le_mul_right W ht).trans hbw
    have hmc := mark_spec (fun q => a q - m) hp1 hiw hi
    change 1 ≤ b p + (i:ℤ)*p ∧ b p + (i:ℤ)*p ≤ W ∧
      (p:ℤ) ∣ b p + (i:ℤ)*p - (a p - m) at hmc
    let z := m + (b p + (i:ℤ)*p)
    have h0 : 0 ≤ m := by unfold m; positivity
    have hz : m < z ∧ z ≤ ((↑((t+1)*W)) : ℤ) := by
      rw [add_mul,one_mul]
      push_cast
      unfold z m at *
      omega
    have hd : (p:ℤ) ∣ z - a p := by
      rw [show z - a p = b p + (i:ℤ)*p - (a p - m) by unfold z; ring]
      exact hmc.2.2
    have hmem : z ∈ S :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,p,hp1,hp2,hp3,hd⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hmem,hz⟩,by unfold z; ring⟩
  exact ⟨A,b,(Nat.mul_le_mul_left _ card_image_le).trans hclip,hh,hs⟩

/- Fix an integer d first. Then n=floor(N^α) lies between k^d and (k+1)^d for
k=floor(N^(α/d)). -/
private lemma weights {α ε : ℝ} (ha : 1/2 ≤ α) (ha' : α < 1) (he : 0 < ε) :
    ∃ d : ℕ, 20 ≤ d ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ δ*d = α ∧
      α+2*δ ≤ 1 ∧ 14*δ ≤ ε := by
  have ha0 : 0 < α := by linarith
  obtain ⟨d,hd⟩ := exists_nat_gt (max 20 (max (2*α/(1-α)) (14*α/ε)))
  rw [max_lt_iff,max_lt_iff] at hd
  have hd0 : (0:ℝ) < d := by linarith [hd.1]
  have h1 := (div_lt_iff₀ (by linarith : 0 < 1-α)).mp hd.2.1
  have h2 := (div_lt_iff₀ he).mp hd.2.2
  refine ⟨d,by exact_mod_cast hd.1.le,α/d,by positivity,?_,div_mul_cancel₀ _ hd0.ne',?_,?_⟩
  · rw [div_le_iff₀ hd0]
    linarith [hd.1]
  · have heq : α/d ≤ (1-α)/2 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith
  · have heq : α/d ≤ ε/14 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith

private lemma size_floor {x α δ ε : ℝ} {d n k m : ℕ} (hx : 2 ≤ x)
    (hd0 : d ≠ 0) (hd : δ*d = α) (hda : α+2*δ ≤ 1) (hde : 14*δ ≤ ε)
    (hk : 4 ≤ k) (hk1 : (k:ℝ) ≤ x^δ) (hk2 : x^δ < k+1)
    (hn1 : (n:ℝ) ≤ x^α) (hn2 : x^α < n+1) (hm : (m:ℝ) < x^(1-ε)) :
    k^d ≤ n ∧ n < (k+1)^d ∧ 2*(n:ℝ)*k ≤ x ∧ 4*(k:ℝ)^13*m ≤ x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hdx : (x^δ)^d = x^α := by rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le,hd]
  have hu : ((k:ℝ)^d) ≤ x^α := by rw [← hdx]; gcongr
  have ht : ((k^d:ℕ):ℝ) < n+1 := by push_cast; exact hu.trans_lt hn2
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.le_of_lt_succ (by exact_mod_cast ht)
  · have hz : x^α < ((k:ℝ)+1)^d := by
      rw [← hdx]; exact pow_lt_pow_left₀ hk2 (by positivity) hd0
    exact_mod_cast hn1.trans_lt hz
  · calc
      2*(n:ℝ)*k ≤ x^δ*x^α*x^δ := by gcongr; linarith
      _ = x^(δ+α+δ) := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1
        (show δ+α+δ ≤ 1 by linarith)).trans (Real.rpow_one x).le
  · calc
      4*(k:ℝ)^13*m ≤ x^δ*(x^δ)^13*x^(1-ε) := by gcongr; linarith
      _ = x^(δ+δ*13+(1-ε)) := by
        rw [Real.rpow_add hx0,Real.rpow_add hx0,Real.rpow_mul hx0.le δ 13]
        norm_num
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1
        (show δ+δ*13+(1-ε) ≤ 1 by linarith)).trans (Real.rpow_one x).le

private lemma energy {α β : Type} [DecidableEq β] (P : Finset α) (A : Finset β) (f : α → β)
    (hf : ∀ p ∈ P, f p ∈ A) : P.card^2 ≤ A.card * (((P ×ˢ P).filter (fun x => f x.1 = f x.2))).card := by
  classical
  have hm : Set.MapsTo (fun x : α × α => f x.1) (↑(((P ×ˢ P).filter (fun x => f x.1 = f x.2)))) (↑A) :=
    fun x hx => hf _ (mem_product.mp (mem_filter.mp hx).1).1
  have hs : (((P ×ˢ P).filter (fun x => f x.1 = f x.2))).card = ∑ a ∈ A, ((P.filter (fun p => f p = a)).card)^2 := by
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl ?_
    intro a ha
    rw [sq,← card_product,← filter_product]
    congr 1
    ext x
    simp only [mem_filter,mem_product]
    grind
  have he : P.card = ∑ a ∈ A, (P.filter (fun p => f p = a)).card :=
    card_eq_sum_card_fiberwise (show Set.MapsTo f (↑P) (↑A) from fun p hp => hf p hp)
  rw [he,hs]
  simpa only [Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun a => (P.filter (fun p => f p = a)).card))

/- Four slices, after Katz and Tao, Bounds on arithmetic projections, and
applications to the Kakeya conjecture (1999), section 4. In their notation
the endpoints are at 0 and 6. Thus the other two projections, divided
by 2 and by 3 respectively, are at 3 and 4. -/
private lemma slices (P : Finset ℕ) (A : Finset ℤ) (b : ℕ → ℤ)
    (h0 : ∀ p ∈ P, b p ∈ A)
    (h3 : ∀ p ∈ P, b p + 3*p ∈ A)
    (h4 : ∀ p ∈ P, b p + 4*p ∈ A)
    (h6 : ∀ p ∈ P, b p + 6*p ∈ A) :
    P.card^4 ≤ A.card^7 := by
  let V := ((P ×ˢ P).filter (fun x => b x.1 = b x.2))
  let g := fun v : ℕ × ℕ => (b v.1 + 4*(v.1:ℤ),b v.2 + 6*(v.2:ℤ))
  let T := ((V ×ˢ V).filter (fun x => g x.1 = g x.2))
  have hv : P.card^2 ≤ A.card*V.card := energy P A b h0
  have ht : V.card^2 ≤ (A×ˢA).card*T.card := by
    apply energy V (A ×ˢ A) g
    intro v h
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_product.mpr ⟨h4 _ hp,h6 _ hq⟩
  let code := fun x : (ℕ × ℕ) × ℕ × ℕ =>
    (b x.1.1 + 3*(x.1.1:ℤ), b x.1.2 + 3*(x.1.2:ℤ), b x.2.1 + 6*(x.2.1:ℤ))
  have hi : T.card ≤ (A ×ˢ A ×ˢ A).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨⟨p,q⟩,r,s⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨hr,_⟩ := mem_product.mp (mem_filter.mp hy).1
      exact mem_product.mpr ⟨h3 _ hp,mem_product.mpr ⟨h3 _ hq,h6 _ hr⟩⟩
    · rintro ⟨⟨p,q⟩,r,s⟩ h ⟨⟨p',q'⟩,r',s'⟩ h' he
      simp only [Finset.mem_coe,T,V,g,mem_filter,mem_product,Prod.mk.injEq,code] at h h' he
      obtain ⟨⟨⟨_,hpq⟩,⟨_,hrs⟩⟩,hp,hq⟩ := h
      obtain ⟨⟨⟨_,hpq'⟩,⟨_,hrs'⟩⟩,hp',hq'⟩ := h'
      obtain ⟨e1,e2,e3⟩ := he
      have hs : s = s' := by omega
      subst s'
      have hr : r = r' := by omega
      subst r'
      have hu : p = p' := by omega
      have hw : q = q' := by omega
      rw [hu,hw]
  simp only [card_product] at ht hi
  calc
    _ = (P.card^2)^2 := by ring
    _ ≤ (A.card*V.card)^2 := Nat.pow_le_pow_left hv 2
    _ = A.card^2 * V.card^2 := mul_pow _ _ 2
    _ ≤ A.card^2 * ((A.card*A.card) * (A.card * (A.card * A.card))) :=
      Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hi))
    _ = _ := by ring

private lemma fourBlock {N n B : ℕ} {X : ℝ} (a : ℕ → ℤ) (hn : 2 < n)
    (hx : (n:ℝ) ≤ X) (hy : X < (n:ℝ)+1) (hb : 0 < B) (hbw : B*(2*n*7) ≤ N) :
    (B:ℝ)^7 * (((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card:ℝ)^4 ≤ (Green43.sievedCard N a X (2*X):ℝ)^7 := by
  obtain ⟨A,b,h,_,hs⟩ := project a hn hx hy hb hbw
  have hkt := slices ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)) A b
    (fun p hp => by simpa using hs p hp 0 (by decide))
    (fun p hp => by simpa using hs p hp 3 (by decide))
    (fun p hp => by simpa using hs p hp 4 (by decide))
    (fun p hp => by simpa using hs p hp 6 (by decide))
  have hg := Nat.pow_le_pow_left h 7
  rw [mul_pow] at hg
  exact_mod_cast (Nat.mul_le_mul_left (B^7) hkt).trans hg

/- Four projections at a time give the loss 3α/7, improving the pair estimate for α above
7/11. -/
private lemma fourRange {α ε : ℝ} (ha : 1/2 ≤ α) (ha' : α < 1) (he : 3*α < 7*ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    (N:ℝ)^(1-ε) ≤ Green43.sievedCard N a ((N:ℝ)^α) (2*(N:ℝ)^α) := by
  let d := min ((1-α)/3) ((7*ε-3*α)/12)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hda : d ≤ (1-α)/3 := min_le_left _ _
  have hde : d ≤ (7*ε-3*α)/12 := min_le_right _ _
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventuallyDy ha ha' hd (by linarith),
    ht.eventually (eventually_ge_atTop 28)] with N hN hD a
  obtain ⟨hN,_,hn,hP⟩ := hN
  have h1 : 1 ≤ (N:ℝ) := by linarith
  have h0 : 0 < (N:ℝ) := by linarith
  let x := (N:ℝ)
  let n := ⌊x^α⌋₊
  let b := 1-α-d
  have hb : 0 ≤ b := by unfold b; linarith
  let B := ⌈x^b⌉₊
  have hu : x^b ≤ (B:ℝ) := Nat.le_ceil _
  have hv : 1 ≤ x^b := Real.one_le_rpow h1 hb
  have hbp : 0 < B := by exact_mod_cast (by linarith : (0:ℝ) < B)
  have hnr : (n:ℝ) ≤ x^α := Nat.floor_le (by positivity)
  have hw : (B:ℝ) * (2*n*7) ≤ x := by
    have hh : (B:ℝ) ≤ 2*x^b := by
      have hm := Nat.ceil_lt_add_one (show 0 ≤ x^b by positivity)
      change (B:ℝ) < x^b+1 at hm
      linarith
    calc
      _ ≤ 2*x^b * (2*x^α*7) := by gcongr
      _ = 28*x^b*x^α := by ring
      _ ≤ x^d*x^b*x^α := by gcongr
      _ = x^(d+b+α) := by rw [← Real.rpow_add h0,← Real.rpow_add h0]
      _ = x := by rw [show d+b+α = 1 by unfold b;ring,Real.rpow_one]
  have hblock := fourBlock a hn hnr (Nat.lt_floor_add_one _) hbp
    (by unfold x at hw; exact_mod_cast hw : B*(2*n*7) ≤ N)
  have hx0 : 0 < x := h0
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ (0:ℕ))).mp
  calc
    (x^(1-ε))^7 = x^((1-ε)*7) := by rw [Real.rpow_mul hx0.le];norm_num
    _ ≤ x^(b*7 + (α-d)*4) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold b;linarith)
    _ = (x^b)^7*(x^(α-d))^4 := by
      rw [Real.rpow_add hx0,Real.rpow_mul hx0.le,Real.rpow_mul hx0.le (α-d)]
      norm_num
    _ ≤ (B:ℝ)^7 * (((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card:ℝ)^4 := by gcongr
    _ ≤ _ := hblock

/- A label consists of an index, a modulus, a residue and a value. There are at most k³
times the support size labels, and deleting deficient labels costs at most k⁷ times
that size. -/
private lemma pruneTable {P : Finset ℕ} {A : Finset ℤ} {k : ℕ} {b : ℕ → ℤ}
    (h : ∀ p ∈ P, ∀ i < k, b p + (i:ℤ)*p ∈ A) :
    ∃ T ⊆ P, P.card ≤ T.card + k^7 * A.card ∧
      ∀ p ∈ T, ∀ i < k, ∀ m < k, k^4 ≤ (((T.filter (fun y => (b p + (i:ℤ)*p) = (b y + (i:ℤ)*y)))).filter
        (fun q => q % (m+1) = p % (m+1))).card := by
  obtain ⟨T,htu,he,hf⟩ := peel (k^4) P (range k ×ˢ range k ×ˢ range k ×ˢ A)
    (fun q u => u.2.2.2 = (b q + (u.1:ℤ)*q) ∧ q % (u.2.1+1) = u.2.2.1)
  simp only [card_product,card_range] at he
  rw [show k^4*(k*(k*(k*A.card))) = k^7*A.card by ring] at he
  refine ⟨T,htu,he,?_⟩
  intro p hp i hi m hm
  rw [filter_filter]
  have hs : p % (m+1) < k := (Nat.mod_lt p (by omega : 0 < m+1)).trans_le hm
  exact hf (i,m,p%(m+1),(b p + (i:ℤ)*p))
    (by simp only [mem_product,mem_range]; exact ⟨hi,hm,hs,h p (htu hp) i hi⟩) p hp ⟨rfl,rfl⟩

private lemma pointStep {b : ℕ → ℤ} {i j p q : ℕ} (h : (b p + (i:ℤ)*p) = (b q + (i:ℤ)*q)) :
    (b q + (j:ℤ)*q) - (b p + (j:ℤ)*p) = ((i:ℤ) - j) * ((p:ℤ) - q) := by
  linear_combination -h

private lemma congruent {b : ℕ → ℤ} {P : Finset ℕ} {i j p m : ℕ} (hne : i ≠ j) :
    ((P.filter (fun y => b p + (i:ℤ)*p = b y + (i:ℤ)*y)).filter (fun q => q % (m+1) = p % (m+1))).card ≤ ((P.image (fun x : ℕ => b x + (j:ℤ)*x)).filter
      (fun w => ((i:ℤ)-j)*((m:ℤ)+1) ∣ w - (b p + (j:ℤ)*p))).card := by
  apply card_le_card_of_injOn (fun x : ℕ => b x + (j:ℤ)*x)
  · intro q hq
    obtain ⟨hm,hres⟩ := mem_filter.mp hq
    obtain ⟨hh,he⟩ := mem_filter.mp hm
    have hd := Nat.modEq_iff_dvd.mp (show Nat.ModEq (m+1) q p from hres)
    push_cast at hd
    refine mem_filter.mpr ⟨mem_image_of_mem _ hh,?_⟩
    rw [pointStep he]
    exact mul_dvd_mul (dvd_refl _) hd
  · intro q hq r hr he
    have hqr := (mem_filter.mp (mem_filter.mp hq).1).2.symm.trans (mem_filter.mp (mem_filter.mp hr).1).2
    have h := pointStep (j:=j) hqr
    dsimp only at he
    rw [he,sub_self,eq_comm,mul_eq_zero] at h
    omega

private lemma capHeavy {n : ℕ} (P : Finset ℕ) (hP : P.card ≤ n)
    (b : ℕ → ℤ) (j : ℕ) :
    ((P.filter (fun p => Nat.sqrt n <
        (P.filter (fun y => b p + (j:ℤ)*p = b y + (j:ℤ)*y)).card)).image (fun x : ℕ => b x + (j:ℤ)*x)).card^2 ≤ n := by
  let B := (P.filter (fun p => Nat.sqrt n <
        (P.filter (fun y => b p + (j:ℤ)*p = b y + (j:ℤ)*y)).card)).image (fun x : ℕ => b x + (j:ℤ)*x)
  have hs : B.card * (Nat.sqrt n+1) ≤ n := by
    calc
      _ = ∑ _w ∈ B, (Nat.sqrt n + 1) := by simp
      _ ≤ ∑ w ∈ B, (P.filter (fun p => (b p + (j:ℤ)*p) = w)).card := by
        apply sum_le_sum
        intro w hw
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
        have hg := (mem_filter.mp hp).2
        have he : (P.filter fun q => (b q + (j:ℤ)*q) = (b p + (j:ℤ)*p)) = (P.filter (fun y => (b p + (j:ℤ)*p) = (b y + (j:ℤ)*y))) := by
          ext q; simp only [mem_filter]; exact and_congr_right fun _ => eq_comm
        rw [he]
        exact hg
      _ ≤ n := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact (card_filter_le _ _).trans hP
  have hb : B.card ≤ Nat.sqrt n := by
    by_contra! h
    have hh := (Nat.mul_le_mul_right _ h).trans hs
    have ht := Nat.sqrt_lt.mp (show Nat.sqrt n < Nat.sqrt n + 1 by omega)
    exact ht.not_ge hh
  rw [sq]
  exact Nat.le_sqrt.mp hb

private lemma dyCap (n : ℕ) : ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)).card ≤ n := by
  have hs : ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)) ⊆ Ioc n (2*n) := by
    intro p hp
    rw [mem_filter,mem_range] at hp
    exact mem_Ioc.mpr ⟨hp.2.1,by omega⟩
  exact (card_le_card hs).trans (by rw [Nat.card_Ioc];omega)

private lemma heavySz {n k t v a : ℕ} (hk : 4 ≤ k)
    (ha : k^12*a ≤ n) (ht : v ≤ t+k^7*a) (hh : n ≤ k^4*v) :
    n ≤ k^5*t := by
  have hb : 2*k^4*(k^7*a) ≤ n := by
    have hj : 2*k^11 ≤ k^12 := by
      have hm : 2 ≤ k := by omega
      rw [show k^12 = k*k^11 by ring]
      exact Nat.mul_le_mul_right _ hm
    rw [show 2*k^4*(k^7*a)=2*k^11*a by ring]
    exact (Nat.mul_le_mul_right _ hj).trans ha
  have hc := hh.trans (Nat.mul_le_mul_left _ ht)
  have he : 2*(k^4*t) ≤ k^5*t := by
    rw [show k^5*t=k*(k^4*t) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  linarith

/- At one index many steps share values with more than sqrt n steps. Delete deficient
labels within that subfamily and project onto the common index. -/
private lemma packed {n k j : ℕ} {Q : Finset ℕ} (hQ : Q.card ≤ n) {b : ℕ → ℤ} {A : Finset ℤ}
    (hk : 4 ≤ k) (hj : j < k) (ha : k^12*A.card ≤ n)
    (hh : ∀ p ∈ Q, 1 ≤ b p ∧ b p ≤ p)
    (hs : ∀ p ∈ Q, ∀ i < k, b p + (i:ℤ)*p ∈ A)
    (he : n ≤ k^4*(Q.filter (fun p => Nat.sqrt n < (Q.filter (fun y => b p + (j:ℤ)*p = b y + (j:ℤ)*y)).card)).card) :
    ∃ (B : Finset ℤ) (F : ℤ → Finset ℕ), B ⊆ A ∧
      n ≤ k^5*(B.biUnion F).card ∧ B.card^2 ≤ n ∧
      (∀ z ∈ B, ∀ i < k, i ≠ j → ∀ m < k,
        k^4 ≤ (B.filter (fun w => ((i:ℤ)-j)*((m:ℤ)+1) ∣ w-z)).card) ∧
      (↑B : Set ℤ).PairwiseDisjoint F ∧
      (∀ z ∈ B, Nat.sqrt n < (F z).card) ∧
      (∀ z ∈ B, ∀ p ∈ F z, p ∈ Q ∧ 1 ≤ z-(j:ℤ)*p ∧ z-(j:ℤ)*p ≤ p ∧
        ∀ i < k, z + ((i:ℤ)-j)*p ∈ A) := by
  let H := (Q.filter (fun p => Nat.sqrt n < (Q.filter (fun y => b p + (j:ℤ)*p = b y + (j:ℤ)*y)).card))
  have hsub : H ⊆ Q := filter_subset _ _
  obtain ⟨P,hp,ht,hf⟩ := pruneTable
    (show ∀ p ∈ H, ∀ i < k, b p + (i:ℤ)*p ∈ A from fun p h => hs p (hsub h))
  let B := P.image (fun x : ℕ => b x + (j:ℤ)*x)
  have hm : B ⊆ A := by
    intro z hz
    obtain ⟨p,hhp,rfl⟩ := mem_image.mp hz
    exact hs p (hsub (hp hhp)) j hj
  have hu := capHeavy Q hQ b j
  have hB : B.card^2 ≤ n := (Nat.pow_le_pow_left (card_le_card
    (image_mono (f:=fun x : ℕ => b x + (j:ℤ)*x) hp)) 2).trans hu
  let F := fun z : ℤ => Q.filter (fun q => z = b q + (j:ℤ)*q)
  have hs' : P ⊆ B.biUnion F := by
    intro p hpp
    exact mem_biUnion.mpr ⟨b p + (j:ℤ)*p, mem_image_of_mem _ hpp,
      mem_filter.mpr ⟨hsub (hp hpp),rfl⟩⟩
  refine ⟨B,F,hm,(heavySz hk ha ht he).trans (Nat.mul_le_mul_left _ (card_le_card hs')),
    hB,?_,?_,?_,?_⟩
  · intro z hz i hi hij m hmi
    obtain ⟨p,hpp,rfl⟩ := mem_image.mp hz
    exact le_trans (hf p hpp i hi m hmi) (congruent (b:=b) (P:=P) (p:=p) (m:=m) hij)
  · intro z _ w _ hne
    exact disjoint_left.mpr fun p hpz hpw =>
      hne ((mem_filter.mp hpz).2.trans (mem_filter.mp hpw).2.symm)
  · intro z hz
    obtain ⟨p,hpp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (hp hpp)).2
  · intro z _ p hpp
    obtain ⟨hpq,rfl⟩ := mem_filter.mp hpp
    refine ⟨hpq,?_,?_,?_⟩
    · simpa using (hh p hpq).1
    · simpa using (hh p hpq).2
    · intro i hi
      rw [show b p + (j:ℤ)*p + ((i:ℤ)-j)*p = b p + (i:ℤ)*p by ring]
      exact hs p hpq i hi

private lemma diffuseSz {n k v t a e g : ℕ} (hk : 4 ≤ k)
    (hv : n ≤ (k+1)*v) (ha : k^12*a ≤ n) (he : k^4*e ≤ k*n)
    (hg : v ≤ g + e) (ht : g ≤ t + k^7*a) :
    n ≤ k^2*t ∧ k^2*(v-t) ≤ n := by
  have h₁ : k^3*e ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [show k*(k^3*e) = k^4*e by ring]
    exact he
  have h₂ : k^3*(k^7*a) ≤ n := by
    rw [show k^3*(k^7*a) = k^10*a by ring]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < k)
      (by decide : 10 ≤ 12))).trans ha
  have h₃ : k^3*(v-t) ≤ 2*n := by
    apply le_trans (Nat.mul_le_mul_left (k^3) (by omega : v-t ≤ e+k^7*a))
    rw [mul_add];omega
  have h₄ : 2*k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k^2) hk]
  have h₅ : 4*(k+1) ≤ k^3 := by nlinarith
  have h₆ := (Nat.mul_le_mul_right (v-t) h₅).trans h₃
  have h₇ := (Nat.mul_le_mul_right (v-t) h₄).trans h₃
  have h₈ := hv.trans (Nat.mul_le_mul_left _ (by omega : v ≤ t + (v-t)))
  have h₉ := Nat.mul_le_mul_right t (by nlinarith : 2*(k+1) ≤ k^2)
  constructor <;> linarith

/- If each index has few steps in oversized fibers, remove all of them and then delete
deficient labels. This leaves almost every step with both bounds. -/
private lemma diffuse {n k : ℕ} {Q : Finset ℕ} {b : ℕ → ℤ} {A : Finset ℤ} (hk : 4 ≤ k)
    (hv : n ≤ (k+1)*Q.card) (ha : k^12*A.card ≤ n)
    (hs : ∀ p ∈ Q, ∀ i < k, b p + (i:ℤ)*p ∈ A)
    (he : ∀ i < k, k^4*(Q.filter (fun p => Nat.sqrt n < (Q.filter (fun y => b p + (i:ℤ)*p = b y + (i:ℤ)*y)).card)).card < n) :
    ∃ P ⊆ Q, n ≤ k^2*P.card ∧ k^2*(Q.card-P.card) ≤ n ∧
      ∀ p ∈ P, ∀ i < k, (∀ m < k,
        k^4 ≤ ((P.filter (fun y => b p + (i:ℤ)*p = b y + (i:ℤ)*y)).filter (fun q => q % (m+1) = p % (m+1))).card) ∧
        (P.filter (fun y => b p + (i:ℤ)*p = b y + (i:ℤ)*y)).card ≤ Nat.sqrt n := by
  let H := fun i : ℕ => (Q.filter (fun p => Nat.sqrt n < (Q.filter (fun y => b p + (i:ℤ)*p = b y + (i:ℤ)*y)).card))
  let E := (range k).biUnion H
  have hb : k^4*E.card ≤ k*n := by
    calc
      _ ≤ k^4*(∑ i ∈ range k, (H i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range k, k^4*(H i).card := by rw [mul_sum]
      _ ≤ ∑ _i ∈ range k, n := sum_le_sum (fun i hi => (he i (mem_range.mp hi)).le)
      _ = k*n := by simp
  let G := Q \ E
  have hG : G ⊆ Q := sdiff_subset
  obtain ⟨P,hp,ht,hf⟩ := pruneTable
    (show ∀ p ∈ G, ∀ i < k, b p + (i:ℤ)*p ∈ A from fun p h => hs p (hG h))
  have hm := diffuseSz hk hv ha hb (show Q.card ≤ G.card + E.card from
    card_le_card_sdiff_add_card) ht
  refine ⟨P,hp.trans hG,hm.1,hm.2,?_⟩
  intro p h i hi
  refine ⟨hf p h i hi,?_⟩
  have hsub : (P.filter (fun y => (b p + (i:ℤ)*p) = (b y + (i:ℤ)*y))) ⊆ (Q.filter (fun y => (b p + (i:ℤ)*p) = (b y + (i:ℤ)*y))) :=
    filter_subset_filter _ (hp.trans hG)
  apply (card_le_card hsub).trans
  by_contra! hm'
  have hx : p ∈ H i := mem_filter.mpr ⟨hG (hp h),hm'⟩
  exact (mem_sdiff.mp (hp h)).2 (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hx⟩)

/-- Concentrated case. At index j every center in B supports more than
sqrt n distinct prime steps. The centers themselves occupy large groups
in each indicated congruence class that they meet. Bound the total number
of steps in these disjoint families. -/
def H1 : Prop :=
  ∀ d : ℕ, 20 ≤ d → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k^d ≤ n → n < (k+1)^d →
    ∀ A B : Finset ℤ, k^12*A.card ≤ n → B ⊆ A → B.card^2 ≤ n →
    ∀ j < k, (∀ z ∈ B, ∀ i < k, i ≠ j → ∀ m < k,
      k^4 ≤ (B.filter (fun w => ((i:ℤ)-j)*((m:ℤ)+1) ∣ w-z)).card) →
    ∀ F : ℤ → Finset ℕ, (↑B : Set ℤ).PairwiseDisjoint F →
    (∀ z ∈ B, Nat.sqrt n < (F z).card) →
    (∀ z ∈ B, ∀ p ∈ F z, Nat.Prime p ∧ n < p ∧ p ≤ 2*n ∧
      1 ≤ z-(j:ℤ)*p ∧ z-(j:ℤ)*p ≤ p ∧ ∀ i < k, z + ((i:ℤ)-j)*p ∈ A) →
    k^5*(B.biUnion F).card < n

/-- Diffuse case. Nearly all primes are present, and no projection
fiber has more than sqrt n lines. Find a single light fiber after
sorting steps in one row by their residues modulo one small integer. -/
def H2 : Prop :=
  ∀ d : ℕ, 20 ≤ d → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k^d ≤ n → n < (k+1)^d →
    let Q := (range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p)
    ∀ P ⊆ Q, n ≤ k^2*P.card → k^2*(Q.card-P.card) ≤ n →
    ∀ (A : Finset ℤ) (b : ℕ → ℤ), k^12*A.card ≤ n → P.card^4 ≤ A.card^7 →
    (∀ p ∈ P, 1 ≤ b p ∧ b p ≤ p) →
    (∀ p ∈ P, ∀ i < k, b p + (i:ℤ)*p ∈ A ∧
      (P.filter (fun q => b p + (i:ℤ)*p = b q + (i:ℤ)*q)).card ≤ Nat.sqrt n) →
    ∃ p ∈ P, ∃ i < k, ∃ m < k,
      ((P.filter (fun q => b p + (i:ℤ)*p = b q + (i:ℤ)*q)).filter
        (fun q => q % (m+1) = p % (m+1))).card < k^4

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_general_exponent_R2.H2 := by
  intro h₁ h₂ α ha ha' ε he
  by_cases he₁ : 2*α-1 < ε
  · exact endpoint ha ha' he₁
  by_cases he₂ : 3*α < 7*ε
  · exact fourRange ha ha' he₂
  obtain ⟨d,hd,δ,hδ,hδ',hda,hb,hc⟩ := weights ha ha' he
  have ht : Tendsto (fun N : ℕ => ⌊(N:ℝ)^δ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventuallyDy ha ha' hδ hδ',ht.eventually (eventually_ge_atTop 7),
    ht.eventually (h₁ d hd),ht.eventually (h₂ d hd)] with N hN hk hconc hdiff a
  obtain ⟨hN,_,hn,hcount⟩ := hN
  let x := (N:ℝ)
  let n := ⌊x^α⌋₊
  let k := ⌊x^δ⌋₊
  change 7 ≤ k at hk
  change 2 < n at hn
  have hk1 : (k:ℝ) ≤ x^δ := Nat.floor_le (by positivity)
  have hk2 : x^δ < k+1 := Nat.lt_floor_add_one _
  have hn1 : (n:ℝ) ≤ x^α := Nat.floor_le (by positivity)
  have hn2 : x^α < n+1 := Nat.lt_floor_add_one _
  by_contra! hbad
  change (Green43.sievedCard N a (x^α) (2*x^α):ℝ) < x^(1-ε) at hbad
  obtain ⟨hl,hr,hw,hm⟩ := size_floor hN (by omega : d ≠ 0) hda hb hc
    (by omega : 4 ≤ k) hk1 hk2 hn1 hn2 hbad
  let Q := ((range (2*n+1)).filter (fun p => n < p ∧ Nat.Prime p))
  have hv : n ≤ (k+1)*Q.card := by
    have hx : 0 < x := by unfold x; linarith
    have hl' : (n:ℝ) ≤ ((k:ℝ)+1)*(Q.card:ℝ) := by
      calc
        _ ≤ x^α := hn1
        _ = x^δ*x^(α-δ) := by rw [← Real.rpow_add hx,add_sub_cancel]
        _ ≤ _ := by gcongr
    exact_mod_cast hl'
  obtain ⟨hB,hW,hfit⟩ := fit (B:=N/(2*n*k)) (by omega : 0 < n)
    (by omega : 0 < k) rfl (by exact_mod_cast hw) (by exact_mod_cast hm)
  obtain ⟨A,b,hba,hb',hs⟩ := project a hn hn1 hn2 hB hW
  have ha' := hfit _ hba
  by_cases h : ∃ j < k, n ≤ k^4*(Q.filter (fun p => Nat.sqrt n < (Q.filter (fun y => b p + (j:ℤ)*p = b y + (j:ℤ)*y)).card)).card
  · obtain ⟨j,hj,hlarge⟩ := h
    obtain ⟨B,F,hBA,hsize,hsmall,hmod,hdis,hrich,hcover⟩ :=
      packed (dyCap n) (by omega : 4 ≤ k) hj ha' hb' hs hlarge
    apply (hconc n hl hr A B ha' hBA hsmall j hj hmod F hdis hrich _).not_ge hsize
    intro z hz p hp
    obtain ⟨hpQ,hrest⟩ := hcover z hz p hp
    obtain ⟨ht',hp1,hp2⟩ := mem_filter.mp hpQ
    exact ⟨hp2,hp1,Nat.le_of_lt_succ (mem_range.mp ht'),hrest⟩
  · push Not at h
    obtain ⟨P,hp,hlp,hmiss,hfull⟩ := diffuse (by omega : 4 ≤ k) hv ha' hs h
    have hkt := slices P A b
      (fun p hpp => by simpa using hs p (hp hpp) 0 (by omega))
      (fun p hpp => by simpa using hs p (hp hpp) 3 (by omega))
      (fun p hpp => by simpa using hs p (hp hpp) 4 (by omega))
      (fun p hpp => by simpa using hs p (hp hpp) 6 (by omega))
    obtain ⟨p,hpp,i,hi,m,hmm,hlow⟩ := hdiff n hl hr P hp hlp hmiss A b ha' hkt
      (fun p hpp => hb' p (hp hpp))
      (fun p hpp i hi => ⟨hs p (hp hpp) i hi,(hfull p hpp i hi).2⟩)
    exact hlow.not_ge ((hfull p hpp i hi).1 m hmm)

end OMA.R_Green43_green_43_variants_general_exponent_R2_H2_R2
