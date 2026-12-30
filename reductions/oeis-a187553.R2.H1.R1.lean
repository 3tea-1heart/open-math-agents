import OMAReductions.R_oeis_a187553_R2

-- Reduction oeis-a187553.R2.H1.R1 of step oeis-a187553.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a187553_R2_H1_R1

open OMA.S_oeis_a187553 Finset

/-!
For the first 22 possible missing sums we give prime certificates.
For each larger sum n, choose the decimal length k nearest to 2n/57.
It suffices to control two averages over all primes below 10^k.

Pair the positive and negative frequencies modulo 120t²+1, where
t = floor(sqrt(k))+1. There is no aliasing since a k-digit number has
digit-square sum at most 81k. The second moment pays for the quadratic
loss in the first t cosine modes. Their contribution offsets the entire
upper-frequency error, leaving the positive zero mode. This proves the
required implication without needing information on either endpoint.
-/

-- The parent reduction by @dchaplinsky supplies square_band. These 22 rows are new.
-- https://github.com/lefttosolve2/open-math-agents/blob/44475ecb8bc0f27612288ec347ffdbc3e519445e/reductions/oeis-a187553.R2.lean
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma boundary : ∀ n : ℕ, 4097 ≤ n → n < 4119 →
    ∃ p : ℕ, p.Prime ∧ digitSquareSum p = n := by
  apply OMA.R_oeis_a187553_R2.square_band 4097 4119
    [(3627714501053749412020827894509987675825862640733566981783183166988371209,241,3),
     (3902877856756712321876555298026757168987243947350984493144781139176585,231,7),
     (44041146417033424058717653860759652254171170579528567239788846958753914099,244,11),
     (3316172631875313633932052273625871556702255237063791089918512123434019,230,5),
     (25786543674847378777936290341369195409258167850792888178716584632109149,233,3),
     (72656980082306989024387450015902387764342381347352791673492474533029691425,245,13),
     (103797621000355712338146259727191166345651647844857329289632149021764971,235,5),
     (1550054969557372809525937161411279949416996817525183223757150647080029,229,5),
     (632210712363629093703945169721790839533642891287456634114506000476309,228,3),
     (11799071541348713244854867801579411206766156219888892684871653083721543105,242,11),
     (793474016363259932733607727322881088302259544664350157307154375283351,228,3),
     (575493743474105344902259200419117530354235800017762359677578354585199597691,248,3),
     (27713122554979160006213765293432683130593786323503068893464602092928881,234,3),
     (5725930230299059820085033833235241136332909004351987325080364330605546673,241,5),
     (12552457395348999963131598374477124070545925500556950838097555462424913185,242,7),
     (1363074257055699773541856831394047762274511539943153304345891152097574671,239,3),
     (364550042335210788368964158056358817570955846695675506916224988158182572625,247,3),
     (2044482591022188215834161102628009108706477510005320776531372656577585543,240,5),
     (2990300359499675195422624867941572631536005768253696797257238594873701,230,13),
     (42523479160776028451746222464296540465270255504439655974561999947317263813,244,5),
     (188663400653824449990105311895101635623943517383063790641695061358412461,236,3),
     (4819133341664972393264144189360577433463111024588350546325762008088681623,241,3)]
  decide +kernel

private lemma cosine_zero (B : ℕ) (d : ℤ)
    (hd : d ≠ 0) (hb : |d| < (2*B+1 : ℕ)) :
    let N : ℕ := 2*B+1
    let x : ℝ := 2 * Real.pi * d / N
    1 + 2 * (∑ j ∈ range B, Real.cos (((j:ℝ)+1)*x)) = 0 := by
  intro N x
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  have hper : (N:ℝ) * x = d * (2*Real.pi) := by
    dsimp [x]
    field_simp
  let z := Complex.exp ((x:ℂ)*Complex.I)
  have hz : z ^ N = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul, ← mul_assoc]
    have h : (N:ℂ) * (x:ℂ) = d * (2 * Real.pi : ℂ) := by exact_mod_cast hper
    rw [h, mul_assoc]
    exact Complex.exp_int_mul_two_pi_mul_I d
  have hne : z ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    rw [← mul_assoc] at hm
    have hh := mul_right_cancel₀ Complex.I_ne_zero hm
    have hm' : x = (m:ℝ) * (2*Real.pi) := by exact_mod_cast hh
    rw [hm', ← mul_assoc] at hper
    have hmul := mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) hper
    have hd' : (N:ℤ)*m = d := by exact_mod_cast hmul
    have hm0 : m ≠ 0 := by intro e; simp [e] at hd'; omega
    have h1 : (1:ℤ) ≤ |m| := by have := abs_pos.mpr hm0; omega
    change |d| < (N:ℤ) at hb
    rw [← hd', abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hb
    exact (not_le_of_gt hb) (le_mul_of_one_le_right (Int.natCast_nonneg _) h1)
  have hsum : (∑ j ∈ range N, z ^ j) = 0 := by
    rw [geom_sum_eq hne, hz, sub_self, zero_div]
  let f : ℕ → ℝ := fun j => Real.cos (((j:ℝ)-B)*x)
  have hs : ∑ j ∈ range N, f j = 0 := by
    have h := congrArg (fun w : ℂ => (w * Complex.exp (-((B:ℂ)*x*Complex.I))).re) hsum
    rw [Finset.sum_mul, Complex.re_sum, zero_mul, Complex.zero_re] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    dsimp only [f,z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  have first : ∑ j ∈ range B, f j = ∑ j ∈ range B, Real.cos (((j:ℝ)+1)*x) := by
    rw [← sum_range_reflect f B]
    refine sum_congr rfl ?_
    intro j hj
    have hj' : j < B := mem_range.mp hj
    have hh : ((B - 1 - j:ℕ):ℝ) - B = -((j:ℝ)+1) := by
      rw [Nat.cast_sub (by omega : j ≤ B-1), Nat.cast_sub (by omega : 1 ≤ B)]
      push_cast
      ring
    dsimp only [f]
    rw [hh, neg_mul, Real.cos_neg]
  have last : (∑ j ∈ range B, f (B+(j+1))) = ∑ j ∈ range B, Real.cos (((j:ℝ)+1)*x) := by
    refine sum_congr rfl ?_
    intro j _
    simp [f]
  have mid : f (B+0) = 1 := by simp [f]
  rw [show N = B+(B+1) by dsimp [N];omega, sum_range_add, first, sum_range_succ', mid, last] at hs
  linarith

private lemma window (t : ℕ) (ht : 12 ≤ t) :
    (∑ j ∈ range t, ((j:ℝ)+1)^2) ≤ 2 / 5 * (t:ℝ)^3 := by
  have h (m : ℕ) : 6 * (∑ j ∈ range m, ((j:ℝ)+1)^2) =
      (m:ℝ)*(m+1)*(2*m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ];push_cast
      linear_combination ih
  have h12 : 12 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1 : ((t:ℝ)+1)*(2*t+1) ≤ 12/5 * (t:ℝ)^2 := by nlinarith
  linarith [h t, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) t)]

private lemma shifted_mass (P : Finset ℕ) (k n : ℕ) (hk : 144 ≤ k)
    (near : 57*k ≤ 2*n+28) (near' : 2*n ≤ 57*k+28)
    (hv : (∑ p ∈ P, (2*(digitSquareSum p:ℝ)-57*k)^2) ≤ 3200*k*(P.card:ℝ)) :
    (∑ p ∈ P, ((digitSquareSum p:ℝ)-n)^2) ≤ 900*k*(P.card:ℝ) := by
  have h1 : 57*(k:ℝ) ≤ 2*n+28 := by exact_mod_cast near
  have h2 : 2*(n:ℝ) ≤ 57*k+28 := by exact_mod_cast near'
  have h3 : (57*(k:ℝ)-2*n)^2 ≤ 28^2 := by nlinarith
  have h4 : (144:ℝ) ≤ k := by exact_mod_cast hk
  have h (x : ℝ) : (x-n)^2 ≤ 11/40*(2*x-57*k)^2+20*k := by
    nlinarith [sq_nonneg ((2*x-57*k)-10*(57*k-2*n))]
  calc
    _ ≤ ∑ p ∈ P, (11/40*(2*(digitSquareSum p:ℝ)-57*k)^2+20*k) :=
      sum_le_sum fun p _ => h _
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
      linarith

private lemma low (P : Finset ℕ) (k n t N : ℕ) (ht : 12 ≤ t)
    (htk : k ≤ t^2) (hN : 120*t^2 ≤ N)
    (hv : (∑ p ∈ P, ((digitSquareSum p:ℝ)-n)^2) ≤ 900*k*(P.card:ℝ)) :
    (t:ℝ)*P.card/2 ≤ ∑ j ∈ range t, ∑ p ∈ P,
      Real.cos (((j:ℝ)+1)*(2*Real.pi*((digitSquareSum p:ℝ)-n)/N)) := by
  have hn : 120*(t:ℝ)^2 ≤ N := by exact_mod_cast hN
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have hk' : (k:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast htk
  have hn' : (0:ℝ) < N := by nlinarith
  have hp : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h (j x : ℝ) :
      1 - (20/(N:ℝ)^2)*j^2*x^2 ≤ Real.cos (j*(2*Real.pi*x/N)) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ j^2*x^2 by positivity)]
  calc
    _ ≤ ∑ j ∈ range t, ∑ p ∈ P,
        (1 - (20/(N:ℝ)^2)*((j:ℝ)+1)^2*((digitSquareSum p:ℝ)-n)^2) := by
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have htP : 0 ≤ (P.card:ℝ) := Nat.cast_nonneg _
      have hq : (∑ p ∈ P, ((digitSquareSum p:ℝ)-n)^2) ≤ 900*(t:ℝ)^2*P.card :=
        hv.trans (by gcongr)
      have hl : (20/(N:ℝ)^2)*(2/5*(t:ℝ)^3)*(900*(t:ℝ)^2*P.card) ≤ (t:ℝ)*P.card/2 := by
        have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 120*(t:ℝ)^2 by positivity) hn 2
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right he htP]
      have hw := window t ht
      have hh : (20/(N:ℝ)^2)*(∑ j ∈ range t, ((j:ℝ)+1)^2)*
          (∑ p ∈ P, ((digitSquareSum p:ℝ)-n)^2) ≤ (t:ℝ)*P.card/2 := by
        exact le_trans (by gcongr) hl
      linarith
    _ ≤ _ := sum_le_sum fun j _ => sum_le_sum fun p _ => h _ _

private lemma mode (P : Finset ℕ) (n j N : ℕ) :
    -‖∑ p ∈ P, Complex.exp (Complex.ofReal (((j:ℝ)+1)*(2*Real.pi*(digitSquareSum p:ℝ)/N)) *
      Complex.I)‖ ≤ ∑ p ∈ P, Real.cos (((j:ℝ)+1)*(2*Real.pi*((digitSquareSum p:ℝ)-n)/N)) := by
  let z := ∑ p ∈ P, Complex.exp (Complex.ofReal (((j:ℝ)+1)*(2*Real.pi*(digitSquareSum p:ℝ)/N)) *
    Complex.I)
  let c := Complex.exp (Complex.ofReal (-(((j:ℝ)+1)*(2*Real.pi*n/N))) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h := (abs_le.mp (Complex.abs_re_le_norm (z*c))).1
  rw [norm_mul, hc, mul_one] at h
  refine le_trans h (le_of_eq ?_)
  dsimp only [z,c]
  rw [Finset.sum_mul, Complex.re_sum]
  apply sum_congr rfl
  intro p _
  rw [← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

private lemma decimal (k p : ℕ) (hp : p < 10^k) : digitSquareSum p ≤ 81*k := by
  induction k generalizing p with
  | zero =>
    have h : p = 0 := by simp at hp; omega
    simp [h, digitSquareSum]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos p with e|e
    · simp [e,digitSquareSum]
    rw [pow_succ] at hp
    have h := ih (p/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hp)
    have h9 : p % 10 ≤ 9 := by omega
    have hs : (p % 10)^2 ≤ 81 := Nat.pow_le_pow_left h9 2
    unfold digitSquareSum at *
    rw [Nat.digits_eq_cons_digits_div (by decide : 2 ≤ 10) (by omega : p ≠ 0)]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A second moment about the digit mean 57k/2, averaged over primes. -/
def H1 : Prop := ∀ k : ℕ, 145 ≤ k →
  let P := (range (10^k)).filter Nat.Prime
  (∑ p ∈ P, (2*(digitSquareSum p:ℝ)-57*k)^2) ≤ 3200*k*(P.card:ℝ)

/-- Integrated cancellation on the upper frequencies of one odd grid.
No pointwise estimates or phases depending on the desired sum are needed. -/
def H2 : Prop := ∀ k : ℕ, 145 ≤ k →
  let P := (range (10^k)).filter Nat.Prime
  let t : ℕ := k.sqrt+1
  let B : ℕ := 60*t^2
  let N : ℕ := 2*B+1
  (∑ j ∈ range (B-t), ‖∑ p ∈ P, Complex.exp
    (Complex.ofReal ((((t+j:ℕ):ℝ)+1)*(2*Real.pi*(digitSquareSum p:ℝ)/N)) * Complex.I)‖)
    ≤ (t:ℝ)*P.card/2

-- The zero frequency contributes a strictly positive term, so a
-- nonnegative sum of the paired positive frequencies suffices.
lemma center (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 4119 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ digitSquareSum p = n := by
  let k := (2*n+28)/57
  have hk : 145 ≤ k := by dsimp [k]; omega
  have left : 57*k ≤ 2*n+28 := by dsimp [k]; omega
  have right : 2*n ≤ 57*k+28 := by dsimp [k]; omega
  let P := (range (10^k)).filter Nat.Prime
  let t := k.sqrt+1
  let B := 60*t^2
  let N := 2*B+1
  have htk : k ≤ t^2 := le_of_lt (Nat.lt_succ_sqrt' k)
  have ht : 12 ≤ t := by nlinarith
  have htB : t ≤ B := by dsimp [B]; nlinarith
  have hN : 120*t^2 ≤ N := by dsimp [N,B]; omega
  let F := fun j : ℕ => ∑ p ∈ P,
    Real.cos (((j:ℝ)+1)*(2*Real.pi*((digitSquareSum p:ℝ)-n)/N))
  have hlo : (t:ℝ)*P.card/2 ≤ ∑ j ∈ range t, F j :=
    low P k n t N ht htk hN (shifted_mass P k n (by omega) left right (h₁ k hk))
  have hhi : -((t:ℝ)*P.card/2) ≤ ∑ j ∈ range (B-t), F (t+j) := by
    refine le_trans (neg_le_neg (h₂ k hk)) ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_le_sum fun j _ => mode P n (t+j) N
  have hpos : 0 ≤ ∑ j ∈ range B, F j := by
    have h := sum_range_add F t (B-t)
    rw [Nat.add_sub_of_le htB] at h
    rw [h]
    linarith only [hlo,hhi]
  have hP : (0:ℝ) < P.card := by
    have h2 : 2 < 10^k := lt_of_lt_of_le (show 2 < 10^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hm : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr h2,Nat.prime_two⟩
    exact_mod_cast card_pos.mpr ⟨2,hm⟩
  by_contra he
  have hzero : (∑ p ∈ P, (1+2*∑ j ∈ range B,
      Real.cos (((j:ℝ)+1)*(2*Real.pi*((digitSquareSum p:ℝ)-n)/N)))) = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpk, hprime⟩ := mem_filter.mp hp
    have hbound := decimal k p (mem_range.mp hpk)
    have hne : digitSquareSum p ≠ n := fun e => he ⟨p,hprime,e⟩
    have hd : (digitSquareSum p:ℤ)-n ≠ 0 := by omega
    have hb : |(digitSquareSum p:ℤ)-n| < (N:ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hs := cosine_zero B ((digitSquareSum p:ℤ)-n) hd hb
    dsimp only at hs
    push_cast at hs
    simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hs
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    Finset.sum_comm] at hzero
  change (P.card:ℝ) + 2*(∑ j ∈ range B, F j) = 0 at hzero
  linarith only [hzero,hP,hpos]

theorem main : H1 → H2 → OMA.R_oeis_a187553_R2.H1 := by
  intro h₁ h₂ a ha _ _
  by_cases h : a+1 < 4119
  · exact boundary (a+1) (by omega) h
  · exact center h₁ h₂ (a+1) (by omega)

end OMA.R_oeis_a187553_R2_H1_R1
