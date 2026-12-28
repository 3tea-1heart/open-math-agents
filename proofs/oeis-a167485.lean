import OMAStatements.S_oeis_a167485

-- Credit: @JohannesDav

namespace A167485Research
def Attains (pool : Finset ℕ) (n : ℕ) : Prop :=
  ∃ picked ⊆ pool, ∑ p ∈ picked, p = n

lemma append_fresh {pool : Finset ℕ} {p n : ℕ} (hp : p ∉ pool)
    (h : Attains pool n) : Attains (insert p pool) (n+p) := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨insert p s, Finset.insert_subset_insert _ hs, by
    rw [Finset.sum_insert (hp <| hs ·), he, Nat.add_comm]⟩

lemma extend_interval {pool : Finset ℕ} {lo hi p : ℕ} (hlo : lo ≤ hi)
    (hr : ∀ n, lo ≤ n → n ≤ hi → Attains pool n) (hp : p ∉ pool)
    (hgap : lo+p ≤ hi+1) : ∀ n, lo ≤ n → n ≤ hi+p → Attains (insert p pool) n := by
  intro n hn htop
  by_cases small : n ≤ hi
  · obtain ⟨s, hs, he⟩ := hr n hn small
    exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
  · simpa only [(by omega : n-p+p = n)] using
      append_fresh hp (hr (n-p) (by omega) (by omega))

open Nat Finset Real

def dyadPrimes (n : ℕ) : Finset ℕ := (Ioc n (2*n)).filter Nat.Prime

private lemma cb_band (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) *
      (2*n)^(dyadPrimes n).card := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have h1 : ∏ p ∈ S, f p = ∏ p ∈ range (2*n+1), f p := by
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  rw [← n.prod_pow_factorization_centralBinom, ← h1,
    ← Finset.prod_filter_mul_prod_filter_not S (· ≤ n)]
  apply Nat.mul_le_mul
  · let T := S.filter (· ≤ n)
    change ∏ p ∈ T, f p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      rw [Finset.prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
      calc
        _ ≤ (Icc 1 (Nat.sqrt (2*n))).card := Finset.card_le_card fun p hp => by
          obtain ⟨h,h'⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.one_lt.le,h'⟩
        _ = _ := by simp
    · let B := (T.filter fun p => ¬ p ≤ Nat.sqrt (2*n))
      have hB : ∏ p ∈ B, f p = ∏ p ∈ B.filter (· ≤ 2*n/3), f p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset ..)
        intro p hp hnot
        have hl : ¬ p ≤ 2*n/3 := fun h => hnot (mem_filter.mpr ⟨hp,h⟩)
        have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
        have h3 : 2*n < 3*p := by omega
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp' h3]
      change ∏ p ∈ B, f p ≤ _
      rw [hB]
      refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      apply le_trans (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p))
      · apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          obtain ⟨hp,hle⟩ := mem_filter.mp hp
          obtain ⟨h,_⟩ := mem_filter.mp hp
          obtain ⟨h,_⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp h).2⟩
        · intro p hp _
          exact (mem_filter.mp hp).2.one_lt.le
      · obtain ⟨hb,_⟩ := mem_filter.mp hp
        obtain ⟨ht,hgt⟩ := mem_filter.mp hb
        obtain ⟨hs,_⟩ := mem_filter.mp ht
        apply le_trans (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le ?_) (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hgt))
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by simpa using hr⟩,hpr⟩

private lemma exponent_room {k : ℕ} (hk : 24 ≤ k) :
    6 * (k + (k+1)*Nat.sqrt (2*(2^k))) ≤ 2^k := by
  let j := k/2
  have hj : 12 ≤ j := by dsimp [j]; omega
  have hr : ∀ a : ℕ, 12 ≤ a → 18*(2*a+2) ≤ 2^a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  have hsmall : 18*(k+1) ≤ 2^j := le_trans (by dsimp [j]; omega) (hr j hj)
  have hl : (2^j)^2 ≤ (2^k : ℕ) := by
    rw [← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hh : 2*(2^k) ≤ ((2:ℕ)*2^j)^2 := by
    rw [← pow_succ', ← pow_succ', ← pow_mul]
    exact pow_right_mono₀ (by decide) (by dsimp [j]; omega)
  have hs := Nat.sqrt_le' (2*2^k)
  have hs' : Nat.sqrt (2*2^k) ≤ 2*2^j := by nlinarith
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  calc
    6*(k+(k+1)*Nat.sqrt (2*2^k)) ≤ 6*(k+(k+1)*(2*2^j)) := by gcongr
    _ ≤ (18*(k+1))*(2^j) := by nlinarith [Nat.mul_le_mul_left (k+1) hp]
    _ ≤ (2^j)^2 := by rw [pow_two]; gcongr
    _ ≤ _ := hl

/-- Explicit lower bound on the number of primes between consecutive powers of two. -/
lemma dyad_prime_count {k : ℕ} (hk : 24 ≤ k) :
    2^k ≤ 2*(k+1)*(dyadPrimes (2^k)).card := by
  let n : ℕ := 2^k
  let c := (dyadPrimes n).card
  have hn : 4 ≤ n := by
    change 2^2 ≤ (2:ℕ)^k
    exact pow_right_mono₀ (by decide) (by omega)
  have hb := cb_band n (by omega)
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hh := hlow.trans_le (Nat.mul_le_mul_left n hb)
  have h2 : 2*n=2^(k+1) := by simp [n,pow_succ']
  change 4^n < n*((2*n)^Nat.sqrt (2*n) * 4^(2*n/3) * (2*n)^c) at hh
  rw [h2] at hh
  conv at hh =>
    lhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  conv at hh =>
    rhs
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
        show n=2^k by rfl,←pow_add]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have room := exponent_room hk
  change 6 * (k + (k+1)*Nat.sqrt (2*n)) ≤ n at room
  rw [← h2] at he
  change n ≤ 2*(k+1)*c
  nlinarith [Nat.div_mul_le_self (2*n) 3]

end A167485Research

namespace A167485Research
open Nat Finset

/-- A dyadic reserve of at least t=2^j primes, all in (3t,32jt]. -/
lemma reserve_prime_count {j : ℕ} (hj : 24 ≤ j) :
    ∃ S : Finset ℕ, 2^j ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ 3*2^j < p ∧ p ≤ 32*j*2^j := by
  let b := j.log2
  let m := 2^(j+b+4)
  refine ⟨dyadPrimes m, ?_, ?_⟩
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hpos : 0 < m := pow_pos (by decide) _
  have hbig := dyad_prime_count (k := j+b+4) (by omega)
  change m ≤ _*(dyadPrimes m).card at hbig
  have hupper : b ≤ j := Nat.log2_le_self _
  have hnext := Nat.lt_log2_self (n := j)
  change j < 2^(b+1) at hnext
  rw [pow_succ] at hnext
  have hn : 2*(j+b+4+1) ≤ 16*(2^b) := by omega
  have hden := Nat.mul_le_mul_right (2^j) hn
  exact Nat.le_of_mul_le_mul_left ((hden.trans hpow.ge).trans hbig) (by omega)
  intro p hp
  obtain ⟨hr,hpr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
  have hpow : m = 16*2^b*2^j := by simp [m,pow_add]; ring
  have hlow : 3 ≤ 16*2^b := by have := Nat.two_pow_pos b; omega
  have hu : 2^b ≤ j := Nat.log2_self_le (by omega)
  refine ⟨hpr,lt_of_le_of_lt ((Nat.mul_le_mul_right _ hlow).trans hpow.ge) ha, ?_⟩
  calc
    p ≤ 2*m := hb
    _ = 32*2^b*2^j := by rw [hpow]; ring
    _ ≤ _ := by gcongr

/-- Sum of the late primes in (4u,8u], at scale u=2^k. -/
lemma tail_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (k+3)*∑ p ∈ dyadPrimes (4*2^k), p := by
  let u := 2^k
  let A := dyadPrimes (4*u)
  have hu : 0 < u := pow_pos (by decide) _
  have h := dyad_prime_count (k := k+2) (by omega)
  have hpow : 2^(k+2) = 4*u := by simp [u,pow_add,Nat.mul_comm]
  rw [hpow] at h
  change 4*u ≤ 2*(k+3)*A.card at h
  have hsum : A.card*(4*u) ≤ ∑ p ∈ A, p := by
    rw [← Finset.sum_const_nat (m := 4*u) (s := A) (f := fun _ => 4*u) (by simp)]
    exact Finset.sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  change u^2 ≤ (k+3)*∑ p ∈ A, p
  calc
    u^2 ≤ (2*(k+3)*A.card)*u := by rw [pow_two]; gcongr; omega
    _ ≤ (k+3)*(A.card*(4*u)) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

open Finset

/-- Quantitative bridge for finite certificate scales: choose an integral dyadic
band above all base primes and below the square of their common lower bound. -/
lemma dyad_prime_mass {k : ℕ} (hk : 24 ≤ k) :
    (2^k)^2 ≤ (2*(k+1)) * ∑ p ∈ dyadPrimes (2^k), p := by
  let n : ℕ := 2^k
  let A := dyadPrimes n
  have h := dyad_prime_count hk
  have hs : A.card*n ≤ ∑ p ∈ A, p := by
    rw [← Finset.sum_const_nat (m := n) (s := A) (f := fun _ => n) (by simp)]
    exact Finset.sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  calc
    (2^k)^2 ≤ (2*(k+1)*A.card)*n := by rw [pow_two]; exact Nat.mul_le_mul_right n h
    _ = (2*(k+1))*(A.card*n) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hs


abbrev scaleT (j : ℕ) := 2^j
abbrev scaleU (j : ℕ) := scaleT j * scaleT j
abbrev scaleH (j : ℕ) := 2*j+1
abbrev scaleD (j : ℕ) := scaleT j / (8*scaleH j)
abbrev scaleBins (j : ℕ) := 16*scaleH j
abbrev scaleM (j : ℕ) := 512*scaleT j*scaleH j
abbrev scaleStart (j : ℕ) :=
  1 + 2*scaleU j*scaleM j + scaleT j*(32*j*scaleT j)

private lemma scale_growth {j : ℕ} (hj : 34 ≤ j) :
    32768*(scaleH j)^3 < scaleT j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    change _ < 2^(j+1)
    rw [pow_succ (2:ℕ) j]
    have hpoly : (scaleH (j+1))^3 ≤ 2*(scaleH j)^3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
      dsimp [scaleH]
      nlinarith only [Nat.zero_le a,Nat.zero_le (a^2),Nat.zero_le (a^3)]
    change 32768 * (scaleH j)^3 < 2^j at ih
    omega

private lemma scale_params {j : ℕ} (hj : 34 ≤ j) :
    1 ≤ scaleH j ∧ 16*scaleH j ≤ scaleT j ∧ 32*j < scaleT j := by
  have h := scale_growth hj
  have h1 : 1 ≤ scaleH j := by simp only [scaleH]; omega
  have hh : scaleH j ≤ (scaleH j)^3 := Nat.le_self_pow (by decide) _
  have h32 : 32*j ≤ 16*scaleH j := by dsimp [scaleH]; omega
  omega

lemma scaleD_pos {j : ℕ} (hj : 34 ≤ j) : 0 < scaleD j := by
  have ⟨h,h1,_⟩ := scale_params hj
  exact Nat.div_pos (by omega) (by positivity)

private lemma scaleD_sandwich {j : ℕ} (hj : 34 ≤ j) :
    scaleT j ≤ 16*scaleH j*scaleD j ∧ 8*scaleH j*scaleD j ≤ scaleT j := by
  let m := 8*scaleH j
  have hm : 0 < m := by dsimp [m,scaleH]; positivity
  have hD := scaleD_pos hj
  have hlow : scaleD j*m ≤ scaleT j := Nat.div_mul_le_self _ _
  have hrem : scaleT j % m < m := Nat.mod_lt _ hm
  have hdecomp : scaleT j%m + m*scaleD j = scaleT j := Nat.mod_add_div _ _
  have hMD : m ≤ m*scaleD j := Nat.le_mul_of_pos_right _ hD
  change (scaleT j ≤ 16*scaleH j*scaleD j) ∧ _
  dsimp [m] at hlow hrem hdecomp hMD
  constructor <;> nlinarith

lemma scale_bins_cover {j : ℕ} (hj : 34 ≤ j) : scaleT j ≤ scaleD j * scaleBins j := by
  simpa [scaleBins, Nat.mul_comm] using (scaleD_sandwich hj).1

lemma scale_band_enough {j : ℕ} (hj : 34 ≤ j) :
    scaleT j*scaleD j + scaleBins j*scaleM j < (dyadPrimes (scaleU j)).card := by
  let t := scaleT j
  let h := scaleH j
  let D := scaleD j
  let K := (dyadPrimes (scaleU j)).card
  have hp : 0 < t := Nat.two_pow_pos _
  have hh : 0 < h := (scale_params hj).1
  have hg : 32768*h^3 < t := scale_growth hj
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul, pow_add]
  have hK := dyad_prime_count (k := 2*j) (by omega)
  rw [← hU] at hK
  change t*t ≤ 2*h*K at hK
  have hD : 8*h*D ≤ t := (scaleD_sandwich hj).2
  change t*D + (16*h)*(512*t*h) < K
  by_contra! hn
  have hK' := Nat.mul_le_mul_left (2*h) hn
  have hD' := Nat.mul_le_mul_right t hD
  have hg' := Nat.mul_lt_mul_of_pos_right hg hp
  nlinarith only [hK,hK',hD',hg']

lemma scale_prime_range {j : ℕ} (hj : 34 ≤ j) : 32*j*scaleT j < scaleU j :=
  Nat.mul_lt_mul_of_pos_right (scale_params hj).2.2 (Nat.two_pow_pos _)

lemma scale_offsets {j d : ℕ} (hj : 34 ≤ j) (hd : scaleD j ≤ d) :
    8*scaleU j + d*(32*j*scaleT j) ≤ d*scaleM j := by
  let t := scaleT j
  let h := scaleH j
  have hD := (scaleD_sandwich hj).1
  have ht : t ≤ 16*h*d := hD.trans (Nat.mul_le_mul_left _ hd)
  have hg := Nat.mul_le_mul_right t ht
  have hjh : j ≤ h := by dsimp [h,scaleH]; omega
  have hjh' := Nat.mul_le_mul_right t (Nat.mul_le_mul_left d hjh)
  change 8*(t*t)+d*(32*j*t) ≤ d*(512*t*h)
  nlinarith only [hg,hjh',Nat.zero_le (d*t*h)]

lemma scaleStart_overlap {j : ℕ} (hj : 34 ≤ j) :
    scaleStart (j+1) ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  let t := scaleT j
  let h := scaleH j
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have hh : 2 ≤ h := by dsimp [h,scaleH]; omega
  have hh' : j+1 ≤ h := by dsimp [h,scaleH]; omega
  have ht' : scaleT (j+1) = 2*t := by simp [scaleT,t,pow_succ']
  have hh2 : scaleH (j+1) = h+2 := by dsimp [h,scaleH]; omega
  have hstart : scaleStart (j+1) ≤ 32768*t^3*h := by
    dsimp only [scaleStart,scaleM,scaleU]
    rw [ht',hh2]
    have a : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
    have b := Nat.mul_le_mul_left (t^2) hh'
    have c := Nat.mul_le_mul_right h a
    have d := Nat.mul_le_mul_left (t^3) (by omega : 2 ≤ h)
    have e : 1 ≤ t^3 := Nat.one_le_pow _ _ ht
    nlinarith only [a,b,c,d,e]
  have h2 : 2*h^2 ≤ h^3 := by rw [pow_succ h 2]; nlinarith [Nat.mul_le_mul_left (h^2) hh]
  have hg : 32768*h^3 < t := scale_growth hj
  have hhg : 32768*h*(h+2) ≤ t := by nlinarith [sq_nonneg (h:ℤ),Nat.mul_le_mul_left h hh]
  have hsm : (h+2)*scaleStart (j+1) ≤ (t*t)^2 := by
    have a := Nat.mul_le_mul_left (h+2) hstart
    have b := Nat.mul_le_mul_left (t^3) hhg
    nlinarith only [a,b]
  have hU : scaleU j = 2^(2*j) := by dsimp [scaleU,scaleT]; rw [two_mul,pow_add]
  have hm := tail_prime_mass (k := 2*j) (by omega)
  rw [← hU] at hm
  change (t*t)^2 ≤ (h+2)*_ at hm
  exact Nat.le_of_mul_le_mul_left (hsm.trans hm) (by omega)

lemma scaleStart_at_base : scaleStart 34 < 10^36 := by decide

/-- Locate the dyadic band for each integer above the finite bridge. -/
lemma exists_covering_scale {n : ℕ} (hn : scaleStart 34 ≤ n) :
    ∃ j : ℕ, 34 ≤ j ∧ scaleStart j ≤ n ∧
      n ≤ ∑ p ∈ dyadPrimes (4*scaleU j), p := by
  by_contra! h
  have retained : ∀ j ≥ 34, scaleStart j ≤ n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j hj ih => exact (scaleStart_overlap hj).trans (h j hj ih).le
  have hr := retained (n+34) (by omega)
  let j := n+34
  have hl : j ≤ scaleStart j := by
    have ht : 1 ≤ scaleT j := Nat.two_pow_pos _
    have h1 : j ≤ j*scaleT j := Nat.le_mul_of_pos_right _ ht
    have h2 : j*scaleT j ≤ scaleT j*(32*j*scaleT j) := by
      calc
        j*scaleT j ≤ 32*(j*scaleT j) := by omega
        _ = 32*j*scaleT j := by ring
        _ ≤ scaleT j*(32*j*scaleT j) := Nat.le_mul_of_pos_left _ ht
    exact h1.trans (h2.trans (Nat.le_add_left _ _))
  change n+34 ≤ scaleStart (n+34) at hl
  omega


/-- Bucket by position and residue; assign each non-minimum to the minimum of its bucket. -/
lemma frequent_gap {s : Finset ℕ} {u t D l M : ℕ} (ht : 0 < t) (hD : 0 < D)
    (hband : ∀ x ∈ s, u ≤ x ∧ x < u+t*t) (hwidth : t ≤ D*l)
    (hmany : t*D + l*M < s.card) :
    ∃ d A, D ≤ d ∧ d < t ∧ M ≤ A.card ∧ A ⊆ s ∧
      (A.image (· + d)) ⊆ s ∧ Disjoint A (A.image (· + d)) := by
  classical
  let key := fun x : ℕ => ((x-u)/t,x%D)
  let piv := fun k : ℕ × ℕ => sInf {x : ℕ | x ∈ s ∧ key x = k}
  have spec (x) (hx : x ∈ s) : piv (key x) ∈ s ∧ key (piv (key x)) = key x :=
    Nat.sInf_mem (s := {z : ℕ | z ∈ s ∧ key z = key x}) ⟨x,hx,rfl⟩
  have le_piv (x) (hx : x ∈ s) : piv (key x) ≤ x :=
    Nat.sInf_le (show x ∈ {z : ℕ | z ∈ s ∧ key z = key x} from ⟨hx,rfl⟩)
  let keys := (Finset.range t) ×ˢ (Finset.range D)
  let bases := (s.image key).image piv
  have hsub : s.image key ⊆ keys := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h1,h2⟩ := hband x hx
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ hD)⟩
  have bc : bases.card ≤ t*D := calc
    _ ≤ (s.image key).card := Finset.card_image_le
    _ ≤ keys.card := Finset.card_le_card hsub
    _ = _ := by simp [keys]
  have bs : bases ⊆ s := by
    intro x hx
    obtain ⟨_,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
    exact (spec v hv).1
  let rest := s \ bases
  have rc : l*M < rest.card := by
    have := Finset.card_sdiff_add_card_eq_card bs
    dsimp [rest]; omega
  let gap := fun x => x/D - piv (key x)/D
  have facts (x) (hx : x ∈ rest) :
      x = piv (key x) + D*gap x ∧ 0 < gap x ∧ D*gap x < t := by
    obtain ⟨hx,hout⟩ := Finset.mem_sdiff.mp hx
    let p := piv (key x)
    have hpk := spec x hx
    have hp := hband p hpk.1
    have hxb := hband x hx
    have hlt : p < x := lt_of_le_of_ne (le_piv x hx) (by
      intro e; apply hout; rw [← e]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem key hx))
    have heq : p%D = x%D := congrArg Prod.snd hpk.2
    have hbin : (p-u)/t = (x-u)/t := congrArg Prod.fst hpk.2
    have hdiv : p/D ≤ x/D := Nat.div_le_div_right hlt.le
    have hid : x = p + D*gap x := by
      change x = p + D*(x/D-p/D)
      rw [Nat.mul_sub]
      have e1 := Nat.mod_add_div x D
      have e2 := Nat.mod_add_div p D
      have e3 := Nat.mul_le_mul_left D hdiv
      omega
    have hb1 := Nat.mod_add_div (p-u) t
    have hb2 := Nat.mod_add_div (x-u) t
    rw [hbin] at hb1
    have hb3 := Nat.mod_lt (x-u) ht
    refine ⟨hid, ?_, by omega⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero, Nat.add_zero] at hid
    omega
  have maps (x) (hx : x ∈ rest) : gap x ∈ Finset.Icc 1 l := by
    have f := facts x hx
    have hl := lt_of_lt_of_le f.2.2 hwidth
    exact Finset.mem_Icc.mpr ⟨f.2.1,(Nat.lt_of_mul_lt_mul_left hl).le⟩
  obtain ⟨j,hj,hbig⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show (Finset.Icc 1 l).card*M < rest.card by simpa using rc)
  let S := rest.filter (fun x => gap x = j)
  have hS : M < S.card := hbig
  have props (x) (hx : x ∈ S) : x = piv (key x) + D*j ∧ D*j<t ∧ piv (key x) ∈ bases := by
    obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hx
    have f := facts x hr
    rw [hj] at f
    exact ⟨f.1,f.2.2,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem key (Finset.mem_sdiff.mp hr).1)⟩
  let A := S.image (fun x => piv (key x))
  have eqim : A.image (· + D*j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      rwa [← (props z hz).1]
    · intro hx
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hx,(props x hx).1.symm⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨D*j,A, Nat.le_mul_of_pos_right _ (Finset.mem_Icc.mp hj).1, (props z hz).2.1, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_image_le (f := (· + D*j)) (s := A); rw [eqim] at this; omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact bs (props z hz).2.2
  · rw [eqim]; exact fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  · rw [eqim]; apply Finset.disjoint_left.mpr
    intro x hx hsx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsx).1).2 (props z hz).2.2


private def subsetResidues (d : ℕ) (S : Finset ℕ) : Finset (ZMod d) :=
  S.powerset.image fun (T : Finset ℕ) => ∑ p ∈ T, (p : ZMod d)

private lemma mem_subsetResidues {d : ℕ} {S : Finset ℕ} {x : ZMod d} :
    x ∈ subsetResidues d S ↔ ∃ T ⊆ S, ∑ p ∈ T, (p : ZMod d) = x := by
  simp [subsetResidues]

private lemma subsetResidues_mono (d : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    subsetResidues d S ⊆ subsetResidues d T := by
  intro x hx
  obtain ⟨U,hU,rfl⟩ := mem_subsetResidues.mp hx
  exact mem_subsetResidues.mpr ⟨U,hU.trans h,rfl⟩

private lemma translate_mem {d p : ℕ} {S : Finset ℕ} (hp : p ∉ S) {x : ZMod d}
    (hx : x ∈ subsetResidues d S) : x+p ∈ subsetResidues d (insert p S) := by
  obtain ⟨T,hT,rfl⟩ := mem_subsetResidues.mp hx
  refine mem_subsetResidues.mpr ⟨insert p T, Finset.insert_subset_insert _ hT, ?_⟩
  rw [Finset.sum_insert (fun h => hp (hT h)), add_comm]

private lemma grow_residues {d p : ℕ} [NeZero d] {S : Finset ℕ}
    (hp : p ∉ S) (hunit : p.Coprime d) (hne : subsetResidues d S ≠ Finset.univ) :
    subsetResidues d S ⊂ subsetResidues d (insert p S) := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨subsetResidues_mono d (Finset.subset_insert _ _), ?_⟩
  intro heq
  apply hne
  apply Finset.eq_univ_of_forall
  intro x
  have hall (n : ℕ) : (n : ZMod d) * p ∈ subsetResidues d S := by
    induction n with
    | zero => exact mem_subsetResidues.mpr ⟨∅,Finset.empty_subset _,by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, heq]
      exact translate_mem hp ih
  let u := ZMod.unitOfCoprime p hunit
  have hh := hall ((x * (↑u⁻¹ : ZMod d)).val)
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hunit] at hh
  change x * (↑u⁻¹ : ZMod d) * ↑u ∈ subsetResidues d S at hh
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hh

private lemma residue_lower_bound {d : ℕ} [NeZero d] (S : Finset ℕ)
    (hc : ∀ p ∈ S, p.Coprime d) :
    min d (S.card+1) ≤ (subsetResidues d S).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetResidues]
  | @insert p S hp ih =>
    obtain hcp := hc p (Finset.mem_insert_self _ _)
    obtain h := ih fun q hq => hc q (Finset.mem_insert_of_mem hq)
    rw [Finset.card_insert_of_notMem hp]
    by_cases heq : subsetResidues d S = Finset.univ
    · have hg := Finset.card_le_card (subsetResidues_mono d (Finset.subset_insert p S))
      rw [heq,Finset.card_univ,ZMod.card] at hg
      omega
    · have hg := Finset.card_lt_card (grow_residues hp hcp heq)
      omega

/-- An attained integer representative of any residue, selected from the unused pool. -/
lemma representative_of_coprime {d : ℕ} (hd : 0 < d) (S : Finset ℕ)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ) :
    ∃ T ⊆ S, (∑ p ∈ T, p) ≡ n [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  have hg := residue_lower_bound S hc
  have heq : subsetResidues d S = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    simpa [ZMod.card,min_eq_left hn] using hg
  have hm : (n : ZMod d) ∈ subsetResidues d S := heq ▸ Finset.mem_univ _
  obtain ⟨T,hT,ht⟩ := mem_subsetResidues.mp hm
  exact ⟨T,hT,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ht)⟩

/-- A full progression in one pool and representatives from a disjoint pool
fill all the intermediate values once there is room for the correction sum. -/
lemma interval_of_progression_coprime {d B M : ℕ} (hd : 0 < d)
    (P S : Finset ℕ) (hdis : Disjoint P S) (hc : ∀ p ∈ S, p.Coprime d)
    (hcard : d ≤ S.card+1)
    (hprog : ∀ j ≤ M, ∃ U ⊆ P, ∑ p ∈ U, p = B + d*j)
    (n : ℕ) (hlo : B + (∑ p ∈ S, p) ≤ n) (hhi : n ≤ B+d*M) :
    ∃ W ⊆ P ∪ S, ∑ p ∈ W, p = n := by
  obtain ⟨T,hT,hmod⟩ := representative_of_coprime hd S hc hcard (n-B)
  have hsum : (∑ p ∈ T, p) ≤ ∑ p ∈ S, p := Finset.sum_le_sum_of_subset hT
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hmul : d*j ≤ d*M := by omega
  have hle := Nat.le_of_mul_le_mul_left hmul hd
  obtain ⟨U,hU,hu⟩ := hprog j hle
  refine ⟨U ∪ T, Finset.union_subset_union hU hT, ?_⟩
  rw [Finset.sum_union (hdis.mono hU hT),hu]
  omega

/-- Take one element from each disjoint pair at distance d. Switching any j
pairs to their right endpoints realizes the corresponding progression term. -/
lemma fixed_pairs_progression (A : Finset ℕ) (d : ℕ)
    (hpair : Disjoint A (A.image (·+d))) (j : ℕ) (hj : j ≤ A.card) :
    ∃ U ⊆ A ∪ A.image (·+d), (∑ p ∈ U, p) = (∑ p ∈ A, p) + d*j := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hj
  have hsub : T.image (·+d) ⊆ A.image (·+d) := Finset.image_subset_image hT
  refine ⟨(A \ T) ∪ T.image (·+d), Finset.union_subset_union Finset.sdiff_subset hsub, ?_⟩
  rw [Finset.sum_union (hpair.mono Finset.sdiff_subset hsub), Finset.sum_image]
  · have hs : (∑ p ∈ A \ T, p) + ∑ p ∈ T, p = ∑ p ∈ A, p := Finset.sum_sdiff hT
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← add_assoc, hs]
    change _ + j*d = _ + d*j
    rw [Nat.mul_comm j d]
  · intro a _ b _ h; exact Nat.add_right_cancel h

lemma interval_of_disjoint_pairs (A S : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hpairs : Disjoint A (A.image (·+d))) (hdis : Disjoint (A ∪ A.image (·+d)) S)
    (hc : ∀ p ∈ S, p.Coprime d) (hn : d ≤ S.card+1) (n : ℕ)
    (hlo : (∑ p ∈ A, p) + ∑ p ∈ S, p ≤ n)
    (hhi : n ≤ (∑ p ∈ A, p) + d*A.card) :
    ∃ W ⊆ (A ∪ A.image (·+d)) ∪ S, ∑ p ∈ W, p = n :=
  interval_of_progression_coprime hd _ _ hdis hc hn (fixed_pairs_progression A d hpairs) n hlo hhi

/-- Append any disjoint finite family whose members each fit the initial width. -/
lemma cover_union_small {P : Finset ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n)
    (T : Finset ℕ) (hd : Disjoint P T) (hgap : ∀ p ∈ T, lo+p ≤ hi+1) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ T, p → Attains (P ∪ T) n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hP
  | @insert p T hp ih =>
    have ih' := ih (hd.mono_right (Finset.subset_insert _ _))
      (fun q hq => hgap q (Finset.mem_insert_of_mem hq))
    have hpf : p ∉ P := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hp' : p ∉ P ∪ T := by simp [hp,hpf]
    have hnew := extend_interval (by omega : lo ≤ hi + ∑ q ∈ T, q) ih' hp'
      (by have := hgap p (Finset.mem_insert_self _ _); omega)
    simpa only [Finset.union_insert, Finset.sum_insert hp, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using hnew

private abbrev primeTail (old top : ℕ) := (Finset.Ioc old top).filter Nat.Prime

private lemma primeTail_mem {old top p : ℕ} :
    p ∈ primeTail old top ↔ old < p ∧ p ≤ top ∧ p.Prime := by
  simp [primeTail, and_assoc]

private lemma primeTail_succ {old top : ℕ} :
    primeTail old (top+1) = if old < top+1 ∧ (top+1).Prime
      then insert (top+1) (primeTail old top) else primeTail old top := by
  ext p
  split
  · rename_i h
    simp only [primeTail_mem,Finset.mem_insert]
    by_cases h' : p = top+1
    · subst p; simp [h.1,h.2]
    · constructor
      · rintro ⟨hp,hl,hp'⟩; exact Or.inr ⟨hp,by omega,hp'⟩
      · rintro (he | ⟨hp,hl,hp'⟩)
        · exact False.elim (h' he)
        · exact ⟨hp,by omega,hp'⟩
  · rename_i h
    simp only [primeTail_mem]
    constructor
    · rintro ⟨hp,hl,hp'⟩
      have hneq : p ≠ top+1 := by rintro rfl; exact h ⟨hp,hp'⟩
      exact ⟨hp,by omega,hp'⟩
    · rintro ⟨hp,hl,hp'⟩; exact ⟨hp,by omega,hp'⟩

/-- Append every prime through top, even when this exceeds the initial width.
Each appended prime pays for the next one, by Bertrand's postulate. -/
lemma tail_primes_cover {P : Finset ℕ} {old lo hi : ℕ} (hold : 0 < old)
    (hpool : ∀ p ∈ P, p ≤ old) (hle : lo ≤ hi)
    (hP : ∀ n, lo ≤ n → n ≤ hi → Attains P n) (hw : lo+2*old ≤ hi+1) (top : ℕ) :
    ∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ (Finset.Ioc old top).filter Nat.Prime, p →
      Attains (P ∪ (Finset.Ioc old top).filter Nat.Prime) n := by
  suffices aux : (∀ n, lo ≤ n → n ≤ hi + ∑ p ∈ primeTail old top, p →
      Attains (P ∪ primeTail old top) n) ∧
      (∀ q ∈ primeTail old top, lo+2*q ≤ hi + (∑ p ∈ primeTail old top, p) + 1) by
    exact aux.1
  induction top with
  | zero => simpa [primeTail] using hP
  | succ top ih =>
    rw [primeTail_succ]
    split
    · rename_i h
      have hf : top+1 ∉ primeTail old top := fun hm => by
        have := (primeTail_mem.mp hm).2.1; omega
      have hfP : top+1 ∉ P := fun hm => by have := hpool _ hm; omega
      have hgap : lo + (top+1) ≤ hi + (∑ p ∈ primeTail old top, p) + 1 := by
        by_cases hs : top+1 ≤ 2*old
        · omega
        obtain ⟨q, hqprime, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul
          (top/2) (by omega)
        have hm := primeTail_mem.mpr (show old < q ∧ q ≤ top ∧ q.Prime from
          ⟨by omega, by omega, hqprime⟩)
        have := ih.2 q hm; omega
      have hf' : top+1 ∉ P ∪ primeTail old top := by simp [hf,hfP]
      have hcov := extend_interval (by omega : lo ≤ hi + ∑ p ∈ primeTail old top, p) ih.1 hf' hgap
      rw [Finset.sum_insert hf, Finset.union_insert]
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcov
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · omega
        · have := ih.2 q hq; omega
    · exact ih

private lemma filter_prefix (xs : List ℕ) (c : ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ j, xs.take j = xs.filter (· < c) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨hall,ht⟩ := List.pairwise_cons.mp hs
    by_cases hx : x < c
    · obtain ⟨j,hj⟩ := ih ht
      exact ⟨j+1, by simp [hx,hj]⟩
    · refine ⟨0, ?_⟩
      have he : xs.filter (· < c) = [] := List.filter_eq_nil_iff.mpr
        fun z hz => by have := hall z hz; simp; omega
      simp [hx,he]

private lemma prime_mem_of_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ p ∈ s, p) : q ∈ s := by
  obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
  have he : q = p := ((Nat.dvd_prime (hs _ hp)).mp hqp).resolve_left hq.ne_one
  exact he ▸ hp

/-- The beginning of the sorted divisor list of a product of distinct primes
whose largest member is below the square of their common lower bound. -/
lemma prime_subset_prefix (s : Finset ℕ) (b : ℕ) (hb : 2 ≤ b)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ b ≤ p ∧ p < b*b) :
    ∃ j, ((((∏ p ∈ s, p).divisors.sort (· ≤ ·)).take j).sum) = 1 + ∑ p ∈ s, p := by
  let m := ∏ p ∈ s, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  have prime_mem {q : ℕ} (hq : q.Prime) (h : q ∣ m) := prime_mem_of_dvd (fun p hp => (hs p hp).1) hq h
  have hset : m.divisors.filter (· < b*b) = insert 1 s := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, hm.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd,hsmall⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨v,he⟩ := hqd
      have hqm : q ∣ m := dvd_trans ⟨v,he⟩ hd
      have hqs := prime_mem hq hqm
      by_cases hv : v = 1
      · exact Or.inr (by simpa [he,hv] using hqs)
      obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd hv
      have hvm : v ∣ m := dvd_trans (he ▸ dvd_mul_left v q) hd
      have hrs := prime_mem hr (dvd_trans hrv hvm)
      have hvpos : 0 < v := by
        by_contra! hn
        have : d = 0 := by simp [he,Nat.eq_zero_of_le_zero hn]
        simp [this, hm.ne'] at hd
      have hrv' := Nat.le_of_dvd hvpos hrv
      have hprod := Nat.mul_le_mul (hs q hqs).2.1 (le_trans (hs r hrs).2.1 hrv')
      omega
    · rintro (rfl | h)
      · exact ⟨one_dvd _, by nlinarith⟩
      · exact ⟨Finset.dvd_prod_of_mem id h,(hs _ h).2.2⟩
  obtain ⟨j,hj⟩ := filter_prefix (m.divisors.sort (· ≤ ·)) (b*b) (Finset.pairwise_sort _ _)
  refine ⟨j, ?_⟩
  change ((m.divisors.sort (· ≤ ·)).take j).sum = _
  rw [hj]
  have hmulti : ((m.divisors.sort (· ≤ ·)).filter (· < b*b) : Multiset ℕ) =
      (insert 1 s).val := by
    rw [← hset]
    change Multiset.filter (· < b*b) (↑(m.divisors.sort (· ≤ ·)) : Multiset ℕ) = _
    rw [Finset.sort_eq]; rfl
  have hsum := congrArg Multiset.sum hmulti
  have h1 : 1 ∉ s := fun h => (hs 1 h).1.not_dvd_one (dvd_refl _)
  simpa [h1, Multiset.sum_coe] using hsum


/-- Assemble one large-scale interval from the count estimates. The endpoints refer to
the divisor sum itself, including the initial divisor one. -/
lemma large_band_coverage {j t D l M : ℕ} (hj : 24 ≤ j) (ht : t = 2^j)
    (hD : 0 < D) (hl : t ≤ D*l)
    (hcount : t*D+l*M < (dyadPrimes (t*t)).card)
    (hwidth : 8*(t*t) + D*(32*j*t) ≤ D*M)
    (hreserve : 32*j*t < t*t) (htbig : 3 < t) (n : ℕ)
    (hnlo : 1+2*(t*t)*M+t*(32*j*t) ≤ n)
    (hnhi : n ≤ ∑ p ∈ dyadPrimes (4*(t*t)), p) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  classical
  let u := t*t
  have hu : 0 < u := Nat.mul_pos (by omega) (by omega)
  have prop {v p : ℕ} (hp : p ∈ dyadPrimes v) : p.Prime ∧ v < p ∧ p ≤ 2*v := by
    have h := mem_filter.mp hp
    exact ⟨h.2,mem_Ioc.mp h.1⟩
  obtain ⟨d, A0, hdD, hdt, hM, has, hbs, hdis⟩ := frequent_gap
    (s := dyadPrimes u) (u := u+1) (by omega : 0<t) hD
    (fun x hx => by obtain ⟨_, h1,h2⟩ := prop hx; dsimp [u] at *; omega) hl hcount
  obtain ⟨A,hA,ac⟩ := exists_subset_card_eq hM
  have hAA : A ⊆ dyadPrimes u := hA.trans has
  have hAB : A.image (·+d) ⊆ dyadPrimes u := (image_subset_image hA).trans hbs
  obtain ⟨S0,hSc,hSp⟩ := reserve_prime_count hj
  rw [← ht] at hSc hSp
  obtain ⟨S,hS,sc⟩ := exists_subset_card_eq (hdt.le.trans hSc)
  have ps {p} (hp : p ∈ S) := hSp p (hS hp)
  have hsdis : Disjoint (A ∪ A.image (·+d)) S := by
    apply disjoint_left.mpr
    intro x hx hy
    have hm := (union_subset hAA hAB) hx
    have hu' := (prop hm).2.1
    have hx' := (ps hy).2.2
    omega
  let P := (A ∪ A.image (·+d)) ∪ S
  let B := ∑ p ∈ A, p
  let R := ∑ p ∈ S, p
  have Rle : R ≤ d*(32*j*t) := by
    calc
      R ≤ S.card • (32*j*t) := Finset.sum_le_card_nsmul _ _ _ (fun p hp => (ps hp).2.2)
      _ = _ := by simp [sc]
  have Ble : B ≤ M*(2*u) := by
    calc
      B ≤ A.card • (2*u) := Finset.sum_le_card_nsmul _ _ _ (fun p hp => (prop (hAA hp)).2.2)
      _ = _ := by simp [ac]
  have hcop (p) (hp : p ∈ S) : p.Coprime d := by
    apply (ps hp).1.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := (ps hp).2.1; omega)
  have hbase : ∀ v, B+R ≤ v → v ≤ B+d*M → Attains P v := by
    intro v hlo hhi
    apply interval_of_disjoint_pairs A S d (by omega)
      (hdis.mono hA (image_subset_image hA)) hsdis hcop (by omega) v hlo
    simpa [ac] using hhi
  have hdwidth : R+8*u ≤ d*M := by
    have hm : 32*j*t ≤ M := by
      have hmult : D*(32*j*t) ≤ D*M := by omega
      exact Nat.le_of_mul_le_mul_left hmult hD
    have he1 := Nat.mul_le_mul_left (d-D) hm
    have he2 := Nat.sub_add_cancel hdD
    have e1 : (d-D)*(32*j*t) + D*(32*j*t) = d*(32*j*t) := by rw [← Nat.add_mul,he2]
    have e2 : (d-D)*M + D*M = d*M := by rw [← Nat.add_mul,he2]
    dsimp [u]; omega
  have pP {p} (hp : p ∈ P) : p.Prime ∧ 3*t < p ∧ p ≤ 2*u := by
    rcases mem_union.mp hp with h | h
    · obtain ⟨hp,hlo,hhi⟩ := prop ((union_subset hAA hAB) h)
      have hu' : 3*t ≤ u := Nat.mul_le_mul_right t htbig.le
      exact ⟨hp,by omega,hhi⟩
    · obtain ⟨hp,hlo,hhi⟩ := ps h
      exact ⟨hp,hlo,by dsimp [u]; omega⟩
  let T := dyadPrimes (4*u)
  have hPT : Disjoint P T := by
    apply disjoint_left.mpr; intro p hp ht'
    have := (pP hp).2.2; have := (prop ht').2.1; omega
  have hstart : B+R+1 ≤ n := by
    have := Nat.mul_le_mul_right (32*j*t) hdt.le
    rw [Nat.mul_comm M] at Ble
    dsimp [u] at Ble; omega
  obtain ⟨W,hW,hval⟩ := cover_union_small (by omega : B+R≤B+d*M) hbase T hPT
    (fun p hp => by have := (prop hp).2.2; omega)
    (n-1) (by omega) (by change n ≤ ∑ p ∈ T, p at hnhi; omega)
  have hW' : ∀ p ∈ W, p.Prime ∧ 3*t ≤ p ∧ p < (3*t)*(3*t) := by
    intro p hp
    have he : 8*u < (3*t)*(3*t) := by dsimp [u]; nlinarith
    rcases mem_union.mp (hW hp) with h | h
    · obtain ⟨hpp,hlo,hhi⟩ := pP h
      exact ⟨hpp,hlo.le,by omega⟩
    · obtain ⟨hpp,hlo,hhi⟩ := prop h
      have hut : 3*t ≤ u := Nat.mul_le_mul_right t htbig.le
      exact ⟨hpp,by omega,by omega⟩
  obtain ⟨k,hk⟩ := prime_subset_prefix W (3*t) (by omega) hW'
  exact ⟨_,Finset.prod_pos (fun p hp => (hW' p hp).1.pos), k, by rw [hk,hval]; omega⟩


lemma from_scale_start (n : ℕ) (hn : scaleStart 34 ≤ n) :
    ∃ m > 0, ∃ k, ((m.divisors.sort (· ≤ ·)).take k).sum = n := by
  obtain ⟨j,hj,hlo,hhi⟩ := exists_covering_scale hn
  have hb : 3 < scaleT j := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)
    change 3<2^j
    omega
  exact large_band_coverage (j := j) (by omega) rfl (scaleD_pos hj)
    (scale_bins_cover hj) (scale_band_enough hj) (scale_offsets hj le_rfl)
    (scale_prime_range hj) hb n hlo hhi


private lemma sorted_divs (m : ℕ) (hm : 0 < m) :
    (Nat.divisors m).sort (· ≤ ·) = (List.range (m+1)).filter (fun d => d ∣ m) := by
  apply List.SortedLT.eq_of_mem_iff
  · exact Finset.sortedLT_sort _
  · exact (List.pairwise_lt_range.filter _).sortedLT
  intro d
  simp only [Finset.mem_sort, Nat.mem_divisors, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h,_⟩
    exact ⟨by have := Nat.le_of_dvd hm h; omega, h⟩
  · rintro ⟨_,h⟩
    exact ⟨h,hm.ne'⟩

/-- Explicit divisor-prefix witnesses for all admissible targets below 88. -/
lemma small_prefix (n : ℕ) (hn : n < 88) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n := by
  have wit (m j : ℕ) (hm : 0 < m := by decide)
      (hj : (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n := by
        rw [sorted_divs _ (by decide)]; decide) :
      ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n :=
    ⟨m, hm, j, hj⟩
  interval_cases n
  · exact wit 1 0
  · exact wit 1 1
  · contradiction
  · exact wit 2 2
  · exact wit 3 2
  · contradiction
  · exact wit 5 2
  · exact wit 4 3
  · exact wit 7 2
  · exact wit 15 3
  · exact wit 12 4
  · exact wit 21 3
  · exact wit 6 4
  · exact wit 9 3
  · exact wit 13 2
  · exact wit 8 4
  · exact wit 12 5
  · exact wit 30 5
  · exact wit 10 4
  · exact wit 42 5
  · exact wit 19 2
  · exact wit 18 5
  · exact wit 20 5
  · exact wit 57 3
  · exact wit 14 4
  · exact wit 36 6
  · exact wit 46 3
  · exact wit 30 6
  · exact wit 12 6
  · exact wit 102 5
  · exact wit 29 2
  · exact wit 16 5
  · exact wit 21 4
  · exact wit 42 6
  · exact wit 62 3
  · exact wit 84 7
  · exact wit 22 4
  · exact wit 36 7
  · exact wit 37 2
  · exact wit 18 6
  · exact wit 27 4
  · exact wit 63 5
  · exact wit 20 6
  · exact wit 50 5
  · exact wit 43 2
  · exact wit 66 6
  · exact wit 52 5
  · exact wit 129 3
  · exact wit 33 4
  · exact wit 75 5
  · exact wit 40 7
  · exact wit 78 6
  · exact wit 48 8
  · exact wit 220 7
  · exact wit 34 4
  · exact wit 36 8
  · exact wit 28 6
  · exact wit 49 3
  · exact wit 60 9
  · exact wit 265 3
  · exact wit 24 8
  · exact wit 132 8
  · exact wit 61 2
  · exact wit 32 6
  · exact wit 56 7
  · exact wit 117 5
  · exact wit 54 7
  · exact wit 100 7
  · exact wit 67 2
  · exact wit 90 9
  · exact wit 84 9
  · exact wit 201 3
  · exact wit 30 8
  · exact wit 98 5
  · exact wit 70 7
  · exact wit 190 6
  · exact wit 48 9
  · exact wit 219 3
  · exact wit 45 6
  · exact wit 144 10
  · exact wit 57 4
  · exact wit 126 9
  · exact wit 108 9
  · exact wit 237 3
  · exact wit 44 6
  · exact wit 180 11
  · exact wit 120 11
  · exact wit 72 10


private def seedPick (pool : List ℕ) (n : ℕ) :=
  ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ pool) ∧ ∑ x ∈ s, x = n

private def pairTerms : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (p,g)::tail => p :: (p+2*g) :: pairTerms tail

private def pairBase (cert : List (ℕ × ℕ)) : ℕ := (cert.map Prod.fst).sum
private def pairWidth (cert : List (ℕ × ℕ)) : ℕ := (cert.map Prod.snd).sum

private def pairOK : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,g)::tail => decide (g ≤ pairWidth tail + 1) && pairOK tail

private lemma append_pick {l L : List ℕ} {p v : ℕ} (fresh : p ∉ l)
    (inc : ∀ x ∈ l, x ∈ L) (hp : p ∈ L) (h : seedPick l v) : seedPick L (p+v) := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨insert p s, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact inc _ (hs _ hx)
  · rw [Finset.sum_insert (fun hm => fresh (hs p hm)), he]

private lemma pair_sound (cert : List (ℕ × ℕ)) (hw : pairOK cert = true)
    (hd : (pairTerms cert).Nodup) :
    ∀ j ≤ pairWidth cert, seedPick (pairTerms cert) (pairBase cert + 2*j) := by
  induction cert with
  | nil =>
    intro j hj
    have hj' : j = 0 := by simpa [pairWidth] using hj
    exact ⟨∅, by simp, by simp [hj',pairBase]⟩
  | cons h tail ih =>
    obtain ⟨p,g⟩ := h
    simp only [pairTerms, List.nodup_cons] at hd
    simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    intro j hj
    have hlen : j ≤ g + pairWidth tail := hj
    have hin : ∀ x ∈ pairTerms tail, x ∈ pairTerms ((p,g)::tail) := by
      intro x hx; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    by_cases hsmall : j ≤ pairWidth tail
    · have h := append_pick (p:=p) (l:=pairTerms tail)
          (fun hx => hd.1 (List.mem_cons_of_mem _ hx)) hin (by simp [pairTerms])
          (ih hw.2 hd.2.2 j hsmall)
      simpa [pairBase, Nat.add_assoc] using h
    · have hs := ih hw.2 hd.2.2 (j-g) (by omega)
      have h := append_pick hd.2.1 hin (by simp [pairTerms]) hs
      have heq : p + 2*g + (pairBase tail + 2*(j-g)) =
          pairBase ((p,g)::tail) + 2*j := by
        change _ = (p + pairBase tail) + 2*j
        omega
      simpa only [heq] using h

def finitePrimeSeed (s cap lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ picked : Finset ℕ,
    (∀ p ∈ picked, s ≤ p ∧ p ≤ cap ∧ p.Prime) ∧ ∑ p ∈ picked, p = n

private lemma bridge_sound (cert : List (ℕ × ℕ)) (extra s cap : ℕ)
    (hw : pairOK cert = true) (hd : (extra :: pairTerms cert).Nodup)
    (hodd : extra % 2 = 1)
    (hp : ∀ p ∈ extra :: pairTerms cert, s ≤ p ∧ p ≤ cap ∧ p.Prime) :
    finitePrimeSeed s cap (pairBase cert+extra) (pairBase cert+2*pairWidth cert) := by
  intro n hlo hhi
  obtain ⟨hf, hd⟩ := List.nodup_cons.mp hd
  have hPick : seedPick (extra::pairTerms cert) n := by
    by_cases par : (n-pairBase cert)%2 = 0
    · let j := (n-pairBase cert)/2
      have hj : j ≤ pairWidth cert := by dsimp [j]; omega
      obtain ⟨g,hg,he⟩ := pair_sound cert hw hd j hj
      exact ⟨g,fun p h => List.mem_cons_of_mem _ (hg p h), by dsimp [j] at he; omega⟩
    · let j := (n-pairBase cert-extra)/2
      have hj : j ≤ pairWidth cert := by dsimp [j]; omega
      have h := append_pick hf (fun x h => List.mem_cons_of_mem extra h)
          (List.mem_cons_self) (pair_sound cert hw hd j hj)
      have eq : extra + (pairBase cert + 2*j) = n := by dsimp [j]; omega
      exact eq ▸ h
  obtain ⟨g,hg,he⟩ := hPick
  exact ⟨g,fun p h => hp p (hg p h),he⟩


private def seedMask : List ℕ → ℕ
  | [] => 1
  | p::l => let m := seedMask l; m ||| (m <<< p)

private lemma seedMask_sound (l : List ℕ) (hd : l.Nodup) (n : ℕ)
    (h : (seedMask l).testBit n = true) : seedPick l n := by
  induction l generalizing n with
  | nil =>
    have hn := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨∅,by simp,by simp [hn]⟩
  | cons p l ih =>
    obtain ⟨hf,hd⟩ := List.nodup_cons.mp hd
    simp only [seedMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with hy | hy
    · obtain ⟨s,hs,he⟩ := ih hd _ hy
      exact ⟨s,fun x hx => List.mem_cons_of_mem _ (hs x hx), he⟩
    · have hy' : p ≤ n ∧ (seedMask l).testBit (n-p) = true := by
        simpa using hy
      have h := append_pick hf (fun x hx => List.mem_cons_of_mem p hx) List.mem_cons_self
        (ih hd _ hy'.2)
      simpa [Nat.add_sub_of_le hy'.1] using h

private lemma small_seed_sound (l : List ℕ) (s cap lo count : ℕ) (hd : l.Nodup)
    (hp : ∀ p ∈ l, s ≤ p ∧ p ≤ cap ∧ p.Prime)
    (hok : (List.range (count+1)).all (fun k => (seedMask l).testBit (lo+k)) = true) :
    finitePrimeSeed s cap lo (lo+count) := by
  intro n hlo hhi
  have hn := List.all_eq_true.mp hok (n-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at hn
  obtain ⟨g,hg,he⟩ := seedMask_sound _ hd n hn
  exact ⟨g, fun p h => hp _ (hg p h), he⟩


/-- One sieve for a whole list: nothing in 2..k*k+1 shares a factor with its product. -/
private lemma isSeed (l : List ℕ) (s cap k : ℕ)
    (h : 1 < s ∧ cap < k*k*(k*k) ∧ (∀ p ∈ l, s ≤ p ∧ p ≤ cap) ∧
      ∀ a < k, ((a*k+2).ascFactorial k).Coprime l.prod) :
    ∀ p ∈ l, s ≤ p ∧ p ≤ cap ∧ p.Prime := by
  intro p hp
  obtain ⟨hs,hc,hb,h⟩ := h
  obtain ⟨h1,h2⟩ := hb p hp
  refine ⟨h1,h2,by_contra fun hn => ?_⟩
  have hq := Nat.minFac_sq_le_self (by omega) hn
  have hq' := Nat.minFac_prime (by omega : p ≠ 1)
  have hq2 := hq'.two_le
  have hl : p.minFac - 2 < k*k := by nlinarith [Nat.sub_le p.minFac 2]
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  refine hq'.not_dvd_one (h _ (Nat.div_lt_of_lt_mul hl) ▸ Nat.dvd_gcd ?_
    ((Nat.minFac_dvd p).trans (List.dvd_prod hp)))
  rw [Nat.ascFactorial_eq_prod_range]
  have := Nat.div_add_mod' (p.minFac-2) k
  exact (dvd_of_eq (by omega)).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt (p.minFac-2) hk)))

/-- Recover the bounded powers of two used as gaps in the three finite witnesses. -/
private def gaps (s : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.mapIdx fun i d => (s + d, min (s / 4) (2 ^ (ds.length - 1 - i)))

private def cert2048 := gaps 2048
  [629, 599, 545, 509, 455, 419, 389, 341, 335, 299, 131, 65, 189, 155, 63, 95, 51, 5, 105, 89, 33]

private def cert1000000 := gaps 1000000
  [1369, 1303, 1177, 1081, 973, 931, 859, 847, 691, 619, 409, 609, 679, 273, 133, 213, 397, 183, 193, 3, 211, 33, 253, 249, 199, 171, 151, 117, 37]

private def cert10000000000 := gaps 10000000000
  [6157, 4687, 4477, 3859, 3787, 3523, 3289, 3199, 2527, 1873, 1519, 1593, 391, 1047, 1087, 741, 319, 1377, 991, 963, 889, 999, 631, 753, 121, 1383, 2941, 207, 259, 1533, 679, 141, 403, 723, 589, 537, 19, 33, 469, 1041, 61, 597, 277]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma primeSeeds :
    finitePrimeSeed 16 64 87 215 ∧
    finitePrimeSeed 64 256 232 744 ∧
    finitePrimeSeed 2048 4096 50572 61819 ∧
    finitePrimeSeed 1000000 2000000 30014444 35038649 ∧
    finitePrimeSeed 10000000000 15001000000 440000062794 493589997281 :=
  ⟨small_seed_sound [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 64 87 128 (by decide) (isSeed _ _ _ 3 (by decide +kernel)) (by decide),
   small_seed_sound [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] 64 256 232 512 (by decide) (isSeed _ _ _ 5 (by decide +kernel)) (by decide),
   bridge_sound cert2048 2063 2048 4096 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 9 (by decide +kernel)),
   bridge_sound cert1000000 1000081 1000000 2000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 38 (by decide +kernel)),
   bridge_sound cert10000000000 10000000103 10000000000 15001000000 (by decide) (by decide) (by decide)
    (isSeed _ _ _ 350 (by decide +kernel))⟩


private abbrev prefixWitness (n : ℕ) :=
  ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n

private lemma prime_seed_span {s cap lo hi top reach : ℕ}
    (seed : finitePrimeSeed s cap lo hi)
    (hs : 2 ≤ s) (hsc : s ≤ cap) (hc' : cap < s*s)
    (ht : top < s*s) (hlo : lo ≤ hi) (hw : lo+2*cap ≤ hi+1)
    (hmass : reach ≤ hi + ∑ p ∈ (Finset.Ioc cap top).filter Nat.Prime, p)
    (n : ℕ) (hstart : 1+lo ≤ n) (hend : n ≤ reach+1) : prefixWitness n := by
  let P := (Finset.Icc s cap).filter Nat.Prime
  have hP : ∀ v, lo ≤ v → v ≤ hi → Attains P v := by
    intro v hv hv'
    obtain ⟨T,hT,ht⟩ := seed v hv hv'
    exact ⟨T, fun q hq => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hT q hq).1,(hT q hq).2.1⟩,(hT q hq).2.2⟩,ht⟩
  obtain ⟨U,hU,hu⟩ := tail_primes_cover (by omega : 0 < cap)
    (fun q (hq : q ∈ P) => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2)
    hlo hP hw top (n-1) (by omega) (by omega)
  have hinfo : ∀ p ∈ U, Nat.Prime p ∧ s ≤ p ∧ p < s*s := by
    intro p hp
    rcases Finset.mem_union.mp (hU hp) with h | h
    · obtain ⟨hbound,hpr⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hbound
      exact ⟨hpr,hl,by omega⟩
    · obtain ⟨hbound,hpr⟩ := Finset.mem_filter.mp h
      obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hbound
      exact ⟨hpr,by omega,by omega⟩
  obtain ⟨j,hj⟩ := prime_subset_prefix U s hs hinfo
  exact ⟨_, Finset.prod_pos (fun p hp => (hinfo p hp).1.pos), j, by omega⟩

private lemma mass_of_subset {old top bound : ℕ} (T : Finset ℕ)
    (h : ∀ p ∈ T, old < p ∧ p ≤ top ∧ p.Prime) (hbound : bound ≤ ∑ p ∈ T, p) :
    bound ≤ ∑ p ∈ (Finset.Ioc old top).filter Nat.Prime, p := by
  exact hbound.trans (Finset.sum_le_sum_of_subset (fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(h p hp).1,(h p hp).2.1⟩,(h p hp).2.2⟩))

private lemma mass_of_dyad {cap top k bound : ℕ} (hk : 24 ≤ k)
    (hlo : cap ≤ 2^k) (hhi : 2*2^k ≤ top) (hm : (2*(k+1))*bound ≤ (2^k)^2) :
    bound ≤ ∑ p ∈ (Finset.Ioc cap top).filter Nat.Prime, p := by
  apply mass_of_subset (dyadPrimes (2^k))
  · intro p hp
    obtain ⟨hb, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpl,hph⟩ := Finset.mem_Ioc.mp hb
    exact ⟨by omega,by omega,hprime⟩
  · exact Nat.le_of_mul_le_mul_left (hm.trans (dyad_prime_mass hk)) (by omega)

private lemma bridge_mass_64 :
    100 ≤ ∑ p ∈ (Finset.Ioc 64 255).filter Nat.Prime, p := by
  apply mass_of_subset ({223} : Finset ℕ)
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    norm_num
  · decide

private lemma bridge_mass_256 :
    51000 ≤ ∑ p ∈ (Finset.Ioc 256 4095).filter Nat.Prime, p := by
  apply mass_of_subset ({3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917} : Finset ℕ)
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

private lemma bridge_mass_4096 :
    30100000 ≤ ∑ p ∈ (Finset.Ioc 4096 4194303).filter Nat.Prime, p := by
  apply mass_of_subset ({3900067,3900097,3900121,3900131,3900167,3900199,3900223,3900227} : Finset ℕ)
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide

lemma finite_bridge (n : ℕ) (hn : n < 10^36) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m > 0, ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n := by
  obtain ⟨seed16, seed64, seed2048, seed1000000, seed10000000000⟩ := primeSeeds
  by_cases h : n < 88
  · exact small_prefix n h h2 h5
  by_cases h1 : n ≤ 233
  · refine prime_seed_span seed16 ?_ ?_ ?_ (top := 255)
      ?_ ?_ ?_ (reach := 315)
      (by have := bridge_mass_64; omega) n (by omega) (by omega) <;> decide
  by_cases h2a : n ≤ 50573
  · refine prime_seed_span seed64 ?_ ?_ ?_ (top := 4095)
      ?_ ?_ ?_ (reach := 51744)
      (by have := bridge_mass_256; omega) n (by omega) (by omega) <;> decide
  by_cases h3 : n ≤ 30014445
  · refine prime_seed_span seed2048 ?_ ?_ ?_ (top := 4194303)
      ?_ ?_ ?_ (reach := 30161819)
      (by have := bridge_mass_4096; omega) n (by omega) (by omega) <;> decide
  by_cases h4 : n ≤ 440000062795
  · have hm := mass_of_dyad (cap := 2000000) (top := 999999999999) (k := 38)
      (bound := 440000062795) (by decide) (by decide) (by decide) (by decide)
    refine prime_seed_span seed1000000 ?_ ?_ ?_
      (top := 999999999999) ?_ ?_ ?_ (reach := 440000062795)
      (by omega) n (by omega) (by omega) <;> decide
  have hm := mass_of_dyad (cap := 15001000000) (top := 99999999999999999999) (k := 65)
    (bound := 10^36) (by decide) (by decide) (by decide) (by decide)
  refine prime_seed_span seed10000000000 ?_ ?_ ?_
    (top := 99999999999999999999) ?_ ?_ ?_ (reach := 10^36)
    (by omega) n (by omega) (by omega) <;> decide

lemma exceptional_sums (m : ℕ) (hm : 0 < m) (j : ℕ) :
    let n := ((m.divisors.sort (· ≤ ·)).take j).sum
    n ≠ 2 ∧ n ≠ 5 := by
  let L := m.divisors.sort (· ≤ ·)
  change (L.take j).sum ≠ 2 ∧ (L.take j).sum ≠ 5
  have hpos (x) (hx : x ∈ L) : 0 < x :=
    Nat.pos_of_mem_divisors ((Finset.mem_sort _).mp hx)
  have h1 : 1 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩)
  have h4 (h : 4 ∈ L) : 2 ∈ L := by
    have hm4 := (Nat.mem_divisors.mp ((Finset.mem_sort _).mp h)).1
    exact (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) hm4,hm.ne'⟩)
  have ho : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  generalize he : L = xs at *
  cases xs with
  | nil => simp at h1
  | cons x xs =>
    have hxpos := hpos x (List.mem_cons_self)
    obtain ⟨hxs,ho⟩ := List.pairwise_cons.mp ho
    have hx : x=1 := by
      rcases List.mem_cons.mp h1 with e | h
      · omega
      · have := hxs 1 h; omega
    subst x
    cases j with
    | zero => simp
    | succ j =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hy := hxs y List.mem_cons_self
        have hys : ∀ w ∈ ys, y < w := (List.pairwise_cons.mp (by assumption : (y::ys).Pairwise (· < ·))).1
        have hy4 : y ≠ 4 := by
          rintro rfl
          have hh := h4 (by simp)
          simp at hh
          have := hys 2 hh
          omega
        cases j with
        | zero => simp
        | succ j =>
          cases ys with
          | nil => simp; omega
          | cons z zs =>
            have hz := hys z List.mem_cons_self
            cases j with
            | zero => simp; omega
            | succ j => simp; omega
end A167485Research

theorem OMA.solution : type_of% @OMA.S_oeis_a167485.main := by
  intro n
  constructor
  · rintro ⟨m,hm,k,hk⟩
    exact hk ▸ A167485Research.exceptional_sums m hm k
  · rintro ⟨h2,h5⟩
    by_cases h : n < 10^36
    · exact A167485Research.finite_bridge n h h2 h5
    · exact A167485Research.from_scale_start n
        (le_trans A167485Research.scaleStart_at_base.le (Nat.le_of_not_gt h))
