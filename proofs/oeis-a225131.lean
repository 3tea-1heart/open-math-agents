import OMAStatements.S_oeis_a225131

/-
The scaled reciprocal numerator argument follows the prime-stream argument of
open-math-agents PR 51288 (for A225129 and the two other companion progressions).
The exponential bound for the primes, certified complex zero, real exclusion and
convolution limit below address Kimberling's A225131.
-/

namespace ProgressionNorm

theorem primitive_prime {p a b : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (div : p ∣ a^2+3*b^2) : p=2 ∨ p=3 ∨ p%6=1 := by
  by_cases two : p=2
  · exact Or.inl two
  by_cases three : p=3
  · exact Or.inr (Or.inl three)
  right; right
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p∣2 := fun e => ((Nat.dvd_prime Nat.prime_two).mp e).elim hp.ne_one two
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h : ¬p∣3 := fun e => ((Nat.dvd_prime Nat.prime_three).mp e).elim hp.ne_one three
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have nzero : (a:ZMod p)^2+3*(b:ZMod p)^2=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a^2+3*b^2) p).mpr div
  have bn : (b:ZMod p)≠0 := by
    intro bz
    rw [bz] at nzero
    simp at nzero
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp nzero)
      ((ZMod.natCast_eq_zero_iff _ _).mp bz) hab
  let u : ZMod p := ((a:ZMod p)-b)/(2*b)
  have cyc : u^2+u+1=0 := by
    dsimp [u]
    field_simp
    linear_combination nzero
  have cube : u^3=1 := by linear_combination (u-1)*cyc
  have ne : u≠1 := by
    rintro he
    rw [he] at cyc
    norm_num at cyc
    exact h3 cyc
  have un : u≠0 := by rintro h; rw [h] at cube; simp at cube
  have ord : orderOf u=3 := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube) |>.resolve_left (by simpa using ne)
  have d3 := ZMod.orderOf_dvd_card_sub_one un
  rw [ord] at d3
  have odd := hp.eq_two_or_odd.resolve_left two
  omega

theorem split_norm {a b : ℕ} (ha : 0<a) :
    ∃ (S : Finset ℕ) (m : ℕ), 0 < m ∧ m^2*(∏ p ∈ S,p)=a^2+3*b^2 ∧
      ∀p∈S, p.Prime ∧ (p=2 ∨ p=3 ∨ p%6=1) := by
  let g:=a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  let x:=a/g
  let y:=b/g
  have hx : x*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy : y*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have xp : 0<x := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at hx
    exact ha.ne' hx.symm
  obtain ⟨q,m,hq,hm,eq,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<x^2+3*y^2 by positivity)
  refine ⟨q.primeFactors,m*g,Nat.mul_pos hm hg,?_,?_⟩
  · rw [Nat.prod_primeFactors_of_squarefree hs,←hx,←hy]
    linear_combination (g^2)*eq
  · intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨prime,primitive_prime prime hxy (eq ▸ dvd_mul_of_dvd_right dvd _)⟩

end ProgressionNorm

namespace ProgressionNorm
open Finset

private def pairValue (T : ℕ) (v : ℕ × ℕ) : ℕ :=
  (3*T^2+v.1)^2+3*v.2^2

private def box (T : ℕ) := range (T^2) ×ˢ range T

private theorem box_bounds {T : ℕ} {v : ℕ × ℕ} (hv : v ∈ box T) :
    (3*T^2+v.1)^2≤pairValue T v ∧ pairValue T v<(3*T^2+v.1+1)^2 ∧
    pairValue T v≤(5*T^2)^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have a:=mem_range.mp ha
  have b:=mem_range.mp hb
  have bs:=Nat.pow_le_pow_left (Nat.le_of_lt b) 2
  have x : 3*T^2+v.1+1≤5*T^2 := by omega
  have next:=Nat.pow_le_pow_left x 2
  unfold pairValue
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · nlinarith
  · nlinarith

private theorem box_inj (T : ℕ) : Set.InjOn (pairValue T) (box T) := by
  intro v hv w hw he
  have a := box_bounds hv
  have b := box_bounds hw
  have eq : v.1=w.1 := by
    rcases lt_trichotomy v.1 w.1 with lt|eq|gt
    · have z := Nat.pow_le_pow_left (show 3*T^2+v.1+1 ≤ 3*T^2+w.1 by omega) 2
      omega
    · exact eq
    · have z := Nat.pow_le_pow_left (show 3*T^2+w.1+1 ≤ 3*T^2+v.1 by omega) 2
      omega
  apply Prod.ext eq
  dsimp [pairValue] at he
  rw [eq] at he
  have := Nat.add_left_cancel he
  nlinarith

private def weight (S : Finset ℕ) := ∏ p ∈ S, p.sqrt

private def buckets (P : Finset ℕ) (A : ℕ) :=
  P.powerset.sigma fun S => Icc 1 (A/weight S)

private def decode (u : Σ _ : Finset ℕ, ℕ) : ℕ := u.2^2*∏ p ∈ u.1,p

private theorem weight_pos {S : Finset ℕ} (h : ∀p∈S, Nat.Prime p) : 0<weight S := by
  exact Finset.prod_pos (fun p hp => Nat.sqrt_pos.mpr (h p hp).pos)

private theorem weight_sq (S : Finset ℕ) : weight S ^ 2 ≤ ∏ p ∈ S,p := by
  unfold weight
  rw [←Finset.prod_pow]
  exact Finset.prod_le_prod' (fun p _ => Nat.sqrt_le' p)

private theorem inject_range {T : ℕ} (pos : 0<T) {P : Finset ℕ}
    (covers : ∀p, Nat.Prime p → (p=2 ∨ p=3 ∨ p%6=1) → p≤(5*T^2)^2 → p∈P) :
    (box T).image (pairValue T) ⊆ (buckets P (5*T^2)).image decode := by
  intro n hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  have bx:=box_bounds hv
  have va : 0<3*T^2+v.1 := by positivity
  obtain ⟨S,m,hm,e,hS⟩ := split_norm (b:=v.2) va
  change m^2*(∏p∈S,p)=pairValue T v at e
  have ss : S⊆P := by
    intro p hp
    obtain ⟨hpr,hr⟩:=hS p hp
    apply covers p hpr hr
    have d : p∣pairValue T v := e ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    exact (Nat.le_of_dvd (bx.1.trans_lt' (by positivity)) d).trans bx.2.2
  have hs := weight_pos (fun p hp => (hS p hp).1)
  have bound : m*weight S≤5*T^2 := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (n:=2) (by decide)).mp
    rw [Nat.mul_pow]
    exact (Nat.mul_le_mul_left _ (weight_sq S)).trans (e.le.trans bx.2.2)
  refine mem_image.mpr ⟨⟨S,m⟩,?_,e⟩
  exact mem_sigma.mpr ⟨mem_powerset.mpr ss,mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hs).mpr bound⟩⟩

private theorem buckets_bound (P : Finset ℕ) (A : ℕ) :
    ((buckets P A).card : ℚ) ≤ A*∏ p∈P,(1+1/(p.sqrt:ℚ)) := by
  rw [Finset.prod_one_add,Finset.mul_sum]
  unfold buckets
  rw [Finset.card_sigma,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro S _
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  have h : ((A / weight S : ℕ) : ℚ)≤(A:ℚ)/(weight S:ℚ) := Nat.cast_div_le
  calc
    _ ≤ (A:ℚ)/(weight S:ℚ) := by simpa using h
    _ = _ := by simp [weight,div_eq_mul_inv]

theorem count_primes {T : ℕ} (pos : 0<T) {P : Finset ℕ}
    (covers : ∀p, Nat.Prime p → (p=2 ∨ p=3 ∨ p%6=1) → p≤(5*T^2)^2 → p∈P) :
    (T:ℚ)≤5*∏ p∈P,(1+1/(p.sqrt:ℚ)) := by
  have a := Finset.card_le_card (inject_range pos covers)
  rw [Finset.card_image_of_injOn (box_inj T)] at a
  have b:=a.trans (Finset.card_image_le)
  have h : ((T^2*T:ℕ):ℚ)≤((buckets P (5*T^2)).card:ℚ) := by
    exact_mod_cast (by simpa [box] using b : T^2*T≤(buckets P (5*T^2)).card)
  have scale := h.trans (buckets_bound P (5*T^2))
  push_cast at scale
  have ht : 0<(T:ℚ)^2 := by positivity
  nlinarith only [scale,ht]

end ProgressionNorm

namespace ProgressionNorm
open Finset

def factor (a : ℕ) : ℚ := 1+1/(a.sqrt:ℚ)

private theorem factor_one (a : ℕ) : 1 ≤ factor a := by unfold factor; linarith [show 0≤1/(a.sqrt:ℚ) by positivity]

private theorem factor_anti {a b : ℕ} (ha : 0 < a) (hab : a≤b) :
    factor b ≤ factor a := by
  unfold factor
  gcongr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem first_factors : 4*(∏ i ∈ range 171,factor (6*i+7)) ≤ 100000 := by
  decide +kernel

private theorem approx_factors (n : ℕ) :
    4*(∏ i ∈ range n, factor (6*i+7)) ≤ 100000*(33/32:ℚ)^n := by
  by_cases small : n ≤ 171
  · have h := prod_le_prod_of_subset_of_one_le (s:=range n) (t:=range 171)
        (f:=fun i => factor (6*i+7)) (range_subset_range.mpr small)
        (fun i _ => (factor_one _).trans' zero_le_one) (fun i _ _ => factor_one _)
    have pow : (1:ℚ) ≤ (33/32:ℚ)^n := one_le_pow₀ (by norm_num)
    linarith [first_factors]
  · have hmn : 171≤n := by omega
    clear small
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction m with
    | zero =>
      have pow : (1:ℚ) ≤ (33/32:ℚ)^171 := one_le_pow₀ (by norm_num)
      simpa using (first_factors.trans (by linarith : (100000:ℚ) ≤ 100000*(33/32:ℚ)^171))
    | succ m ih =>
      change 4*(∏ i ∈ range ((171+m)+1), factor (6*i+7)) ≤ 100000*(33/32:ℚ)^((171+m)+1)
      rw [Finset.prod_range_succ, pow_succ,←mul_assoc,←mul_assoc]
      have h : 1024 ≤ 6*(171+m)+7 := by omega
      have w : factor (6*(171+m)+7) ≤ 33/32 := by
        exact (factor_anti (by decide : 0<1024) h).trans (by norm_num [factor])
      exact mul_le_mul (ih (by omega)) w (zero_le_one.trans (factor_one _)) (by positivity)

theorem prime_growth (p : ℕ → ℕ) (mono : StrictMono p) (pr : ∀j,(p j).Prime)
    (res : ∀j,p j%6=1) (onto : ∀v, v.Prime → v%6=1 → ∃j,p j=v) (n : ℕ) :
    (p n : ℚ) ≤ 10^25*(8/7:ℚ)^n := by
  let I := (range n).image p
  let P := insert 2 (insert 3 I)
  have low (j : ℕ) : 6*j+7≤p j := by
    induction j with
    | zero => have := (pr 0).two_le; have := res 0; omega
    | succ j ih =>
      have h1:=res (j+1); have h2:=res j; have h3 : p j < p (j+1) := mono (by omega); omega
  have no2 : 2∉I := by
    rintro h; obtain ⟨j,_,he⟩:=Finset.mem_image.mp h; have:=low j; omega
  have no3 : 3∉I := by
    rintro h; obtain ⟨j,_,he⟩:=Finset.mem_image.mp h; have:=low j; omega
  have product : (∏ a∈P,factor a) ≤ 100000*(33/32:ℚ)^n := by
    change (∏ a∈insert 2 (insert 3 ((range n).image p)), factor a) ≤ _
    rw [prod_insert (show 2 ∉ insert 3 I by simpa only [mem_insert,not_or] using And.intro (by decide : (2:ℕ) ≠ 3) no2),prod_insert no3,prod_image mono.injective.injOn]
    have f2 : factor 2=2 := by norm_num [factor]
    have f3 : factor 3=2 := by norm_num [factor]
    rw [f2,f3,←mul_assoc]
    have h := Finset.prod_le_prod (s:=range n) (f:=fun i => factor (p i))
        (g:=fun i => factor (6*i+7)) (fun i _ => zero_le_one.trans (factor_one _))
        (fun i _ => factor_anti (by omega) (low i))
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤2*2)).trans (by norm_num; exact approx_factors n)
  let U : ℚ := 100000*(33/32:ℚ)^n
  let T := ⌊5*U⌋₊+1
  have U1 : 1 ≤ U := by
    have := one_le_pow₀ (n:=n) (by norm_num : (1:ℚ)≤33/32)
    dsimp [U]; linarith
  have lowT : 5*U < (T:ℚ) := by simpa [T] using Nat.lt_floor_add_one (5*U)
  have highT : (T:ℚ) ≤ 6*U := by
    have := Nat.floor_le (a:=5*U) (by linarith : 0≤5*U)
    dsimp [T]; push_cast; linarith
  have p_bound : p n ≤ (5*T^2)^2 := by
    by_contra! h
    have g := count_primes (T:=T) (P:=P) (by dsimp [T]; omega) (by
      intro v hp hc hb
      rcases hc with rfl|rfl|r
      · simp [P]
      · simp [P]
      obtain ⟨j,rfl⟩:=onto v hp r
      have : j<n := mono.lt_iff_lt.mp (hb.trans_lt h)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr this,rfl⟩)))
    change (T:ℚ) ≤ 5*∏ a∈P,factor a at g
    change _ ≤ U at product
    linarith
  have bound : (p n : ℚ) ≤ (5*(T:ℚ)^2)^2 := by exact_mod_cast p_bound
  calc
    _ ≤ (5*(6*U)^2)^2 := bound.trans (by gcongr)
    _ = (25*6^4*100000^4)*((33/32:ℚ)^4)^n := by dsimp [U]; rw [←pow_mul, mul_comm 4 n,pow_mul]; ring
    _ ≤ _ := by gcongr <;> norm_num
end ProgressionNorm

namespace PrimeIndex

def good (v:ℕ) := v.Prime ∧ v ≡ 1 [MOD 6]
noncomputable def p := Nat.nth good
-- Only the divisors up to the square root matter in this finite check.
private def avoid (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => avoid n k && n % (k+2) != 0

private theorem avoid_iff (n k : ℕ) : avoid n k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ n := by
  induction k with
  | zero => exact ⟨λ _ d h e ↦ by omega, λ _ ↦ rfl⟩
  | succ k ih =>
    rw [avoid,Bool.and_eq_true,ih,bne_iff_ne]
    constructor
    · rintro ⟨h,a⟩ d hd e
      by_cases h' : d ≤ k+1
      · exact h d hd h'
      have : d = k+2 := by omega
      exact λ dv ↦ a (Nat.mod_eq_zero_of_dvd (this ▸ dv))
    · intro h
      exact ⟨λ d u v ↦ h d u (by omega), λ e ↦ h (k+2) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero e)⟩

private def hit (n : ℕ) := (n % 6 == 1) && decide (2 ≤ n) && avoid n (n.sqrt - 1)
private theorem hit_iff (n : ℕ) : hit n = true ↔ good n := by
  simp only [hit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,avoid_iff,good,Nat.prime_def_le_sqrt]
  change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ n % 6 = 1
  exact ⟨λ ⟨⟨a,b⟩,c⟩ ↦ ⟨⟨b,λ d x y ↦ c d x (by omega)⟩,a⟩,
    λ ⟨⟨b,c⟩,a⟩ ↦ ⟨⟨a,b⟩,λ d x y ↦ c d x (by omega)⟩⟩

private instance : DecidablePred good := λ n ↦ decidable_of_iff (hit n = true) (hit_iff n)

theorem inf : (Set.ofPred good).Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6)
theorem mono : StrictMono p := Nat.nth_strictMono inf
theorem mem (n:ℕ) : good (p n) := Nat.nth_mem_of_infinite inf n
theorem growth (n:ℕ) : (p n:ℚ) ≤ 10^25*(8/7:ℚ)^n :=
  ProgressionNorm.prime_growth p mono (fun n => (mem n).1) (fun n => (mem n).2)
    (fun v h r => @Nat.subset_range_nth good v ⟨h,r⟩) n

private theorem upperStep {n a b:ℕ} (prior : p n ≤ a) (lt : a<b) (hb : good b) :
    p (n+1) ≤ b := by
  by_contra! big
  exact lt.not_ge ((Nat.le_nth_of_lt_nth_succ (p:=good) big hb).trans prior)

def data (n : ℕ) : ℕ :=
  ([7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997,1009,1021,1033,1039,1051,1063,1069,1087,1093,1117,1123,1129,1153,1171,1201,1213,1231,1237,1249,1279,1291,1297,1303,1321,1327,1381,1399,1423,1429,1447,1453,1459,1471,1483,1489,1531,1543,1549,1567,1579,1597,1609,1621,1627,1657,1663,1669,1693,1699,1723,1741,1747,1753,1759,1777,1783,1789,1801,1831,1861,1867,1873,1879,1933] : List ℕ).getD n 0

private theorem nextStep {n a b:ℕ} (prior : p n=a) (lt : a<b)
    (hb : good b)
    (gap : ∀j:Fin (b-a-1), ¬good (a+1+j)) : p (n+1) = b := by
  apply le_antisymm (upperStep prior.le lt hb)
  by_contra! too
  have s : a < p (n+1) := prior ▸ mono (Nat.lt_succ_self n)
  let j : Fin (b-a-1) := ⟨p (n+1)-a-1, by omega⟩
  have bi : a+1+j.val=p (n+1) := by dsimp [j]; omega
  exact gap j (bi ▸ mem _)

private theorem index0 : p 0=7 := by
  have hn : Nat.count good 7=0 := by decide
  exact hn ▸ Nat.nth_count (p:=good) (n:=7) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checkData : ∀ i : Fin 143, data i < data (i.val+1) ∧ good (data (i.val+1)) ∧
    ∀ j : Fin (data (i.val+1)-data i-1), ¬ good (data i+1+j) := by decide +kernel

theorem first (n:ℕ) (hn:n<144) : p n = data n := by
  induction n with
  | zero => exact index0
  | succ n ih =>
    obtain ⟨lt,mem,gap⟩ := checkData ⟨n,by omega⟩
    exact nextStep (ih (by omega)) lt mem gap

-- For the longer tail, only the upper bound on p 1000 matters.
private def tally : ℕ → ℕ
  | 0 => 0
  | n+1 => tally n + if good (6*n+1) then 1 else 0

private theorem tally_le (n : ℕ) : tally n ≤ Nat.count good (6*n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    refine le_trans ?_ (Nat.count_monotone good (show 6*n+1+1 ≤ 6*(n+1) by omega))
    rw [tally, Nat.count_succ]
    exact Nat.add_le_add_right (ih.trans (Nat.count_monotone good (Nat.le_succ _))) _

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem intermediate {i : ℕ} (h : i ≤ 1000) : p i ≤ 20000 := by
  have h0 : 1000 < tally 3000 := by decide +kernel
  exact (Nat.nth_lt_of_lt_count ((h.trans_lt h0).trans_le (tally_le 3000))).le.trans (by decide)
end PrimeIndex

namespace ReciprocalLimit
open Filter Finset
open scoped Topology

private theorem forward_powers (b : ℕ→ℝ) (bn : ∀n,b n≠0) (q : ℝ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q)) (k:ℕ) :
    Tendsto (fun n => b n/b (n+k)) atTop (𝓝 (q^k)) := by
  induction k with
  | zero => simp [bn]
  | succ k ih =>
    have step := (tendsto_add_atTop_iff_nat k).mpr rat
    rw [pow_succ]
    convert ih.mul step using 1
    funext n
    rw [Nat.add_succ]
    field_simp [bn]

private theorem relative_bound (b : ℕ→ℝ) (bn : ∀n,b n≠0) {q θ : ℝ} (hq : |q|<θ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q)) :
    ∃C:ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀k≤n, |b (n-k)/b n|≤C*θ^k := by
  have hθ : 0<θ := (abs_nonneg _).trans_lt hq
  obtain ⟨N,hN⟩:=eventually_atTop.mp (rat.abs.eventually_lt_const hq)
  let g (n:ℕ) := |b n| *θ^n
  have gp (n) : 0<g n := mul_pos (abs_pos.mpr (bn _)) (pow_pos hθ n)
  have mon : MonotoneOn g (Set.Ici N) := monotoneOn_nat_Ici_of_le_succ (by
    intro n hn
    have h := hN n hn
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr (bn _))] at h
    dsimp [g]
    rw [pow_succ]
    nlinarith [mul_lt_mul_of_pos_right h (pow_pos hθ n)])
  let S := ∑ i∈range (N+1), g i
  have early (i:ℕ) (hi:i≤N) : g i≤S :=
    single_le_sum (fun i _ => (gp i).le) (mem_range.mpr (by omega))
  let C := S/g N
  have one : 1≤C := (one_le_div (gp _)).mpr (early N le_rfl)
  refine ⟨C,zero_le_one.trans one,eventually_atTop.mpr ⟨N,fun n hn k hk => ?_⟩⟩
  have rel : g (n-k) ≤ C*g n := by
    by_cases h : N≤n-k
    · exact (mon h hn (Nat.sub_le _ _)).trans (le_mul_of_one_le_left (gp _).le one)
    · have hn' := mon (by simp) hn hn
      calc
        _ ≤ S := early _ (by omega)
        _ = C*g N := by dsimp [C]; field_simp [(gp N).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hn' (zero_le_one.trans one)
  rw [abs_div,div_le_iff₀ (abs_pos.mpr (bn n))]
  apply le_of_mul_le_mul_right ?_ (pow_pos hθ (n-k))
  dsimp [g] at rel
  calc
    _ ≤ C*(|b n| * θ^n) := rel
    _ = _ := by rw [show θ^n=θ^k*θ^(n-k) by rw [←pow_add,Nat.add_sub_of_le hk]]; ring

theorem real_zero (a b : ℕ→ℝ) (bn : ∀n,b n≠0) (q θ : ℝ) (hq : |q|<θ)
    (rat : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 q))
    (sum : Summable (fun k => |a k| *θ^k))
    (rec : ∀n, 0<n → ∑k∈range (n+1), a k*b (n-k)=0) :
    ∑' k, a k*q^k = 0 := by
  let f (n k : ℕ) : ℝ := if k≤n then a k*(b (n-k)/b n) else 0
  obtain ⟨C,hC,bound⟩ := relative_bound b bn hq rat
  have dom := sum.mul_left C
  have pt (k) : Tendsto (fun n => f n k) atTop (𝓝 (a k*q^k)) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa [f] using (forward_powers b bn q rat k).const_mul (a k)
  have est : ∀ᶠ n in atTop,∀k, ‖f n k‖ ≤ C*(|a k| *θ^k) := by
    filter_upwards [bound] with n hn k
    by_cases hk : k≤n
    · simp only [f,if_pos hk,Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ |a k| *(C*θ^k) := mul_le_mul_of_nonneg_left (hn k hk) (abs_nonneg _)
        _ = _ := by ring
    · simp [f,hk]; positivity [abs_nonneg q |>.trans hq.le]
  have limit := tendsto_tsum_of_dominated_convergence dom pt est
  have zero : ∀ᶠ n in atTop,(∑' k,f n k)=0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [tsum_eq_sum (s:=range (n+1)) (fun k hk => by
      have : ¬ k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      simp [f,this])]
    have eq : ∑k∈range (n+1),f n k=(∑k∈range (n+1),a k*b (n-k))/b n := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro k hk
      simp [f,Nat.le_of_lt_succ (mem_range.mp hk),mul_div_assoc]
    rw [eq,rec n hn,zero_div]
  exact tendsto_nhds_unique limit ((tendsto_const_nhds (x:=(0:ℝ))).congr' (zero.mono (fun _ h => h.symm)))

theorem complex_obstruction (a b : ℕ→ℝ) (bn : ∀n,b n≠0) (l : ℝ)
    (rat : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 l))
    (conv : ∀n, ∑k∈range (n+1), a k*b (n-k)=if n=0 then 1 else 0)
    (z : ℂ) (hz : z≠0) (sum : Summable (fun n => ‖(a n:ℂ)*z^n‖))
    (zero : ∑' n, (a n:ℂ)*z^n=0) : 1 ≤ |l| *‖z‖ := by
  by_contra! lt
  have sz : Summable (fun n => ‖(b n:ℂ)*z^n‖) := by
    apply summable_of_ratio_test_tendsto_lt_one lt
    · exact Eventually.of_forall (fun n => norm_ne_zero_iff.mpr (mul_ne_zero (by exact_mod_cast bn n) (pow_ne_zero _ hz)))
    · convert rat.abs.mul_const ‖z‖ using 1
      funext n
      simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_div,pow_succ]
      field_simp [(norm_pos_iff.mpr hz).ne']
  have prod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sum sz
  have term (n:ℕ) : ∑k∈range (n+1), ((a k:ℂ)*z^k)*((b (n-k):ℂ)*z^(n-k)) =
      if n=0 then 1 else 0 := by
    have eq : ∑k∈range (n+1), ((a k:ℂ)*z^k)*((b (n-k):ℂ)*z^(n-k)) =
        ((∑k∈range (n+1),a k*b (n-k):ℝ):ℂ)*z^n := by
      push_cast
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      have h : k+(n-k)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
      have power : z^k*z^(n-k)=z^n := by rw [←pow_add,h]
      linear_combination (a k:ℂ)*(b (n-k):ℂ)*power
    rw [eq,conv]
    by_cases hn : n=0
    · subst n; norm_num
    · simp [hn]
  simp [zero,term] at prod
end ReciprocalLimit

namespace BallArithmetic
def scale : ℤ := 1000000000000

structure Ball where
  x : ℤ
  y : ℤ
  e : ℕ
  deriving DecidableEq

def Ball.size (b:Ball) : ℤ := |b.x|+|b.y|
def exactNat (n:ℕ) : Ball := ⟨n*scale,0,0⟩
def origin := exactNat 0

def step (b a z h:Ball) : Prop :=
    (a.e:ℤ)*scale + (z.size+z.e)*h.e + z.e*h.size +
      |(a.x-b.x)*scale+z.x*h.x-z.y*h.y| +
      |(a.y-b.y)*scale+z.x*h.y+z.y*h.x| ≤ (b.e:ℤ)*scale
instance (b a z h:Ball) : Decidable (step b a z h) := inferInstanceAs (Decidable (_≤_))

noncomputable section
private def point (b:Ball) : ℂ := ⟨b.x,b.y⟩
def center (b:Ball) : ℂ := point b / (scale:ℂ)
def covers (b:Ball) (z:ℂ) := ‖(scale:ℂ)*z-point b‖≤(b.e:ℝ)

private theorem scale_pos : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
private theorem bound (b:Ball) : ‖point b‖≤(b.size:ℝ) := by
  simpa [point,Ball.size] using Complex.norm_le_abs_re_add_abs_im (point b)

theorem covers_iff (b:Ball) (z:ℂ) : covers b z ↔ ‖z-center b‖ ≤ (b.e:ℝ)/(scale:ℝ) := by
  rw [le_div_iff₀ scale_pos]
  have eq : (z-center b)*(scale:ℂ)=(scale:ℂ)*z-point b := by
    dsimp [center]; field_simp [show (scale:ℂ)≠0 by norm_num [scale]]
  rw [covers,←eq,norm_mul]
  norm_num [scale]

theorem exact_covers (n:ℕ) : covers (exactNat n) n := by
  rw [covers_iff]
  have eq : center (exactNat n) = (n:ℂ) := by
    apply Complex.ext <;> simp [center,point,exactNat,scale]
  rw [eq]; simp [exactNat]

theorem center_re (b:Ball) : (center b).re=(b.x:ℝ)/scale := by simp [center,point]
theorem center_im (b:Ball) : (center b).im=(b.y:ℝ)/scale := by simp [center,point]

theorem distance_bound {b:Ball} {z:ℂ} (hc:covers b z) (t:ℂ) :
    ‖z-t‖ ≤ (b.e:ℝ)/scale + (|(b.x:ℝ)/scale-t.re|+|(b.y:ℝ)/scale-t.im|) := by
  apply (show ‖z-t‖ ≤ ‖z-center b‖+‖center b-t‖ by simpa [dist_eq_norm] using dist_triangle z (center b) t).trans
  apply add_le_add ((covers_iff _ _).mp hc)
  simpa [center_re,center_im] using Complex.norm_le_abs_re_add_abs_im (center b - t)

theorem re_lower {b:Ball} {z:ℂ} (hc:covers b z) : (b.x:ℝ)/scale-(b.e:ℝ)/scale ≤ z.re := by
  have sub := (Complex.abs_re_le_norm (z-center b)).trans ((covers_iff _ _).mp hc)
  rw [Complex.sub_re,center_re,abs_le] at sub
  linarith [sub.1]

theorem input_real (b:Ball) (h:b.y=0) (x:ℝ) (lo:(b.x:ℝ)/scale-b.e/scale≤x)
    (hi:x≤(b.x:ℝ)/scale+b.e/scale) : covers b (x:ℂ) := by
  have eq : center b = ((b.x:ℝ)/scale:ℝ) := by
    apply Complex.ext <;> simp [center_re,center_im,h]
  rw [covers_iff,eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,by linarith⟩

theorem step_correct {b a z h:Ball} {av zv hv:ℂ} (chk : step b a z h)
    (ha:covers a av) (hz:covers z zv) (hh:covers h hv) : covers b (av+zv*hv) := by
  let s : ℂ := scale
  have sn : ‖s‖=(scale:ℝ) := by norm_num [s,scale]
  change ‖s*av-point a‖≤_ at ha
  change ‖s*zv-point z‖≤_ at hz
  change ‖s*hv-point h‖≤_ at hh
  have zn : ‖s*zv‖≤(z.size:ℝ)+z.e := by
    calc
      _ = ‖point z+(s*zv-point z)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (bound _) hz)
  let err : ℂ := s*(point a-point b)+point z*point h
  let ex : ℤ := (a.x-b.x)*scale+z.x*h.x-z.y*h.y
  let ey : ℤ := (a.y-b.y)*scale+z.x*h.y+z.y*h.x
  have exr : err.re=(ex:ℝ) := by simp [err,ex,s,point,Complex.mul_re]; ring
  have eyr : err.im=(ey:ℝ) := by simp [err,ey,s,point,Complex.mul_im]; ring
  have er : ‖err‖≤ |(ex:ℝ)|+|(ey:ℝ)| := by simpa [exr,eyr] using Complex.norm_le_abs_re_add_abs_im err
  have num : (a.e:ℝ)*scale+((z.size:ℝ)+z.e)*h.e+z.e*(h.size:ℝ)+|(ex:ℝ)|+|(ey:ℝ)| ≤ (b.e:ℝ)*scale := by
    exact_mod_cast chk
  apply le_of_mul_le_mul_right ?_ scale_pos
  change ‖s*(av+zv*hv)-point b‖*(scale:ℝ) ≤ _
  rw [←sn,←norm_mul]
  have e : (s*(av+zv*hv)-point b)*s=(s*av-point a)*s+(s*zv)*(s*hv-point h)+(s*zv-point z)*point h+err := by dsimp [err]; ring
  rw [e]
  calc
    _ ≤ ((‖(s*av-point a)*s‖+‖(s*zv)*(s*hv-point h)‖)+‖(s*zv-point z)*point h‖)+‖err‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      rw [sn]
      apply le_trans _ num
      have a1:=mul_le_mul_of_nonneg_right ha scale_pos.le
      have a2:=mul_le_mul zn hh (norm_nonneg _) (by exact_mod_cast (show 0≤z.size+(z.e:ℤ) by unfold Ball.size; positivity))
      have a3:=mul_le_mul hz (bound h) (norm_nonneg _) (by positivity)
      simp only [norm_mul,sn] at a1 a2 a3 ⊢
      linarith
end
end BallArithmetic

noncomputable section
namespace PrimeAnalytic
open Finset
open scoped Topology

def R : ℝ := 4/5
private def rate : ℝ := 31/25

private theorem growthR (n:ℕ) : (PrimeIndex.p n:ℝ) ≤ 10^25*(8/7:ℝ)^n := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (PrimeIndex.growth n)
  push_cast at h
  exact h

theorem global {x:ℝ} (hx : 0≤x) (hr:x≤R) :
    Summable (fun n => (PrimeIndex.p n:ℝ)*x^n) := by
  have r : (8/7:ℝ)*x < 1 := by dsimp [R] at hr; linarith
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_geometric_of_lt_one (by positivity) r).mul_left (10^25))
  intro n
  have h : (PrimeIndex.p n:ℝ) ≤ 10^25*(8/7:ℝ)^n := growthR n
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hx _)

def value (z:ℂ) := ∑' n, (PrimeIndex.p n:ℂ)*z^n
def head (z:ℂ) := ∑ n ∈ range 144,(PrimeIndex.p n:ℂ)*z^n
def rest (z:ℂ) := ∑' n, (PrimeIndex.p (n+144):ℂ)*z^(n+144)

theorem sumNorm {z:ℂ} (hz:‖z‖≤R) : Summable (fun n => ‖(PrimeIndex.p n:ℂ)*z^n‖) := by
  simpa [norm_mul] using global (norm_nonneg z) hz

theorem split {z:ℂ} (hz:‖z‖≤R) : value z = head z + rest z :=
  ((sumNorm hz).of_norm.sum_add_tsum_nat_add 144).symm

private theorem expBound (j:ℕ) : (PrimeIndex.p (j+144):ℝ) ≤ 20000*rate^j := by
  by_cases h : j+144≤1000
  · have ha : (PrimeIndex.p (j+144):ℝ)≤20000 := by exact_mod_cast PrimeIndex.intermediate h
    have := one_le_pow₀ (n:=j) (by norm_num [rate] : 1≤rate)
    linarith
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 856≤j by omega)
    have v := growthR (856+k+144)
    have hv : (PrimeIndex.p (856+k+144):ℝ)≤10^25*(8/7:ℝ)^(1000+k) := by
      rw [show 1000+k=856+k+144 by omega]; exact v
    have start : (10:ℝ)^25*(8/7:ℝ)^1000 ≤ 20000*rate^856  := by
      have a : (500:ℝ)*(8/7)^125 ≤ rate^107 := by norm_num [rate]
      calc
        _ ≤ 20000*(500*(8/7:ℝ)^125)^8 := by
          rw [mul_pow,←pow_mul,←mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ)^25≤20000*500^8) (by positivity)
        _ ≤ 20000*(rate^107)^8 := by gcongr
        _ = _ := by rw [←pow_mul]
    have inc : (8/7:ℝ)^k ≤ rate^k := by gcongr; norm_num [rate]
    apply hv.trans
    rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact mul_le_mul start inc (by positivity) (by unfold rate; positivity)

private theorem lineBound (j:ℕ) : (j:ℝ)+144 ≤ 250*(251/250:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have ge := one_le_pow₀ (n:=j) (by norm_num : (1:ℝ)≤251/250)
    rw [pow_succ,Nat.cast_succ]; linarith

private theorem powers {z w:ℂ} (hz:‖z‖≤R) (hw:‖w‖≤R) (n:ℕ) :
    ‖z^n-w^n‖*R ≤ n*R^n*‖z-w‖ := by
  have hr : 0≤R := by norm_num [R]
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : z^(n+1)-w^(n+1)=z^n*(z-w)+(z^n-w^n)*w := by rw [pow_succ,pow_succ]; ring
    rw [eq]
    calc
      _ ≤ (‖z^n*(z-w)‖+‖(z^n-w^n)*w‖)*R := mul_le_mul_of_nonneg_right (norm_add_le _ _) hr
      _ ≤ (R^n*‖z-w‖+‖z^n-w^n‖*R)*R := by simp only [norm_mul,norm_pow]; gcongr
      _ ≤ (R^n*‖z-w‖+n*R^n*‖z-w‖)*R := by gcongr
      _ = _ := by rw [pow_succ,Nat.cast_succ]; ring

private theorem geoTail {d u v:ℝ} {f : ℕ→ℂ} (_hu:0≤u) (hv:0≤v) (h:d≥0)
    (r:v<1) (hb : ∀j,‖f j‖≤(d*u)*v^j) (out:ℝ) (ho : u/(1-v)≤out) :
    ‖∑' j,f j‖ ≤ d*out := by
  have b := (summable_geometric_of_lt_one hv r).mul_left (d*u)
  apply (tsum_of_norm_bounded b.hasSum hb).trans
  rw [_root_.tsum_mul_left,tsum_geometric_of_lt_one hv r]
  simpa [div_eq_mul_inv,mul_assoc] using (mul_le_mul_of_nonneg_left ho h)

theorem rest_bound {z:ℂ} (hz:‖z‖≤R) : ‖rest z‖≤1/10^7 := by
  let v:=rate*R
  let u:=20000*R^144
  have hr : 0≤R := by norm_num [R]
  have b (j:ℕ) : ‖(PrimeIndex.p (j+144):ℂ)*z^(j+144)‖ ≤ (1*u)*v^j := by
    simp only [norm_mul,norm_natCast,norm_pow,one_mul]
    calc
      _ ≤ (20000*rate^j)*R^(j+144) := mul_le_mul (expBound j) (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _) (by dsimp [rate]; positivity)
      _ = _ := by dsimp [u,v]; rw [pow_add,mul_pow]; ring
  simpa only [one_mul,rest] using geoTail (d:=1) (u:=u) (v:=v) (by dsimp [u]; positivity) (by norm_num [v,rate,R])
    (by norm_num) (by norm_num [v,rate,R]) b (1/10^7) (by norm_num [v,u,rate,R])

theorem rest_lipschitz {z w:ℂ} (hz:‖z‖≤R) (hw:‖w‖≤R) :
    ‖rest z-rest w‖≤‖z-w‖/1000 := by
  let v:=(251/250:ℝ)*rate*R
  let u:=(250*20000)*R^143
  have hr : 0<R := by norm_num [R]
  have ss (z:ℂ) (hz:‖z‖≤R) : Summable (fun j => (PrimeIndex.p (j+144):ℂ)*z^(j+144)) :=
    (summable_nat_add_iff 144).mpr (sumNorm hz).of_norm
  unfold rest
  rw [←(ss z hz).tsum_sub (ss w hw)]
  have b (j:ℕ) : ‖(PrimeIndex.p (j+144):ℂ)*z^(j+144)-(PrimeIndex.p (j+144):ℂ)*w^(j+144)‖≤
      (‖z-w‖*u)*v^j := by
    rw [←mul_sub,norm_mul,norm_natCast]
    have base := powers hz hw (j+144)
    have pw : ‖z^(j+144)-w^(j+144)‖ ≤ ((j:ℝ)+144)*R^(j+143)*‖z-w‖ := by
      apply le_of_mul_le_mul_right ?_ hr
      apply base.trans_eq
      have e : R^(j+144)=R^(j+143)*R := pow_succ R (j+143)
      rw [e]; push_cast; ring
    calc
      _ ≤ (20000*rate^j)*((250*(251/250:ℝ)^j)*R^(j+143)*‖z-w‖) :=
        mul_le_mul (expBound j) (pw.trans (by gcongr; exact lineBound j)) (norm_nonneg _) (by dsimp [rate]; positivity)
      _ = _ := by dsimp [u,v]; rw [pow_add,mul_pow,mul_pow]; ring
  simpa [div_eq_mul_inv] using geoTail (u:=u) (v:=v) (by dsimp [u]; positivity) (by norm_num [v,R,rate])
    (norm_nonneg _) (by norm_num [v,R,rate]) b (1/1000) (by norm_num [u,v,R,rate])
end PrimeAnalytic


end

namespace CertifiedHorner
open BallArithmetic Finset

noncomputable def horner (z:ℂ) (i:ℕ) : ℕ→ℂ
  | 0 => 0
  | k+1 => (PrimeIndex.data i:ℂ)+z*horner z (i+1) k

noncomputable def quotient (z w:ℂ) (i:ℕ) : ℕ→ℂ
  | 0 => 0
  | k+1 => horner z (i+1) k+w*quotient z w (i+1) k

private theorem horner_sum (z:ℂ) (i k:ℕ) : horner z i k =
    ∑j∈range k,(PrimeIndex.data (i+j):ℂ)*z^j := by
  induction k generalizing i with
  | zero => simp [horner]
  | succ k ih =>
    rw [horner,ih,sum_range_succ',Finset.mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show i+1+j=i+(j+1) by omega,pow_succ]
    ring

theorem head_eq (z:ℂ) : PrimeAnalytic.head z = horner z 0 144 := by
  rw [PrimeAnalytic.head,horner_sum]
  apply sum_congr rfl
  intro j hj
  rw [zero_add,PrimeIndex.first _ (mem_range.mp hj)]

theorem diff (z w:ℂ) (i k:ℕ) : horner z i k-horner w i k = (z-w)*quotient z w i k := by
  induction k generalizing i with
  | zero => simp [quotient,horner]
  | succ k ih =>
    simp only [quotient,horner]
    linear_combination w*ih (i+1)

-- Given a rounded center, take the least integral radius allowed by step.
def enclose (a z h : Ball) (x y : ℤ) : Ball :=
  let m := (a.e:ℤ)*scale + (z.size+z.e)*h.e + z.e*h.size +
      |(a.x-x)*scale+z.x*h.x-z.y*h.y| +
      |(a.y-y)*scale+z.x*h.y+z.y*h.x|
  ⟨x,y,((m+scale-1)/scale).toNat⟩

theorem enclose_step (a z h : Ball) (x y : ℤ) : step (enclose a z h x y) a z h := by
  simp only [step,enclose,scale]
  omega

def advance (a z h : Ball) : Ball :=
  enclose a z h (a.x+(z.x*h.x-z.y*h.y+scale/2)/scale)
    (a.y+(z.x*h.y+z.y*h.x+scale/2)/scale)

def series (z : Ball) (i : ℕ) : ℕ → Ball
  | 0 => origin
  | k+1 => advance (exactNat (PrimeIndex.data i)) z (series z (i+1) k)

def slope (z w : Ball) (i : ℕ) : ℕ → Ball
  | 0 => origin
  | k+1 => advance (series z (i+1) k) w (slope z w (i+1) k)

theorem verify (z : Ball) (i k : ℕ) {v : ℂ} (hz : covers z v) :
    covers (series z i k) (horner v i k) := by
  induction k generalizing i with
  | zero => simpa [horner,series,origin] using exact_covers 0
  | succ k ih =>
    rw [series,horner,advance]
    exact step_correct (enclose_step _ _ _ _ _) (exact_covers _) hz (ih _)

theorem verifyQ (z w : Ball) (i k : ℕ) {v t : ℂ} (hz : covers z v) (hw : covers w t) :
    covers (slope z w i k) (quotient v t i k) := by
  induction k generalizing i with
  | zero => simpa [quotient,slope,origin] using exact_covers 0
  | succ k ih =>
    rw [slope,quotient,advance]
    exact step_correct (enclose_step _ _ _ _ _) (verify _ _ _ hz) hw (ih _)
end CertifiedHorner

namespace PrimeCertificates
open BallArithmetic CertifiedHorner

noncomputable def c : ℂ := ⟨-7486422/10^9,795764297/10^9⟩
noncomputable def D : ℂ := ⟨-28,29⟩
noncomputable def δ : ℝ := 1/10^6

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real0 (x:ℝ) (lo:(-4/5:ℝ)≤x) (hi:x≤(-31/40:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-787500000000,0,12500000000⟩
  have hv : series z 0 144 = ⟨2783598304872,0,1562208334353⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2783598304872:ℝ)/scale-1562208334353/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real1 (x:ℝ) (lo:(-31/40:ℝ)≤x) (hi:x≤(-3/4:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-762500000000,0,12500000000⟩
  have hv : series z 0 144 = ⟨2623556163012,0,1244673800099⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2623556163012:ℝ)/scale-1244673800099/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real2 (x:ℝ) (lo:(-3/4:ℝ)≤x) (hi:x≤(-7/10:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-725000000000,0,25000000000⟩
  have hv : series z 0 144 = ⟨2475413422472,0,2057526392221⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2475413422472:ℝ)/scale-2057526392221/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real3 (x:ℝ) (lo:(-7/10:ℝ)≤x) (hi:x≤(-13/20:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-675000000000,0,25000000000⟩
  have hv : series z 0 144 = ⟨2417150246325,0,1473141340768⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2417150246325:ℝ)/scale-1473141340768/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real4 (x:ℝ) (lo:(-13/20:ℝ)≤x) (hi:x≤(-3/5:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-625000000000,0,25000000000⟩
  have hv : series z 0 144 = ⟨2479936532837,0,1124157124806⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2479936532837:ℝ)/scale-1124157124806/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real5 (x:ℝ) (lo:(-3/5:ℝ)≤x) (hi:x≤(-1/2:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-550000000000,0,50000000000⟩
  have hv : series z 0 144 = ⟨2729691322320,0,1832788830502⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (2729691322320:ℝ)/scale-1832788830502/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real6 (x:ℝ) (lo:(-1/2:ℝ)≤x) (hi:x≤(-2/5:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-450000000000,0,50000000000⟩
  have hv : series z 0 144 = ⟨3237649079449,0,1298154845958⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (3237649079449:ℝ)/scale-1298154845958/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem real7 (x:ℝ) (lo:(-2/5:ℝ)≤x) (hi:x≤(0/1:ℝ)) :
    1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  let z : Ball := ⟨-200000000000,0,200000000000⟩
  have hv : series z 0 144 = ⟨4960641016466,0,4698960995321⟩ := by unfold z; decide +kernel
  have inBox : covers z (x:ℂ) := input_real z rfl x (by norm_num [z,scale]; linarith) (by norm_num [z,scale]; linarith)
  have hx := re_lower (verify z 0 144 inBox)
  rw [hv] at hx
  change (4960641016466:ℝ)/scale-4698960995321/scale ≤ (horner (x:ℂ) 0 144).re at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
theorem real_head (x:ℝ) (lo:-4/5≤x) (hi:x≤0) : 1/10 ≤ (PrimeAnalytic.head (x:ℂ)).re := by
  by_cases t0 : x≤(-31/40:ℝ)
  · exact real0 x (by linarith) t0
  by_cases t1 : x≤(-3/4:ℝ)
  · exact real1 x (by linarith) t1
  by_cases t2 : x≤(-7/10:ℝ)
  · exact real2 x (by linarith) t2
  by_cases t3 : x≤(-13/20:ℝ)
  · exact real3 x (by linarith) t3
  by_cases t4 : x≤(-3/5:ℝ)
  · exact real4 x (by linarith) t4
  by_cases t5 : x≤(-1/2:ℝ)
  · exact real5 x (by linarith) t5
  by_cases t6 : x≤(-2/5:ℝ)
  · exact real6 x (by linarith) t6
  exact real7 x (by linarith) (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem center_head : ‖PrimeAnalytic.head c‖ ≤ 1/10^7 := by
  let z : Ball := ⟨-7486422000,795764297000,0⟩
  have hv : series z 0 144 = ⟨13832,4720,5⟩ := by unfold z; decide +kernel
  have eq : center z=c := by apply Complex.ext <;> norm_num [center_re,center_im,c,z,scale]
  have hc : covers z c := by rw [covers_iff,eq]; norm_num [z]
  have hx := distance_bound (verify z 0 144 hc) 0
  rw [hv] at hx
  change ‖horner c 0 144-0‖ ≤ (5:ℝ)/scale+(|(13832:ℝ)/scale-(0:ℂ).re|+|(4720:ℝ)/scale-(0:ℂ).im|) at hx
  rw [head_eq]; norm_num [scale] at hx; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem quotient_bound (z w:ℂ) (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) : ‖quotient z w 0 144-D‖ ≤ 1 := by
  let b : Ball := ⟨-7486422000,795764297000,1000000⟩
  have hv : slope b b 0 144 = ⟨-27974841585951,28541647587265,3027710423⟩ := by unfold b; decide +kernel
  have eq : center b=c := by apply Complex.ext <;> norm_num [center_re,center_im,c,b,scale]
  have cov (u:ℂ) (hu:‖u-c‖≤δ) : covers b u := by rw [covers_iff,eq]; convert hu using 1; norm_num [b,scale,δ]
  have hc : covers (⟨-27974841585951,28541647587265,3027710423⟩ : Ball) (quotient z w 0 144) := by
    rw [← hv]
    exact verifyQ b b 0 144 (cov z hz) (cov w hw)
  exact (distance_bound hc D).trans (by norm_num [scale,D])
end PrimeCertificates

namespace PrimeAnalytic
open PrimeCertificates CertifiedHorner
open scoped Topology NNReal

private theorem triangle (a b d:ℂ) : ‖a-d‖≤‖a-b‖+‖b-d‖ := by
  simpa [dist_eq_norm] using dist_triangle a b d

private theorem c_norm : ‖c‖+δ<R := by
  have h : ‖c‖^2=633296862894266293/1000000000000000000 := (Complex.sq_norm c).trans (by norm_num [c,Complex.normSq_apply])
  by_contra! hn
  have b : (799/1000:ℝ) ≤ ‖c‖ := by dsimp [δ,R] at hn; linarith
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤799/1000) b 2]

private theorem D_norm : 40≤‖D‖ := by
  have h : ‖D‖^2=1625 := (Complex.sq_norm D).trans (by norm_num [D,Complex.normSq_apply])
  by_contra! hn
  nlinarith [pow_le_pow_left₀ (norm_nonneg D) hn.le 2]

private theorem disk_norm {z:ℂ} (hz:‖z-c‖≤δ) : ‖z‖<R := by
  have h := triangle z c 0
  simp only [sub_zero] at h
  linarith [c_norm]

private theorem cval : ‖value c‖≤1/10^6 := by
  have hc : ‖c-c‖≤δ := by norm_num [δ]
  rw [split (disk_norm hc).le]
  exact (norm_add_le _ _).trans (by linarith [center_head,rest_bound (disk_norm hc).le])

private theorem error {z w:ℂ} (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) :
    ‖(value z-value w)-(z-w)*D‖ ≤ 2*‖z-w‖ := by
  have headDiff : head z-head w=(z-w)*quotient z w 0 144 := by rw [head_eq,head_eq,diff]
  have eq : (value z-value w)-(z-w)*D=
      (z-w)*(quotient z w 0 144-D)+(rest z-rest w) := by
    rw [split (disk_norm hz).le,split (disk_norm hw).le]
    linear_combination headDiff
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have h := mul_le_mul_of_nonneg_left (quotient_bound z w hz hw) (norm_nonneg (z-w))
  linarith [rest_lipschitz (disk_norm hz).le (disk_norm hw).le, norm_nonneg (z-w)]

theorem nonreal_zero : ∃z:ℂ, z≠0 ∧ ‖z‖<R ∧ value z=0 := by
  let f (z:ℂ) := z-value z/D
  have Dn : D≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<40) D_norm)
  have small {z w:ℂ} (hz:‖z-c‖≤δ) (hw:‖w-c‖≤δ) : ‖f z-f w‖ ≤ (1/2:ℝ)*‖z-w‖ := by
    have eq : f z-f w= -((value z-value w)-(z-w)*D)/D := by dsimp [f]; field_simp;ring
    rw [eq,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr Dn)]
    apply (error hz hw).trans
    nlinarith [mul_le_mul_of_nonneg_left D_norm (norm_nonneg (z-w)),norm_nonneg (z-w)]
  have centerMove : ‖f c-c‖ ≤ δ/2 := by
    have e : f c-c= -(value c/D) := by dsimp [f];ring
    rw [e,norm_neg,norm_div,div_le_iff₀ (norm_pos_iff.mpr Dn)]
    dsimp [δ]; linarith [D_norm,cval]
  let s := Metric.closedBall c δ
  have hc : c∈s := Metric.mem_closedBall_self (by norm_num [δ])
  have maps : Set.MapsTo f s s := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz ⊢
    have h := small hz (show ‖c-c‖≤δ by norm_num [δ])
    linarith [triangle (f z) (f c) c]
  let k : ℝ≥0 := 1/2
  have co : ContractingWith k (maps.restrict f s s) := by
    refine ⟨by norm_num [k], LipschitzWith.of_dist_le_mul (fun z w => ?_)⟩
    have zmem := z.property
    have wmem := w.property
    rw [Metric.mem_closedBall,dist_eq_norm] at zmem wmem
    simpa only [Subtype.dist_eq,dist_eq_norm,Set.MapsTo.val_restrict_apply,k,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using small zmem wmem
  obtain ⟨z,hz,he,_,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps co hc (by simp)
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have ze : value z=0 := by
    change z-value z/D=z at he
    exact (div_eq_zero_iff.mp (by linear_combination -he : value z/D=0)).resolve_right Dn
  refine ⟨z,?_,disk_norm hz,ze⟩
  rintro rfl
  have h:= Complex.abs_im_le_norm (0-c)
  norm_num [c,δ] at hz h
  linarith

theorem real_nonzero (x:ℝ) (hx:|x|≤R) : (∑'n,(PrimeIndex.p n:ℝ)*x^n)≠0 := by
  obtain ⟨lo,hi⟩:=abs_le.mp hx
  by_cases h:0≤x
  · apply ne_of_gt
    have s:=global h hi
    have low: (PrimeIndex.p 0:ℝ)*x^0 ≤ ∑'n,(PrimeIndex.p n:ℝ)*x^n :=
      s.le_tsum 0 (fun _ _ => by positivity)
    have p0 : PrimeIndex.p 0=7 := (PrimeIndex.first 0 (by decide)).trans (by decide)
    rw [p0] at low; norm_num at low; linarith
  · have xn : ‖(x:ℂ)‖≤R := by simpa [Real.norm_eq_abs] using hx
    have rr := rest_bound xn
    have rr' := (Complex.abs_re_le_norm (rest (x:ℂ))).trans rr
    have hh:=real_head x (by dsimp [R] at lo;linarith) (le_of_not_ge h)
    have pos : 0 < (value x).re := by
      rw [split xn,Complex.add_re]
      linarith [(abs_le.mp rr').1]
    intro e
    have eq : value (x:ℂ)=0 := by
      have h0:= congrArg Complex.ofReal e
      simpa [value,Complex.ofReal_tsum] using h0
    rw [eq] at pos; norm_num at pos
end PrimeAnalytic

namespace OMA.S_oeis_a225131
open Filter Finset
open scoped Topology

private structure PrimeStream where
  term : ℕ → ℕ
  increasing : StrictMono term
  prime (n : ℕ) : (term n).Prime

section
variable (s : PrimeStream)

private noncomputable def scaleInput : ℕ → ℤ
  | 0 => 1
  | n+1 => (s.term (n+1) : ℤ) * (s.term 0:ℤ)^n
private noncomputable def intSeries : PowerSeries ℤ :=
  (PowerSeries.mk (scaleInput s)).invOfUnit 1
private noncomputable def c (n : ℕ) : ℤ := PowerSeries.coeff n (intSeries s)
private theorem c_zero : c s 0 = 1 := by
  simp [c, intSeries, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
private theorem c_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℤ)*(s.term 0:ℤ)^i*c s (n-i)) + c s (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_invOfUnit (PowerSeries.mk (scaleInput s)) 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; rfl))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [scaleInput, c, intSeries] using h
private theorem b_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℚ)*reciprocal s.term (n-i)) + (s.term 0:ℚ)*reciprocal s.term (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_inv_cancel (primeSeries s.term) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [primeSeries, (s.prime 0).ne_zero]))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [reciprocal, primeSeries, (s.prime 0).ne_zero] using h
private theorem b_zero : reciprocal s.term 0 = 1/(s.term 0:ℚ) := by
  rw [reciprocal, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff, primeSeries, PowerSeries.coeff_mk]
  exact inv_eq_one_div _
private theorem c_scale (n : ℕ) : (c s n : ℚ) = (s.term 0:ℚ)^(n+1)*reciprocal s.term n := by
  have hd : (s.term 0:ℚ) ≠ 0 := by exact_mod_cast (s.prime 0).ne_zero
  induction n using Nat.strong_induction_on with
  | h n IH =>
    cases n with
    | zero => simp [c_zero s, b_zero s, hd]
    | succ n =>
      have hc : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) + (c s (n+1):ℚ) = 0 := by
        exact_mod_cast c_rec s n
      have hs : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) =
          (s.term 0:ℚ)^(n+1)*(∑ i ∈ range (n+1), (s.term (i+1):ℚ)*reciprocal s.term (n-i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [IH (n-i) (by omega)]
        have hpow : (s.term 0:ℚ)^i * (s.term 0:ℚ)^(n-i+1) = (s.term 0:ℚ)^(n+1) := by rw [← pow_add]; congr 1; omega
        linear_combination (s.term (i+1) : ℚ) * reciprocal s.term (n-i) * hpow
      rw [hs] at hc
      rw [pow_succ (s.term 0:ℚ) (n+1)]
      linear_combination hc - (s.term 0:ℚ)^(n+1)*b_rec s n
private theorem c_mod (n : ℕ) : (c s n : ZMod (s.term 0)) ≠ 0 := by
  let : Fact (Nat.Prime (s.term 0)) := ⟨s.prime 0⟩
  induction n with
  | zero => simp [c_zero s]
  | succ n ih =>
    have h := congrArg (Int.castRingHom (ZMod (s.term 0))) (c_rec s n)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Int.coe_castRingHom,
      Int.cast_natCast] at h
    rw [Finset.sum_range_succ'] at h
    simp at h
    intro hn
    rw [hn, add_zero, mul_eq_zero] at h
    apply h.elim _ ih
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).1 he
    exact ((Nat.dvd_prime (s.prime 1)).1 hdiv).elim (s.prime 0).ne_one (s.increasing (by decide : 0<1)).ne
private theorem num_eq (n : ℕ) : numerator s.term n = c s n := by
  have co : (c s n).natAbs.Coprime (s.term 0) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (s.prime 0)]
    exact fun h => c_mod s n <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.dvd_natAbs.1 <| Int.natCast_dvd_natCast.2 h)
  have hn : 0 < (s.term 0:ℤ) := by exact_mod_cast (s.prime 0).pos
  have h := Rat.num_div_eq_of_coprime (a := c s n) (b := (s.term 0:ℤ)^(n+1)) (by positivity)
      (by simpa using co.pow_right (n+1))
  have he : reciprocal s.term n = (c s n : ℚ)/(s.term 0:ℚ)^(n+1) := by
    rw [c_scale s]; field_simp [ne_of_gt hn, (s.prime 0).ne_zero]
  simpa [numerator, he] using h
private theorem c_ne (n : ℕ) : c s n ≠ 0 := fun h => c_mod s n (by simp [h])
private theorem br_scale (n : ℕ) : (c s n : ℝ) = (s.term 0:ℝ)^(n+1)*(reciprocal s.term n : ℝ) := by
  exact_mod_cast c_scale s n
private theorem r_ne (n : ℕ) : (reciprocal s.term n : ℝ) ≠ 0 := by
  intro h
  have h' := br_scale s n
  rw [h, mul_zero, Int.cast_eq_zero] at h'
  exact c_ne s n h'

end
private noncomputable def stream : PrimeStream where
  term := PrimeIndex.p
  increasing := Nat.nth_strictMono (Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6))
  prime n := (Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_and_modEq (by decide : 6 ≠ 0) (by decide : Nat.Coprime 1 6)) n).1

private theorem convolution (n:ℕ) :
    ∑ k∈range (n+1), (stream.term k:ℝ)*(reciprocal stream.term (n-k):ℝ)=if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [b_zero,div_eq_mul_inv,(stream.prime 0).ne_zero]
  | succ n =>
    rw [sum_range_succ']
    simpa [Nat.add_sub_add_right] using (show
      (∑ i∈range (n+1),(stream.term (i+1):ℝ)*(reciprocal stream.term (n-i):ℝ))+
        (stream.term 0:ℝ)*(reciprocal stream.term (n+1):ℝ)=0 by exact_mod_cast b_rec stream n)

theorem result : ¬∃L:ℝ, Tendsto (fun n =>
    (numerator (primesIn 6 1) (n+1):ℝ)/numerator (primesIn 6 1) n) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  let a (n:ℕ) : ℝ := stream.term n
  let b (n:ℕ) : ℝ := reciprocal stream.term n
  let l : ℝ := L/(stream.term 0:ℝ)
  change Tendsto (fun n => (numerator stream.term (n+1):ℝ)/numerator stream.term n) _ _ at hL
  have hd : (stream.term 0:ℝ) ≠ 0 := by exact_mod_cast (stream.prime 0).ne_zero
  have bn (n:ℕ) : b n≠0 := r_ne stream n
  have ratio : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 l) := by
    have h := hL.div_const (stream.term 0:ℝ)
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp [b]
    rw [num_eq stream,num_eq stream,br_scale stream,br_scale stream,pow_succ (stream.term 0:ℝ) (n+1)]
    field_simp [hd]
  obtain ⟨z,hz,hzr,hval⟩:=PrimeAnalytic.nonreal_zero
  have ob := ReciprocalLimit.complex_obstruction a b bn l ratio convolution z hz (by
    simpa only [a,stream,Complex.ofReal_natCast] using PrimeAnalytic.sumNorm hzr.le) (by
    simpa only [a,stream,PrimeAnalytic.value,Complex.ofReal_natCast] using hval)
  have labs : 0 < |l| := by
    by_contra! h
    have e : |l|=0:=le_antisymm h (abs_nonneg _)
    rw [e,zero_mul] at ob; linarith
  have q : |l⁻¹| < PrimeAnalytic.R := by
    rw [abs_inv,inv_lt_iff_one_lt_mul₀ labs]
    have p := mul_lt_mul_of_pos_left hzr labs
    linarith
  have inv : Tendsto (fun n => b n/b (n+1)) atTop (𝓝 l⁻¹) := by
    simpa [inv_div] using ratio.inv₀ (abs_pos.mp labs)
  have realZ := ReciprocalLimit.real_zero a b bn l⁻¹ PrimeAnalytic.R q inv (by
    simpa [a,stream] using PrimeAnalytic.global (show 0≤PrimeAnalytic.R by norm_num [PrimeAnalytic.R]) le_rfl) (by
    intro n hn
    simpa [hn.ne'] using convolution n)
  exact PrimeAnalytic.real_nonzero l⁻¹ q.le realZ
end OMA.S_oeis_a225131

theorem OMA.solution : type_of% @OMA.S_oeis_a225131.main := OMA.S_oeis_a225131.result
