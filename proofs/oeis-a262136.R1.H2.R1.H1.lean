import OMAReductions.R_oeis_a262136_R1_H2_R1

/-!
# A262136 (ii), disjoint short blocks
Source: https://oeis.org/A262136, Zhi-Wei Sun's conjecture (ii).
Target: oeis-a262136.R1.H2.R1.H1, from the reduction by @para1lel.
The earlier desk notes by @Cameron-Lyons and @vavo describe the
prime-power transfer and related short cases. Here a uniform estimate
on the denominator after removing the first two factors, combined with
a quadratic saving on lcmUpto, covers both orders of the blocks.
-/

namespace Block262136
open Finset OMA.S_oeis_a262136

-- The AP and LCM infrastructure is adapted from @huangxp12's
-- oeis-a262136.R1.H2.R1.H3. The block identities and pair monotonicity
-- are from @para1lel's oeis-a262136.R1.H2.R1 (Apache-2.0).
/-- A prime power in the upper half causes at least one carry. -/
private lemma lcm_halves {n a b : ℕ} (hn : 0 < n) (hs : n = a+b) (hab : a ≤ b) :
    Nat.lcmUpto n ∣ n.choose a * Nat.lcmUpto b := by
  have ch : a ≤ n := by omega
  have nz := Nat.choose_ne_zero ch
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero nz (Nat.lcmUpto_ne_zero b))]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul nz (Nat.lcmUpto_ne_zero b),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto b hp]
  by_cases h : p.log n ≤ p.log b
  · omega
  have up := Nat.pow_log_le_self p hn.ne'
  have lo := Nat.lt_pow_succ_log_self hp.one_lt b
  have gt : b < p^(p.log n) :=
    lo.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have le : p.log n ≤ p.log b + 1 := by
    by_contra! bad
    have a₁ := (Nat.pow_le_pow_right hp.pos
      (show p.log b + 1 + 1 ≤ p.log n by omega)).trans up
    rw [pow_succ] at a₁
    have e := Nat.mul_le_mul_left (p^(p.log b+1)) hp.two_le
    change b < p^(p.log b+1) at lo
    omega
  have one : 0 < (n.choose a).factorization p := by
    rw [Nat.factorization_choose hp ch (Nat.lt_succ_self _)]
    refine Finset.card_pos.mpr ⟨p.log n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega,by omega⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (show a < p^p.log n by omega),
      Nat.mod_eq_of_lt (show n-a < p^p.log n by omega)]
    omega
  omega

/-- The product of r+1 consecutive denominators of the progression. -/
private def AP (a u r : ℕ) : ℕ := ∏ i ∈ range (r+1), (a+u*i)

private lemma AP0 (a u : ℕ) : AP a u 0 = a := by simp [AP]

private lemma APlast (a u r : ℕ) : AP a u (r+1) = AP a u r * (a+u*(r+1)) := by
  unfold AP; rw [prod_range_succ]

private lemma APfirst (a u r : ℕ) : AP a u (r+1) = AP (a+u) u r * a := by
  unfold AP
  rw [prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i hi
  ring

private lemma APcop {a u : ℕ} (h : a.Coprime u) (r : ℕ) : (AP a u r).Coprime u := by
  apply Nat.Coprime.symm
  unfold AP
  apply Nat.Coprime.prod_right
  intro i hi
  exact ((Nat.coprime_add_mul_left_left _ _ _).mpr h).symm

/-- Intersecting consecutive subproducts gives the factorial with no loss from u. -/
private lemma APdvd {a u Z r : ℕ} (h : a.Coprime u)
    (mult : ∀ i ≤ r, a+u*i ∣ Z) : AP a u r ∣ Z * r.factorial := by
  induction r generalizing a with
  | zero => simpa [AP0] using mult 0 le_rfl
  | succ r ih =>
    have h1 := ih h (fun i hi => mult i (by omega))
    have hcop : (a+u).Coprime u := by
      simpa only [Nat.mul_one] using (Nat.coprime_add_mul_left_left a u 1).mpr h
    have h2 := ih hcop (fun i hi => by
      rw [show a+u+u*i=a+u*(i+1) by ring]
      exact mult (i+1) (by omega))
    have d1 : AP a u (r+1) ∣ Z * r.factorial * (a+u*(r+1)) := by
      rw [APlast]
      exact mul_dvd_mul h1 dvd_rfl
    have d2 : AP a u (r+1) ∣ Z * r.factorial * a := by
      rw [APfirst]
      exact mul_dvd_mul h2 dvd_rfl
    apply (APcop h _).dvd_of_dvd_mul_left
    rw [Nat.factorial_succ,show u * (Z * ((r+1) * r.factorial)) =
      Z * r.factorial * (a+u*(r+1)) - Z * r.factorial * a by
      rw [Nat.mul_add, Nat.add_sub_cancel_left]; ring]
    exact Nat.dvd_sub d1 d2

private lemma APsuffix {a u : ℕ} (ha : 0 < a) (r : ℕ) :
    ∃ k ≤ r, r+1 ≤ a+(u+1)*k ∧
      a*(u+1)^r*(r-k).factorial ≤ AP (a+u*k) u (r-k) := by
  induction r with
  | zero => exact ⟨0,le_rfl,by omega,by simp [AP0]⟩
  | succ r ih =>
    obtain ⟨k,hk,fit,low⟩ := ih
    have hk' : r+1-k = r-k+1 := by omega
    have eq : a+u*k+u*(r-k+1) = a+u*(r+1) := by
      rw [Nat.add_assoc, ← Nat.mul_add, show k+(r-k+1)=r+1 by omega]
    have more : a*(u+1)^(r+1)*(r+1-k).factorial ≤ AP (a+u*k) u (r+1-k) := by
      rw [hk', APlast, eq, Nat.factorial_succ, pow_succ]
      have w : (u+1)*(r-k+1) ≤ a+u*(r+1) := by
        have uw : (u+1)*(r-k+1)+(u+1)*k = (u+1)*(r+1) := by
          rw [← Nat.mul_add, show r-k+1+k=r+1 by omega]
        nlinarith only [uw,fit]
      calc
        _ = a*(u+1)^r*(r-k).factorial*((u+1)*(r-k+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul low w
    by_cases fit' : r+1+1 ≤ a+(u+1)*k
    · exact ⟨k,by omega,fit',more⟩
    have h : a+(u+1)*k = r+1 := by omega
    have hkval : a+u*k = r-k+1 := by rw [Nat.add_mul] at h; omega
    refine ⟨k+1,by omega,?_,?_⟩
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hk', APfirst, Nat.factorial_succ] at more
    rw [Nat.add_sub_add_right, show a+u*(k+1)=a+u*k+u by ring]
    have pm : 0 < a+u*k := by omega
    rw [← hkval] at more
    apply Nat.le_of_mul_le_mul_right _ pm
    exact le_trans (le_of_eq (by rw [Nat.mul_assoc, Nat.mul_comm (r-k).factorial])) more

private lemma APgrowth {a u r Z : ℕ} (ha : 0 < a) (h : a.Coprime u) (hZ : 0 < Z)
    (mult : ∀ i ≤ r, a+u*i ∣ Z) : a*(u+1)^r ≤ Z := by
  obtain ⟨k,hk,_,low⟩ := APsuffix (u:=u) ha r
  have dh := APdvd (Z:=Z) (r:=r-k) ((Nat.coprime_add_mul_left_left a u k).mpr h) (by
    intro i hi
    rw [show a+u*k+u*i=a+u*(k+i) by ring]
    exact mult (k+i) (by omega))
  exact Nat.le_of_mul_le_mul_right
    (low.trans (Nat.le_of_dvd (mul_pos hZ (Nat.factorial_pos _)) dh)) (Nat.factorial_pos _)

private lemma share_factor {I : Finset ℕ} {w L c : ℕ} {W : ℕ → ℕ}
    (hw : 0 < w) (hl : 0 < L) (hc : 0 < c) (hW : ∀ i ∈ I, W i ≠ 0)
    (d : w ∣ c * I.lcm W) (overlap : ∀ i ∈ I, Nat.gcd w (W i) ∣ L) :
    w ∣ c * L := by
  have nz : I.lcm W ≠ 0 := by simpa using hW
  rw [← Nat.factorization_prime_le_iff_dvd hw.ne' (by positivity)]
  intro p hp
  have h := Nat.factorization_le_factorization_of_dvd_right (a:=p) d
    hw.ne' (mul_ne_zero hc.ne' nz)
  rw [Nat.factorization_mul hc.ne' nz, Finsupp.coe_add, Pi.add_apply,
    Finset.factorization_lcm hW p] at h
  rw [Nat.factorization_mul hc.ne' hl.ne', Finsupp.coe_add, Pi.add_apply]
  by_cases hwl : w.factorization p ≤ L.factorization p
  · omega
  apply h.trans
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro i hi
  have c := Nat.factorization_le_factorization_of_dvd_right (a:=p) (overlap i hi)
    (Nat.gcd_pos_of_pos_left (W i) hw).ne' hl.ne'
  rw [Nat.factorization_gcd hw.ne' (hW i hi)] at c
  change min (w.factorization p) ((W i).factorization p) ≤ L.factorization p at c
  change (W i).factorization p ≤ _
  omega

private lemma peels_prime {I : Finset ℕ} {W : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (e : p ∣ I.lcm W) : ∃ i ∈ I, p ∣ W i := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at e
    exact False.elim (hp.not_dvd_one e)
  | @insert i I hi ih =>
    rw [Finset.lcm_insert] at e
    rcases hp.dvd_or_dvd_of_dvd_lcm e with left|right
    · exact ⟨i,Finset.mem_insert_self _ _,left⟩
    obtain ⟨j,hj,d⟩ := ih right
    exact ⟨j,Finset.mem_insert_of_mem hj,d⟩

private def atom (W : ℕ → ℕ) (j m i : ℕ) : ℚ := (-1:ℚ)^(i-j) / (W i : ℚ)^m

private lemma clear_sum {W : ℕ → ℕ} {j m D : ℕ} (J : Finset ℕ)
    (hW : ∀ i ∈ J, W i ≠ 0)
    (d : ∀ i ∈ J, W i ∣ D) :
    ∃ z : ℤ, (∑ i ∈ J, atom W j m i) * (D:ℚ)^m = (z:ℚ) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨z,e⟩ := ih (fun k hk => hW k (Finset.mem_insert_of_mem hk))
      (fun k hk => d k (Finset.mem_insert_of_mem hk))
    have nz : W i ≠ 0 := hW i (Finset.mem_insert_self _ _)
    obtain ⟨r,hr⟩ := d i (Finset.mem_insert_self _ _)
    refine ⟨(-1:ℤ)^(i-j) * (r:ℤ)^m + z,?_⟩
    rw [Finset.sum_insert hi,add_mul,e,hr,atom]
    push_cast
    rw [mul_pow]
    field_simp

private lemma peel_sum {W : ℕ → ℕ} {j m i : ℕ} {I J : Finset ℕ}
    (hW : ∀ k ∈ I, W k ≠ 0) (hJI : J ⊆ I) :
    ∃ z : ℤ, (∑ k ∈ J, atom W j m k) * (((I.erase i).lcm W:ℕ):ℚ)^m =
      (z:ℚ) + if i ∈ J then atom W j m i * (((I.erase i).lcm W:ℕ):ℚ)^m else 0 := by
  obtain ⟨z,ez⟩ := clear_sum (W:=W) (j:=j) (m:=m) (D:=(I.erase i).lcm W)
    (J.erase i) (fun k hk => hW k (hJI (Finset.mem_erase.mp hk).2)) (by
      intro k hk
      obtain ⟨a,b⟩ := Finset.mem_erase.mp hk
      exact Finset.dvd_lcm (Finset.mem_erase.mpr ⟨a,hJI b⟩))
  refine ⟨z,?_⟩
  split
  next h => rw [← Finset.sum_erase_add _ _ h, add_mul, ez]
  next h => simpa only [Finset.erase_eq_of_notMem h, add_zero] using ez

private lemma APnaturals (r : ℕ) : 4^r * r.factorial ≤ AP (r+1) 1 r := by
  induction r with
  | zero => simp [AP0]
  | succ r ih =>
    have ep : AP (r+1+1) 1 (r+1) * (r+1) =
        AP (r+1) 1 r * (2*r+2) * (2*r+3) := by
      rw [← APfirst (r+1) 1 (r+1), APlast, APlast]
      ring
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    rw [ep, Nat.factorial_succ,pow_succ]
    calc
      _ = 4^r*r.factorial*(2*r+2)*(2*r+2) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) (by omega)

private def val (u v i : ℕ) := u*i-v

private lemma val_shift {u v i k : ℕ} (hu : v < u) (hi : 1 ≤ i) (hk : i ≤ k) :
    val u v k = val u v i + u*(k-i) := by
  have a := Nat.mul_le_mul_left u hi
  have b := Nat.mul_le_mul_left u hk
  unfold val
  rw [Nat.mul_sub]; omega

private lemma val_cop {u v i : ℕ} (hu : v < u) (hi : 1 ≤ i)
    (cop : Nat.gcd u v = 1) : (val u v i).Coprime u := by
  let d := Nat.gcd (val u v i) u
  have du : d ∣ u := Nat.gcd_dvd_right _ _
  have dv : d ∣ v := by
    have c := Nat.mul_le_mul_left u hi
    have b : d ∣ u*i - (u*i-v) := Nat.dvd_sub (dvd_mul_of_dvd_left du i)
      (Nat.gcd_dvd_left _ _)
    rwa [show u*i-(u*i-v)=v by omega] at b
  have done := Nat.dvd_gcd du dv
  rw [cop] at done
  exact Nat.eq_one_of_dvd_one done

private lemma overlap_gcd {u v i r k : ℕ} (hu : v < u) (cop : Nat.gcd u v = 1)
    (hi : 1 ≤ i) (hik : i < k) (hkr : k-i ≤ r) :
    Nat.gcd (val u v i) (val u v k) ∣ Nat.lcmUpto r := by
  let d := Nat.gcd (val u v i) (val u v k)
  have h1 : d ∣ val u v i := Nat.gcd_dvd_left _ _
  have h2 : d ∣ val u v k := Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_sub h2 h1
  rw [val_shift hu hi hik.le, Nat.add_sub_cancel_left] at h3
  have hcop : Nat.Coprime d u := Nat.Coprime.coprime_dvd_left h1 (val_cop hu hi cop)
  have d' := hcop.dvd_of_dvd_mul_left h3
  apply d'.trans
  exact Finset.dvd_lcm (f:=id) (show k-i ∈ Finset.Icc 1 r by simp;omega)

private lemma special_prime {a u r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hc : a.Coprime u)
    (case' : (u = 1 ∧ a ≤ r) ∨ (u = 2 ∧ a < 2*r)) :
    ∃ p i : ℕ, p.Prime ∧ (u = 2 → p ≠ 2) ∧ i ≤ r ∧ p = a+u*i ∧ a+u*r < 2*p := by
  let n := (a+u*r)/2
  have hn : n ≠ 0 := by unfold n;omega
  obtain ⟨p,hp,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  unfold n at lo up
  rcases case' with ⟨rfl,har⟩|⟨rfl,har⟩
  · exact ⟨p,p-a,hp,by omega,by omega,by omega,by omega⟩
  · have he : p ≠ 2 := by omega
    have odd := hp.odd_of_ne_two he
    have aodd : Odd a := Nat.coprime_two_right.mp hc
    rcases odd with ⟨x,xh⟩
    rcases aodd with ⟨y,yh⟩
    exact ⟨p,(p-a)/2,hp,by omega,by omega,by omega,by omega⟩

private lemma val_positive {u v i : ℕ} (hu : v < u) (hi : 1 ≤ i) : 0 < val u v i := by
  have h := Nat.mul_le_mul_left u hi
  unfold val
  omega

private abbrev T (u v m r j k : ℕ) : ℚ := OMA.S_oeis_a262136.T u v m r j k

private abbrev Q (u v m a b : ℕ) : ℚ := T u v m 1 a b

private def dval (u v i : ℕ) : ℕ := u * i - v

private lemma dval_pos {u v i : ℕ} (hvu : v < u) (hi : 1 ≤ i) : 1 ≤ dval u v i := by
  dsimp [dval]
  have : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  omega

private lemma dval_succ {u v i : ℕ} (hvu : v < u) (hi : 1 ≤ i) :
    dval u v (i + 1) = dval u v i + u := by
  dsimp [dval]
  have : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  have : u * (i + 1) = u * i + u := by ring
  omega

private lemma dval_strictMono {u v i j : ℕ} (hvu : v < u) (hi : 1 ≤ i) (hij : i < j) :
    dval u v i < dval u v j := by
  dsimp [dval]
  have h1 : u ≤ u * i := Nat.le_mul_of_pos_right u hi
  have h2 : u * i < u * j := Nat.mul_lt_mul_of_pos_left hij (by omega)
  omega

private lemma Q_self (u v m a : ℕ) :
    Q u v m a a = 1 / ((dval u v a : ℕ) : ℚ) ^ m := by
  unfold Q T OMA.S_oeis_a262136.T dval
  simp

private lemma Q_split {u v m a p b : ℕ} (hap : a ≤ p) (hpb : p < b) :
    Q u v m a b = Q u v m a p + (-1 : ℚ) ^ (p + 1 - a) * Q u v m (p + 1) b := by
  unfold Q T OMA.S_oeis_a262136.T
  have hunion : Finset.Icc a b = Finset.Icc a p ∪ Finset.Icc (p + 1) b := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a p) (Finset.Icc (p + 1) b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpi : p + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  simp only [one_mul]
  rw [mul_div_assoc', ← pow_add]
  have hexp : p + 1 - a + (i - (p + 1)) = i - a := by omega
  rw [hexp]

private lemma Q_split_one {u v m a b : ℕ} (hab : a < b) :
    Q u v m a b = 1 / ((dval u v a : ℕ) : ℚ) ^ m - Q u v m (a + 1) b := by
  rw [Q_split le_rfl hab, Q_self]
  have h1 : a + 1 - a = 1 := by omega
  rw [h1, pow_one]
  ring

private lemma Q_pair {u v m a : ℕ} :
    Q u v m a (a + 1) =
      1 / ((dval u v a : ℕ) : ℚ) ^ m - 1 / ((dval u v (a + 1) : ℕ) : ℚ) ^ m := by
  rw [Q_split_one (by omega : a < a + 1), Q_self]

private lemma Q_split_two {u v m a b : ℕ} (hab : a + 2 ≤ b) :
    Q u v m a b = Q u v m a (a + 1) + Q u v m (a + 2) b := by
  rw [Q_split (by omega : a ≤ a + 1) (by omega : a + 1 < b)]
  have h2 : a + 1 + 1 - a = 2 := by omega
  rw [h2]
  norm_num

private lemma Q_pair_pos {u v m a : ℕ} (hvu : v < u) (hm : 0 < m) (ha : 1 ≤ a) :
    0 < Q u v m a (a + 1) := by
  rw [Q_pair]
  have hpos : (0 : ℚ) < ((dval u v a : ℕ) : ℚ) ^ m := by
    have : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
    positivity
  have hlt : ((dval u v a : ℕ) : ℚ) ^ m < ((dval u v (a + 1) : ℕ) : ℚ) ^ m := by
    have hlt_base : (dval u v a : ℚ) < (dval u v (a + 1) : ℚ) := by
      exact_mod_cast dval_strictMono hvu ha (by omega)
    exact pow_lt_pow_left₀ hlt_base (Nat.cast_nonneg _) (by omega)
  have hdiv := one_div_lt_one_div_of_lt hpos hlt
  linarith

private lemma Q_pos {u v m : ℕ} (hvu : v < u) (hm : 0 < m) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → 0 < Q u v m a b := by
  intro a b
  induction hlen : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    intro ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Q_self]
      have : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
      positivity
    · rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt2
      · exact Q_pair_pos hvu hm ha
      · rw [Q_split_two (by omega : a + 2 ≤ b)]
        have h1 := Q_pair_pos hvu hm ha
        have h2 := ih (b - (a + 2)) (by omega) rfl (by omega) (by omega)
        linarith

private lemma Q_pair_strictAnti {u v m a c : ℕ} (hvu : v < u) (hm : 0 < m)
    (ha : 1 ≤ a) (hac : a < c) :
    Q u v m c (c + 1) < Q u v m a (a + 1) := by
  rw [Q_pair, Q_pair]
  have expand : ∀ x : ℕ, 1 ≤ x →
      (1 : ℚ) / (x : ℚ) ^ m - 1 / ((x + u : ℕ) : ℚ) ^ m =
        (u : ℚ) * ∑ i ∈ Finset.range m,
          1 / ((x : ℚ) ^ (i + 1) * ((x + u : ℕ) : ℚ) ^ (m - i)) := by
    intro x hx
    have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have hxu_ne : ((x + u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : x + u ≠ 0)
    have hgeom :
        ((x + u : ℕ) : ℚ) ^ m - (x : ℚ) ^ m =
          (u : ℚ) * ∑ i ∈ Finset.range m, ((x + u : ℕ) : ℚ) ^ i * (x : ℚ) ^ (m - 1 - i) := by
      have h := geom_sum₂_mul ((x + u : ℕ) : ℚ) (x : ℚ) m
      have hdiff : ((x + u : ℕ) : ℚ) - (x : ℚ) = (u : ℚ) := by push_cast; ring
      rw [hdiff, mul_comm] at h
      exact h.symm
    have hfrac :
        (1 : ℚ) / (x : ℚ) ^ m - 1 / ((x + u : ℕ) : ℚ) ^ m =
          (((x + u : ℕ) : ℚ) ^ m - (x : ℚ) ^ m) / ((x : ℚ) ^ m * ((x + u : ℕ) : ℚ) ^ m) := by
      field_simp [hx_ne, hxu_ne]
    rw [hfrac, hgeom, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have h1 : (x : ℚ) ^ m = (x : ℚ) ^ (m - 1 - i) * (x : ℚ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : ((x + u : ℕ) : ℚ) ^ m = ((x + u : ℕ) : ℚ) ^ i * ((x + u : ℕ) : ℚ) ^ (m - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2]
    have hxm1 : (x : ℚ) ^ (m - 1 - i) ≠ 0 := pow_ne_zero _ hx_ne
    have hxi1 : (x : ℚ) ^ (i + 1) ≠ 0 := pow_ne_zero _ hx_ne
    have hxui : ((x + u : ℕ) : ℚ) ^ i ≠ 0 := pow_ne_zero _ hxu_ne
    have hxumi : ((x + u : ℕ) : ℚ) ^ (m - i) ≠ 0 := pow_ne_zero _ hxu_ne
    field_simp [hxm1, hxi1, hxui, hxumi]
  rw [dval_succ hvu ha, dval_succ hvu (by omega : 1 ≤ c),
    expand (dval u v a) (dval_pos hvu ha),
    expand (dval u v c) (dval_pos hvu (by omega : 1 ≤ c))]
  have hu_pos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
  refine mul_lt_mul_of_pos_left ?_ hu_pos
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
  have him : i < m := Finset.mem_range.mp hi
  have hda : (0 : ℚ) < (dval u v a : ℚ) := by exact_mod_cast dval_pos hvu ha
  have hdau : (0 : ℚ) < ((dval u v a + u : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < dval u v a + u by have := dval_pos hvu ha; omega)
  have hlt1 : (dval u v a : ℚ) < (dval u v c : ℚ) := by
    exact_mod_cast dval_strictMono hvu ha hac
  have hlt2 : ((dval u v a + u : ℕ) : ℚ) < ((dval u v c + u : ℕ) : ℚ) := by
    have : dval u v a + u < dval u v c + u := by
      have := dval_strictMono hvu ha hac; omega
    exact_mod_cast this
  have hp1 : (dval u v a : ℚ) ^ (i + 1) < (dval u v c : ℚ) ^ (i + 1) :=
    pow_lt_pow_left₀ hlt1 hda.le (by omega)
  have hp2 : ((dval u v a + u : ℕ) : ℚ) ^ (m - i) < ((dval u v c + u : ℕ) : ℚ) ^ (m - i) :=
    pow_lt_pow_left₀ hlt2 hdau.le (by omega)
  have hden_pos : (0 : ℚ) < (dval u v a : ℚ) ^ (i + 1) * ((dval u v a + u : ℕ) : ℚ) ^ (m - i) := by
    positivity
  have hden_lt :
      (dval u v a : ℚ) ^ (i + 1) * ((dval u v a + u : ℕ) : ℚ) ^ (m - i) <
        (dval u v c : ℚ) ^ (i + 1) * ((dval u v c + u : ℕ) : ℚ) ^ (m - i) :=
    mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-- At index 21 the central binomial coefficient has lost a factor of eight,
and its successive ratios are bounded by four. -/
private lemma central_eighth {a : ℕ} (ha : 21 ≤ a) :
    8 * Nat.centralBinom a ≤ 4 ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  | succ a _ ih =>
    have step : Nat.centralBinom (a+1) ≤ 4 * Nat.centralBinom a := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
      rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ 8 * (4 * Nat.centralBinom a) := Nat.mul_le_mul_left _ step
      _ = 8 * Nat.centralBinom a * 4 := by ring
      _ ≤ 4 ^ a * 4 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

private lemma lcm_tiny {r : ℕ} (hr : 14 ≤ r) (hu : r < 42) :
    (r+1)*(r+2)*Nat.lcmUpto r < 4^r := by
  have small : ∀ j : Fin 42, 14 ≤ j.val →
      (j.val+1)*(j.val+2)*Nat.lcmUpto j.val < 4^j.val := by decide +kernel
  exact small ⟨r,hu⟩ hr

private lemma lcm_quadratic {r : ℕ} (hr : 14 ≤ r) :
    (r+1)*(r+2)*Nat.lcmUpto r < 4^r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hu : r < 42
    · exact lcm_tiny hr hu
    let a := r / 2
    let b := r - a
    have ha : 21 ≤ a := by unfold a; omega
    have hab : a ≤ b := by unfold b a; omega
    have hs : r = a+b := by unfold b a; omega
    have bound : 4 * r.choose a ≤ 4^a := by
      have h1 := Nat.choose_le_choose a (show r ≤ 2*a+1 by unfold a; omega)
      rw [Nat.choose_succ_left _ _ (by omega)] at h1
      have h2 := Nat.choose_le_centralBinom (a-1) a
      have h3 := Nat.choose_le_centralBinom a a
      have h4 := central_eighth ha
      omega
    have div : Nat.lcmUpto r ≤ r.choose a * Nat.lcmUpto b :=
      Nat.le_of_dvd (mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos b))
        (lcm_halves (by omega) hs hab)
    have small := ih b (by omega) (by omega)
    have size : (r+1)*(r+2) ≤ (2*(b+1))*(2*(b+2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc
      _ ≤ (2*(b+1))*(2*(b+2))*(r.choose a * Nat.lcmUpto b) := Nat.mul_le_mul size div
      _ = (4 * r.choose a)*((b+1)*(b+2)*Nat.lcmUpto b) := by ring
      _ ≤ 4^a * ((b+1)*(b+2)*Nat.lcmUpto b) := Nat.mul_le_mul_right _ bound
      _ < 4^a * 4^b := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = 4^r := by rw [← pow_add, ← hs]

/-- Removing the first two terms of a progression leaves its tail product. -/
private lemma AP_drop_two {A u r : ℕ} (hr : 2 ≤ r) :
    AP A u r = A*(A+u)*AP (A+u+u) u (r-2) := by
  have h := APfirst A u (r-2+1)
  rw [show r-2+1+1 = r by omega, APfirst (A+u) u (r-2)] at h
  rw [h]
  ring

/-- Even the slowest admissible progression starting at r+3 is too large
for the residual factorial bound. -/
private lemma outer_tail {r : ℕ} (hr : 3 ≤ r) :
    Nat.lcmUpto r * r.factorial < AP (r+3) 1 (r-2) ∧
      (r+1)*Nat.lcmUpto r < 4^r := by
  by_cases hsmall : r < 14
  · have cases : ∀ j : Fin 14, 3 ≤ j.val →
        Nat.lcmUpto j.val * j.val.factorial < AP (j.val+3) 1 (j.val-2) ∧
          (j.val+1)*Nat.lcmUpto j.val < 4^j.val := by decide +kernel
    exact cases ⟨r,hsmall⟩ hr
  have quad := lcm_quadratic (r := r) (by omega)
  constructor
  · have lower := APnaturals r
    rw [AP_drop_two (r := r) (by omega)] at lower
    apply Nat.lt_of_mul_lt_mul_left (a := (r+1)*(r+2))
    rw [← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right quad (Nat.factorial_pos r)).trans_le lower
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right (r+1) (show 0 < r+2 by omega))) quad

/-- Cancel the first two factors against the auxiliary multiplier, then
compare the remaining progression with a tail of the natural numbers. -/
private lemma outer_bound_le {A u r Z : ℕ} (ha : 2 ≤ A) (hu : 1 ≤ u) (hr : 2 ≤ r)
    (hc : A.Coprime u) (small : r = 2 → 5 ≤ A + 2*u) (hz : 0 < Z)
    (hZ : Z ≤ A*(A+u)) (mult : ∀ i ≤ r, A+u*i ∣ Z*Nat.lcmUpto r) :
    (u = 1 ∧ A ≤ r) ∨ (u = 2 ∧ A < 2*r) := by
  have pos := mul_pos hz (Nat.lcmUpto_pos r)
  have high : Z*Nat.lcmUpto r ≤ A*(A+u)*Nat.lcmUpto r :=
    Nat.mul_le_mul_right _ hZ
  have tail : AP (A+u+u) u (r-2) ≤ Nat.lcmUpto r * r.factorial := by
    have prod := Nat.le_of_dvd (mul_pos pos (Nat.factorial_pos r)) (APdvd hc mult)
    have bound := prod.trans (Nat.mul_le_mul_right _ high)
    rw [AP_drop_two hr, Nat.mul_assoc (A*(A+u)) (Nat.lcmUpto r)] at bound
    exact Nat.le_of_mul_le_mul_left bound (by positivity)
  have hr3 : 3 ≤ r := by
    by_contra! h
    have eq : r = 2 := by omega
    have low := small eq
    rw [eq, Nat.sub_self, AP0] at tail
    have two : Nat.lcmUpto 2 * Nat.factorial 2 = 4 := by decide +kernel
    rw [two] at tail
    omega
  obtain ⟨lower, linear⟩ := outer_tail hr3
  have fit : A+u+u < r+3 := by
    by_contra! big
    apply (not_le_of_gt lower)
    refine le_trans ?_ tail
    unfold AP
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    exact Nat.add_le_add big (Nat.mul_le_mul_right _ hu)
  have growth : (u+1)^r ≤ (A+u)*Nat.lcmUpto r := by
    have bound := (APgrowth (by omega) hc pos mult).trans high
    rw [Nat.mul_assoc A (A+u)] at bound
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  have hu3 : u < 3 := by
    by_contra! h
    apply (not_le_of_gt linear)
    exact (Nat.pow_le_pow_left (show 4 ≤ u+1 by omega) r).trans
      (growth.trans (Nat.mul_le_mul_right _ (by omega)))
  omega

private def even_over_odd (z : ℚ) : Prop :=
  ∃ x y : ℤ, Even x ∧ Odd y ∧ z * (y : ℚ) = x

private lemma even_sum {q r : ℚ} (hq : even_over_odd q) (hr : even_over_odd r) :
    even_over_odd (q + r) := by
  obtain ⟨x,y,hx,hy,eq⟩ := hq
  obtain ⟨v,w,hv,hw,er⟩ := hr
  refine ⟨x*w+v*y, y*w, (hx.mul_right w).add (hv.mul_right y), hy.mul hw, ?_⟩
  push_cast
  rw [← eq, ← er]
  ring

private lemma odd_step_power {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    Odd ((dval 2 1 i : ℤ)^m) := by
  apply Odd.pow
  refine ⟨(i : ℤ)-1, ?_⟩
  unfold dval
  omega

/-- Consecutive terms with odd denominators have an even numerator after subtraction. -/
private lemma even_step_pair {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    even_over_odd (Q 2 1 m a (a+1)) := by
  have p := odd_step_power ha m
  have q := odd_step_power (i := a+1) (by omega) m
  have x : (0 : ℚ) < (dval 2 1 a : ℚ) := by
    exact_mod_cast dval_pos (by decide : 1 < 2) ha
  have y : (0 : ℚ) < (dval 2 1 (a+1) : ℚ) := by
    exact_mod_cast dval_pos (by decide : 1 < 2) (by omega : 1 ≤ a+1)
  refine ⟨_, _, q.sub_odd p, p.mul q, ?_⟩
  rw [Q_pair]
  push_cast
  field_simp

/-- Grouping adjacent terms either leaves the positive last term or yields
an even numerator over an odd common denominator. -/
private lemma two_step_alternatives {m : ℕ} (hm : 0 < m) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      1 / (dval 2 1 b : ℚ)^m ≤ Q 2 1 m a b ∨ even_over_odd (Q 2 1 m a b) := by
  intro a b
  induction hlen : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    intro ha hb
    rcases eq_or_lt_of_le hb with rfl | hlt
    · left
      rw [Q_self]
    rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt2
    · exact Or.inr (even_step_pair ha m)
    rw [Q_split_two (by omega : a+2 ≤ b)]
    rcases ih (b - (a+2)) (by omega) rfl (by omega) (by omega) with low | even
    · have pos := Q_pair_pos (by decide : 1 < 2) hm ha
      exact Or.inl (low.trans (le_add_of_nonneg_left pos.le))
    · exact Or.inr (even_sum (even_step_pair ha m) even)

private lemma two_step {u v m a b c : ℕ} (hu : v < u) (hm : 0 < m)
    (cop : Nat.gcd u v = 1) (ha : 1 ≤ a) (hb : a ≤ b) (hc : b < c) (h2 : u = 2) :
    Q u v m a b ≠ Q u v m c c := by
  subst u
  have hv : v = 1 := by
    by_contra! bad
    have z : v = 0 := by omega
    simp [z] at cop
  subst v
  intro eq
  rw [Q_self] at eq
  have hbq : (0 : ℚ) < (dval 2 1 b : ℚ) := by
    exact_mod_cast dval_pos hu (by omega : 1 ≤ b)
  have lt : (dval 2 1 b : ℚ) < (dval 2 1 c : ℚ) := by
    exact_mod_cast dval_strictMono hu (by omega) hc
  rcases two_step_alternatives hm ha hb with low | ⟨x,y,hx,hy,hxy⟩
  · rw [eq] at low
    exact (not_le_of_gt (one_div_lt_one_div_of_lt (pow_pos hbq m)
      (pow_lt_pow_left₀ lt hbq.le hm.ne'))) low
  · have hq : (dval 2 1 c : ℚ)^m ≠ 0 := (pow_pos (hbq.trans lt) m).ne'
    rw [eq, div_mul_eq_mul_div, one_mul, div_eq_iff hq] at hxy
    have hy' : y = x * (dval 2 1 c : ℤ)^m := by exact_mod_cast hxy
    have both : Even y := hy'.symm ▸ hx.mul_right _
    obtain ⟨s,hs⟩ := both
    obtain ⟨t,ht⟩ := hy
    omega

/-- Removing a single term bounds each denominator, regardless of its sign. -/
private lemma cleared_term {u v m a b Z i : ℕ}
    (hu : v < u) (hm : 0 < m) (ha : 1 ≤ a) (hi : i ∈ Icc a b)
    (clear : ∃ z : ℤ, Q u v m a b * (Z : ℚ)^m = (z : ℚ)) :
    val u v i ∣ Z * ((Icc a b).erase i).lcm (val u v) := by
  let I := Icc a b
  let W := val u v
  let D := (I.erase i).lcm W
  have pos (t : ℕ) (ht : t ∈ I) : W t ≠ 0 :=
    (val_positive hu (ha.trans (mem_Icc.mp ht).1)).ne'
  have eq : Q u v m a b = ∑ t ∈ I, atom W a m t := by
    simp only [Q,T,OMA.S_oeis_a262136.T,one_mul,atom,I,W,val]
  obtain ⟨z,hz⟩ := clear
  obtain ⟨w,hw⟩ := peel_sum (m:=m) (i:=i) (j:=a) pos (Subset.refl I)
  rw [if_pos hi, ← eq] at hw
  change Q u v m a b * (D:ℚ)^m = (w:ℚ) + atom W a m i * (D:ℚ)^m at hw
  have e : atom W a m i * ((Z:ℚ) * D)^m =
      (z:ℚ) * (D:ℚ)^m - w * (Z:ℚ)^m := by
    rw [mul_pow, ← hz]
    linear_combination -((Z:ℚ)^m) * hw
  apply (Nat.pow_dvd_pow_iff hm.ne').mp
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(-1:ℤ)^(i-a) * (z*(D:ℤ)^m-w*(Z:ℤ)^m), ?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  change ((Z:ℚ)*D)^m = (W i : ℚ)^m * ((-1:ℚ)^(i-a) * ((z:ℚ)*D^m-w*(Z:ℚ)^m))
  rw [← e,atom]
  have nz := pos i hi
  have sign : (-1:ℚ)^(i-a) * (-1:ℚ)^(i-a) = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination -((Z:ℚ) * D)^m * sign

private lemma common_multiple {u v m a b Z : ℕ} (hu : v < u) (hm : 0 < m)
    (cop : Nat.gcd u v = 1) (ha : 1 ≤ a) (hab : a ≤ b) (hz : 0 < Z)
    (clear : ∃ z : ℤ, Q u v m a b * (Z : ℚ)^m = (z : ℚ)) :
    ∀ i ≤ b-a, val u v a + u*i ∣ Z * Nat.lcmUpto (b-a) := by
  intro i hi
  have e : val u v (a+i) = val u v a + u*i := by
    simpa using val_shift (k:=a+i) hu ha (by omega)
  rw [← e]
  have mem : a+i ∈ Icc a b := by simp; omega
  have ha' : 1 ≤ a+i := by omega
  apply share_factor (val_positive hu ha') (Nat.lcmUpto_pos _) hz
    (fun l hl => (val_positive hu (ha.trans (mem_Icc.mp (mem_erase.mp hl).2).1)).ne')
    (cleared_term hu hm ha mem clear)
  intro l hl
  obtain ⟨ne,hl⟩ := mem_erase.mp hl
  obtain ⟨lb,ub⟩ := mem_Icc.mp hl
  rcases lt_or_gt_of_ne ne with e|e
  · rw [Nat.gcd_comm]
    exact overlap_gcd hu cop (by omega) e (by omega)
  exact overlap_gcd hu cop (by omega) e (by omega)

/-- A prime in the top half of the block cannot be cancelled internally. -/
private lemma forced_prime {u v m a b Z : ℕ} (hu : v < u) (hm : 0 < m)
    (cop : Nat.gcd u v = 1) (ha : 1 ≤ a) (hv : 2 ≤ val u v a) (hb : a < b)
    (clear : ∃ z : ℤ, Q u v m a b * (Z : ℚ)^m = (z : ℚ))
    (cases : (u = 1 ∧ val u v a ≤ b-a) ∨ (u = 2 ∧ val u v a < 2*(b-a))) :
    ∃ p : ℕ, p.Prime ∧ val u v a ≤ p ∧ val u v b < 2*p ∧ p ∣ Z := by
  obtain ⟨p,i,hp,_,hi,he,hbig⟩ :=
    special_prime hv (by omega : 1 ≤ b-a) (val_cop hu ha cop) cases
  have ep : p = val u v (a+i) := by
    rw [val_shift hu ha (by omega : a ≤ a+i), Nat.add_sub_cancel_left, he]
  rw [← val_shift hu ha hb.le] at hbig
  have mem : a+i ∈ Icc a b := by simp; omega
  refine ⟨p,hp,by omega,hbig,?_⟩
  have div := cleared_term hu hm ha mem clear
  rw [← ep] at div
  rcases hp.dvd_mul.mp div with z|d
  · exact z
  obtain ⟨l,hl,pl⟩ := peels_prime hp d
  obtain ⟨ne,hl⟩ := mem_erase.mp hl
  obtain ⟨lb,ub⟩ := mem_Icc.mp hl
  have ll := ha.trans lb
  have below : val u v l < 2*p := by
    rcases eq_or_lt_of_le ub with rfl|lt
    · exact hbig
    exact lt_trans (dval_strictMono hu ll lt) hbig
  obtain ⟨q,hq⟩ := pl
  have nq : q ≠ 0 := by
    intro eq
    have := val_positive hu ll
    rw [hq,eq,Nat.mul_zero] at this
    omega
  have tq : q < 2 := by
    rw [hq, Nat.mul_comm 2 p] at below
    exact Nat.lt_of_mul_lt_mul_left below
  rw [show q=1 by omega, mul_one, ep] at hq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ((dval_strictMono hu ll h).ne hq).elim
  · exact ((dval_strictMono hu (by omega) h).ne hq.symm).elim

private lemma half_drop {u v m a b : ℕ} (hu : v < u) (hm : 0 < m)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    1 / (dval u v a : ℚ)^m - 1 / (dval u v b : ℚ)^m ≤ 2 * Q u v m a b := by
  generalize hw : b - a = w
  induction w using Nat.strong_induction_on generalizing a with
  | h w ih =>
    by_cases h : a+2 ≤ b
    · have h' := ih (b-(a+2)) (by omega) (a:=a+2) (by omega) h rfl
      have step := Q_pair_strictAnti (c:=a+1) hu hm ha (by omega)
      rw [Q_pair, Q_pair] at step
      rw [Q_split_two h, Q_pair]
      linarith
    rcases eq_or_lt_of_le hab with rfl|lt
    · rw [Q_self,sub_self]
      positivity
    have e : b = a+1 := by omega
    rw [e, ← Q_pair]
    linarith [Q_pair_pos hu hm ha]

private lemma singleton_cap {u v m a b c : ℕ} (hu : v < u) (hm : 0 < m)
    (ha : 1 ≤ a) (hb : a+2 ≤ b)
    (he : Q u v m a b = Q u v m c c) :
    dval u v c ≤ dval u v a * (dval u v a + u) := by
  have h := Q_pos (a:=a+2) hu hm (by omega) hb
  rw [Q_split_two hb, Q_pair, Q_self] at he
  have ap := dval_pos hu ha
  have bp := dval_pos hu (by omega : 1 ≤ a+1)
  have bigger := Nat.pow_lt_pow_left (dval_strictMono hu ha (by omega : a < a+1)) hm.ne'
  have gap : (dval u v a : ℚ)^m + 1 ≤ (dval u v (a+1) : ℚ)^m := by
    exact_mod_cast (show dval u v a ^ m + 1 ≤ dval u v (a+1) ^ m from bigger)
  have hlow : (1:ℚ) / ((dval u v a:ℚ)*dval u v (a+1))^m ≤
      1 / (dval u v a : ℚ)^m - 1 / (dval u v (a+1) : ℚ)^m := by
    rw [mul_pow]
    field_simp
    linarith
  rw [← dval_succ hu ha]
  by_contra! bad
  have bq : (dval u v a:ℚ)*dval u v (a+1) < dval u v c := by exact_mod_cast bad
  have hbig := one_div_lt_one_div_of_lt
    (by positivity) (pow_lt_pow_left₀ bq (by positivity) hm.ne')
  linarith

private lemma unit_short {m a b c : ℕ} (hm : 0 < m) (ha : 2 ≤ a)
    (hb : a+3 ≤ b) (hs : a ≤ b-a)
    (four : 4 ∣ c) (hp : ∃ p : ℕ, p.Prime ∧ a ≤ p ∧ b < 2*p ∧ p ∣ c)
    (hc : b < c) (eq : Q 1 0 m a b = Q 1 0 m c c) : False := by
  obtain ⟨p,pr,_,pb,pc⟩ := hp
  have cop : p.Coprime 2 := pr.coprime_iff_not_dvd.mpr (fun dv =>
    (by have := Nat.le_of_dvd (by decide : 0 < 2) dv; omega))
  have d : p * 4 ∣ c := (show p.Coprime 4 from cop.pow_right 2).mul_dvd_of_dvd_of_dvd pc four
  have bc : 2*b < c := by have := Nat.le_of_dvd (by omega : 0 < c) d; omega
  have drop := half_drop (by decide : 0 < 1) hm (by omega : 1 ≤ a) (by omega : a ≤ b)
  rw [eq,Q_self] at drop
  simp only [dval,one_mul,Nat.sub_zero] at drop
  have t : 2 ≤ (2:ℚ)^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 1 ≤ m from hm)
  have ab' : 2 * (a:ℚ)^m ≤ (b:ℚ)^m := calc
    _ ≤ (2*(a:ℚ))^m := by rw [mul_pow]; gcongr
    _ ≤ _ := by gcongr; exact_mod_cast (show 2*a ≤ b by omega)
  have bc' : 2 * (b:ℚ)^m < (c:ℚ)^m := calc
    _ ≤ (2*(b:ℚ))^m := by rw [mul_pow]; gcongr
    _ < _ := pow_lt_pow_left₀ (by exact_mod_cast bc) (by positivity) hm.ne'
  have bpos : 0 < b := by omega
  have cpos : 0 < c := by omega
  have ablo : (2:ℚ) / (b:ℚ)^m ≤ 1 / (a:ℚ)^m := by
    field_simp
    linarith
  have off : (2:ℚ) / (c:ℚ)^m < 1 / (b:ℚ)^m := by
    field_simp
    linarith
  simp only [div_eq_mul_inv, one_mul] at ablo off drop
  linarith only [ablo, off, drop]

private lemma pair_first {u v m a c d : ℕ}
    (hu : v < u) (hm : 0 < m) (cop : Nat.gcd u v = 1)
    (ha : 1 ≤ a) (hv : 2 ≤ val u v a) (hac : a+1 < c) (hcd : c+2 ≤ d)
    (eq : Q u v m a (a+1) = Q u v m c d) : False := by
  let W := val u v
  let Z := W a * W (a+1)
  have pa : 0 < W a := val_positive hu ha
  have pb : 0 < W (a+1) := val_positive hu (by omega)
  have ac : W a < W c := dval_strictMono hu ha (by omega)
  have bc : W (a+1) < W c := dval_strictMono hu (by omega) hac
  have hc : 1 ≤ c := by omega
  have hz : 0 < Z := mul_pos pa pb
  have hZ : Z ≤ W c * (W c + u) := Nat.mul_le_mul ac.le (by omega)
  have clear : ∃ z : ℤ, Q u v m c d * (Z:ℚ)^m = (z:ℚ) := by
    rw [← eq,Q_pair]
    refine ⟨(W (a+1):ℤ)^m - (W a:ℤ)^m,?_⟩
    change (1/(W a:ℚ)^m - 1/(W (a+1):ℚ)^m) * ((W a * W (a+1):ℕ):ℚ)^m = _
    push_cast
    rw [mul_pow]
    field_simp
  change 2 ≤ W a at hv
  have hv' : 2 ≤ val u v c := le_trans hv ac.le
  have small : d-c=2 → 5 ≤ W c+2*u := by omega
  have cases := outer_bound_le hv' (by omega : 1 ≤ u) (by omega : 2 ≤ d-c)
    (val_cop hu hc cop) small hz hZ (common_multiple hu hm cop hc (by omega) hz clear)
  obtain ⟨p,hp,low,_,dvd⟩ := forced_prime hu hm cop hc hv' (by omega) clear cases
  change W c ≤ p at low
  rcases hp.dvd_mul.mp dvd with ea|eb
  · have := Nat.le_of_dvd pa ea; omega
  · have := Nat.le_of_dvd pb eb; omega

private lemma single_last {u v m a b c : ℕ}
    (hu : v < u) (hm : 0 < m) (cop : Nat.gcd u v = 1)
    (ha : 1 ≤ a) (hv : 2 ≤ val u v a) (hb : a+3 ≤ b) (hc : b < c)
    (spec : Odd u → ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ u * i - v) ↔
      (∃ i ∈ Finset.Icc c c, 2 ^ e ∣ u * i - v))
    (eq : Q u v m a b = Q u v m c c) : False := by
  have hz : 0 < val u v c := val_positive hu (by omega)
  have clear : ∃ z : ℤ, Q u v m a b * (val u v c:ℚ)^m = (z:ℚ) := by
    refine ⟨1, ?_⟩
    rw [eq,Q_self]
    change 1 / (val u v c : ℚ)^m * (val u v c:ℚ)^m = _
    push_cast
    field_simp
  have cap : val u v c ≤ val u v a * (val u v a + u) :=
    singleton_cap hu hm ha (by omega) eq
  have cases := outer_bound_le hv (by omega : 1 ≤ u) (by omega : 2 ≤ b-a)
    (val_cop hu ha cop) (by omega) hz cap (common_multiple hu hm cop ha (by omega) hz clear)
  have prime := forced_prime hu hm cop ha hv (by omega) clear cases
  rcases cases with ⟨rfl,hs⟩|⟨h2,_⟩
  · obtain rfl : v = 0 := by omega
    have four : 4 ∣ c := by
      have sp := spec (by decide) 2
      simp only [one_mul,Nat.sub_zero,show (2:ℕ)^2=4 by decide, Icc_self,
        mem_singleton, exists_eq_left] at sp
      apply sp.mp
      exact ⟨4*((a+3)/4), mem_Icc.mpr (by omega), dvd_mul_right _ _⟩
    simp only [val,one_mul,Nat.sub_zero] at hv hs prime
    exact unit_short hm hv hb hs four prime hc eq
  · exact two_step hu hm cop ha (by omega) hc h2 eq

theorem short_blocks : OMA.R_oeis_a262136_R1_H2_R1.H1 := by
  intro u v m hu hm cop _ a b c d ha hv hab hbc hcd lengths spec eq
  rcases lengths with ⟨rfl,h⟩|⟨h,h'⟩
  · exact pair_first hu hm cop ha hv hbc h eq
  rcases eq_or_lt_of_le hcd with rfl|cd
  · exact single_last hu hm cop ha hv h hbc spec eq
  have hd : d = c+1 := by omega
  subst d
  change Q u v m a b = Q u v m c (c+1) at eq
  rw [Q_split_two (by omega : a+2 ≤ b)] at eq
  have ps := Q_pos (a:=a+2) hu hm (by omega) (by omega : a+2 ≤ b)
  have lt := Q_pair_strictAnti (c:=c) hu hm ha (by omega)
  linarith

end Block262136

theorem OMA.solution : OMA.R_oeis_a262136_R1_H2_R1.H1 :=
  Block262136.short_blocks
