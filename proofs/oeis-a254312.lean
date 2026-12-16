import OMAStatements.S_oeis_a254312

namespace ApproxWork
open Polynomial

def coreP {R : Type} [Semiring R] (x : R) := (x+2)^11 * (x+3)^14 * (x+4)^9 * (5*x+12)^2 * (17*x^2+102*x+144) * (19*x^2+108*x+144)

def env {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (t : R) := (|t-2|+1/1000)^11 * (|t-3|+1/1000)^14 * (|t-4|+1/1000)^9 * (|5*t-12|+5/1000)^2 * (|17*(t-3)^2-9|+34/1000) * (|19*(t-3)^2+6*(t-3)-9|+44/1000)

set_option maxRecDepth 10000 in
lemma boxQ : ∀ i : Fin 2000, let t : ℚ := 2 + i.val/1000; 2 * 4^20 * env t ≤ t^20 := by decide +kernel

lemma env_cast (t : ℚ) : ((env t : ℚ):ℝ) = env (t:ℝ) := by unfold env; push_cast; rfl

set_option maxHeartbeats 1000000 in
lemma eval_neg_bound (x : ℝ) (hx : x ∈ Set.Icc 2 4) : 2 * 4^20 * |coreP (-x)| ≤ x^20 := by
  by_cases h : x = 4
  · subst x; norm_num [coreP]
  let i := ⌊1000*(x-2)⌋₊
  have hx2 := hx.1
  have hx4 := lt_of_le_of_ne hx.2 h
  have hi : i<2000 := (Nat.floor_lt (by positivity)).2 (by norm_num; linarith)
  have h0 : (i:ℝ) ≤ 1000*(x-2) := Nat.floor_le (by linarith)
  have h1 : 1000*(x-2) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  let t : ℝ := 2 + i/1000
  have ht : t ≤ x ∧ x ≤ t+1/1000 := by dsimp [t]; constructor <;> linarith
  have ht2 : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hlin (k a : ℝ) (hk : 0 ≤ k) : |k*x-a| ≤ |k*t-a|+k/1000 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le (k*t-a),le_abs_self (k*t-a), mul_le_mul_of_nonneg_left ht.1 hk, mul_le_mul_of_nonneg_left ht.2 hk]
  have hs : |(x-3)^2 - (t-3)^2| ≤ 2/1000 := by
    rw [sq_sub_sq,abs_mul]
    calc _ ≤ (2:ℝ)*(1/1000) := mul_le_mul (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]) (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]) (abs_nonneg _) (by norm_num)
         _ = _ := by ring
  have hquad (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : |a*(x-3)^2+b*(x-3)-9| ≤ |a*(t-3)^2+b*(t-3)-9|+(2*a+b)/1000 := by
    rw [abs_le] at hs ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht.1 hb,mul_le_mul_of_nonneg_left ht.2 hb,mul_le_mul_of_nonneg_left hs.1 ha,mul_le_mul_of_nonneg_left hs.2 ha,le_abs_self (a*(t-3)^2+b*(t-3)-9),neg_abs_le (a*(t-3)^2+b*(t-3)-9)]
  have hb := (Rat.cast_le (K := ℝ)).mpr (boxQ ⟨i,hi⟩)
  dsimp only at hb
  push_cast [env_cast] at hb
  have hb' : 2 * 4^20 * env t ≤ t^20 := hb
  refine le_trans ?_ (hb'.trans (pow_le_pow_left₀ (by linarith) ht.1 _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold coreP env
  simp only [abs_mul,abs_pow]
  rw [show -x+2 = -(x-2) by ring, show -x+3 = -(x-3) by ring, show -x+4 = -(x-4) by ring, show 5*(-x)+12 = -(5*x-12) by ring, show 17*(-x)^2+102*(-x)+144 = 17*(x-3)^2-9 by ring, show 19*(-x)^2+108*(-x)+144 = 19*(x-3)^2+6*(x-3)-9 by ring]
  simp only [abs_neg]
  have h2 := hlin 1 2 (by norm_num)
  have h3 := hlin 1 3 (by norm_num)
  have h4 := hlin 1 4 (by norm_num)
  have h5 := hlin 5 12 (by norm_num)
  have h6 := hquad 17 0 (by norm_num) (by norm_num)
  have h7 := hquad 19 6 (by norm_num) (by norm_num)
  norm_num only [one_mul,zero_mul,add_zero] at h2 h3 h4 h6
  norm_num1 at h6 h7
  gcongr <;> first | assumption | linarith only [h2,h3,h4,h5,h6,h7]

lemma common (n : ℕ) : ∃ M : ℕ, 0 < M ∧ M ≤ 4^n ∧ ∀ i, 0 < i → i ≤ n → i ∣ M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine ⟨1, by decide, Nat.one_le_pow _ _ (by decide), ?_⟩
      intro i h1 h2
      have : i = 1 := by omega
      simp [this]
    let b := (n+1)/2
    let a := n/2
    have hb : b < n := by dsimp [b]; omega
    have hab : a+b=n := by dsimp [a,b]; omega
    obtain ⟨M,hM,hMb,hdiv⟩ := ih b hb
    refine ⟨M * n.choose a, Nat.mul_pos hM (Nat.choose_pos (by omega)), ?_, ?_⟩
    · have hc : n.choose a ≤ 2^(n-1) := by obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega); exact Nat.choose_succ_le_two_pow _ _
      refine (Nat.mul_le_mul hMb hc).trans ?_
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide); dsimp [b]; omega
    intro i hi hin
    by_cases hib : i ≤ b
    · exact dvd_mul_of_dvd_left (hdiv _ hi hib) _
    have hn' : i + (n-i) = n := by omega
    rw [← hn', Nat.add_choose_eq, Finset.mul_sum]
    apply Finset.dvd_sum
    rintro ⟨j,k⟩ hjk
    have hj : j+k=a := by simpa using hjk
    dsimp only at *
    cases j with
    | zero => rw [Nat.choose_eq_zero_of_lt (show n-i < k by omega), mul_zero, mul_zero]; exact dvd_zero _
    | succ j =>
      obtain ⟨z,hz⟩ := hdiv (j+1) (by omega) (by dsimp [a,b] at *; omega)
      have hrec : i.choose (j+1) * (j+1) = i * (i-1).choose j := by
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        exact (Nat.add_one_mul_choose_eq i j).symm
      refine ⟨z * (i-1).choose j * (n-i).choose k, ?_⟩
      rw [hz]; linear_combination z * (n-i).choose k * hrec

lemma scale_pos (b : ℕ) (p : Polynomial ℕ) (i : ℕ) : (p.comp (C b * X)).coeff i = p.coeff i * b^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp,coeff_add,hp,hq,add_mul]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]; simp only [coeff_monomial]; split <;> simp_all

set_option maxHeartbeats 1000000 in
lemma testscale (b : ℕ) (hb : b ∈ Finset.Icc 2 4) : C (b^20) ∣ coreP (C b * X : Polynomial ℕ) := by
  simp only [Finset.mem_Icc] at hb
  obtain ⟨hl,hu⟩ := hb
  interval_cases b
  · use (X+1)^11 * (2*X+3)^14 * (X+2)^9 * (10*X+12)^2 * (68*X^2+204*X+144) * (76*X^2+216*X+144)
    simp [coreP]; ring
  · use (3*X+2)^11 * (X+1)^14 * (3*X+4)^9 * (5*X+4)^2 * (17*X^2+34*X+16) * (19*X^2+36*X+16)
    simp [coreP]; ring
  · use (2*X+1)^11 * (4*X+3)^14 * (X+1)^9 * (5*X+3)^2 * (34*X^2+51*X+18) * (19*X^2+27*X+9)
    simp [coreP]; ring

lemma scaled (b m : ℕ) (p : Polynomial ℕ) (hp : p = (X+3)*(coreP X)^(2*m)) (hsc : C (b^20) ∣ coreP (C b * X : Polynomial ℕ)) (j : ℕ) : b^(40*m) ∣ p.coeff j*b^j := by
  obtain ⟨q,hq⟩ := hsc
  rw [← scale_pos, hp, mul_comp,pow_comp]
  have he : (coreP (X:Polynomial ℕ)).comp (C b * X) = coreP (C b * X) := by simp [coreP, pow_comp,add_comp,mul_comp]
  rw [he,hq,mul_pow,← C_pow,← pow_mul,show 20*(2*m)=40*m by omega, mul_left_comm, coeff_C_mul]
  exact dvd_mul_right _ _

lemma coeff_pos_mul {p q : Polynomial ℕ} {i j : ℕ} (h : 0 < p.coeff i) (g : 0 < q.coeff j) : 0 < (p*q).coeff (i+j) := by
  rw [coeff_mul]
  exact (Nat.mul_pos h g).trans_le (Finset.single_le_sum (f := fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2) (fun _ _ => Nat.zero_le _) (show (i,j) ∈ _ by simp))

lemma generalized (P : Polynomial ℕ) (m : ℕ) (hp : P = (X+3)*(coreP X)^(2*m)) : P.natDegree < 80*m+2 ∧ 0 < P.coeff (40*m) ∧ P.eval 1 ≤ 2^(2+184*m) ∧ ∀ x : ℝ, P.eval₂ (Nat.castRingHom ℝ) (-x) = (3-x)*(coreP (-x))^(2*m) := by
  subst P
  have hdeg : (coreP (X : Polynomial ℕ)).natDegree = 40 := by unfold coreP; compute_degree!
  have hne : coreP (X : Polynomial ℕ) ≠ 0 := fun h => by simp [h] at hdeg
  constructor
  · apply Nat.lt_of_le_of_lt (Polynomial.natDegree_mul_le ..)
    have h1 : (X+3 : Polynomial ℕ).natDegree ≤ 1 := by compute_degree
    rw [Polynomial.natDegree_pow, hdeg]; omega
  constructor
  · let Q := (coreP (X:Polynomial ℕ))^m
    have hz : 0 < Q.coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      simp only [Q,coreP,eval_pow,eval_mul,eval_add,eval_ofNat,eval_X]
      apply Nat.pow_pos; decide
    have hl : 0 < Q.coeff (40*m) := by
      have hdegQ : Q.natDegree = 40*m := by simp [Q,hdeg,Nat.mul_comm]
      rw [← hdegQ,coeff_natDegree]; exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hne))
    rw [show 2*m=m+m by omega,pow_add]
    simpa only [zero_add] using coeff_pos_mul (p:=X+3) (i:=0) (by simp) (coeff_pos_mul hz hl)
  constructor
  · have hc : coreP (1:ℕ) ≤ 2^92 := by decide
    have he : ((coreP (X : Polynomial ℕ)).eval 1) = coreP (1:ℕ) := by simp [coreP]
    rw [eval_mul,eval_add,eval_pow,he]
    simp only [eval_X,eval_ofNat]
    rw [pow_add,show 184*m = 92*(2*m) by omega, pow_mul (2:ℕ) 92]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  · intro x; simp only [coreP, eval₂_pow,eval₂_mul,eval₂_add,eval₂_X,eval₂_ofNat]; ring

lemma coeffAt (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ∈ p.support
  · rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum; simp only [one_pow,mul_one]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · simp [notMem_support_iff.mp hi]

def ps {K : Type} [Field K] (lg : K → K) (k : ℤ) := if k = 0 then lg else fun x => x^k / (k:K)

lemma diff_p (k : ℤ) (x : ℝ) (hx : 0 < x) : HasDerivAt (ps Real.log k) (x^k / x) x := by
  by_cases hk : k=0
  · subst k; simpa [ps] using Real.hasDerivAt_log hx.ne'
  simp only [ps,if_neg hk]
  have h' := (hasDerivAt_zpow k x (Or.inl hx.ne')).div_const (k:ℝ)
  apply h'.congr_deriv
  rw [zpow_sub₀ hx.ne', zpow_one]
  field_simp

lemma for_poly (p : Polynomial ℕ) (d B : ℕ) (hd : p.natDegree < B) (x : ℝ) (hx : 0 < x) : HasDerivAt (fun z : ℝ => ∑ j ∈ Finset.range B, ((p.coeff j:ℝ) * (-1:ℝ)^j) * ps Real.log ((j:ℤ)-d) z) (p.eval₂ (Nat.castRingHom ℝ) (-x) / x^d / x) x := by
  apply (HasDerivAt.fun_sum (u:=Finset.range B) (fun i _ => (diff_p ((i:ℤ)-d) x hx).const_mul ((p.coeff i:ℝ)*(-1:ℝ)^i))).congr_deriv
  rw [p.eval₂_eq_sum_range' _ hd _, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_sub₀ hx.ne',zpow_natCast,zpow_natCast]
  push_cast
  ring

lemma single_int (b M w d j : ℕ) (hb : 0 < b) (hscale : b^d ∣ w*b^j) (hne : j ≠ d) (hdiv : ((j:ℤ)-d).natAbs ∣ M) : ∃ z : ℤ, (M:ℝ)*((w:ℝ)*(-1:ℝ)^j*ps Real.log ((j:ℤ)-d) b)=z := by
  have hh : (j:ℤ)-d ≠ 0 := by omega
  obtain ⟨t,ht⟩ := hscale
  have hM : (j:ℤ)-d ∣ (M:ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)
  obtain ⟨s,hs⟩ := hM
  use t * ((-1:ℤ)^j) * s
  simp only [ps,if_neg hh,zpow_sub₀ (by positivity : (b:ℝ) ≠ 0),zpow_natCast]
  have ha : (w:ℝ)*b^j = b^d*t := by exact_mod_cast ht
  have hb' : (M:ℝ) = ((j:ℝ)-d)*s := by exact_mod_cast hs
  push_cast
  rw [hb']
  field_simp [sub_ne_zero.mpr (by exact_mod_cast hne : (j:ℝ)≠d)]
  linear_combination (s:ℝ)*ha

lemma sumint (m M b : ℕ) (p : Polynomial ℕ) (hb : 0 < b)
    (hscale : ∀ j, b^(40*m) ∣ p.coeff j * b^j)
    (hM : ∀ i, 0 < i → i ≤ 40*m+1 → i ∣ M) :
    ∃ z : ℤ, (M:ℝ)*(∑ j ∈ Finset.range (80*m+2), ((p.coeff j:ℝ)*(-1:ℝ)^j)*ps Real.log ((j:ℤ)-(40*m:ℕ)) b) = M*(p.coeff (40*m):ℝ)*Real.log b + z := by
  let B := Finset.range (80*m+2)
  let d := 40*m
  have hd : d ∈ B := Finset.mem_range.mpr (by dsimp [d]; omega)
  let g (j : ℕ) : ℝ := (M:ℝ)*((p.coeff j:ℝ)*(-1:ℝ)^j*ps Real.log ((j:ℤ)-(d:ℕ)) b)
  have h (j:ℕ) (hj : j ∈ B.erase d) : ∃ z : ℤ, g j=z := by
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hj
    apply single_int b M _ d j hb (hscale _) hn
    have hi' := Finset.mem_range.mp hi
    apply hM <;> dsimp [d] at * <;> omega
  choose Z hZ using h
  refine ⟨∑ j ∈ (B.erase d).attach, Z j.val j.property, ?_⟩
  rw [Finset.mul_sum]
  change (∑ j ∈ B, g j) = _
  rw [← Finset.sum_erase_add _ _ hd, ← Finset.sum_attach (B.erase d) g]
  have hsign : (-1:ℝ)^d = 1 := by dsimp [d]; rw [pow_mul]; norm_num
  have hg : g d = M*(p.coeff (40*m):ℝ)*Real.log b := by simp [g,hsign,ps,d,mul_assoc]
  rw [hg,add_comm,Int.cast_sum]; congr 1
  exact Finset.sum_congr rfl (fun j _ => hZ j.val j.property)

lemma bridge (m : ℕ) (f : ℝ → ℝ)
    (hder : ∀ x, 0<x → HasDerivAt f ((3-x)*coreP (-x)^(2*m)/x^(40*m)/x) x) :
    0 ≤ f 3-f 2 ∧ f 3-f 2 ≤ 1/(4^(40*m)*2^(2*m)) ∧ f 4-f 3 ≤ 0 ∧ -(f 4-f 3) ≤ 1/(4^(40*m)*2^(2*m)) := by
  have hper (x:ℝ) (hx : x ∈ Set.Icc 2 4) : |(3-x)*coreP (-x)^(2*m)/x^(40*m)/x| ≤ 1/(4^(40*m)*2^(2*m)) := by
    have htwo := hx.1
    have hfour := hx.2
    have h := pow_le_pow_left₀ (by positivity) (eval_neg_bound x hx) (2*m)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,show 20*(2*m) = 40*m by omega] at h
    rw [abs_div,abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos (by linarith : 0<x)]
    field_simp
    have hdiff : |3-x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hh := mul_le_mul_of_nonneg_right hdiff (by positivity : (0:ℝ) ≤ 2 ^ (2*m)*4^(40*m)*|coreP (-x)|^(2*m))
    nlinarith only [hh,h,mul_le_mul_of_nonneg_left htwo (pow_nonneg (by linarith : 0 ≤ x) (40*m)), pow_nonneg (by linarith : 0 ≤ x) (40*m)]
  have mv (a : ℝ) (ha : 2 ≤ a) : ∃ x ∈ Set.Ioo a (a+1), f (a+1) - f a = (3-x)*coreP (-x)^(2*m)/x^(40*m)/x := by
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f _ (by linarith : a<a+1) (fun y hy => (hder y (by linarith [hy.1])).continuousAt.continuousWithinAt) (fun y hy => hder y (by linarith [hy.1]))
    exact ⟨x,hx, by simpa using he.symm⟩
  obtain ⟨x,hx,he⟩ := mv 2 (by norm_num)
  obtain ⟨y,hy,hf⟩ := mv 3 (by norm_num)
  norm_num at hx he hy hf
  rw [he,hf]
  have hx' : 0 ≤ coreP (-x)^(2*m) := by rw [pow_mul']; positivity
  have hy' : 0 ≤ coreP (-y)^(2*m) := by rw [pow_mul']; positivity
  have h1 := (abs_le.mp (hper x ⟨hx.1.le,by linarith [hx.2]⟩)).2
  have h2 := (abs_le.mp (hper y ⟨by linarith [hy.1],hy.2.le⟩)).1
  refine ⟨?_,h1,?_,by linarith only [h2]⟩
  · have hx0 : 0 < x := by linarith [hx.1]
    exact div_nonneg (div_nonneg (mul_nonneg (by linarith [hx.2]) hx') (by positivity)) hx0.le
  · have := hy.1; exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy') (by positivity)) (by linarith)

lemma mainmath (m n v M C : ℕ) (hm : 20 ≤ m) (hn : n ≤ v) (hv : v < 400*(m+1)) (hmv : 400*m ≤ v)
    (hM : 0 < M) (hMb : M ≤ 4^(40*m+1)) (hc : 0 < C) (hCb : C ≤ 2^(2+184*m))
    (f : ℝ → ℝ) (hInt : ∀ b : ℕ, 2 ≤ b → b ≤ 4 → ∃ z : ℤ, (M:ℝ)*f b = M*C*Real.log b + z)
    (hF : 0 ≤ f 3-f 2 ∧ f 3-f 2 ≤ 1/(4^(40*m)*2^(2*m)) ∧ f 4-f 3 ≤ 0 ∧ -(f 4-f 3) ≤ 1/(4^(40*m)*2^(2*m)))
    (h : (3:ℕ)^v < 2^(n+v)) : 1/((2:ℝ)^v-1) ≤ ((n+v:ℕ):ℝ)*Real.log 2 - v*Real.log 3 := by
  let L := ((n+v:ℕ):ℝ)*Real.log 2 - v*Real.log 3
  have hlog : 0 < L := by
    have h' : (3:ℝ)^v < 2^(n+v) := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    dsimp [L]; simpa only [Real.log_pow,sub_pos] using this
  obtain ⟨z₂,h₂⟩ := hInt 2 (by decide) (by decide)
  obtain ⟨z₃,h₃⟩ := hInt 3 (by decide) (by decide)
  obtain ⟨z₄,h₄⟩ := hInt 4 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₄
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h₄
  norm_num only [Nat.cast_ofNat] at h₄
  let z : ℤ := ((v:ℤ)-n)*(z₃-z₂) - n*(z₄-z₃)
  have heq : (z:ℝ) = (M:ℝ)*C*L + (M:ℝ)*(((v:ℝ)-n)*(f 3-f 2) - n*(f 4-f 3)) := by
    dsimp [z,L]; push_cast
    linear_combination ((v:ℝ)-n)*h₂-(v:ℝ)*h₃+(n:ℝ)*h₄
  obtain ⟨ha,hb,hd,he⟩ := hF
  have hvn : 0 ≤ (v:ℝ)-n := by exact_mod_cast (Int.sub_nonneg.mpr (show (n:ℤ) ≤ v by exact_mod_cast hn))
  have hnneg := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) hd).trans (mul_nonneg hvn ha))
  have hz : 0 < (z:ℝ) := heq ▸ add_pos_of_pos_of_nonneg (mul_pos (by positivity) hlog) (mul_nonneg (by positivity) hnneg)
  have hzr : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by exact_mod_cast (show (0:ℤ) < z by exact_mod_cast hz))
  have hden : 8 * v ≤ 2^(2*m) := by
    suffices 3200*(m+1) ≤ 2^(2*m) by omega
    clear * - hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [show 2*(m+1) = 2*m+2 by omega,pow_add]; omega
  have hden' : 8*(v:ℝ) ≤ 2^(2*m) := by exact_mod_cast hden
  have hMr : (M:ℝ) ≤ 4^(40*m)*4 := by rw [← pow_succ]; exact_mod_cast hMb
  have hs : ((v:ℝ)-n)*(f 3-f 2)-n*(f 4-f 3) ≤ v/(4^(40*m)*2^(2*m)) := by
    simp only [div_eq_mul_inv,one_mul] at hb he ⊢
    linarith only [mul_le_mul_of_nonneg_left hb hvn, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]
  have hs' := mul_le_mul hMr hs hnneg (by positivity)
  have hhalf : (4:ℝ)^(40*m)*4*((v:ℝ)/(4^(40*m)*2^(2*m))) ≤ 1/2 := by
    field_simp; nlinarith [mul_le_mul_of_nonneg_left hden' (by positivity : 0 ≤ (4:ℝ)^(40*m))]
  have hLC : 1 ≤ 2*((M:ℝ)*C)*L := by linarith [hs'.trans hhalf]
  have hpow : 2*(M*C) + 1 ≤ 2^v := by
    have hmc := Nat.mul_le_mul hMb hCb
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add] at hmc
    have hle : 2 + (2*(40*m+1) + (2+184*m)) ≤ v := by omega
    have hpl := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    rw [pow_add (2:ℕ) 2] at hpl
    nlinarith [Nat.mul_pos hM hc]
  have hp' : 2*((M:ℝ)*C)+1 ≤ 2^v := by exact_mod_cast hpow
  have hpos : 0 < (M:ℝ)*C := by positivity
  apply (div_le_iff₀ (by linarith : (0:ℝ) < 2^v-1)).2
  change 1 ≤ L * _
  nlinarith [mul_le_mul_of_nonneg_right hp' hlog.le]

lemma largeLog (n v : ℕ) (hv : 20000 < v) (hn : n ≤ v) (h : (3:ℕ)^v < 2^(n+v)) : 1/((2:ℝ)^v-1) ≤ ((n+v:ℕ):ℝ)*Real.log 2 - v*Real.log 3 := by
  let m := v/400
  let p : Polynomial ℕ := (X+3)*(coreP X)^(2*m)
  obtain ⟨hdeg,hpos,hval,hev⟩ := generalized p m rfl
  obtain ⟨M,hM,hMb,hdiv⟩ := common (40*m+1)
  let f (z : ℝ) := ∑ j ∈ Finset.range (80*m+2), ((p.coeff j:ℝ)*(-1:ℝ)^j)*ps Real.log ((j:ℤ)-(40*m:ℕ)) z
  apply mainmath m n v M (p.coeff (40*m)) (by dsimp [m]; omega) hn (by dsimp [m]; omega) (by dsimp [m]; omega) hM hMb hpos ((coeffAt _ _).trans hval) f _ _ h
  · intro b hl hu
    exact sumint m M b p (by omega) (scaled b m p rfl (testscale b (Finset.mem_Icc.mpr ⟨hl,hu⟩))) hdiv
  · apply bridge m f
    intro x hx
    have hd := for_poly p (40*m) (80*m+2) hdeg x hx
    rw [hev] at hd
    exact hd

lemma gap {n v : ℕ} (hv : 0 < v) (h : (3:ℕ)^v < 2^(n+v)) : (3:ℕ)^v+2^n ≤ 2^(n+v)+1 := by
  by_cases hn : v < n
  · have hu : (3:ℕ)^v ≤ 2^v * 2^v := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
    have hn' : (2:ℕ)^v * 2 ≤ 2^n := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hn
    have hv' : 2 ≤ 2^v := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v from hv) : 2^1 ≤ 2^v)
    rw [pow_add]; nlinarith [Nat.mul_le_mul_right (2^v) hn', Nat.mul_le_mul_left (2^n) hv']
  by_cases h18 : v < 18
  · have small : ∀ i j : Fin 18, 0 < j.val → 3^j.val < 2^(i.val+j.val) → 3^j.val+2^i.val ≤ 2^(i.val+j.val)+1 := by decide
    exact small ⟨n,by omega⟩ ⟨v,h18⟩ hv h
  have hf : 1/((2:ℝ)^v-1) ≤ ((n+v:ℕ):ℝ)*Real.log 2 - v*Real.log 3 := by
    by_cases hlarge : 20000 < v
    · exact largeLog n v hlarge (by omega) h
    have logp (a b i j : ℕ) (ha : 0 < a) (hh : a^i < b^j) : (i:ℝ)*Real.log a < (j:ℝ)*Real.log b := by
      have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
      have hh' : (a:ℝ)^i < b^j := by exact_mod_cast hh
      simpa only [Real.log_pow] using Real.log_lt_log (pow_pos ha' i) hh'
    have h1 := logp 2 3 50508 31867 (by decide) (by decide +kernel)
    have h2 := logp 3 2 47468 75235 (by decide) (by decide +kernel)
    have h3 := logp 3 2 v (n+v) (by decide) h
    push_cast at h1 h2 h3
    have hlo := mul_lt_mul_of_pos_left h1 (by exact_mod_cast hv : (0:ℝ)<v)
    have hhi := mul_lt_mul_of_pos_left h2 (by exact_mod_cast hv : (0:ℝ)<v)
    have hlg := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hc : (50508*(v:ℝ))*Real.log 2 < (31867*(n+v:ℝ))*Real.log 2 := by linarith only [hlo,h3]
    have hd : 50508*v < 31867*(n+v) := by exact_mod_cast (lt_of_mul_lt_mul_right hc hlg.le)
    have hg : 75235*v+1 ≤ 47468*(n+v) := by omega
    have hg' : 75235*(v:ℝ)+1 ≤ 47468*(n+v:ℝ) := by exact_mod_cast hg
    have hh := mul_le_mul_of_nonneg_right hg' hlg.le
    have hl : 1/((2:ℝ)^v-1) ≤ 1/200000 := by
      have hpow : (2:ℝ)^18 ≤ 2^v := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr; linarith
    push_cast; linarith only [hl,hhi,hh,Real.log_two_gt_d9]
  have hq : 0 < (3 : ℝ)^v := by positivity
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2^(n+v) / 3^v)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hd : (1 : ℝ) / (2^v - 1) ≤ (2^(n+v) - 3^v) / 3^v := by
    rw [sub_div, div_self hq.ne']; exact hf.trans hlog
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) hv.ne')) hq, pow_add] at hd
  have hg : (3 : ℝ)^v + 2^n ≤ 2^n * 2^v := by
    by_contra! hg
    nlinarith only [mul_lt_mul_of_pos_right hg (by positivity : 0 < (2 : ℝ)^v), hd]
  rw [← pow_add] at hg
  have hg' : (3 : ℕ)^v + 2^n ≤ 2^(n+v) := by exact_mod_cast hg
  omega
end ApproxWork

namespace Rows
open OMA.S_oeis_a254312

def c (r e : ℕ) := if r % 2 = 0 then (if e % 2 = 0 then 1 else 2) else 0
lemma modThree (j : ℕ) : 2^j % 3 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; split <;> split <;> omega
lemma congruence (r e t : ℕ) : (2^e * t + 2) % 3 = 2^r % 3 ↔ (t + c r e) % 3 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, modThree, modThree]
  unfold c
  split <;> split <;> omega
lemma c_le (r e : ℕ) : c r e ≤ 2 := by unfold c; split_ifs <;> decide
lemma sign (j : ℕ) : (-1 : ℤ)^j = if j % 2 = 0 then 1 else -1 := by
  split <;> rename_i h
  · exact (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega : j % 2 = 1)).neg_one_pow
lemma inner (r e k : ℕ) :
    (6 : ℤ)*k - (3 - (-1 : ℤ)^e)*(1 - (-1 : ℤ)^(r+1))/2 = 2*(3*(k:ℤ)-c r e) := by
  simp only [sign, c]
  split_ifs <;> omega
lemma beatty_lo (r : ℕ) : r+1 ≤ a (r+1) := by
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3/2))).2
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num : (3:ℝ)/2 ≤ 3)) (by positivity)
lemma pv_eq (r u : ℕ) (hu : u%2=1) : padicValNat 2 (2^r*u) = r := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ u), add_zero, padicValNat.prime_pow]
lemma row_rec {r e t m : ℕ} (he : r+1 ≤ e) (ht : 0<t)
    (h : 3*m + 2^r = 2^e *t + 2) : padicValNat 2 (3*m-2) = r := by
  let s := 2^(e-(r+1))*t
  have hs : 0<s := Nat.mul_pos (Nat.two_pow_pos _) ht
  have hf : 2^e*t = 2^r*(2*s) := by
    dsimp [s]
    rw [← mul_assoc 2, ← pow_succ', ← mul_assoc, ← pow_add]
    congr 2
    omega
  have heq : 3*m-2 = 2^r*(2*s-1) := by
    rw [hf] at h
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  exact heq ▸ pv_eq r _ (by omega)
lemma entry_formula (r k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ A (r+1) k = (m:ℤ) ∧
      padicValNat 2 (3*m-2) = r ∧
      3*(m:ℤ)+2^r=2^(a (r+1))*(3*(k:ℤ)-c r (a (r+1)))+2 := by
  let e := a (r+1)
  let t := 3*k-c r e
  have hcK : c r e < 3*k := (c_le r e).trans_lt ((by decide : 2<3).trans_le (Nat.le_mul_of_pos_right _ hk))
  have ht : 0<t := Nat.sub_pos_of_lt hcK
  have htc : t+c r e = 3*k := Nat.sub_add_cancel hcK.le
  have hmod := (congruence r e t).2 (by rw [htc]; omega)
  have hl : r+1 ≤ e := beatty_lo r
  have hbig := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ e by omega)).trans (Nat.le_mul_of_pos_right (2^e) ht)
  let m := (2^e*t+2-2^r)/3
  have heq : 3*m+2^r = 2^e*t+2 := by dsimp [m]; omega
  have hm : 0 < m := by omega
  have h2 : 3*(m:ℤ)+2^r=2^e*t+2 := by exact_mod_cast heq
  have h3 : (t:ℤ) + c r e = 3*(k:ℤ) := by exact_mod_cast htc
  rw [show (t:ℤ) = 3*(k:ℤ)-c r e by omega] at h2
  refine ⟨m,hm,?_,row_rec hl ht heq,h2⟩
  unfold A
  rw [inner, pow_succ (2:ℤ)]
  change (2^e*(2*(3*(k:ℤ)-c r e))-2^r*2+4)/6 = (m:ℤ)
  rw [show 2^e*(2*(3*(k:ℤ)-c r e))-2^r*2+4 = 6*(m:ℤ) by linear_combination -2*h2]
  omega
lemma injA : Set.InjOn (fun p : ℕ × ℕ => A p.1 p.2) {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2} := by
  rintro ⟨r,k⟩ hr ⟨s,l⟩ hs h
  obtain ⟨hr,hk⟩ : 0<r ∧ 0<k := hr
  obtain ⟨hs,hl⟩ : 0<s ∧ 0<l := hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨m,_,hm,hv,he⟩ := entry_formula r k hk
  obtain ⟨j,_,hj,hw,hf⟩ := entry_formula s l hl
  change A (r+1) k = A (s+1) l at h
  have hmj : m = j := by exact_mod_cast hm.symm.trans (h.trans hj)
  subst j
  rw [hw] at hv
  subst s
  have ha := mul_left_cancel₀ (by positivity : (2:ℤ)^(a (r+1)) ≠ 0) (add_right_cancel (he.symm.trans hf))
  have hkl : k=l := by omega
  subst l
  rfl
lemma decomp (x : ℕ) (hx : 0 < x) : ∃ u, u%2=1 ∧ x=2^(padicValNat 2 x)*u := by
  obtain ⟨u,hu⟩ := (padicValNat_dvd_iff_le (p:=2) hx.ne').mpr (Nat.le_refl (padicValNat 2 x))
  refine ⟨u,?_,hu⟩
  by_contra! h
  have hd : 2^(padicValNat 2 x + 1) ∣ x := by
    obtain ⟨s,hs⟩ : 2 ∣ u := by omega
    exact ⟨s,by rw [pow_succ,mul_assoc,← hs,← hu]⟩
  have := (padicValNat_dvd_iff_le (p:=2) hx.ne').mp hd
  omega
lemma step_nf (m r : ℕ) (hm : 0 < m) (hr : r = padicValNat 2 (3*m-2)) : ∃ v q : ℕ, 0<v ∧ q%2=1 ∧ 3*m+2^r=2^(r+v)*q+2 ∧ 6*S m = 3+(3:ℚ)^v*q := by
  obtain ⟨u,hu,hfac⟩ := decomp (3*m-2) (by omega)
  rw [← hr] at hfac
  obtain ⟨q,hq,hf⟩ := decomp (1+u) (by omega)
  let v := padicValNat 2 (1+u)
  change 1+u=2^v*q at hf
  have hv : 0 < v := by
    by_contra! h
    have hv' : v=0 := by omega
    rw [hv',pow_zero,one_mul] at hf
    omega
  have he1 : 3*(4*m-3)+1 = 2^(2+r)*u := by rw [pow_add,mul_assoc,← hfac]; omega
  have hF : F (4*m-3) = u := by simp [F,he1,pv_eq _ _ hu]
  refine ⟨v,q,hv,hq,?_,?_⟩
  · rw [pow_add,mul_assoc,← hf,mul_add,mul_one,← hfac]; omega
  · simp only [S,hF]
    change 6*((3+(3/2:ℚ)^v*(1+u:ℕ))/6) = _
    rw [hf]; push_cast; rw [div_pow]; field_simp
lemma beatty_cmp (r v : ℕ) : a (r+1) ≤ r+v ↔ 2^(r+1+v) < (3:ℕ)^v := by
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have h : 0 ≤ ((r+1:ℕ):ℝ)*Real.log 3/Real.log (3/2) := by positivity
  have h2 : (0:ℝ) < 2^(r+1+v) := by positivity
  have h3 : (0:ℝ) < 3^v := by positivity
  rw [← Nat.lt_succ_iff,a,Nat.floor_lt h,div_lt_iff₀ hl]
  have hr : (2:ℝ)^(r+1+v) < 3^v ↔ 2^(r+1+v) < (3:ℕ)^v := by exact_mod_cast Iff.rfl
  rw [← hr, ← Real.log_lt_log_iff h2 h3,Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num)]
  push_cast
  constructor <;> intro hh <;> linarith
lemma range_char (m r v q : ℕ) (hv : 0<v) (hq : q%2=1)
    (he : 3*m+2^r=2^(r+v)*q+2) (hs : 6*S m = 3+(3:ℚ)^v*q) :
    (m:ℚ) < S m ↔ 2^(r+1+v) < (3:ℕ)^v := by
  have he' : 3*(m:ℚ)+2^r=2^(r+v)*q+2 := by exact_mod_cast he
  have he2 : (2:ℚ)^(r+1+v)=2*2^(r+v) := by rw [show r+1+v = (r+v)+1 by omega,pow_succ']
  have hpar : (3:ℕ)^v % 2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have hne : (3:ℕ)^v ≠ 2^(r+1+v) := by rw [show r+1+v = (r+v)+1 by omega,pow_succ]; omega
  constructor
  · intro ha; by_contra! hb
    have hg := ApproxWork.gap hv (lt_of_le_of_ne hb hne)
    have hg' : (3:ℚ)^v+2^(r+1) ≤ 2^(r+1+v)+1 := by exact_mod_cast hg
    have hm := mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg (α:=ℚ) q)
    rw [he2,pow_succ] at hm
    have hp : (1:ℚ) ≤ 2^r := one_le_pow₀ (by norm_num)
    have hq' : (1:ℚ) ≤ q := by exact_mod_cast (by omega : 1≤q)
    nlinarith only [hm,he',hs,ha,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq'),hq']
  · intro ha
    have h' : (2:ℚ)^(r+1+v) < 3^v := by exact_mod_cast ha
    have hh := mul_lt_mul_of_pos_right h' (show (0:ℚ)<q by exact_mod_cast (by omega : 0<q))
    rw [he2] at hh
    have hp : (1:ℚ) ≤ 2^r := one_le_pow₀ (by norm_num)
    linarith only [he',hs,hh,hp]
lemma rowIff (r v q m : ℕ) (hq : q%2=1) (he : 3*m+2^r=2^(r+v)*q+2) :
    (∃ k : ℕ, 0<k ∧ A (r+1) k=(m:ℤ)) ↔ a (r+1) ≤ r+v := by
  let e := a (r+1)
  have hqpos : 0<q := by omega
  have hprod : 0<2^(r+v)*q := by positivity
  have hdvd : 2^e ∣ 2^(r+v)*q ↔ e ≤ r+v := by rw [padicValNat_dvd_iff_le hprod.ne',pv_eq _ _ hq]
  change _ ↔ e ≤ _
  rw [← hdvd]
  have he' : 3*(m:ℤ)+2^r=2^(r+v)*q+2 := by exact_mod_cast he
  constructor
  · rintro ⟨k,hk,hkm⟩
    let t := 3*k-c r e
    have ht : t+c r e=3*k := Nat.sub_add_cancel ((c_le _ _).trans (le_trans (by decide : 2≤3) (Nat.le_mul_of_pos_right _ hk)))
    have ht' : (t:ℤ)+c r e = 3*(k:ℤ) := by exact_mod_cast ht
    obtain ⟨j,_,hj,_,ha⟩ := entry_formula r k hk
    have hjm : j=m := by exact_mod_cast hj.symm.trans hkm
    subst j
    change _ = (2:ℤ)^e*(3*(k:ℤ)-c r e)+2 at ha
    rw [show 3*(k:ℤ)-c r e = t by omega] at ha
    refine ⟨t,?_⟩
    exact_mod_cast (show (2:ℤ)^(r+v)*q=2^e*t by omega)
  · rintro ⟨t,ht⟩
    have ht0 : 0 < t := by
      by_contra! h
      have h' : t=0 := by omega
      rw [h',mul_zero] at ht
      omega
    have hg : (2^e*t+2)%3 = 2^r%3 := by rw [← ht,← he]; omega
    have hd := (congruence r e t).mp hg
    let k := (t+c r e)/3
    have hke : t+c r e = 3*k := by dsimp [k]; omega
    have hk : 0<k := by omega
    obtain ⟨j,_,hj,_,ha⟩ := entry_formula r k hk
    refine ⟨k,hk,?_⟩
    change _ = (2:ℤ)^e*(3*(k:ℤ)-c r e)+2 at ha
    have hke' : (t:ℤ)+c r e=3*k := by exact_mod_cast hke
    rw [show 3*(k:ℤ)-c r e = t by omega] at ha
    have ht' : (2:ℤ)^(r+v)*q=2^e*t := by exact_mod_cast ht
    rw [hj]
    omega
lemma criterion (r m : ℕ) (hm : 0 < m) (hr : r = padicValNat 2 (3*m-2)) : (m:ℚ) < S m ↔ ∃ k : ℕ, 0 < k ∧ A (r+1) k=(m:ℤ) := by
  obtain ⟨v,q,hv,hq,he,hs⟩ := step_nf m r hm hr
  rw [range_char m r v q hv hq he hs, rowIff r v q m hq he,beatty_cmp]
end Rows

open Rows OMA.S_oeis_a254312

theorem OMA.solution : type_of% @OMA.S_oeis_a254312.main := by
  refine ⟨injA,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨n,k⟩, h, rfl⟩
    obtain ⟨hn,hk⟩ : 0<n ∧ 0<k := h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨m,hm,he,hv,_⟩ := entry_formula r k hk
    change 1 ≤ A (r+1) k ∧ ((A (r+1) k : ℤ):ℚ) < S (A (r+1) k).toNat
    rw [he]
    simpa using And.intro (show 1 ≤ (m:ℤ) by omega) ((criterion r m hm hv.symm).2 ⟨k,hk,he⟩)
  · intro z hz
    obtain ⟨hz,hS⟩ : 1 ≤ z ∧ (z:ℚ) < S z.toNat := hz
    lift z to ℕ using (by omega)
    have hm : 0 < z := by omega
    simp only [Int.toNat_natCast, Int.cast_natCast] at hS
    obtain ⟨k,hk,he⟩ := (criterion _ z hm rfl).1 hS
    exact ⟨(_,k),⟨Nat.succ_pos _,hk⟩,he⟩
