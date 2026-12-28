import OMAReductions.R_oeis_a062730_R3_H1_R1

-- Reduction oeis-a062730.R3.H1.R1.H2.R1 of step oeis-a062730.R3.H1.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a062730_R3_H1_R1_H2_R1

open Finset OMA.R_oeis_a062730_R3

/-!
# Equally spaced arithmetic progressions in Pascal rows

Source: OEIS A062730. The earlier R2.H1.R1 reduction excludes d = 4,5,6
on the left half by locating a sign change. Here a divided difference
gives a short integer interval for the offset, with a second bound at
the top of the range. We use the cross-products identity of @yuka30240.

Put x = r-2j, where j is the middle column. For a specified spacing d
we take s to be twice the integer part of (d²+2)/3 and e = x²-r-s.
The equation has the form e (q + x² b) = a. Each sign certificate is
an expansion in nonnegative variables. Since e is even, it is at least
two. Comparing a with multiples of q bounds both e and r. This reduces
a possible exception to a few values of x and e, with r and j determined.
-/

private lemma window {r j s K R : ℕ} (hj : 2*j ≤ r) (hs : Even s)
    {a q b : ℤ} (ha : 0 < a) (hq : 0 < q) (hb : 0 ≤ b)
    (lo : 0 < K*q-a) (hi : R ≤ r → 0 < 2*q-a)
    (he : (((r:ℤ)-2*j)^2-r-s)*(q+((r:ℤ)-2*j)^2*b) = a) :
    2 ≤ (r-2*j)^2-r-s ∧ (r-2*j)^2-r-s < K ∧ r < R := by
  let x : ℤ := r - 2*(j:ℤ)
  have ep : Even (x^2-r-s) := by
    obtain ⟨u, hu⟩ := hs
    have hu' : (s:ℤ) = (u:ℤ)+u := by exact_mod_cast hu
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self x
    refine ⟨m-x-j-u, ?_⟩
    dsimp [x] at hm ⊢
    linear_combination hm - hu'
  have le : q ≤ q+x^2*b := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hb)
  have pos : 0 < x^2-r-s := pos_of_mul_pos_left (he.trans_gt ha) (hq.le.trans le)
  have l : 2 ≤ x^2-r-s := by obtain ⟨u, hu⟩ := ep; omega
  have lower := mul_le_mul l le hq.le pos.le
  have hR : r < R := by
    by_contra! h
    have := hi h
    change (x^2-r-s)*(q+x^2*b) = a at he
    omega
  have k : x^2-r-s < K := by
    by_contra! h
    have := mul_le_mul h le hq.le pos.le
    change (x^2-r-s)*(q+x^2*b) = a at he
    omega
  have cas : ((r-2*j : ℕ) : ℤ)^2 = x^2 := by
    rw [Nat.cast_sub hj]; push_cast; rfl
  rw [← Nat.cast_pow] at cas
  omega

private lemma productCast {v d : ℕ} (h : d ≤ v) :
    (v.descFactorial d : ℤ) = ∏ i ∈ range d, ((v : ℤ)-i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), ih (by omega),
      Finset.prod_range_succ, mul_comm]

private lemma cross {r i j k d : ℕ} (ij : i < j) (jk : j < k) (kr : k ≤ r)
    (a : j-i = d) (b : k-j = d) (hap : 2*r.choose j = r.choose i + r.choose k) :
    2 * (r-j+d).descFactorial d * (j+d).descFactorial d =
    j.descFactorial d * (j+d).descFactorial d +
      (r-j+d).descFactorial d * (r-j).descFactorial d := by
  have e := cross_products r i j k ij jk kr hap
  rw [a,b, show r-i = r-j+d by omega, show k=j+d by omega] at e
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  linear_combination d.factorial^2 * e


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude4 {r j : ℕ} (hr : 300 < r) (hj : 4 ≤ j) (hk : 2*(j+4) ≤ r)
    (eq : 2 * (r-j+4).descFactorial 4 * (j+4).descFactorial 4 =
    j.descFactorial 4 * (j+4).descFactorial 4 +
      (r-j+4).descFactorial 4 * (r-j).descFactorial 4) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 32*n^5 + 320*n^4 + 864*n^3 + 64*n^2
     - 2048*n - 1536
  let q : ℤ := n^6 + 11*n^5 + 50*n^4 + 192*n^3
     + 616*n^2 + 976*n + 512
  let b : ℤ := 2*n^4 + 6*n^3 + n^2*x^2 - 40*n^2
     + 3*n*x^2 - 132*n + 2*x^2 - 88
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (2:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 301 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+301 :=
      ⟨n-301, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(12:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 4 ≤ r-j+4 by omega),
      productCast (show 4 ≤ j+4 by omega), productCast hj,
      productCast (show 4 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -4*e
  obtain ⟨p1, p2, p3⟩ := window (s:=12) (K:=2) (r:=r) (j:=j) (by omega)
    ⟨6, by decide⟩ ha hq hb lo hi he
  omega

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude5 {r j : ℕ} (hr : 300 < r) (hj : 5 ≤ j) (hk : 2*(j+5) ≤ r)
    (eq : 2 * (r-j+5).descFactorial 5 * (j+5).descFactorial 5 =
    j.descFactorial 5 * (j+5).descFactorial 5 +
      (r-j+5).descFactorial 5 * (r-j).descFactorial 5) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 2240*n^7 + 35200*n^6 + 203904*n^5 + 480000*n^4
     - 344128*n^3 - 4010112*n^2 - 4712192*n + 741888
  let q : ℤ := 25*n^8 + 400*n^7 + 3160*n^6 + 21920*n^5
     + 127056*n^4 + 484992*n^3 + 1073472*n^2 + 1135616*n
     + 368384
  let b : ℤ := 100*n^6 + 560*n^5 + 110*n^4*x^2 - 4360*n^4
     + 560*n^3*x^2 - 32704*n^3 + 20*n^2*x^4 - 184*n^2*x^2
     - 67296*n^2 + 16*n*x^4 + 736*n*x^2 - 106560*n
     + x^6 - 152*x^4 + 7632*x^2 - 133504
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (2:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 301 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+301 :=
      ⟨n-301, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(18:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 5 ≤ r-j+5 by omega),
      productCast (show 5 ≤ j+5 by omega), productCast hj,
      productCast (show 5 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -256*e
  obtain ⟨p1, p2, p3⟩ := window (s:=18) (K:=2) (r:=r) (j:=j) (by omega)
    ⟨9, by decide⟩ ha hq hb lo hi he
  omega

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude6 {r j : ℕ} (hr : 300 < r) (hj : 6 ≤ j) (hk : 2*(j+6) ≤ r)
    (eq : 2 * (r-j+6).descFactorial 6 * (j+6).descFactorial 6 =
    j.descFactorial 6 * (j+6).descFactorial 6 +
      (r-j+6).descFactorial 6 * (r-j).descFactorial 6) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 12*n^10 + 2132*n^9 + 46256*n^8 + 459784*n^7
     + 2440268*n^6 + 4127908*n^5 - 21427336*n^4 - 99514624*n^3
     - 86121600*n^2 + 94924800*n + 105062400
  let q : ℤ := 9*n^10 + 195*n^9 + 2338*n^8 + 25072*n^7
     + 229880*n^6 + 1576996*n^5 + 7316828*n^4 + 20587624*n^3
     + 31742272*n^2 + 23783040*n + 6681600
  let b : ℤ := 60*n^8 + 508*n^7 + 118*n^6*x^2 - 4640*n^6
     + 858*n^5*x^2 - 58544*n^5 + 60*n^4*x^4 - 2276*n^4*x^2
     - 220700*n^4 + 204*n^3*x^4 - 6756*n^3*x^2 - 845252*n^3
     + 9*n^2*x^6 - 1572*n^2*x^4 + 109852*n^2*x^2 - 3584888*n^2
     + 27*n*x^6 - 5244*n*x^4 + 323544*n*x^2 - 6675072*n
     + 18*x^6 - 3528*x^4 + 209952*x^2 - 3768192
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (4:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 314 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+314 :=
      ⟨n-314, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(24:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 6 ≤ r-j+6 by omega),
      productCast (show 6 ≤ j+6 by omega), productCast hj,
      productCast (show 6 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -256*e
  obtain ⟨p1, p2, p3⟩ := window (s:=24) (K:=4) (r:=r) (j:=j) (by omega)
    ⟨12, by decide⟩ ha hq hb lo hi he
  have cert : ∀ a : Fin 19, ∀ b : Fin 4,
      let z := a.val
      let m := z^2-24-b.val
      let h := (m-z)/2
      300 < m → 6 ≤ h → 2*(h+6) ≤ m →
      2*(m-h+6).descFactorial 6 * (h+6).descFactorial 6 ≠
        h.descFactorial 6 * (h+6).descFactorial 6 +
        (m-h+6).descFactorial 6 * (m-h).descFactorial 6 := by decide +kernel
  have cut : r-2*j < 19 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have bad := cert ⟨r-2*j, cut⟩ ⟨(r-2*j)^2-r-24, p2⟩
  dsimp only at bad
  rw [show (r-2*j)^2-24-((r-2*j)^2-r-24) = r by omega,
      show (r-(r-2*j))/2 = j by omega] at bad
  exact bad hr hj hk eq

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude7 {r j : ℕ} (hr : 300 < r) (hj : 7 ≤ j) (hk : 2*(j+7) ≤ r)
    (eq : 2 * (r-j+7).descFactorial 7 * (j+7).descFactorial 7 =
    j.descFactorial 7 * (j+7).descFactorial 7 +
      (r-j+7).descFactorial 7 * (r-j).descFactorial 7) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 18816*n^11 + 569856*n^10 + 8912512*n^9 + 82498304*n^8
     + 344736384*n^7 - 338480128*n^6 - 8409951872*n^5 - 27430764800*n^4
     - 14136640512*n^3 + 104202455040*n^2 + 170235648000*n + 15054336000
  let q : ℤ := 49*n^12 + 1372*n^11 + 24892*n^10 + 375648*n^9
     + 4660208*n^8 + 47273408*n^7 + 354827712*n^6 + 1803750656*n^5
     + 6008321152*n^4 + 12533544960*n^3 + 14862210048*n^2 + 10257960960*n
     + 5677516800
  let b : ℤ := 490*n^10 + 5684*n^9 + 1519*n^8*x^2 - 53788*n^8
     + 14616*n^7*x^2 - 1048768*n^7 + 1484*n^6*x^4 - 77672*n^6*x^2
     - 6598144*n^6 + 8680*n^5*x^4 - 467712*n^5*x^2 - 45864384*n^5
     + 511*n^4*x^6 - 87416*n^4*x^4 + 6561248*n^4*x^2 - 336761024*n^4
     + 2380*n^3*x^6 - 533952*n^3*x^4 + 42037824*n^3*x^2 - 1366431616*n^3
     + 42*n^2*x^8 - 6292*n^2*x^6 - 323200*n^2*x^4 + 78397248*n^2*x^2
     - 2804140288*n^2 + 36*n*x^8 - 2144*n*x^6 - 1078592*n*x^4
     + 122781184*n*x^2 - 3317266944*n + x^10 - 428*x^8
     + 69168*x^6 - 5203264*x^4 + 177875456*x^2 - 2177399808
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (2:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 301 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+301 :=
      ⟨n-301, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(34:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 7 ≤ r-j+7 by omega),
      productCast (show 7 ≤ j+7 by omega), productCast hj,
      productCast (show 7 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -4096*e
  obtain ⟨p1, p2, p3⟩ := window (s:=34) (K:=2) (r:=r) (j:=j) (by omega)
    ⟨17, by decide⟩ ha hq hb lo hi he
  omega

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude8 {r j : ℕ} (hr : 300 < r) (hj : 8 ≤ j) (hk : 2*(j+8) ≤ r)
    (eq : 2 * (r-j+8).descFactorial 8 * (j+8).descFactorial 8 =
    j.descFactorial 8 * (j+8).descFactorial 8 +
      (r-j+8).descFactorial 8 * (r-j).descFactorial 8) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 672*n^13 + 26304*n^12 + 591776*n^11 + 8167872*n^10
     + 59733472*n^9 + 142751040*n^8 - 1111755808*n^7 - 10961386432*n^6
     - 32104899584*n^5 + 31773236736*n^4 + 331544195072*n^3 + 401356922880*n^2
     - 181138227200*n - 305070080000
  let q : ℤ := n^14 + 35*n^13 + 882*n^12 + 17656*n^11
     + 292488*n^10 + 4143616*n^9 + 45335936*n^8 + 360157120*n^7
     + 2046054304*n^6 + 8008078144*n^5 + 20612325632*n^4 + 36377695744*n^3
     + 52321421312*n^2 + 56126013440*n + 25850675200
  let b : ℤ := 14*n^12 + 210*n^11 + 63*n^10*x^2 - 2000*n^10
     + 765*n^9*x^2 - 56732*n^9 + 100*n^8*x^4 - 6322*n^8*x^2
     - 541224*n^8 + 828*n^7*x^4 - 57088*n^7*x^2 - 5946176*n^7
     + 63*n^6*x^6 - 11200*n^6*x^4 + 859440*n^6*x^2 - 65231104*n^6
     + 413*n^5*x^6 - 97768*n^5*x^4 + 8899552*n^5*x^2 - 438297760*n^5
     + 14*n^4*x^8 - 3170*n^4*x^6 + 51312*n^4*x^4 + 28373472*n^4*x^2
     - 1783037376*n^4 + 50*n^3*x^8 - 11480*n^3*x^6 + 131072*n^3*x^4
     + 100916288*n^3*x^2 - 5129188864*n^3 + n^2*x^10 - 464*n^2*x^8
     + 88680*n^2*x^6 - 9055232*n^2*x^4 + 489661568*n^2*x^2 - 11058864640*n^2
     + 3*n*x^10 - 1532*n*x^8 + 290016*n*x^6 - 25067968*n*x^4
     + 971742976*n*x^2 - 13896437760*n + 2*x^10 - 1032*x^8
     + 193376*x^6 - 16018816*x^4 + 562614272*x^2 - 6562250752
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (4:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 340 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+340 :=
      ⟨n-340, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(44:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 8 ≤ r-j+8 by omega),
      productCast (show 8 ≤ j+8 by omega), productCast hj,
      productCast (show 8 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -256*e
  obtain ⟨p1, p2, p3⟩ := window (s:=44) (K:=4) (r:=r) (j:=j) (by omega)
    ⟨22, by decide⟩ ha hq hb lo hi he
  have cert : ∀ a : Fin 20, ∀ b : Fin 4,
      let z := a.val
      let m := z^2-44-b.val
      let h := (m-z)/2
      300 < m → 8 ≤ h → 2*(h+8) ≤ m →
      2*(m-h+8).descFactorial 8 * (h+8).descFactorial 8 ≠
        h.descFactorial 8 * (h+8).descFactorial 8 +
        (m-h+8).descFactorial 8 * (m-h).descFactorial 8 := by decide +kernel
  have cut : r-2*j < 20 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have bad := cert ⟨r-2*j, cut⟩ ⟨(r-2*j)^2-r-44, p2⟩
  dsimp only at bad
  rw [show (r-2*j)^2-44-((r-2*j)^2-r-44) = r by omega,
      show (r-(r-2*j))/2 = j by omega] at bad
  exact bad hr hj hk eq

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude9 {r j : ℕ} (hr : 300 < r) (hj : 9 ≤ j) (hk : 2*(j+9) ≤ r)
    (eq : 2 * (r-j+9).descFactorial 9 * (j+9).descFactorial 9 =
    j.descFactorial 9 * (j+9).descFactorial 9 +
      (r-j+9).descFactorial 9 * (r-j).descFactorial 9) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 108*n^16 + 95328*n^15 + 4664592*n^14 + 140695200*n^13
     + 2655452424*n^12 + 29462704800*n^11 + 174113672016*n^10 + 53308166240*n^9
     - 8045646024084*n^8 - 56922002660352*n^7 - 97608255703744*n^6 + 499085108757504*n^5
     + 2483702789761152*n^4 + 3227338214383616*n^3 - 3177692540697600*n^2 - 11152680979046400*n
     - 4386215007360000
  let q : ℤ := 81*n^16 + 3456*n^15 + 114192*n^14 + 2909232*n^13
     + 62661024*n^12 + 1184958456*n^11 + 17780546064*n^10 + 202796069712*n^9
     + 1734396337600*n^8 + 10783209941268*n^7 + 47871976944072*n^6 + 156772224813712*n^5
     + 402978283749792*n^4 + 814787853008832*n^3 + 1193712789941632*n^2 + 1085563015914240*n
     + 400852301299200
  let b : ℤ := 1512*n^14 + 28224*n^13 + 9324*n^12*x^2 - 262944*n^12
     + 138240*n^11*x^2 - 10489248*n^11 + 21816*n^10*x^4 - 1579248*n^10*x^2
     - 142117896*n^10 + 234432*n^9*x^4 - 19185672*n^9*x^2 - 2262906816*n^9
     + 21942*n^8*x^6 - 4160280*n^8*x^4 + 323131152*n^8*x^2 - 34443438384*n^8
     + 189312*n^7*x^6 - 47131296*n^7*x^4 + 4751149488*n^7*x^2 - 341177775392*n^7
     + 9240*n^6*x^8 - 2535504*n^6*x^6 + 109062384*n^6*x^4 + 22252060096*n^6*x^2
     - 2257009249836*n^6 + 54720*n^5*x^8 - 16187088*n^5*x^6 + 714010144*n^5*x^4
     + 138150544212*n^5*x^2 - 11425463949552*n^5 + 1548*n^4*x^10 - 716736*n^4*x^8
     + 135582880*n^4*x^6 - 15735686508*n^4*x^4 + 1218203582808*n^4*x^2 - 45776866685648*n^4
     + 6912*n^3*x^10 - 3908960*n^3*x^8 + 857139732*n^3*x^6 - 93279202272*n^3*x^4
     + 5187460976800*n^3*x^2 - 126716329789056*n^3 + 72*n^2*x^12 - 33488*n^2*x^10
     + 2771604*n^2*x^8 + 791833320*n^2*x^6 - 163019770400*n^2*x^4 + 10173090838464*n^2*x^2
     - 211084482371904*n^2 + 64*n*x^12 - 21228*n*x^10 - 2899920*n*x^8
     + 1886837488*n*x^6 - 253949291904*n*x^4 + 12767284960320*n*x^2 - 209854310485760*n
     + x^14 - 924*x^12 + 345048*x^10 - 66761264*x^8
     + 7106256096*x^6 - 405415561920*x^4 + 11091846724480*x^2 - 116600797262592
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (6:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 1687 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+1687 :=
      ⟨n-1687, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(54:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 9 ≤ r-j+9 by omega),
      productCast (show 9 ≤ j+9 by omega), productCast hj,
      productCast (show 9 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -65536*e
  obtain ⟨p1, p2, p3⟩ := window (s:=54) (K:=6) (r:=r) (j:=j) (by omega)
    ⟨27, by decide⟩ ha hq hb lo hi he
  have cert : ∀ a : Fin 42, ∀ b : Fin 6,
      let z := a.val
      let m := z^2-54-b.val
      let h := (m-z)/2
      300 < m → 9 ≤ h → 2*(h+9) ≤ m →
      2*(m-h+9).descFactorial 9 * (h+9).descFactorial 9 ≠
        h.descFactorial 9 * (h+9).descFactorial 9 +
        (m-h+9).descFactorial 9 * (m-h).descFactorial 9 := by decide +kernel
  have cut : r-2*j < 42 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have bad := cert ⟨r-2*j, cut⟩ ⟨(r-2*j)^2-r-54, p2⟩
  dsimp only at bad
  rw [show (r-2*j)^2-54-((r-2*j)^2-r-54) = r by omega,
      show (r-(r-2*j))/2 = j by omega] at bad
  exact bad hr hj hk eq

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem exclude10 {r j : ℕ} (hr : 300 < r) (hj : 10 ≤ j) (hk : 2*(j+10) ≤ r)
    (eq : 2 * (r-j+10).descFactorial 10 * (j+10).descFactorial 10 =
    j.descFactorial 10 * (j+10).descFactorial 10 +
      (r-j+10).descFactorial 10 * (r-j).descFactorial 10) : False := by
  let n : ℤ := r
  let x := n-2*(j:ℤ)
  let a : ℤ := 42240*n^17 + 2534400*n^16 + 101922304*n^15 + 2548728320*n^14
     + 39644076032*n^13 + 384736567808*n^12 + 1599427985920*n^11 - 11614284216832*n^10
     - 194473269050624*n^9 - 941224879781376*n^8 - 132278236116992*n^7 + 19872142615814144*n^6
     + 88768844306481152*n^5 + 60906564222189568*n^4 - 486310715674591232*n^3 - 941691011053125632*n^2
     - 144892010220748800*n + 319105762171289600
  let q : ℤ := 25*n^18 + 1275*n^17 + 55410*n^16 + 1740720*n^15
     + 46691456*n^14 + 1108272672*n^13 + 21333543872*n^12 + 325837488896*n^11
     + 3866675752192*n^10 + 34552986987776*n^9 + 231607098201856*n^8 + 1192825240519168*n^7
     + 4844535155273728*n^6 + 15818950179069952*n^5 + 41947427950886912*n^4 + 85044771517628416*n^3
     + 111813525843738624*n^2 + 77438897881088000*n + 20689340648652800
  let b : ℤ := 600*n^16 + 13560*n^15 + 4860*n^14*x^2 - 100560*n^14
     + 85860*n^13*x^2 - 6213904*n^13 + 15720*n^12*x^4 - 1203784*n^12*x^2
     - 121381216*n^12 + 208616*n^11*x^4 - 18592784*n^11*x^2 - 2670292800*n^11
     + 23126*n^10*x^6 - 4621872*n^10*x^4 + 359273152*n^10*x^2 - 52716767104*n^10
     + 250130*n^9*x^6 - 64763600*n^9*x^4 + 6981561440*n^9*x^2 - 711062483712*n^9
     + 15720*n^8*x^8 - 4865940*n^8*x^6 + 286028640*n^8*x^4 + 45795919168*n^8*x^2
     - 6844915483648*n^8 + 128520*n^7*x^8 - 43979760*n^7*x^6 + 2677199488*n^7*x^4
     + 442094035968*n^7*x^2 - 52529595037440*n^7 + 4860*n^6*x^10 - 2374320*n^6*x^8
     + 447117568*n^6*x^6 - 54834665216*n^6*x^4 + 5712010135296*n^6*x^2 - 326115520358912*n^6
     + 30660*n^5*x^10 - 17948720*n^5*x^8 + 4126412000*n^5*x^6 - 514855343360*n^5*x^4
     + 38897851970560*n^5*x^2 - 1498200154056704*n^5 + 600*n^4*x^12 - 365000*n^4*x^10
     + 64675680*n^4*x^8 + 1036587840*n^4*x^6 - 1447650050560*n^4*x^4 + 144881826262016*n^4*x^2
     - 4791369235726336*n^4 + 2200*n^3*x^12 - 1377200*n^3*x^10 + 246303680*n^3*x^8
     + 3200879360*n^3*x^6 - 4829642415104*n^3*x^4 + 421482773897216*n^3*x^2 - 11099520124190720*n^3
     + 25*n^2*x^14 - 24400*n^2*x^12 + 10088640*n^2*x^10 - 2330129280*n^2*x^8
     + 324497600256*n^2*x^6 - 26487644608512*n^2*x^4 + 1121871868936192*n^2*x^2 - 19452531958349824*n^2
     + 75*n*x^14 - 79600*n*x^12 + 33787040*n*x^10 - 7349863680*n*x^8
     + 871125553920*n*x^6 - 55103319613440*n*x^4 + 1694851292528640*n*x^2 - 21392319871713280*n
     + 50*x^14 - 53600*x^12 + 22712000*x^10 - 4853568000*x^8
     + 552432652800*x^6 - 32455356825600*x^4 + 883169116160000*x^2 - 9466369015808000
  have shift : ∃ u : ℤ, 0 ≤ u ∧ n = u+301 := ⟨n-301, by unfold n; omega, by ring⟩
  obtain ⟨u, hu, en⟩ := shift
  have ha : 0 < a := by unfold a; rw [en]; ring_nf; positivity
  have hq : 0 < q := by unfold q; rw [en]; ring_nf; positivity
  have hb : 0 ≤ b := by unfold b; rw [en]; ring_nf; positivity
  have lo : 0 < (6:ℕ)*q-a := by unfold q a; rw [en]; push_cast; ring_nf; positivity
  have hi : 854 ≤ r → 0 < 2*q-a := by
    intro hh
    obtain ⟨v, hv, er⟩ : ∃ v : ℤ, 0 ≤ v ∧ n = v+854 :=
      ⟨n-854, by unfold n; omega, by ring⟩
    unfold q a
    rw [er]
    ring_nf
    positivity
  have he : (x^2-n-(68:ℕ))*(q+x^2*b) = a := by
    have e := congrArg (fun t : ℕ => (t : ℤ)) eq
    simp only [Nat.cast_mul, Nat.cast_ofNat, productCast (show 10 ≤ r-j+10 by omega),
      productCast (show 10 ≤ j+10 by omega), productCast hj,
      productCast (show 10 ≤ r-j by omega), Nat.cast_add, Nat.cast_sub (show j ≤ r by omega)] at e
    norm_num [Finset.prod_range_succ] at e
    unfold q a b x n
    push_cast
    linear_combination -65536*e
  obtain ⟨p1, p2, p3⟩ := window (s:=68) (K:=6) (r:=r) (j:=j) (by omega)
    ⟨34, by decide⟩ ha hq hb lo hi he
  have cert : ∀ a : Fin 31, ∀ b : Fin 6,
      let z := a.val
      let m := z^2-68-b.val
      let h := (m-z)/2
      300 < m → 10 ≤ h → 2*(h+10) ≤ m →
      2*(m-h+10).descFactorial 10 * (h+10).descFactorial 10 ≠
        h.descFactorial 10 * (h+10).descFactorial 10 +
        (m-h+10).descFactorial 10 * (m-h).descFactorial 10 := by decide +kernel
  have cut : r-2*j < 31 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have bad := cert ⟨r-2*j, cut⟩ ⟨(r-2*j)^2-r-68, p2⟩
  dsimp only at bad
  rw [show (r-2*j)^2-68-((r-2*j)^2-r-68) = r by omega,
      show (r-(r-2*j))/2 = j by omega] at bad
  exact bad hr hj hk eq

/-- No progression at these spacings for any r > 300. -/
theorem uniform {r i j k : ℕ} (hr : 300 < r) (ij : i < j) (jk : j < k) (hk : 2*k ≤ r)
    (lo : 4 ≤ k-j) (hi : k-j ≤ 10) (hj : j-i = k-j) :
    2*r.choose j ≠ r.choose i + r.choose k := by
  intro hap
  have e := cross ij jk (by omega : k ≤ r) hj rfl hap
  generalize hd : k-j = d at lo hi e
  interval_cases d
  · exact exclude4 hr (by omega) (by omega) e
  · exact exclude5 hr (by omega) (by omega) e
  · exact exclude6 hr (by omega) (by omega) e
  · exact exclude7 hr (by omega) (by omega) e
  · exact exclude8 hr (by omega) (by omega) e
  · exact exclude9 hr (by omega) (by omega) e
  · exact exclude10 hr (by omega) (by omega) e

/- When d is a multiple of three, the limiting offset 2(d²+2)/3 lies
strictly between consecutive even integers. Otherwise it is itself even.
Separate the remaining cases along this distinction. -/
def H1 : Prop :=
  ∀ r i j k : ℕ, 300 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    11 ≤ k-j → 3 ∣ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 300 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    11 ≤ k-j → ¬ 3 ∣ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R3_H1_R1.H2 := by
  intro h1 h2 r i j k hr h24 ij jk hk lo eq
  by_cases hi : k-j ≤ 10
  · intro _ _ _ _ _ _ hap
    exact (uniform hr ij jk hk lo hi eq hap).elim
  by_cases m : 3 ∣ k-j
  · exact h1 r i j k hr h24 ij jk hk (by omega) m eq
  · exact h2 r i j k hr h24 ij jk hk (by omega) m eq

end OMA.R_oeis_a062730_R3_H1_R1_H2_R1
