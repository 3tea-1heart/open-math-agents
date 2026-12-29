import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction OeisA245212.conjecture.R1.H2.R2.H2.R3 of step OeisA245212.conjecture.R1.H2.R2.H2
-- Credit: @a458312

namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R3


open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- Parameter T is the divisor count of the odd cofactor m, not a prime bound.
Write m=w*z with coprime factors. The positive integer difference after retaining
only the leading terms in z gives minFac(z) ≤ 4*(k+1)*T^4*w^2. Adding the entire
power p^e to w costs a factor of at most (e+1)^2 in the exponent budget.
This bounds m and then k without specifying any prime.

T < 12 is eliminated, including a finite kernel evaluation when there are two bases.
For each remaining T, H1 has only k, p and the two exponents to check: the larger
base is a forced integer quotient. H2 bounds the cofactor for three or more bases.

The divisor-moment formula follows the earlier reductions by DomTheDeveloper
and Anmol Sahu. The local prime power estimate follows @kumagi's reduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/422a96c86056691d948539ce1c40a275e5a9d5be/reductions/OeisA245212.conjecture.R1.H2.R2.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/6e8b8f1651be0f7da68b3ecd57af66094c8036a8/reductions/OeisA245212.conjecture.R1.H2.R2.H2.R2.lean
-/

lemma card_pos {n : ℕ} (h : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨n,Nat.mem_divisors_self n h.ne'⟩

lemma basic {n : ℕ} (h : 0 < n) :
    let a := n*n.divisors.card
    let b := ∑ d ∈ n.divisors, d*d.divisors.card
    0 < σ 1 n ∧ σ 1 n ≤ a ∧ a ≤ b ∧ b ≤ n.divisors.card^2*n := by
  dsimp only
  rw [sigma_one_apply]
  refine ⟨?_,?_,?_,?_⟩
  · exact h.trans_le (Finset.single_le_sum (f:=fun d : ℕ => d)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n h.ne'))
  · calc
      _ ≤ ∑ _ ∈ n.divisors, n := Finset.sum_le_sum fun d hd => Nat.divisor_le hd
      _ = _ := by simp [mul_comm]
  · exact Finset.single_le_sum (f:=fun d : ℕ => d*d.divisors.card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n h.ne')
  · calc
      _ ≤ ∑ _ ∈ n.divisors, n*n.divisors.card := by
        apply Finset.sum_le_sum
        intro d hd
        exact Nat.mul_le_mul (Nat.divisor_le hd)
          (Finset.card_le_card (Nat.divisors_subset_of_dvd h.ne' (Nat.mem_divisors.mp hd).1))
      _ = _ := by simp [pow_two, mul_comm, mul_left_comm]

lemma proper {z : ℕ} (hz : 1 < z) :
    let s := z.divisors.card
    ∃ x y : ℕ, (∑ d ∈ z.divisors, d*d.divisors.card) = s*z+x ∧
      σ 1 z = z+y ∧ 0 < x ∧ y ≤ x ∧ z.minFac*x ≤ s^2*z := by
  have ne : z ≠ 0 := by omega
  let x := ∑ d ∈ z.properDivisors, d*d.divisors.card
  let y := ∑ d ∈ z.properDivisors, d
  dsimp only
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  · have eq := Nat.cons_self_properDivisors ne
    rw [← eq, Finset.sum_cons, mul_comm z, eq]
  · rw [sigma_one_apply, ← Nat.cons_self_properDivisors ne, Finset.sum_cons]
  · have m : 1 ∈ z.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,hz⟩
    have e := Finset.single_le_sum (f:=fun d : ℕ => d*d.divisors.card)
      (fun _ _ => Nat.zero_le _) m
    exact (show 1 ≤ x by simpa [x] using e)
  · apply Finset.sum_le_sum
    intro d hd
    have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)
    exact Nat.le_mul_of_pos_right _ (card_pos hpos)
  · have sub : z.properDivisors ⊆ z.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hd).1,ne⟩
    unfold x
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ z.properDivisors, z*z.divisors.card := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
        have dz := Nat.div_mul_cancel dvd
        have hg : 2 ≤ z/d := by
          by_contra! h
          have h1 := Nat.mul_le_mul_right d (show z/d ≤ 1 by omega)
          omega
        have hmin := Nat.minFac_le_of_dvd hg (Nat.div_dvd_of_dvd dvd)
        have hle : z.minFac*d ≤ z := (Nat.mul_le_mul_right d hmin).trans_eq dz
        rw [← mul_assoc]
        exact Nat.mul_le_mul hle (Finset.card_le_card (Nat.divisors_subset_of_dvd ne dvd))
      _ ≤ ∑ _ ∈ z.divisors, z*z.divisors.card :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp [pow_two,mul_comm,mul_left_comm]

lemma gap_size {d u a b c n : ℕ} (hd : 0 < d) (hb : 0 < b) (hc : c ≤ b) (hn : 0 < n)
    (e : d*(u+1)*a = (d*u+1)*b+(d-1)*c+n) :
    d ≤ 2*b*n := by
  have hc' := congrArg (fun z : ℕ => z*c) (Nat.sub_add_cancel (show 1 ≤ d from hd))
  have raw : d*((u+1)*a) + c = d*(u*b+c) + b+n := by
    linarith only [e,hc']
  have gt : u*b+c < (u+1)*a := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    omega
  have g := Nat.mul_le_mul_left d (show u*b+c+1 ≤ (u+1)*a from gt)
  rw [Nat.mul_add, mul_one] at g
  have bn := Nat.le_mul_of_pos_right b hn
  have nb := Nat.le_mul_of_pos_left n hb
  have sum : d ≤ b+n := by omega
  linarith only [bn,nb,sum]

lemma gap_of_equation {k d a b c s z x y : ℕ}
    (hd : 0 < d) (hb : 0 < b) (hc : c ≤ b) (hs : 0 < s) (hz : 0 < z)
    (hx : 0 < x)
    (e : d*(k+1)*(a*(s*z)) = (d*k+1)*(b*(s*z+x)) + (d-1)*(c*(z+y))) :
    ∃ n : ℕ, 0 < n ∧ d ≤ 2*(s*b)*n ∧
        n*z = (d*k+1)*b*x + (d-1)*c*y := by
  let L := d*(k+1)*(s*a)
  let R := (d*k+1)*(s*b)+(d-1)*c
  let t := (d*k+1)*b*x + (d-1)*c*y
  have e' : L*z = R*z + t := by
    unfold L R t
    linarith only [e]
  have ht : 0 < t := by unfold t; positivity
  have hr : R < L := (Nat.mul_lt_mul_right hz).mp (by omega)
  have hc' : c ≤ s*b := hc.trans (Nat.le_mul_of_pos_left _ hs)
  have hn := Nat.sub_pos_of_lt hr
  have eq : L = R+(L-R) := (Nat.add_sub_of_le hr.le).symm
  refine ⟨L-R,hn,gap_size hd (Nat.mul_pos hs hb) hc' hn eq,?_⟩
  rw [Nat.sub_mul, e', Nat.add_sub_cancel_left]

lemma next_prime {k d b c s z x y n p : ℕ} (hd : 0 < d) (hc : c ≤ b) (hz : 0 < z)
    (hy : y ≤ x) (hx : p*x ≤ s^2*z)
    (hn : 0 < n) (gap : d ≤ 2*(s*b)*n)
    (he : n*z = (d*k+1)*b*x + (d-1)*c*y) :
    p ≤ 4*(k+1)*s^3*b^2 := by
  have hb : (d*k+1)*b*x ≤ d*(k+1)*b*x := by
    have hh : d*k+1 ≤ d*(k+1) := by rw [Nat.mul_add,mul_one]; omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
  have hc' : (d-1)*c*y ≤ d*(k+1)*b*x :=
    Nat.mul_le_mul (Nat.mul_le_mul (by rw [Nat.mul_add,mul_one]; omega) hc) hy
  have nd : n*z ≤ 2*d*(k+1)*b*x := by linarith only [he,hb,hc']
  have ph : p*n ≤ 2*d*(k+1)*b*s^2 := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have a1 := Nat.mul_le_mul_left p nd
    have a2 := Nat.mul_le_mul_left (2*d*(k+1)*b) hx
    linarith only [a1,a2]
  apply Nat.le_of_mul_le_mul_right _ hn
  have a3 := Nat.mul_le_mul_right (2*(k+1)*b*s^2) gap
  linarith only [a3,ph]

lemma block_limit {k d a b c s z x y p w t : ℕ}
    (hd : 0 < d) (hb : 0 < b) (hc : c ≤ b) (hs : 0 < s) (hz : 0 < z)
    (hx : 0 < x) (hy : y ≤ x) (px : p*x ≤ s^2*z) (cap : b ≤ t^2*w)
    (e : d*(k+1)*(a*(s*z)) = (d*k+1)*(b*(s*z+x)) + (d-1)*(c*(z+y))) :
    p ≤ 4*(k+1)*(t*s)^4*w^2 := by
  obtain ⟨n,hn,gap,he⟩ := gap_of_equation hd hb hc hs hz hx e
  have lim := next_prime hd hc hz hy px hn gap he
  have t1 := Nat.pow_le_pow_left cap 2
  have t2 := Nat.pow_le_pow_right hs (show 3 ≤ 4 by decide)
  have t3 := Nat.mul_le_mul_left (4*(k+1)) (Nat.mul_le_mul t2 t1)
  linarith only [lim,t3]

lemma moment_mul {w z : ℕ} (h : w.Coprime z) :
    (∑ d ∈ (w*z).divisors, d*d.divisors.card) =
      (∑ d ∈ w.divisors, d*d.divisors.card)*(∑ d ∈ z.divisors, d*d.divisors.card) := by
  let W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  have hw : W.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have hW (n : ℕ) : W n = ∑ d ∈ n.divisors, d*d.divisors.card := by
    simp only [W, mul_zeta_apply, pmul_apply, id_apply, sigma_zero_apply]
  simpa only [hW] using hw.map_mul_of_coprime h

lemma min_factor_bound {m w z k d : ℕ} (hw : 0 < w) (hz : 1 < z) (hc : w.Coprime z)
    (hd : 0 < d) (hm : m = w*z)
    (balance : d*(k+1)*(m*m.divisors.card) =
      (d*k+1)*(∑ i ∈ m.divisors, i*i.divisors.card) + (d-1)*(σ 1 m)) :
    z.minFac ≤ 4*(k+1)*m.divisors.card^4*w^2 := by
  obtain ⟨pos,sl,lf,cap⟩ := basic hw
  obtain ⟨x,y,hx,hy,xp,xy,px⟩ := proper hz
  have hb := pos.trans_le (sl.trans lf)
  have he : m*m.divisors.card = w*w.divisors.card*(z.divisors.card*z) := by
    rw [hm,hc.card_divisors_mul]
    ring
  rw [he,hm,moment_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc,hx,hy] at balance
  rw [hm,hc.card_divisors_mul]
  have zpos : 0 < z := by omega
  exact block_limit hd hb (sl.trans lf) (card_pos zpos) zpos xp xy px cap balance

lemma extend {b w p : ℕ} (e : ℕ) (hb : 0 < b) (hp : p.Prime)
    (hc : w.Coprime (p^e)) (lim : p ≤ (b*w)^2)
    (old : b*w ≤ b^(w.divisors.card^2)) :
    b*(w*p^e) ≤ b^((w*p^e).divisors.card^2) := by
  have ct : (w*p^e).divisors.card = w.divisors.card*(e+1) := by
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  rw [ct,← mul_assoc]
  calc
    _ ≤ b*w*((b*w)^2)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim _)
    _ = (b*w)^(2*e+1) := by rw [← pow_mul,pow_succ']
    _ ≤ (b^(w.divisors.card^2))^(2*e+1) := Nat.pow_le_pow_left old _
    _ ≤ _ := by
      rw [← pow_mul, mul_pow]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by nlinarith))

lemma iterate {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (step : ∀ w z : ℕ, 0 < w → 1 < z → w.Coprime z → m = w*z →
         z.minFac ≤ (b*w)^2) :
    b*m ≤ b^(m.divisors.card^2) := by
  suffices claim : ∀ z w : ℕ, 0 < w → 0 < z → w.Coprime z → m = w*z →
      b*w ≤ b^(w.divisors.card^2) → b*m ≤ b^(m.divisors.card^2) by
    exact claim m 1 (by decide) hm (Nat.coprime_one_left m) (one_mul _).symm (by simp)
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro w hw hz hc eq prev
    by_cases hz1 : z = 1
    · have h := eq.trans (by rw [hz1,mul_one])
      simpa only [h] using prev
    have hz2 : 1 < z := by omega
    let p := z.minFac
    let e := z.factorization p
    let r := z/(p^e)
    have hp : Nat.Prime p := Nat.minFac_prime hz1
    have he : 0 < e := (hp.dvd_iff_one_le_factorization hz.ne').mp (Nat.minFac_dvd z)
    have hpp : 1 < p^e := Nat.one_lt_pow he.ne' hp.one_lt
    have dec : p^e*r = z := Nat.ordProj_mul_ordCompl_eq_self z p
    have pos : 0 < r := Nat.pos_of_mul_pos_left (show 0 < p^e*r by rw [dec]; exact hz)
    have lt : r < z := by
      have h := Nat.mul_lt_mul_of_pos_right hpp pos
      rwa [one_mul,dec] at h
    have cp : w.Coprime (p^e) := hc.of_dvd_right ⟨r,dec.symm⟩
    have cr : w.Coprime r := hc.of_dvd_right ⟨p^e,(mul_comm _ _).trans dec |>.symm⟩
    have pe : (p^e).Coprime r := (Nat.coprime_ordCompl hp hz.ne').pow_left e
    refine ih r lt (w*p^e) (by positivity) pos (cr.mul_left pe) ?_ ?_
    · rwa [mul_assoc,dec]
    · exact extend e hb hp cp (step w z hw hz2 hc eq) prev

theorem height {m k d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (balance : d*(k+1)*(m*m.divisors.card) =
      (d*k+1)*(∑ i ∈ m.divisors, i*i.divisors.card) + (d-1)*(σ 1 m)) :
    let b := 2*(k+1)*m.divisors.card^2
    b*m ≤ b^(m.divisors.card^2) := by
  have ct := card_pos hm
  dsimp only
  apply iterate (by positivity) hm
  intro w z hw hz hc eq
  have h := min_factor_bound hw hz hc hd eq balance
  refine h.trans ?_
  have h1 : k+1 ≤ (k+1)^2 := by nlinarith
  have h2 := Nat.mul_le_mul_right (4*m.divisors.card^4*w^2) h1
  linarith only [h2]

lemma small_exponent {u t : ℕ} (ht : 0 < t)
    (h : 2^u ≤ (2*u*t^2)^(t^2)) : u < 16*t^4 := by
  let r := u.sqrt
  have hr : r+1 ≤ 2^r := Nat.lt_two_pow_self
  have hu : u ≤ 2^(2*r) := by
    rw [mul_comm 2 r,pow_mul]
    exact (Nat.lt_succ_sqrt' u).le.trans (Nat.pow_le_pow_left hr _)
  have hc : t^2 ≤ 2^(2*t) := by
    rw [mul_comm 2 t,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have bound : 2*u*t^2 ≤ 2^(1+2*r+2*t) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hc
  have ll := h.trans (Nat.pow_le_pow_left bound (t^2))
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ll
  by_contra! hbig
  have hh : 4*t^2 ≤ r := by
    apply Nat.le_sqrt.mpr
    linarith only [hbig]
  have aa : 1+2*t ≤ r := by nlinarith
  have hh' := Nat.mul_le_mul_right r hh
  have aa' := Nat.mul_le_mul_right (t^2) aa
  have rs : r*r ≤ u := Nat.sqrt_le u
  have rp : 0 < r := by omega
  have pos : 0 < r*t^2 := by positivity
  linarith only [hh',aa',rs,pos,ll]

lemma linear_moment {k d a f s : ℕ} (p : 0 < d) (hs : s ≤ a) (hf : a < f)
    (bal : d*(a-s-k*(f-a)) = a-s+(f-a)) :
    d ≤ f ∧ d*(k+1)*a = (d*k+1)*f + (d-1)*s := by
  have pos : 0 < a-s-k*(f-a) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at bal
    omega
  have u := Nat.sub_add_cancel hs
  have v := Nat.sub_add_cancel hf.le
  have w := Nat.sub_add_cancel (show k*(f-a) ≤ a-s by omega)
  have pd := Nat.sub_add_cancel (show 1 ≤ d from p)
  have hdf := Nat.mul_le_mul_left d (show 1 ≤ a-s-k*(f-a) from pos)
  rw [mul_one] at hdf
  refine ⟨by omega,?_⟩
  have e1 := congrArg (fun z : ℕ => d*z) u
  have e2 := congrArg (fun z : ℕ => d*k*z) v
  have e3 := congrArg (fun z : ℕ => d*z) w
  have e4 := congrArg (fun z : ℕ => z*s) pd
  linarith only [e1,e2,e3,e4,u,v,bal]

lemma log_estimate {u t m : ℕ} (ht : 0 < t) (hu : 0 < u)
    (box : 2*u*t^2*m ≤ (2*u*t^2)^(t^2)) (lo : 2^u ≤ t^2*m) :
    let l := 5+6*Nat.clog 2 t
    u ≤ l*t^2 ∧ m ≤ (2*l*t^4)^(t^2-1) := by
  let l := 5+6*Nat.clog 2 t
  have one : 1 ≤ 2*u := by omega
  have h1 := Nat.mul_le_mul_right (t^2*m) one
  rw [one_mul,← mul_assoc] at h1
  have expo := lo.trans (h1.trans box)
  have cut := small_exponent ht expo
  have base : 2*u*t^2 ≤ 2^l := by
    calc
      _ ≤ 32*t^6 := by
        have h := Nat.mul_le_mul_right (2*t^2) cut.le
        linarith only [h]
      _ ≤ 32*(2^Nat.clog 2 t)^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
      _ = 2^l := by unfold l; rw [pow_add,mul_comm 6 _,pow_mul]; rfl
  have lm := expo.trans (Nat.pow_le_pow_left base _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at lm
  have smaller : 2*u*t^2 ≤ 2*l*t^4 := by
    have e := Nat.mul_le_mul_right (2*t^2) lm
    linarith only [e]
  have bd : m ≤ (2*u*t^2)^(t^2-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*u*t^2)
    rw [← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow 2 t ht)]
    exact box
  exact ⟨lm,bd.trans (Nat.pow_le_pow_left smaller _)⟩

theorem finite_box {m k : ℕ} (hm : 1 < m) :
    let a := m*m.divisors.card
    let f := ∑ d ∈ m.divisors, d*d.divisors.card
    let s := σ 1 m
    let t := m.divisors.card
    let l := 5+6*Nat.clog 2 t
    2^(k+1)*(a-s-k*(f-a)) = a-s+(f-a) →
      k+1 ≤ l*t^2 ∧ m ≤ (2*l*t^4)^(t^2-1) := by
  dsimp only
  intro h
  have pos : 0 < m := by omega
  obtain ⟨_,hs,_,cap⟩ := basic pos
  obtain ⟨x,_,e,_,xp,_,_⟩ := proper hm
  have hf : m*m.divisors.card < ∑ d ∈ m.divisors, d*d.divisors.card := by
    rw [e,mul_comm m]
    omega
  obtain ⟨lo,eq⟩ := linear_moment (Nat.two_pow_pos _) hs hf h
  have box := height pos (Nat.two_pow_pos _) eq
  exact log_estimate (card_pos pos) (by omega) box (lo.trans cap)

lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d*d.divisors.card) = ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]

lemma local_bounds {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e) < 2*p^e ∧
    (p-1)*(∑ d ∈ (p^e).divisors, d*d.divisors.card) + σ 1 (p^e) =
      p*(p^e*(p^e).divisors.card) := by
  rw [moment_at_power p e hp, sigma_one_apply_prime_pow hp, Nat.divisors_prime_pow hp,
    card_map, card_range]
  have hp2 := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [sum_range_succ _ (e+1), sum_range_succ _ (e+1)]
    constructor
    · have := (ih.1.trans_le (Nat.mul_le_mul_right (p^e) hp2))
      rw [pow_succ']
      omega
    have hprod : (p-1)*p^(e+1)*(e+1+1) + p^(e+1)*(e+1+1) =
        p*p^(e+1)*(e+1+1) := by
      have : p-1+1=p := by omega
      nlinarith only [congrArg (fun t : ℕ => t*p^(e+1)*(e+1+1)) this]
    rw [Nat.mul_add (p-1)]
    have h := ih.2
    rw [pow_succ' p e] at hprod ⊢
    linarith only [h,hprod]

lemma power_data {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    let a := p^e*(p^e).divisors.card
    let f := ∑ d ∈ (p^e).divisors, d*d.divisors.card
    let s := σ 1 (p^e)
    s ≤ a ∧ a < f ∧ (p-1)*(f-a) = a-s ∧ f ≤ 2*a := by
  have h := Nat.one_lt_pow he.ne' hp.one_lt
  obtain ⟨_,hs,le,_⟩ := basic (show 0 < p^e by omega)
  obtain ⟨x,_,e1,_,hx,_,_⟩ := proper h
  have hf : p^e*(p^e).divisors.card < ∑ d ∈ (p^e).divisors, d*d.divisors.card := by
    rw [e1,mul_comm (p^e)]
    omega
  have hm := (local_bounds hp e).2
  have hr := congrArg (fun z : ℕ => z*(p^e*(p^e).divisors.card))
    (Nat.sub_add_cancel (show 1 ≤ p from hp.pos))
  have sub := congrArg (fun z : ℕ => (p-1)*z) (Nat.sub_add_cancel le)
  have heq : (p-1)*((∑ d ∈ (p^e).divisors, d*d.divisors.card)-p^e*(p^e).divisors.card) =
      p^e*(p^e).divisors.card-σ 1 (p^e) := by
    linarith only [hm,hr,sub,Nat.sub_add_cancel hs]
  refine ⟨hs,hf,heq,?_⟩
  have ge := Nat.le_mul_of_pos_left
    ((∑ d ∈ (p^e).divisors, d*d.divisors.card)-p^e*(p^e).divisors.card)
    (show 0 < p-1 by have := hp.two_le; omega)
  omega

lemma no_single {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    let a := p^e*(p^e).divisors.card
    let f := ∑ d ∈ (p^e).divisors, d*d.divisors.card
    let x := a-σ 1 (p^e)
    let y := f-a
    let k := x/y
    2^(k+1)*(x-k*y) ≠ x+y := by
  obtain ⟨_,lt,h,_⟩ := power_data hp he
  dsimp only at *
  rw [← h, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt lt), Nat.sub_self,mul_zero]
  omega

lemma product_ratio {p q a b f g s t u : ℕ} (h : p ≤ q)
    (sp : s ≤ a) (sq : t ≤ b) (fp : a < f) (gq : b < g)
    (lp : (p-1)*(f-a) = a-s) (lq : (q-1)*(g-b) = b-t)
    (cap : g ≤ 2*b) (pos : 0 < a) (lo : a*b-s*t < u*(f*g-a*b)) :
    p ≤ 3*u := by
  let x := a*b - s*t
  let y := f*g - a*b
  have xval : x+s*t=a*b := Nat.sub_add_cancel (Nat.mul_le_mul sp sq)
  have fab : a*b < f*g :=
    (Nat.mul_lt_mul_of_pos_left gq pos).trans_le (Nat.mul_le_mul_right _ fp.le)
  have yval : y+a*b=f*g := Nat.sub_add_cancel fab.le
  have eq : y=(f-a)*g+a*(g-b) := by
    linarith only [yval,congrArg (fun z => z*g) (Nat.sub_add_cancel fp.le),
      congrArg (fun z => a*z) (Nat.sub_add_cancel gq.le)]
  have l1 : (a-s)*b ≤ x := by
    have ub := Nat.mul_le_mul_left s sq
    linarith only [ub,xval,congrArg (fun z => z*b) (Nat.sub_add_cancel sp)]
  have l2 : a*(b-t) ≤ x := by
    have ub := Nat.mul_le_mul_right t sp
    linarith only [ub,xval,congrArg (fun z => a*z) (Nat.sub_add_cancel sq)]
  have g1 := Nat.mul_le_mul_left (a-s) cap
  have g2 := Nat.mul_le_mul_right (g-b) (Nat.sub_le_sub_right h 1)
  have g3 := Nat.mul_le_mul_left a (g2.trans_eq lq)
  have final : (p-1)*y ≤ 3*x := by
    rw [eq, mul_add,← mul_assoc,lp]
    linarith only [g1,g3,l1,l2]
  change x < u*y at lo
  have tight : (p-1)*y < 3*u*y := by linarith only [lo,final]
  have lt := Nat.lt_of_mul_lt_mul_right tight
  omega

lemma left_prime {p q e f u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : p ≤ q) (he : 0 < e) (hf : 0 < f) (hc : (p^e).Coprime (q^f)) :
    let m := p^e*q^f
    let a := m*m.divisors.card
    let b := ∑ d ∈ m.divisors,d*d.divisors.card
    a-σ 1 m < u*(b-a) → p ≤ 3*u := by
  obtain ⟨sp,fp,lp,_⟩ := power_data hp he
  obtain ⟨sq,gq,lq,cap⟩ := power_data hq hf
  have ep : 0 < p^e := pow_pos hp.pos _
  have ea := Nat.mul_pos ep (card_pos ep)
  have t : p^e*q^f*(p^e*q^f).divisors.card =
      p^e*(p^e).divisors.card*(q^f*(q^f).divisors.card) := by
    rw [hc.card_divisors_mul]
    ring
  dsimp only
  rw [t,moment_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc]
  exact product_ratio ho sp sq fp gq lp lq cap ea

lemma exp_cut {u : ℕ} (h : 192 ≤ u) : 10^18*(4*u)^13 < 2^u := by
  induction u,h using Nat.le_induction with
  | base => decide +kernel
  | succ u hu ih =>
    have step := Nat.pow_le_pow_left (show 192*(4*(u+1)) ≤ 193*(4*u) by omega) 13
    rw [mul_pow 192,mul_pow 193] at step
    have rr : (193:ℕ)^13 ≤ 2*192^13 := by decide +kernel
    have aux : (4*(u+1))^13 ≤ 2*(4*u)^13 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (192:ℕ)^13 by positivity)
      exact step.trans (by
        have h := Nat.mul_le_mul_right ((4*u)^13) rr
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
    have h := Nat.mul_le_mul_left (10^18) aux
    rw [pow_succ 2 u]
    linarith only [h,ih]

lemma exponents {e f : ℕ} (he : 0 < e) (hf : 0 < f) (ht : (e+1)*(f+1) ≤ 10) :
    e ≤ 4 ∧ f ≤ 4 ∧ e+f+2*e*f ≤ 13 := by
  have b1 := Nat.mul_le_mul_right (f+1) (show 2 ≤ e+1 by omega)
  have b2 := Nat.mul_le_mul_left (e+1) (show 2 ≤ f+1 by omega)
  have ec : e ≤ 4 := by omega
  have fc : f ≤ 4 := by omega
  refine ⟨ec,fc,?_⟩
  interval_cases e <;> interval_cases f <;> first | decide | contradiction

lemma box_cut {p q e f u t : ℕ} (hu : 0 < u) (he : 0 < e) (hf : 0 < f)
    (ht : (e+1)*(f+1) ≤ 10) (ct : t ≤ 10) (sp : p ≤ 3*u)
    (sq : q ≤ 4*u*t^4*(p^e)^2) (low : 2^u ≤ t^2*(p^e*q^f)) :
    u < 192 := by
  obtain ⟨_,fc,et⟩ := exponents he hf ht
  have p4 : p ≤ 4*u := by omega
  have q4 : q ≤ 4*u*10^4*((4*u)^e)^2 :=
    sq.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ct _))
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left p4 _) _))
  have a1 := Nat.mul_le_mul (Nat.pow_le_pow_left ct 2)
    (Nat.mul_le_mul (Nat.pow_le_pow_left p4 e) (Nat.pow_le_pow_left q4 f))
  have a2 : 10^2*((4*u)^e*(4*u*10^4*((4*u)^e)^2)^f) =
      10^(2+4*f)*(4*u)^(e+f+2*e*f) := by
    generalize 4*u = v
    rw [mul_pow (v*10^4) _ f,mul_pow v (10^4) f,← pow_mul 10 4, ← pow_mul v e 2,
      ← pow_mul v (e*2) f,show e*2=2*e by omega,pow_add,pow_add,pow_add]
    ring
  have a3 := Nat.mul_le_mul
    (Nat.pow_le_pow_right (show 0 < 10 by decide) (show 2+4*f ≤ 18 by omega))
    (Nat.pow_le_pow_right (show 0 < 4*u by omega) et)
  by_contra! h
  exact (not_lt.mpr (low.trans (a1.trans (a2.le.trans a3)))) (exp_cut h)

lemma power_cut {p q e f k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : p ≤ q) (he : 0 < e) (hf : 0 < f) (hc : (p^e).Coprime (q^f))
    (ht : (e+1)*(f+1) ≤ 10) :
    let m := p^e*q^f
    let a := m*m.divisors.card
    let b := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := b-a
    k = x/y → 2^(k+1)*(x-k*y)=x+y → p ≤ 3*(k+1) ∧ k+1 < 192 := by
  let m := p^e*q^f
  have wp := pow_pos hp.pos e
  have zp := Nat.one_lt_pow hf.ne' hq.one_lt
  have hm : 1 < m := zp.trans_le (Nat.le_mul_of_pos_left _ wp)
  have mp : 0 < m := by omega
  obtain ⟨_,hs,_,cap⟩ := basic mp
  obtain ⟨x,_,e1,_,xp,_,_⟩ := proper hm
  have gt : m*m.divisors.card < ∑ d ∈ m.divisors, d*d.divisors.card := by
    rw [e1,mul_comm m]
    omega
  dsimp only
  intro hk bal
  have qmin : (q^f).minFac = q := by
    have r := Nat.minFac_prime zp.ne'
    exact (Nat.prime_dvd_prime_iff_eq r hq).mp (r.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have ct : m.divisors.card ≤ 10 := by
    unfold m
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,
      card_map, card_range, card_map, card_range]
    exact ht
  have sm := left_prime hp hq ho he hf hc (u:=k+1)
    ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gt)).mp (hk ▸ Nat.lt_succ_self _))
  obtain ⟨lo,eq⟩ := linear_moment (Nat.two_pow_pos _) hs gt bal
  have lim := min_factor_bound wp zp hc (Nat.two_pow_pos _) (show m=p^e*q^f from rfl) eq
  rw [qmin] at lim
  exact ⟨sm,box_cut (Nat.succ_pos _) he hf ht ct sm lim (lo.trans cap)⟩

lemma sum_bounds {q b c f : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f) :
    let l := f*b+c
    let s := ∑ j ∈ range f, q^j*((j+1)*b+c)
    l*q^(f-1) ≤ s ∧ (q-1)*s < l*q^f := by
  dsimp only
  constructor
  · have h := Finset.single_le_sum (f:=fun j => q^j*((j+1)*b+c))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show f-1 < f by omega))
    rw [Nat.sub_add_cancel hf, mul_comm (q^(f-1))] at h
    exact h
  · have lim : (∑ j ∈ range f, q^j*((j+1)*b+c)) ≤
        (∑ j ∈ range f, q^j)*(f*b+c) := by
      rw [sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hj)) _)
    have geom : (q-1)*(∑ j ∈ range f, q^j) + 1 = q^f := by
      clear lim hf
      induction f with
      | zero => simp
      | succ f ih =>
        rw [sum_range_succ,pow_succ]
        have e := congrArg (fun z : ℕ => z*q^f)
          (Nat.sub_add_cancel (show 1 ≤ q by omega))
        linarith only [ih,e]
    have eq := congrArg (fun z : ℕ => z*(f*b+c)) geom
    have pos : 0 < f*b+c := by positivity
    linarith only [Nat.mul_le_mul_left (q-1) lim,eq,pos]

lemma force_last {q f a b c : ℕ} (hq : 1 < q) (hb : 0 < b) (hf : 0 < f)
    (e : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 := by
  let h := (f+1)*a-((f+1)*b+c)
  let r := ∑ j ∈ range f, q^j*((j+1)*b+c)
  have he : h*q^f = r := by
    have shift : (f+1)*a*q^f = ((f+1)*b+c)*q^f + r := by
      have er : r = (∑ j ∈ range f,q^j*(j+1))*b + (∑ j ∈ range f,q^j)*c := by
        unfold r
        rw [sum_mul,sum_mul,← sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [sum_range_succ,sum_range_succ] at e
      linarith only [e,er]
    unfold h
    rw [Nat.sub_mul,shift,Nat.add_sub_cancel_left]
  have low : (f*b+c)*q^(f-1) ≤ r := (sum_bounds hq hb hf).1
  have high : (q-1)*r < (f*b+c)*q^f := (sum_bounds hq hb hf).2
  rw [← he] at low high
  have qpos : 0 < q := by omega
  have lh : (q-1)*h < f*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^f by positivity)).mp
    rwa [mul_assoc]
  have rh : f*b+c ≤ q*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(f-1) by positivity)
    rw [mul_comm q h, mul_assoc, ← pow_succ', Nat.sub_add_cancel hf]
    exact low
  have pos : 0 < f*b+c := by positivity
  have hp : 0 < h := by by_contra! h0; rw [show h = 0 by omega,mul_zero] at rh; omega
  have upper := (Nat.div_lt_iff_lt_mul hp).mpr (show f*b+c-1 < q*h by omega)
  have lower := (Nat.le_div_iff_mul_le hp).mpr (show (q-1)*h ≤ f*b+c-1 by omega)
  exact ⟨hp,show q = (f*b+c-1)/h+1 by omega⟩

lemma split_first {m : ℕ} (hm : 1 < m) :
    ∃ p e z : ℕ, p.Prime ∧ p=m.minFac ∧ 0 < e ∧ 0 < z ∧
      (p^e).Coprime z ∧ m=p^e*z ∧ m.divisors.card=(e+1)*z.divisors.card := by
  let p := m.minFac
  let e := m.factorization p
  let z := m/(p^e)
  have hn : m ≠ 0 := by omega
  have hp := Nat.minFac_prime hm.ne'
  have he : 0 < e := (hp.dvd_iff_one_le_factorization hn).mp (Nat.minFac_dvd m)
  have eq : p^e*z=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hz : 0 < z := Nat.pos_of_mul_pos_left (show 0 < p^e*z by omega)
  have hc : (p^e).Coprime z := (Nat.coprime_ordCompl hp hn).pow_left e
  refine ⟨p,e,z,hp,rfl,he,hz,hc,eq.symm,?_⟩
  have h := hc.card_divisors_mul
  rw [eq, Nat.divisors_prime_pow hp,card_map,card_range] at h
  exact h

lemma two_divisors {m : ℕ} (hm : 1 < m) : 2 ≤ m.divisors.card := by
  obtain ⟨_,e,z,_,_,he,hz,_,_,ht⟩ := split_first hm
  rw [ht]
  exact le_trans (by omega : 2 ≤ e+1) (Nat.le_mul_of_pos_right _ (card_pos hz))

lemma of_two_divisors {m : ℕ} (hm : 1 < m) (ht : m.divisors.card = 2) : m.Prime := by
  obtain ⟨p,e,z,hp,_,he,hz,_,eq,ta⟩ := split_first hm
  have one : z = 1 := by
    by_contra hn
    have le := Nat.mul_le_mul (show 2 ≤ e+1 by omega) (two_divisors (show 1 < z by omega))
    omega
  subst z
  simp at ta eq
  have h1 : e = 1 := by omega
  simpa only [eq,h1,pow_one] using hp

lemma tau_even {m : ℕ} (hm : 0 < m) (hs : ¬ IsSquare m) : Even m.divisors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h : 1 < m := by
      by_contra! h
      exact hs ⟨1,by omega⟩
    obtain ⟨p,e,z,hp,_,he,hz,_,eq,ht⟩ := split_first h
    rw [ht]
    rcases Nat.even_or_odd e with ⟨j,hj⟩ | he'
    · have lt : z < m := by
        have h1 := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he.ne' hp.one_lt) hz
        rwa [one_mul,← eq] at h1
      have nz : ¬ IsSquare z := by
        intro hsq
        have hpe : IsSquare (p^e) := ⟨p^j,by rw [hj,pow_add]⟩
        exact hs (eq ▸ hpe.mul hsq)
      exact (ih z lt hz nz).mul_left _
    · exact (he'.add_odd (by decide : Odd (1:ℕ))).mul_right _

lemma squarefree_moment {m : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    Odd (∑ d ∈ m.divisors, d*d.divisors.card) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 1
    · simp [h]
    obtain ⟨p,hp,x,rfl⟩ := Nat.exists_prime_and_dvd h
    have xpos : 0 < x := Nat.pos_of_ne_zero hs.of_mul_right.ne_zero
    have lt : x < p*x := by nlinarith [hp.two_le]
    have odd := ih x lt xpos hs.of_mul_right
    rw [moment_mul (Nat.coprime_of_squarefree_mul hs)]
    apply Odd.mul _ odd
    have h := moment_at_power p 1 hp
    norm_num [Finset.sum_range_succ] at h
    rw [h]
    exact ⟨p,by ring⟩

lemma even_sigma {m : ℕ} (ho : Odd m) (hs : ¬ IsSquare m) : Even (σ 1 m) := by
  have h := tau_even ho.pos hs
  rw [sigma_one_apply]
  have eq : (∑ d ∈ m.divisors, d) ≡ ∑ _ ∈ m.divisors, (1:ℕ) [MOD 2] := by
    apply Nat.ModEq.sum
    intro d hd
    exact Nat.odd_iff.mp (ho.of_dvd_nat (Nat.mem_divisors.mp hd).1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at eq
  unfold Nat.ModEq at eq
  exact Nat.even_iff.mpr (eq.trans (Nat.even_iff.mp h))

lemma not_free {m k : ℕ} (ho : Odd m) (hs : ¬ IsSquare m) :
    let a := m*m.divisors.card
    let f := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := f-a
    2^(k+1)*(x-k*y)=x+y → ¬ Squarefree m := by
  dsimp only
  intro eq free
  have fodd := Nat.odd_iff.mp (squarefree_moment ho.pos free)
  have seven := Nat.even_iff.mp (even_sigma ho hs)
  obtain ⟨_,sa,af,_⟩ := basic ho.pos
  have ev : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
  have div := dvd_mul_of_dvd_left ev
    (m*m.divisors.card-σ 1 m-k*((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card))
  rw [eq] at div
  omega

lemma classify {m k : ℕ} (hm : 1 < m) (ho : Odd m) (hs : ¬ IsSquare m)
    (ht : m.divisors.card ≤ 10) :
    let a := m*m.divisors.card
    let f := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := f-a
    k = x/y → 2^(k+1)*(x-k*y)=x+y →
    ∃ p q e r : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧
      0 < e ∧ 0 < r ∧ (p^e).Coprime (q^r) ∧ m=p^e*q^r ∧ (e+1)*(r+1) ≤ 10 := by
  dsimp only
  intro hk heq
  have nfree := not_free ho hs heq
  obtain ⟨p,e,z,hp,hmin,he,hz,hc,hmz,ct⟩ := split_first hm
  have hp3 : 3 ≤ p := by
    have d : p ∣ m := by rw [hmin]; exact Nat.minFac_dvd _
    have h := Nat.odd_iff.mp (ho.of_dvd_nat d)
    have := hp.two_le
    omega
  by_cases z1 : z = 1
  · rw [z1,mul_one] at hmz
    rw [hk,hmz] at heq
    exact (no_single hp he heq).elim
  obtain ⟨q,r,z',hq,_,hr,hz',hc',eq',ct'⟩ := split_first (show 1 < z by omega)
  have pq : p ≤ q := by
    rw [hmin]
    apply Nat.minFac_le_of_dvd hq.two_le
    rw [hmz,eq']
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hr.ne') _) _
  have bound : (e+1)*((r+1)*z'.divisors.card) ≤ 10 := by rwa [ct,ct'] at ht
  by_cases h : z' = 1
  · rw [h,mul_one] at eq'
    rw [eq'] at hmz hc
    simp [h] at bound
    exact ⟨p,q,e,r,hp,hq,hp3,pq,he,hr,hc,hmz,bound⟩
  have big : 1 < z' := by omega
  have card := two_divisors big
  have a : 2 ≤ e+1 := by omega
  have b : 2 ≤ r+1 := by omega
  have le3 := Nat.mul_le_mul_left (e+1) (Nat.mul_le_mul b card)
  have le4 := Nat.mul_le_mul a (Nat.mul_le_mul_right z'.divisors.card b)
  have le5 := Nat.mul_le_mul a (Nat.mul_le_mul_left (r+1) card)
  have hone : e=1 ∧ r=1 ∧ z'.divisors.card=2 := by omega
  obtain ⟨rfl,rfl,cc⟩ := hone
  have hrp := of_two_divisors big cc
  rw [pow_one] at hmz hc eq' hc'
  exfalso
  apply nfree
  rw [hmz]
  refine Nat.squarefree_mul_iff.mpr ⟨hc,hp.squarefree,?_⟩
  rw [eq']
  exact Nat.squarefree_mul_iff.mpr ⟨hc',hq.squarefree,hrp.squarefree⟩

lemma select_powers {ok : ℕ → ℕ → Bool} {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (ht : (e+1)*(f+1) ≤ 10)
    (t11 : ok 1 1 = true)
    (t12 : ok 1 2 = true)
    (t13 : ok 1 3 = true)
    (t14 : ok 1 4 = true)
    (t21 : ok 2 1 = true)
    (t22 : ok 2 2 = true)
    (t31 : ok 3 1 = true)
    (t41 : ok 4 1 = true) :
    ok e f = true := by
  obtain ⟨le,lf,_⟩ := exponents he hf ht
  interval_cases e <;> interval_cases f <;> first | assumption | contradiction

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 18000 in
lemma finite_grid {p q k e f : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (pq : p ≤ q)
    (hk : 1 ≤ k) (ku : k+1 < 192) (pu : p ≤ 3*(k+1))
    (he : 0 < e) (hf : 0 < f) (ht : (e+1)*(f+1) ≤ 10) :
    let a := 2^(k+1)*(k+1)*(p^e*(e+1))
    let b := (2^(k+1)*k+1)*(∑ j ∈ range (e+1), p^j*(j+1))
    let c := (2^(k+1)-1)*(∑ j ∈ range (e+1), p^j)
    let h := (f+1)*a-((f+1)*b+c)
    0 < h → q = (f*b+c-1)/h+1 →
    a*(q^f*(f+1)) ≠ b*(∑ j ∈ range (f+1),q^j*(j+1)) +
      c*(∑ j ∈ range (f+1),q^j) := by
  let moment := fun r j : ℕ =>
    if j=1 then 1+r*2 else if j=2 then 1+r*2+r^2*3 else
    if j=3 then 1+r*2+r^2*3+r^3*4 else 1+r*2+r^2*3+r^3*4+r^4*5
  let sigmaP := fun r j : ℕ =>
    if j=1 then 1+r else if j=2 then 1+r+r^2 else
    if j=3 then 1+r+r^2+r^3 else 1+r+r^2+r^3+r^4
  let test := fun i r x y : ℕ =>
    let a := 2^(i+1)*(i+1)*(r^x*(x+1))
    let b := (2^(i+1)*i+1)*moment r x
    let c := (2^(i+1)-1)*sigmaP r x
    let h := (y+1)*a-((y+1)*b+c)
    let t := (y*b+c-1)/h+1
    h == 0 || decide (t < r) || a*(t^y*(y+1)) != b*moment t y + c*sigmaP t y
  let primes := (List.range' 3 571).filter fun r =>
    (List.range' 2 22).all fun j => decide (r ≤ j) || r%j != 0
  let ok := fun x y : ℕ => primes.all fun r =>
    (List.range' 1 190).all fun i => decide (3*(i+1) < r) || test i r x y
  have t11 : ok 1 1 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t12 : ok 1 2 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t13 : ok 1 3 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t14 : ok 1 4 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t21 : ok 2 1 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t22 : ok 2 2 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t31 : ok 3 1 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  have t41 : ok 4 1 = true := by
    unfold ok primes test moment sigmaP
    decide +kernel
  obtain ⟨le,lf,_⟩ := exponents he hf ht
  have ha := select_powers (ok:=ok) he hf ht t11 t12 t13 t14 t21 t22 t31 t41
  have mp : p ∈ primes := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'.mpr ⟨p-3, by omega, by omega⟩,List.all_eq_true.mpr ?_⟩
    intro j mh
    obtain ⟨r,hr,rfl⟩ := List.mem_range'.mp mh
    rw [Bool.or_eq_true, decide_eq_true_eq,bne_iff_ne]
    by_cases h : p ≤ 2+1*r
    · exact Or.inl h
    · refine Or.inr fun e => ?_
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e) with hh|hh <;> omega
  have mk : k ∈ List.range' 1 190 := List.mem_range'.mpr ⟨k-1, by omega, by omega⟩
  have m := List.all_eq_true.mp (List.all_eq_true.mp ha p mp) k mk
  rw [Bool.or_eq_true,decide_eq_true_eq] at m
  have pass := m.resolve_left (Nat.not_lt.mpr pu)
  have conv (r j : ℕ) (hj : 0 < j) (jh : j ≤ 4) :
      moment r j = (∑ z ∈ range (j+1),r^z*(z+1)) ∧
      sigmaP r j = (∑ z ∈ range (j+1),r^z) := by
    interval_cases j <;> norm_num [moment,sigmaP,sum_range_succ]
  dsimp only [test] at pass
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    (conv p e he le).1,(conv p e he le).2] at pass
  have cm (r : ℕ) := (conv r f hf lf).1
  have cs (r : ℕ) := (conv r f hf lf).2
  simp only [cm,cs] at pass
  dsimp only
  intro hh heq
  subst q
  exact pass.resolve_left (fun h => h.elim hh.ne' (Nat.not_lt.mpr pq))

lemma no_pair {p q e f k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (pq : p ≤ q) (he : 0 < e) (hf : 0 < f)
    (hc : (p^e).Coprime (q^f)) (ht : (e+1)*(f+1) ≤ 10) (hk : 1 ≤ k) :
    let m := p^e*q^f
    let a := m*m.divisors.card
    let b := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := b-a
    k = x/y → 2^(k+1)*(x-k*y) ≠ x+y := by
  dsimp only
  intro hdiv bal
  obtain ⟨pbound,kbound⟩ := power_cut hp hq pq he hf hc ht hdiv bal
  have w := pow_pos hp.pos e
  have z := Nat.one_lt_pow hf.ne' hq.one_lt
  have hm := z.trans_le (Nat.le_mul_of_pos_left _ w)
  obtain ⟨_,hs,_,_⟩ := basic (show 0 < p^e*q^f by omega)
  obtain ⟨x,_,e1,_,xp,_,_⟩ := proper hm
  have gt : p^e*q^f*(p^e*q^f).divisors.card <
      ∑ i ∈ (p^e*q^f).divisors, i*i.divisors.card := by
    rw [e1,mul_comm (p^e*q^f)]
    omega
  have eq := (linear_moment (Nat.two_pow_pos _) hs gt bal).2
  let a := 2^(k+1)*(k+1)*(p^e*(e+1))
  let b := (2^(k+1)*k+1)*(∑ j ∈ range (e+1), p^j*(j+1))
  let c := (2^(k+1)-1)*(∑ j ∈ range (e+1), p^j)
  have bp : 0 < b := by
    have hh := (power_data hp he).2.1
    have pos := (Nat.zero_le _).trans_lt hh
    rw [moment_at_power p e hp] at pos
    exact Nat.mul_pos (Nat.succ_pos _) pos
  have prod : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j) := by
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,
      card_map,card_range,card_map,card_range,moment_mul hc,
      moment_at_power p e hp,moment_at_power q f hq,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at eq
    unfold a b c
    linarith only [eq]
  obtain ⟨pos,forced⟩ := force_last hq.one_lt bp hf prod
  exact finite_grid hp hp3 pq hk kbound pbound he hf ht pos forced prod

theorem divisor_test {m k : ℕ} (ho : Odd m) (hm : 1 < m) (hs : ¬ IsSquare m) (hk : 1 ≤ k) :
    let a := m*m.divisors.card
    let b := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := b-a
    let t := m.divisors.card
    let l := 5+6*Nat.clog 2 t
    k=x/y → 2^(k+1)*(x-k*y) = x+y →
    12 ≤ t ∧ Even t ∧ ¬ Squarefree m ∧ k+1 ≤ l*t^2 ∧ m ≤ (2*l*t^4)^(t^2-1) := by
  dsimp only
  intro hdiv bal
  have ev := tau_even ho.pos hs
  refine ⟨?_,ev,not_free ho hs bal,finite_box hm bal⟩
  by_contra! h
  have small : m.divisors.card ≤ 10 := by obtain ⟨n,hn⟩ := ev; omega
  obtain ⟨p,q,e,f,hp,hq,hp3,pq,he,hf,hc,rfl,ht⟩ := classify hm ho hs small hdiv bal
  exact no_pair hp hq hp3 pq he hf hc ht hk hdiv bal

lemma bases {m k : ℕ} (hm : 1 < m) (ho : Odd m) (count : m.primeFactors.card ≤ 2) :
    let a := m*m.divisors.card
    let f := ∑ d ∈ m.divisors, d*d.divisors.card
    let x := a-σ 1 m
    let y := f-a
    k=x/y → 2^(k+1)*(x-k*y)=x+y →
    ∃ p q e r : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧
      0 < e ∧ 0 < r ∧ (p^e).Coprime (q^r) ∧ m=p^e*q^r := by
  dsimp only
  intro hk heq
  have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hf := Nat.prod_primeFactors_pow_factorization ho.pos.ne'
  have one : ∀ p ∈ m.primeFactors, p.Prime ∧ 3 ≤ p ∧ 0 < m.factorization p := by
    intro p hp
    obtain ⟨pp,pd,ne⟩ := Nat.mem_primeFactors.mp hp
    have := pp.two_le
    have ho' := Nat.odd_iff.mp (ho.of_dvd_nat pd)
    exact ⟨pp,by omega,(pp.dvd_iff_one_le_factorization ne).mp pd⟩
  by_cases he : m.primeFactors.card = 1
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp he
    obtain ⟨pp,_,pe⟩ := one p (by rw [hp];simp)
    rw [hp,Finset.prod_singleton] at hf
    rw [hk,hf] at heq
    exact (no_single pp pe heq).elim
  obtain ⟨p,q,hpq,ht⟩ := Finset.card_eq_two.mp (show m.primeFactors.card=2 by omega)
  obtain ⟨pp,p3,pe⟩ := one p (by rw [ht];simp)
  obtain ⟨qp,q3,qe⟩ := one q (by rw [ht];simp)
  rw [ht,Finset.prod_pair hpq] at hf
  have hco := ((Nat.coprime_primes pp qp).mpr hpq).pow (m.factorization p) (m.factorization q)
  rcases lt_or_gt_of_ne hpq with h|h
  · exact ⟨p,q,_,_,pp,qp,p3,h,pe,qe,hco,hf⟩
  · exact ⟨q,p,_,_,qp,pp,q3,h,qe,pe,hco.symm,hf.trans (mul_comm _ _)⟩

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → Even t →
    let l := 5+6*Nat.clog 2 t
    ∀ k p e f : ℕ, 1 ≤ k → k+1 ≤ l*t^2 →
      p.Prime → 3 ≤ p → p ≤ 3*(k+1) →
      0 < e → 0 < f → (e+1)*(f+1) = t →
      let a := 2^(k+1)*(k+1)*(p^e*(e+1))
      let b := (2^(k+1)*k+1)*(∑ j ∈ range (e+1), p^j*(j+1))
      let c := (2^(k+1)-1)*(∑ j ∈ range (e+1), p^j)
      let h := (f+1)*a-((f+1)*b+c)
      let q := (f*b+c-1)/h+1
      0 < h → p < q → q.Prime → ¬ IsSquare (p^e*q^f) →
      a*(q^f*(f+1)) ≠ b*(∑ j ∈ range (f+1),q^j*(j+1)) +
        c*(∑ j ∈ range (f+1),q^j)

def H2 : Prop :=
  ∀ t : ℕ, 12 ≤ t → Even t →
    let l := 5+6*Nat.clog 2 t
    ∀ m : ℕ, m ≤ (2*l*t^4)^(t^2-1) → m.divisors.card = t →
      Odd m → 1 < m → ¬ IsSquare m → ¬ Squarefree m → 3 ≤ m.primeFactors.card →
      let a := m*m.divisors.card
      let f := ∑ d ∈ m.divisors, d*d.divisors.card
      let x := a-σ 1 m
      let y := f-a
      let k := x/y
      1 ≤ k → k+1 ≤ l*t^2 → 2^(k+1)*(x-k*y) ≠ x+y

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2.H2 := by
  intro pair rest m ho hm hs
  let k := (m*m.divisors.card-σ 1 m)/((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card)
  dsimp only
  intro hk bal
  change 1 ≤ k at hk
  obtain ⟨lo,even,nf,kb,mb⟩ := divisor_test ho hm hs hk rfl bal
  by_cases h : 3 ≤ m.primeFactors.card
  · exact rest _ lo even m mb rfl ho hm hs nf h hk kb bal
  obtain ⟨p,q,e,f,hp,hq,hp3,pq,he,hf,hc,hm'⟩ :=
    bases (k:=k) hm ho (by omega) rfl bal
  have hdiv : k = (m*m.divisors.card-σ 1 m)/
      ((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card) := rfl
  change 2^(k+1)*(m*m.divisors.card-σ 1 m-
      k*((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card)) =
      (m*m.divisors.card-σ 1 m)+((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card) at bal
  clear_value k
  subst m
  have hct : (e+1)*(f+1) = (p^e*q^f).divisors.card := by
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,
      card_map,card_range,card_map,card_range]
  have w := pow_pos hp.pos e
  have z := Nat.one_lt_pow hf.ne' hq.one_lt
  have hm := z.trans_le (Nat.le_mul_of_pos_left _ w)
  obtain ⟨_,ssa,_,_⟩ := basic (show 0 < p^e*q^f by omega)
  obtain ⟨x,_,e1,_,xp,_,_⟩ := proper hm
  have gt : p^e*q^f*(p^e*q^f).divisors.card <
      ∑ i ∈ (p^e*q^f).divisors, i*i.divisors.card := by
    rw [e1,mul_comm (p^e*q^f)]
    omega
  have eq := (linear_moment (Nat.two_pow_pos _) ssa gt bal).2
  let a := 2^(k+1)*(k+1)*(p^e*(e+1))
  let b := (2^(k+1)*k+1)*(∑ j ∈ range (e+1), p^j*(j+1))
  let c := (2^(k+1)-1)*(∑ j ∈ range (e+1), p^j)
  have bp : 0 < b := by
    have hh := (power_data hp he).2.1
    have pos := (Nat.zero_le _).trans_lt hh
    rw [moment_at_power p e hp] at pos
    exact Nat.mul_pos (Nat.succ_pos _) pos
  have prod : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j) := by
    rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq,
      card_map,card_range,card_map,card_range,moment_mul hc,
      moment_at_power p e hp,moment_at_power q f hq,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at eq
    unfold a b c
    linarith only [eq]
  obtain ⟨pos,forced⟩ := force_last hq.one_lt bp hf prod
  have pbound := left_prime hp hq pq.le he hf hc (u:=k+1)
    ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gt)).mp (by rw [← hdiv];omega))
  have reject := pair _ lo even k p e f hk kb hp hp3 pbound he hf hct
  subst q
  exact reject pos pq hq hs prod

end OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R3
