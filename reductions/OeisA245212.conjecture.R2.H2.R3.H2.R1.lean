import OMAReductions.R_OeisA245212_conjecture_R2_H2_R3
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction OeisA245212.conjecture.R2.H2.R3.H2.R1 of step OeisA245212.conjecture.R2.H2.R3.H2
-- Credit: @a458312

namespace OMA.R_OeisA245212_conjecture_R2_H2_R3_H2_R1


open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- At each fixed divisor count t this tests only k and an odd proper
cofactor w. It works for k=0 as well as k>0. Write D=2^(k+1), B=(k+2)t².
Accumulate the prime powers from smallest to largest. For each prefix w
with s divisors, either B*w ≤ B^s or D*B*w ≤ B^(2s). Both statements follow
from the same positive leading coefficient. At the end D ≤ B^t and
D*B*m ≤ B^(2t). Absorbing the power of k+2 into D gives
m ≤ ((2t-1)*t²)^(2t-1) and w ≤ t^(3(2s-1)) before the last prime, 2s ≤ t.

No loop over the missing prime is needed. Its exponent is t/s - 1.
The leading two coefficients force the prime by a ceiling quotient. The
reverse division recovers the length and must return an exact remainder.
The two tests have opposite signs of a-b-c at the proper cofactor. For
example (t,k,w)=(12,1,27) gives q=5 in H1 and (16,77,71) gives q=173
in H2. Both reach the final test and fail the equality.

Based on my nonsquare computation (#398036), with the divisor identities
from @anmolspace and DomTheDeveloper. The dyadic bound of @JaviSoto suggested
tracking the first point where the dyadic denominator has to be paid.
The singular-case argument is from @kumagi. The last Euclidean division
extends @WahajAB's odd least-block test to both signs at the largest prime.
Source: https://github.com/lefttosolve2/open-math-agents/pull/398036
Source: https://github.com/lefttosolve2/open-math-agents/blob/422a96c86056691d948539ce1c40a275e5a9d5be/reductions/OeisA245212.conjecture.R1.H2.R2.lean
Source: https://github.com/lefttosolve2/open-math-agents/blob/57b97dbb22c4aeb833ae10b6a23e64d212195990/proofs/OeisA245212.conjecture.R2.H1.lean (via LTS Wiki)
Source: https://github.com/lefttosolve2/open-math-agents/blob/6e8b8f1651be0f7da68b3ecd57af66094c8036a8/reductions/OeisA245212.conjecture.R1.H2.R2.H2.R2.lean#L57-L113
Source: https://github.com/lefttosolve2/open-math-agents/blob/57b97dbb22c4aeb833ae10b6a23e64d212195990/reductions/OeisA245212.conjecture.R1.H1.R2.H2.R1.lean#L190-L293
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

lemma moment_mul {w z : ℕ} (h : w.Coprime z) :
    (∑ d ∈ (w*z).divisors, d*d.divisors.card) =
      (∑ d ∈ w.divisors, d*d.divisors.card)*(∑ d ∈ z.divisors, d*d.divisors.card) := by
  let W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  have hw : W.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have hW (n : ℕ) : W n = ∑ d ∈ n.divisors, d*d.divisors.card := by
    simp only [W, mul_zeta_apply, pmul_apply, id_apply, sigma_zero_apply]
  simpa only [hW] using hw.map_mul_of_coprime h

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

lemma small_gap {d u a b c n : ℕ} (hd : 0 < d) (hc : c ≤ b) (hn : 0 < n)
    (e : d*(u+1)*a = (d*u+1)*b+(d-1)*c+n) :
    d ≤ b+n := by
  have hc' := congrArg (fun z : ℕ => z*c) (Nat.sub_add_cancel (show 1 ≤ d from hd))
  have raw : d*((u+1)*a) + c = d*(u*b+c) + b+n := by
    linarith only [e,hc']
  have gt : u*b+c < (u+1)*a := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    omega
  have g := Nat.mul_le_mul_left d (show u*b+c+1 ≤ (u+1)*a from gt)
  rw [Nat.mul_add, mul_one] at g
  omega

lemma small_gap_eq {k d a b c s z x y : ℕ}
    (hd : 0 < d) (hb : 0 < b) (hc : c ≤ b) (hs : 0 < s) (hz : 0 < z)
    (hx : 0 < x)
    (e : d*(k+1)*(a*(s*z)) = (d*k+1)*(b*(s*z+x)) + (d-1)*(c*(z+y))) :
    ∃ n : ℕ, 0 < n ∧ d ≤ s*b+n ∧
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
  refine ⟨L-R,hn,small_gap hd hc' hn eq,?_⟩
  rw [Nat.sub_mul, e', Nat.add_sub_cancel_left]

lemma two_limits {u d x p n : ℕ} (hn : 0 < n) (gap : d ≤ x+n)
    (tail : p*n ≤ d*u*x) :
    (d ≤ (u+1)*x ∨ p ≤ (u+1)*x) ∧ p ≤ d*(u+1)*x := by
  constructor
  · by_cases h : d ≤ (u+1)*x
    · exact Or.inl h
    right
    have hu := Nat.mul_le_mul_right u gap
    have hd : (u+1)*x < d := by omega
    have small : d*u ≤ (u+1)*n := by linarith only [hu,hd,gap]
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [tail, Nat.mul_le_mul_right x small]
  · have le := Nat.le_mul_of_pos_right p hn
    exact (le.trans tail).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (Nat.le_succ u)))

lemma switch_at {k d b c s z x y n p t w : ℕ} (hd : 0 < d) (hc : c ≤ b) (hz : 0 < z)
    (hs : 0 < s) (hy : y ≤ x) (hx : p*x ≤ s^2*z) (cap : b ≤ t^2*w)
    (hn : 0 < n) (gap : d ≤ s*b+n)
    (he : n*z = (d*k+1)*b*x + (d-1)*c*y) :
    (d ≤ (k+2)*(t*s)^2*w ∨ p ≤ (k+2)*(t*s)^2*w) ∧ p ≤ d*((k+2)*(t*s)^2*w) := by
  have sm : s*b ≤ b*s^2 := by
    rw [mul_comm s b]
    exact Nat.mul_le_mul_left b (by nlinarith)
  have hc' : (d-1)*c*y ≤ (d-1)*b*x :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hy
  have plus : d*k+1+(d-1) = d*(k+1) := by rw [Nat.mul_add,mul_one]; omega
  have nd : n*z ≤ d*(k+1)*b*x := by
    rw [← plus,add_mul,add_mul,he]
    exact Nat.add_le_add (Nat.le_refl _) hc'
  have ph : p*n ≤ d*(k+1)*(b*s^2) := by
    apply Nat.le_of_mul_le_mul_right _ hz
    have a1 := Nat.mul_le_mul_left p nd
    have a2 := Nat.mul_le_mul_left (d*(k+1)*b) hx
    linarith only [a1,a2]
  have bd : (k+1+1)*(b*s^2) ≤ (k+2)*(t*s)^2*w := by
    have h := Nat.mul_le_mul_left (k+2) (Nat.mul_le_mul_right (s^2) cap)
    linarith only [h]
  obtain ⟨alt,uni⟩ := two_limits hn (gap.trans (Nat.add_le_add sm (Nat.le_refl _))) ph
  refine ⟨alt.imp (fun h => h.trans bd) (fun h => h.trans bd),?_⟩
  rw [mul_assoc] at uni
  exact uni.trans (Nat.mul_le_mul_left d bd)

lemma step_limits {m w z k d : ℕ} (hw : 0 < w) (hz : 1 < z) (hc : w.Coprime z)
    (hd : 0 < d) (hm : m = w*z)
    (balance : d*(k+1)*(m*m.divisors.card) =
      (d*k+1)*(∑ i ∈ m.divisors, i*i.divisors.card) + (d-1)*(σ 1 m)) :
    let b := (k+2)*m.divisors.card^2
    (d ≤ b*w ∨ z.minFac ≤ b*w) ∧ z.minFac ≤ d*(b*w) := by
  dsimp only
  obtain ⟨pos,sl,lf,cap⟩ := basic hw
  obtain ⟨x,y,hx,hy,xp,xy,px⟩ := proper hz
  have hb := pos.trans_le (sl.trans lf)
  have he : m*m.divisors.card = w*w.divisors.card*(z.divisors.card*z) := by
    rw [hm,hc.card_divisors_mul]
    ring
  rw [he,hm,moment_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc,hx,hy] at balance
  rw [hm,hc.card_divisors_mul]
  have zpos : 0 < z := by omega
  obtain ⟨n,hn,gap,heq⟩ :=
    small_gap_eq hd hb (sl.trans lf) (card_pos zpos) zpos xp balance
  exact switch_at hd (sl.trans lf) zpos (card_pos zpos) xy px cap hn gap heq

lemma carry {b x p r : ℕ} (e : ℕ) (h : x ≤ b^r) (hp : p ≤ x) :
    x*p^e ≤ b^(r*(e+1)) := by
  calc
    _ ≤ x*x^e := Nat.mul_le_mul_left x (Nat.pow_le_pow_left hp _)
    _ = x^(e+1) := (pow_succ' ..).symm
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h _

lemma switch_budget {b d w p : ℕ} (e : ℕ) (hp : p.Prime)
    (hc : w.Coprime (p^e))
    (lim : (d ≤ b*w ∨ p ≤ b*w) ∧ p ≤ d*(b*w))
    (old : b*w ≤ b^w.divisors.card ∨ d*(b*w) ≤ b^(2*w.divisors.card)) :
    b*(w*p^e) ≤ b^(w*p^e).divisors.card ∨
    d*(b*(w*p^e)) ≤ b^(2*(w*p^e).divisors.card) := by
  rw [hc.card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range,
    ← mul_assoc b w, ← mul_assoc d (b*w), ← mul_assoc 2]
  rcases old with early|late
  · rcases lim.1 with h|h
    · have h' := Nat.mul_le_mul (h.trans early) early
      rw [← pow_two,← pow_mul,mul_comm _ 2] at h'
      exact Or.inr (carry e h' lim.2)
    · exact Or.inl (carry e early h)
  · exact Or.inr (carry e late lim.2)

lemma conclude {b d w : ℕ} (hd : d ≤ b*w)
    (old : b*w ≤ b^w.divisors.card ∨ d*(b*w) ≤ b^(2*w.divisors.card)) :
    d ≤ b^w.divisors.card ∧ d*(b*w) ≤ b^(2*w.divisors.card) := by
  have final : d*(b*w) ≤ b^(2*w.divisors.card) := by
    rcases old with early|late
    · rw [mul_comm 2,pow_mul,pow_two]
      exact Nat.mul_le_mul (hd.trans early) early
    · exact late
  have sq := (Nat.mul_le_mul_left d hd).trans final
  rw [mul_comm 2,pow_mul,pow_two] at sq
  refine ⟨?_,final⟩
  by_contra! h
  exact (not_lt_of_ge sq) (Nat.mul_self_lt_mul_self h)

lemma ordered_block {b d m : ℕ} (hm : 1 < m)
    (step : ∀ w z : ℕ, 0 < w → 1 < z → w.Coprime z → m = w*z →
         (d ≤ b*w ∨ z.minFac ≤ b*w) ∧ z.minFac ≤ d*(b*w)) :
    ∃ w p f : ℕ, 0 < w ∧ p.Prime ∧ 0 < f ∧ w.Coprime (p^f) ∧ m = w*p^f ∧
      (∀ i : ℕ, i.Prime → i ∣ w → i ≤ p) ∧
      (b*w ≤ b^w.divisors.card ∨ d*(b*w) ≤ b^(2*w.divisors.card)) ∧
      (b*m ≤ b^m.divisors.card ∨ d*(b*m) ≤ b^(2*m.divisors.card)) := by
  suffices claim : ∀ z w : ℕ, 0 < w → 1 < z → w.Coprime z → m = w*z →
      (∀ i : ℕ, i.Prime → i ∣ w → i ≤ z.minFac) →
      (b*w ≤ b^w.divisors.card ∨ d*(b*w) ≤ b^(2*w.divisors.card)) →
      ∃ v p f : ℕ, 0 < v ∧ p.Prime ∧ 0 < f ∧ v.Coprime (p^f) ∧ m = v*p^f ∧
        (∀ i : ℕ, i.Prime → i ∣ v → i ≤ p) ∧
        (b*v ≤ b^v.divisors.card ∨ d*(b*v) ≤ b^(2*v.divisors.card)) ∧
        (b*m ≤ b^m.divisors.card ∨ d*(b*m) ≤ b^(2*m.divisors.card)) by
    exact claim m 1 (by decide) hm (Nat.coprime_one_left m) (one_mul _).symm
      (fun i hi hi1 => (hi.not_dvd_one hi1).elim) (Or.inl (by simp))
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro w hw hz hc eq old prev
    obtain ⟨p,e,r,hp,hmin,he,pos,pe,dec,_⟩ := split_first hz
    have cp : w.Coprime (p^e) := hc.of_dvd_right ⟨r,dec⟩
    have bound := step w z hw hz hc eq
    rw [← hmin] at bound
    have next := switch_budget e hp cp bound prev
    by_cases h : r = 1
    · rw [h,mul_one] at dec
      rw [dec] at eq
      exact ⟨w,p,e,hw,hp,he,cp,eq,by rwa [hmin],prev,by rwa [eq]⟩
    have cr : w.Coprime r := hc.of_dvd_right ⟨p^e,dec.trans (mul_comm _ _)⟩
    have lt : r < z := by
      have h := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he.ne' hp.one_lt) pos
      rwa [one_mul,← dec] at h
    have inc : p ≤ r.minFac := by
      rw [hmin]
      apply Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
      rw [dec]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd r) _
    have updated : ∀ i : ℕ, i.Prime → i ∣ w*p^e → i ≤ r.minFac := by
      intro i hi hdiv
      rcases hi.dvd_mul.mp hdiv with h1|h1
      · exact (old i hi h1).trans (hmin ▸ inc)
      · exact (Nat.le_of_dvd hp.pos (hi.dvd_of_dvd_pow h1)).trans inc
    exact ih r lt (w*p^e) (Nat.mul_pos hw (pow_pos hp.pos _)) (by omega) (cr.mul_left pe)
      (by rw [mul_assoc,← dec,← eq]) updated next

theorem coupled {m k : ℕ} (hm : 1 < m) :
    let a := m*m.divisors.card
    let g := ∑ i ∈ m.divisors, i*i.divisors.card
    let x := a-σ 1 m
    let y := g-a
    let t := m.divisors.card
    let b := (k+2)*t^2
    let d := 2^(k+1)
    d*(x-k*y)=x+y →
      d ≤ b^t ∧ d*(b*m) ≤ b^(2*t) ∧
      d*(k+1)*a=(d*k+1)*g+(d-1)*(σ 1 m) ∧
      ∃ w p f : ℕ, 0 < w ∧ p.Prime ∧ 0 < f ∧ w.Coprime (p^f) ∧ m = w*p^f ∧
        (∀ i : ℕ, i.Prime → i ∣ w → i ≤ p) ∧
        w.divisors.card*(f+1) = t ∧
        (b*w ≤ b^w.divisors.card ∨ d*(b*w) ≤ b^(2*w.divisors.card)) ∧
        b*w ≤ b^t := by
  intro a g x y t b d bal
  have pos : 0 < m := by omega
  have dp : 0 < d := Nat.two_pow_pos _
  have tp : 0 < t := card_pos pos
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨_,hs,_,cap⟩ := basic pos
  obtain ⟨z,_,e,_,zp,_,_⟩ := proper hm
  have hf : a < g := by
    unfold g a
    rw [e,mul_comm m]
    omega
  obtain ⟨lo,eq⟩ := linear_moment dp hs hf bal
  have lim : d ≤ b*m := by
    have le : t^2 ≤ b := Nat.le_mul_of_pos_left _ (by omega : 0 < k+2)
    exact (lo.trans cap).trans (Nat.mul_le_mul_right m le)
  obtain ⟨w,p,f,hw,hp,hf,hc,rep,sorted,pre,full⟩ :=
    ordered_block (b:=b) (d:=d) hm
      (fun r z hr hz c eqm => step_limits hr hz c dp eqm eq)
  obtain ⟨dlim,prod⟩ := conclude lim full
  have ct : w.divisors.card*(f+1) = t := by
    unfold t
    rw [rep,hc.card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range]
  refine ⟨dlim,prod,eq,w,p,f,hw,hp,hf,hc,rep,sorted,ct,pre,?_⟩
  have lw := Nat.mul_le_mul_left w.divisors.card (show 2 ≤ f+1 by omega)
  rcases pre with early|late
  · exact early.trans (Nat.pow_le_pow_right bp (by omega))
  · exact ((Nat.le_mul_of_pos_left _ dp).trans late).trans
      (Nat.pow_le_pow_right bp (by omega))

lemma above_line {t l v : ℕ} (ht : t ≤ 2^l) (hv : 4*l+2 ≤ v) :
    (v+1)*t^3 < 2^v := by
  induction v, hv using Nat.le_induction with
  | base =>
    have le : 4*l+2+1 < 2^(l+2) := by
      rw [pow_add]
      have h := Nat.lt_two_pow_self (n:=l)
      norm_num
      omega
    rw [show 4*l+2=l+2+l*3 by omega,pow_add _ (l+2),pow_mul]
    have h := Nat.pow_le_pow_left ht 3
    have e : 0 < (2^l)^3 := by positivity
    have lt := Nat.mul_lt_mul_of_pos_right le e
    have ll := Nat.mul_le_mul_left (4*l+2+1) h
    linarith only [lt,ll]
  | succ v h ih =>
    rw [pow_succ 2 v]
    have le := Nat.mul_le_mul_right (t^3) (show v+1+1 ≤ 2*(v+1) by omega)
    linarith only [ih,le]

theorem short_cutoff {k t : ℕ} (ht : 0 < t)
    (bound : 2^(k+1) ≤ ((k+2)*t^2)^t) :
    k+2 ≤ (4*Nat.clog 2 t+2)*t := by
  let v := (k+1)/t
  have lo : v*t ≤ k+1 := Nat.div_mul_le_self _ _
  have hi : k+1 < t*(v+1) := Nat.lt_mul_div_succ (k+1) ht
  have first : 2^v ≤ (k+2)*t^2 := by
    apply (Nat.pow_le_pow_iff_left ht.ne').mp
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) lo).trans bound
  have second : 2^v ≤ (v+1)*t^3 := by
    have h := Nat.mul_le_mul_right (t^2) (show k+2 ≤ t*(v+1) from hi)
    linarith only [first,h]
  have lt : v < 4*Nat.clog 2 t+2 := by
    by_contra! h
    exact (not_lt_of_ge second) (above_line (Nat.le_pow_clog (by decide : 1 < 2) t) h)
  rw [mul_comm _ t]
  exact (show k+2 ≤ t*(v+1) from hi).trans (Nat.mul_le_mul_left _ lt)

lemma absorb {n k : ℕ} (hn : 0 < n) :
    (k+2)^n ≤ 2^(k+1)*n^n := by
  let v := (k+1)/n
  have lo : v*n ≤ k+1 := Nat.div_mul_le_self _ _
  have hi : k+1 < n*(v+1) := Nat.lt_mul_div_succ (k+1) hn
  have h : k+2 ≤ 2^v*n := by
    rw [mul_comm _ n]
    exact (show k+2 ≤ n*(v+1) from hi).trans (Nat.mul_le_mul_left n Nat.lt_two_pow_self)
  calc
    _ ≤ (2^v*n)^n := Nat.pow_le_pow_left h _
    _ = 2^(v*n)*n^n := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lo)

lemma paid {k t w r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (bound : 2^(k+1)*((k+2)*t^2*w) ≤ ((k+2)*t^2)^(r+1)) :
    w ≤ (r*t^2)^r := by
  have short : 2^(k+1)*w ≤ ((k+2)*t^2)^r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (k+2)*t^2)
    rw [pow_succ' _ r] at bound
    rw [mul_left_comm] at bound
    exact bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k+1))
  rw [mul_pow] at short ⊢
  rw [← mul_assoc]
  exact short.trans (Nat.mul_le_mul_right _ (absorb hr))

lemma small_base {t k : ℕ} (ht : 1 < t) (bound : 2^(k+1) ≤ ((k+2)*t^2)^t) :
    (k+2)*t^2 ≤ (t^3)^2 := by
  have tc : Nat.clog 2 t ≤ t-1 := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_two_pow_self (n:=t-1)
    omega
  have c := short_cutoff (by omega) bound
  have le : 4*Nat.clog 2 t+2 ≤ t^3 := by
    have g := Nat.mul_le_mul_left t (show 4 ≤ t^2 by nlinarith)
    linarith only [show Nat.clog 2 t+1 ≤ t by omega,g]
  have h := c.trans (Nat.mul_le_mul_right _ le)
  have f := Nat.mul_le_mul_right (t^2) h
  linarith only [f]

lemma prefixes {t k s w : ℕ} (ht : 1 < t) (hs : 0 < s) (h : 2*s ≤ t)
    (dyadic : 2^(k+1) ≤ ((k+2)*t^2)^t)
    (pre : (k+2)*t^2*w ≤ ((k+2)*t^2)^s ∨
      2^(k+1)*((k+2)*t^2*w) ≤ ((k+2)*t^2)^(2*s)) :
    w ≤ (t^3)^(2*s-1) := by
  have tp : 0 < t := by omega
  rcases pre with early|late
  · have bill : w ≤ ((k+2)*t^2)^(s-1) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (k+2)*t^2)
      rw [← pow_succ',Nat.sub_add_cancel hs]
      exact early
    have le := bill.trans (Nat.pow_le_pow_left (small_base ht dyadic) _)
    rw [← pow_mul] at le
    exact le.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  · have h' : (2*s-1)*t^2 ≤ t^3 := by
      rw [show t^3=t*t^2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have bill : w ≤ ((2*s-1)*t^2)^(2*s-1) := by
      apply paid (k:=k) tp (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)]
    exact bill.trans (Nat.pow_le_pow_left h' _)

lemma no_singular {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (hc : p.Coprime b)
    (h : p ≠ 2) (he : p * σ 1 b = 2 * (b * b.divisors.card)) : False := by
  have hdiv : p ∣ b.divisors.card := by
    have h2 := (Nat.coprime_primes hp Nat.prime_two).mpr h
    exact hc.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_left ⟨_,he.symm⟩)
  rw [Nat.card_divisors hb.ne'] at hdiv
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨e,r,hqr,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' q prime.ne_one
  have cop := prime.coprime_iff_not_dvd.mpr hqr
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro hz; simp [hz] at eqn; omega)
  have heq : b.factorization q = e := by
    rw [eqn,Nat.factorization_mul (pow_ne_zero _ prime.ne_zero) hr.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hqr,add_zero,
      Nat.Prime.factorization_pow prime]
    simp
  rw [heq] at hpq
  have hpe := Nat.le_of_dvd (by omega) hpq
  rw [eqn,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
    (cop.pow_left e).card_divisors_mul,Nat.divisors_prime_pow prime,card_map,card_range] at he
  have hlt : σ 1 (q^e)*σ 1 r < 2*q^e*(r*r.divisors.card) :=
    (Nat.mul_lt_mul_of_pos_right (local_bounds prime e).1 (basic hr).1).trans_le
      (Nat.mul_le_mul_left _ (basic hr).2.1)
  have hk := Nat.mul_lt_mul_of_pos_left hlt hp.pos
  have hs := Nat.mul_le_mul_right (2*q^e*(r*r.divisors.card)) hpe
  nlinarith only [hk,hs,he]

lemma nonzero_slope {w p k : ℕ} (ow : Odd w) (hp : p.Prime) (op : Odd p)
    (hc : w.Coprime p) :
    2^(k+1)*(k+1)*(w*w.divisors.card) ≠ p*((2^(k+1)-1)*(σ 1 w)) := by
  have cp := (Nat.coprime_two_right.mpr op).pow_right k
  have ct := cp.mul_right hc.symm
  have pow : (σ 1 (2^k)) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom_sum_mul_add (1:ℕ) (k+1)
    norm_num at h
    rw [pow_succ]
    omega
  have cpw := (Nat.coprime_two_left.mpr ow).pow_left k
  intro eq
  refine no_singular (Nat.mul_pos (Nat.two_pow_pos _) ow.pos) hp ct
      (by intro h; rw [h] at op; exact (by decide : ¬ Odd (2 : ℕ)) op) ?_
  rw [cpw.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two,
    card_map,card_range,isMultiplicative_sigma.map_mul_of_coprime cpw,pow,← eq]
  ring

lemma tiny_tail {q : ℕ} (hq : 3 ≤ q) (e : ℕ) : e+1+1 < q*q^e := by
  induction e with
  | zero => rw [pow_zero,mul_one]; omega
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    have h := Nat.mul_le_mul_right q ih
    nlinarith only [ih,h,Nat.mul_le_mul_left (e+1+1) hq,hq]

lemma exact_tail {q f u v s : ℕ} (hq : 3 ≤ q) (hu : 0 < u)
    (geom : (q-1)*s+1 = q*q^f) (eq : u*s = v*(q^f*(f+1))) :
    0 < v ∧ q^f ∣ u ∧ q^f ≤ u ∧
    q*u/((q-1)*v) = f+1 ∧ q*u%((q-1)*v)*q^f = u := by
  let c := f+1
  let P := q^f
  let d := q-1
  have pp : 0 < P := pow_pos (by omega) _
  have small : c+1 < q*P := tiny_tail hq f
  have hpow : q*P*u = P*(c*(d*v)) + u := by
    have a1 := congrArg (fun t => t*u) geom
    have a2 := congrArg (fun t => (q-1)*t) eq
    unfold c P d
    linarith only [a1,a2]
  have hstrict : c*(d*v) < q*u := by
    apply Nat.lt_of_mul_lt_mul_left (a := P)
    linarith only [hpow,hu]
  let r := q*u-c*(d*v)
  have hr : 0 < r := Nat.sub_pos_of_lt hstrict
  have hdiv : q*u = c*(d*v)+r := by omega
  have hpr : P*r = u := by
    linarith only [hpow,congrArg (fun t => P*t) hdiv]
  have hsmall : r < d*v := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    linarith only [Nat.mul_lt_mul_of_pos_right small hr,hdiv,
      congrArg (fun t => q*t) hpr]
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hr.trans hsmall)
  have hquot : q*u/(d*v) = c :=
    Nat.div_eq_of_lt_le (by omega) (by linarith only [hdiv,hsmall])
  have hrem : q*u%(d*v) = r := by
    have hm := Nat.mod_add_div (q*u) (d*v)
    rw [hquot] at hm
    linarith only [hm,hdiv]
  have hdvd : P ∣ u := ⟨r,hpr.symm⟩
  refine ⟨hv,hdvd,Nat.le_of_dvd hu hdvd,hquot,?_⟩
  change q*u%(d*v)*P = u
  rw [hrem,mul_comm,hpr]

lemma positive_side {g h i j s l : ℕ} (hs : 0 < s)
    (lt : h < g) (eq : g*s+i*l=h*s+j*l) :
    i < j ∧ (g-h)*s = (j-i)*l := by
  have a := Nat.mul_lt_mul_of_pos_right lt hs
  have b : i < j := Nat.lt_of_mul_lt_mul_right (show i*l < j*l by omega)
  rw [Nat.sub_mul,Nat.sub_mul]
  exact ⟨b,by omega⟩

lemma slope_sides {q a b c l g s : ℕ} (hq : 1 < q)
    (hs : 0 < s) (hl : 0 < l) (non : a ≠ q*c)
    (local_eq : (q-1)*g+s=q*l) (eq : a*l=b*g+c*s) :
    (q*c < b+c ∧ (q-1)*a < q*b ∧ (b+c-q*c)*s = (q*b-(q-1)*a)*l) ∨
    (b+c < q*c ∧ q*b < (q-1)*a ∧ (q*c-(b+c))*s = ((q-1)*a-q*b)*l) := by
  have prev := Nat.sub_add_cancel (by omega : 1 ≤ q)
  have raw : (b+c)*s + (q-1)*a*l = q*c*s + q*b*l := by
    linarith only [congrArg (fun t => b*t) local_eq,congrArg (fun t => (q-1)*t) eq,
      congrArg (fun t => t*c*s) prev]
  rcases lt_trichotomy (q*c) (b+c) with h|h|h
  · exact Or.inl ⟨h,positive_side hs h raw⟩
  · rw [h] at raw
    have e : (q-1)*a=q*b := Nat.eq_of_mul_eq_mul_right hl (Nat.add_left_cancel raw)
    exfalso
    apply non
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q-1 by omega)
    linarith only [e,congrArg (fun t => q*t) h,congrArg (fun t => t*q*c) prev]
  · exact Or.inr ⟨h,positive_side hs h raw.symm⟩

lemma last_identity {q f a b c : ℕ} (hq : q.Prime)
    (non : a ≠ q*c) (eq : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let s := σ 1 (q^f)
    let l := q^f*(f+1)
    (q*c < b+c ∧ (q-1)*a < q*b ∧ (b+c-q*c)*s = (q*b-(q-1)*a)*l) ∨
    (b+c < q*c ∧ q*b < (q-1)*a ∧ (q*c-(b+c))*s = ((q-1)*a-q*b)*l) := by
  have local_eq := (local_bounds hq f).2
  have count : (q^f).divisors.card = f+1 := by
    rw [Nat.divisors_prime_pow hq,card_map,card_range]
  rw [count] at local_eq
  rw [← moment_at_power q f hq,← sigma_one_apply_prime_pow hq] at eq
  exact slope_sides hq.one_lt (basic (pow_pos hq.pos f)).1
      (Nat.mul_pos (pow_pos hq.pos _) (Nat.succ_pos _)) non local_eq eq

lemma directed {q a b c l s : ℕ} (hq : 1 < q) (hs : s < l)
    (side : (q*c < b+c ∧ (q-1)*a < q*b ∧ (b+c-q*c)*s = (q*b-(q-1)*a)*l) ∨
      (b+c < q*c ∧ q*b < (q-1)*a ∧ (q*c-(b+c))*s = ((q-1)*a-q*b)*l)) :
    (b+c < a ∧ q*c < b+c ∧ (q-1)*a < q*b ∧ (b+c-q*c)*s = (q*b-(q-1)*a)*l) ∨
    (a < b+c ∧ b+c < q*c ∧ q*b < (q-1)*a ∧ (q*c-(b+c))*s = ((q-1)*a-q*b)*l) := by
  have g : (q-1)*(b+c)+b+c=q*b+q*c := by
    linarith only [congrArg (fun t => t*(b+c)) (Nat.sub_add_cancel (by omega : 1 ≤ q))]
  rcases side with ⟨hu,hv,he⟩|⟨hu,hv,he⟩
  · refine Or.inl ⟨?_,hu,hv,he⟩
    have comp : q*b-(q-1)*a < b+c-q*c := by
      apply Nat.lt_of_mul_lt_mul_right (a:=l)
      rw [← he]
      exact Nat.mul_lt_mul_of_pos_left hs (Nat.sub_pos_of_lt hu)
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    omega
  · refine Or.inr ⟨?_,hu,hv,he⟩
    have comp : (q-1)*a-q*b < q*c-(b+c) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=l)
      rw [← he]
      exact Nat.mul_lt_mul_of_pos_left hs (Nat.sub_pos_of_lt hu)
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    omega

lemma final_quotients {q f a b c : ℕ} (hq : q.Prime) (oq : Odd q)
    (hf : 0 < f) (hb : 0 < b) (non : a ≠ q*c) (eq : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j)) :
    let h := (f+1)*a-((f+1)*b+c)
    0 < h ∧ q = (f*b+c-1)/h+1 ∧
    ((b+c < a ∧ q*c < b+c ∧ (q-1)*a < q*b ∧
      let u := b+c-q*c
      let v := q*b-(q-1)*a
      q^f ∣ u ∧ q*u/((q-1)*v) = f+1 ∧ q*u%((q-1)*v)*q^f = u) ∨
    (a < b+c ∧ b+c < q*c ∧ q*b < (q-1)*a ∧
      let u := q*c-(b+c)
      let v := (q-1)*a-q*b
      q^f ∣ u ∧ q*u/((q-1)*v) = f+1 ∧ q*u%((q-1)*v)*q^f = u)) := by
  have h3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp oq
    omega
  have geom : (q-1)*(σ 1 (q^f))+1 = q*q^f := by
    rw [sigma_one_apply_prime_pow hq,mul_comm (q-1)]
    have h := geom_sum_mul_add (q-1) (f+1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q),pow_succ' q f] at h
  have hs : σ 1 (q^f) < q^f*(f+1) :=
    (local_bounds hq f).1.trans_le (by rw [mul_comm _ (f+1)]; exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨pos,forced⟩ := force_last hq.one_lt hb hf eq
  refine ⟨pos,forced,?_⟩
  rcases directed hq.one_lt hs (last_identity hq non eq) with
    ⟨ha,hu,hv,he⟩|⟨ha,hu,hv,he⟩
  · obtain ⟨_,dvd,_,len,rest⟩ := exact_tail h3 (Nat.sub_pos_of_lt hu) geom he
    exact Or.inl ⟨ha,hu,hv,dvd,len,rest⟩
  · obtain ⟨_,dvd,_,len,rest⟩ := exact_tail h3 (Nat.sub_pos_of_lt hu) geom he
    exact Or.inr ⟨ha,hu,hv,dvd,len,rest⟩

lemma choose_tail {m k : ℕ} (hm : 1 < m) (om : Odd m) :
    let x := m*m.divisors.card-σ 1 m
    let y := (∑ i ∈ m.divisors, i*i.divisors.card)-m*m.divisors.card
    let t := m.divisors.card
    let d := 2^(k+1)
    let B := (k+2)*t^2
    d*(x-k*y)=x+y →
    k+2 ≤ (4*Nat.clog 2 t+2)*t ∧ d ≤ B^t ∧
    ∃ w q f : ℕ, 1 < w ∧ Odd w ∧ q.Prime ∧ Odd q ∧ w.Coprime q ∧
      (∀ i : ℕ, i.Prime → i ∣ w → i ≤ q) ∧ m = w*q^f ∧
      let s := w.divisors.card
      0 < f ∧ s*(f+1) = t ∧ 2*s ≤ t ∧ w ≤ (t^3)^(2*s-1) ∧
      (B*w ≤ B^s ∨ d*(B*w) ≤ B^(2*s)) ∧
      let a := d*(k+1)*(w*s)
      let b := (d*k+1)*(∑ j ∈ w.divisors, j*j.divisors.card)
      let c := (d-1)*(σ 1 w)
      let h := (f+1)*a-((f+1)*b+c)
      0 < h ∧ q = (f*b+c-1)/h+1 ∧
      ((b+c < a ∧ q*c < b+c ∧ (q-1)*a < q*b ∧
        let u := b+c-q*c
        let v := q*b-(q-1)*a
        q^f ∣ u ∧ q*u/((q-1)*v) = f+1 ∧ q*u%((q-1)*v)*q^f = u) ∨
      (a < b+c ∧ b+c < q*c ∧ q*b < (q-1)*a ∧
        let u := q*c-(b+c)
        let v := (q-1)*a-q*b
        q^f ∣ u ∧ q*u/((q-1)*v) = f+1 ∧ q*u%((q-1)*v)*q^f = u)) := by
  intro x y t d B bal
  have ht : 1 < t := two_divisors hm
  obtain ⟨dlim,_,eq,w,q,f,hw,hq,hf,hc,rep,order,count,pre,_⟩ := coupled hm bal
  have ow := om.of_dvd_nat (show w ∣ m from ⟨_,rep⟩)
  have oq := om.of_dvd_nat (show q ∣ m by
    rw [rep]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hf.ne') _)
  have cp : w.Coprime q := hc.of_dvd_right (dvd_pow_self _ hf.ne')
  have sl : 2*w.divisors.card ≤ t := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 2 ≤ f+1 by omega)).trans_eq count
  have wb := prefixes ht (card_pos hw) sl dlim pre
  let a := d*(k+1)*(w*w.divisors.card)
  let b := (d*k+1)*(∑ j ∈ w.divisors, j*j.divisors.card)
  let c := (d-1)*(σ 1 w)
  have bp : 0 < b := by
    obtain ⟨p,hs,hf,_⟩ := basic hw
    exact Nat.mul_pos (Nat.succ_pos _) (p.trans_le (hs.trans hf))
  have fact : a*(q^f*(f+1)) =
      b*(∑ j ∈ range (f+1),q^j*(j+1)) + c*(∑ j ∈ range (f+1),q^j) := by
    change d*(k+1)*(m*m.divisors.card)=(d*k+1)*(∑ i ∈ m.divisors, i*i.divisors.card)
      + (d-1)*(σ 1 m) at eq
    rw [rep,hc.card_divisors_mul,Nat.divisors_prime_pow hq,
      card_map,card_range,moment_mul hc,moment_at_power q f hq,
      isMultiplicative_sigma.map_mul_of_coprime hc,sigma_one_apply_prime_pow hq] at eq
    unfold a b c
    linarith only [eq]
  have result := final_quotients hq oq hf bp (nonzero_slope (k:=k) ow hq oq cp) fact
  have gt : 1 < w := by
    by_contra! h
    have e : w = 1 := by omega
    have ha : a = b+c := by
      unfold a b c
      have dp : 0 < d := Nat.two_pow_pos _
      simp only [e]
      simp
      rw [mul_add,mul_one]
      omega
    have hh : b+c < a ∨ a < b+c := result.2.2.imp And.left And.left
    omega
  exact ⟨short_cutoff (by omega : 0 < t) dlim,dlim,
    w,q,f,gt,ow,hq,oq,cp,order,rep,hf,count,sl,wb,pre,result⟩

/-- The proper prefix has positive deficit. -/
def H1 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ k : ℕ, k+2 ≤ (4*Nat.clog 2 t+2)*t →
    let d := 2^(k+1)
    let B := (k+2)*t^2
    d ≤ B^t → ∀ w : ℕ, 1 < w → Odd w →
      let s := w.divisors.card
      2*s ≤ t → s ∣ t → w ≤ (t^3)^(2*s-1) →
      (B*w ≤ B^s ∨ d*(B*w) ≤ B^(2*s)) →
      let f := t/s-1
      let a := d*(k+1)*(w*s)
      let b := (d*k+1)*(∑ j ∈ w.divisors, j*j.divisors.card)
      let c := (d-1)*(σ 1 w)
      let h := (f+1)*a-((f+1)*b+c)
      let q := (f*b+c-1)/h+1
      0 < h → q.Prime → Odd q → w.Coprime q →
      (∀ i : ℕ, i.Prime → i ∣ w → i ≤ q) →
      b+c < a → q*c < b+c → (q-1)*a < q*b →
      let u := b+c-q*c
      let v := q*b-(q-1)*a
      q ∣ u → q^f ≤ u → q*u/((q-1)*v) = f+1 →
      q*u%((q-1)*v)*q^f ≠ u

/-- The proper prefix has negative deficit. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ k : ℕ, k+2 ≤ (4*Nat.clog 2 t+2)*t →
    let d := 2^(k+1)
    let B := (k+2)*t^2
    d ≤ B^t → ∀ w : ℕ, 1 < w → Odd w →
      let s := w.divisors.card
      2*s ≤ t → s ∣ t → w ≤ (t^3)^(2*s-1) →
      (B*w ≤ B^s ∨ d*(B*w) ≤ B^(2*s)) →
      let f := t/s-1
      let a := d*(k+1)*(w*s)
      let b := (d*k+1)*(∑ j ∈ w.divisors, j*j.divisors.card)
      let c := (d-1)*(σ 1 w)
      let h := (f+1)*a-((f+1)*b+c)
      let q := (f*b+c-1)/h+1
      0 < h → q.Prime → Odd q → w.Coprime q →
      (∀ i : ℕ, i.Prime → i ∣ w → i ≤ q) →
      a < b+c → b+c < q*c → q*b < (q-1)*a →
      let u := q*c-(b+c)
      let v := (q-1)*a-q*b
      q ∣ u → q^f ≤ u → q*u/((q-1)*v) = f+1 →
      q*u%((q-1)*v)*q^f ≠ u

theorem test {m k : ℕ} (hm : 1 < m) (om : Odd m) (pos : H1) (neg : H2) :
    let x := m*m.divisors.card-σ 1 m
    let y := (∑ i ∈ m.divisors, i*i.divisors.card)-m*m.divisors.card
    2^(k+1)*(x-k*y) ≠ x+y := by
  intro x y he
  obtain ⟨kd,dt,w,q,f,hw,ow,hq,oq,hc,order,_,hf,ct,ls,wb,pre,hp,force,sign⟩ :=
    choose_tail hm om he
  have two := two_divisors hw
  have four : 4 ≤ m.divisors.card := by omega
  have divides : w.divisors.card ∣ m.divisors.card := ⟨f+1,ct.symm⟩
  have ff : m.divisors.card/w.divisors.card-1=f := by
    rw [← ct,Nat.mul_div_cancel_left _ (card_pos ow.pos),Nat.add_sub_cancel]
  have lt := pos _ four k kd dt w hw ow ls divides wb pre
  have gt := neg _ four k kd dt w hw ow ls divides wb pre
  dsimp only at lt gt
  rw [ff,← force] at lt gt
  have sub : ∀ u : ℕ, q^f ∣ u → q ∣ u := fun _ h => (dvd_pow_self _ hf.ne').trans h
  rcases sign with ⟨ha,hu,hv,div,len,rest⟩|⟨ha,hu,hv,div,len,rest⟩
  · exact lt hp hq oq hc order ha hu hv (sub _ div) (Nat.le_of_dvd (Nat.sub_pos_of_lt hu) div) len rest
  · exact gt hp hq oq hc order ha hu hv (sub _ div) (Nat.le_of_dvd (Nat.sub_pos_of_lt hu) div) len rest

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R3.H2 := by
  intro pos neg t k _ m _ om hm _ B C P dv _ h
  have eq : P*(B-k*C)= B+C := by
    have d : B-k*C=(B+C)/P := (congrArg (fun z : ℕ => z-k*C) h).trans (Nat.add_sub_cancel_left _ _)
    rw [d]
    exact Nat.mul_div_cancel' dv
  have v : (∑ i ∈ m.divisors, i*i.divisors.card) = m*m.divisors.card+C := by
    rw [← Nat.cons_self_properDivisors om.pos.ne',Finset.sum_cons,Nat.cons_self_properDivisors om.pos.ne']
  apply test (k:=k) hm om pos neg
  rw [v,Nat.add_sub_cancel_left]
  unfold B at eq
  rw [sigma_zero_apply] at eq
  exact eq

end OMA.R_OeisA245212_conjecture_R2_H2_R3_H2_R1
